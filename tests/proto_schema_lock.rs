//! Mechanical schema-lock test locking `src/proto.rs`, `src/aquery.rs`, and `src/graph.rs`
//! against the vendored official upstream Bazel protobuf schemas (`proto/build.proto` and
//! `proto/analysis_v2.proto`).
//!
//! Runs hermetically under both `cargo test` and `bazel test //...` with zero host `protoc`
//! dependency. Fails immediately if ANY tag number, wire type, repeated/singular cardinality,
//! nested message target, proto2 unpacked numeric modifier, or enum discriminator drifts from
//! upstream Bazel.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Cursor;

use bazel_delta::graph::BuildGraph;
use bazel_delta::proto::{
    Attribute, Configuration, ConfiguredTarget, CqueryResult, FilesetEntry, LabelDictUnaryEntry,
    LabelKeyedStringDictEntry, LabelListDictEntry, Rule, StreamedCqueryReader, Target, attribute,
    attribute_discriminator, fileset_entry, target, target_type,
};
use prost::Message;

// ---------------------------------------------------------------------------
// Minimal deterministic `.proto` (proto2 + proto3) parser
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ProtoSyntax {
    Proto2,
    Proto3,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ProtoLabel {
    Required,
    Optional,
    Repeated,
    Singular, // proto3 implicit presence
}

#[derive(Debug, Clone)]
struct ProtoField {
    label: ProtoLabel,
    proto_type: String,
    name: String,
    tag: u32,
    packed_option: Option<bool>,
}

#[derive(Debug, Clone)]
struct ProtoMessage {
    syntax: ProtoSyntax,
    fields_by_name: BTreeMap<String, ProtoField>,
    reserved_tags: BTreeSet<u32>,
}

#[derive(Debug, Clone)]
struct ProtoSchema {
    messages: BTreeMap<String, ProtoMessage>,
    enums: BTreeMap<String, BTreeMap<String, i32>>,
}

fn strip_proto_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut in_str = false;
    while i < bytes.len() {
        if in_str {
            let b = bytes[i];
            out.push(b as char);
            if b == b'\\' && i + 1 < bytes.len() {
                i += 1;
                out.push(bytes[i] as char);
            } else if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if bytes[i] == b'"' {
            in_str = true;
            out.push('"');
            i += 1;
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            out.push(' ');
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Str(String),
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Semi,
    Eq,
    Comma,
}

fn tokenize_proto(src: &str) -> Vec<Tok> {
    let clean = strip_proto_comments(src);
    let bytes = clean.as_bytes();
    let mut toks = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        match b {
            b'{' => {
                toks.push(Tok::LBrace);
                i += 1;
            }
            b'}' => {
                toks.push(Tok::RBrace);
                i += 1;
            }
            b'[' => {
                toks.push(Tok::LBracket);
                i += 1;
            }
            b']' => {
                toks.push(Tok::RBracket);
                i += 1;
            }
            b';' => {
                toks.push(Tok::Semi);
                i += 1;
            }
            b'=' => {
                toks.push(Tok::Eq);
                i += 1;
            }
            b',' => {
                toks.push(Tok::Comma);
                i += 1;
            }
            b'"' => {
                i += 1;
                let start = i;
                while i < bytes.len() && bytes[i] != b'"' {
                    if bytes[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
                toks.push(Tok::Str(clean[start..i].to_owned()));
                i = (i + 1).min(bytes.len());
            }
            _ => {
                let start = i;
                while i < bytes.len()
                    && !bytes[i].is_ascii_whitespace()
                    && !matches!(
                        bytes[i],
                        b'{' | b'}' | b'[' | b']' | b';' | b'=' | b',' | b'"'
                    )
                {
                    i += 1;
                }
                toks.push(Tok::Ident(clean[start..i].to_owned()));
            }
        }
    }
    toks
}

struct ProtoParser {
    toks: Vec<Tok>,
    pos: usize,
    syntax: ProtoSyntax,
    package: String,
}

impl ProtoParser {
    fn new(src: &str) -> Self {
        Self {
            toks: tokenize_proto(src),
            pos: 0,
            syntax: ProtoSyntax::Proto2,
            package: String::new(),
        }
    }

    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<Tok> {
        if self.pos < self.toks.len() {
            let t = self.toks[self.pos].clone();
            self.pos += 1;
            Some(t)
        } else {
            None
        }
    }

    fn expect_ident(&mut self) -> String {
        match self.next() {
            Some(Tok::Ident(s)) => s,
            other => panic!("expected ident in .proto, got {other:?}"),
        }
    }

    fn skip_until_semi(&mut self) {
        while let Some(tok) = self.next() {
            if tok == Tok::Semi {
                break;
            }
        }
    }

    fn parse_into(&mut self, schema: &mut ProtoSchema) {
        while let Some(tok) = self.peek().cloned() {
            match tok {
                Tok::Ident(ref kw) if kw == "syntax" => {
                    self.next();
                    assert_eq!(self.next(), Some(Tok::Eq));
                    let s = match self.next() {
                        Some(Tok::Str(s)) => s,
                        other => panic!("expected syntax string, got {other:?}"),
                    };
                    self.syntax = match s.as_str() {
                        "proto2" => ProtoSyntax::Proto2,
                        "proto3" => ProtoSyntax::Proto3,
                        other => panic!("unsupported syntax {other}"),
                    };
                    assert_eq!(self.next(), Some(Tok::Semi));
                }
                Tok::Ident(ref kw) if kw == "package" => {
                    self.next();
                    self.package = self.expect_ident();
                    assert_eq!(self.next(), Some(Tok::Semi));
                }
                Tok::Ident(ref kw) if kw == "import" || kw == "option" => {
                    self.skip_until_semi();
                }
                Tok::Ident(ref kw) if kw == "message" => {
                    self.next();
                    let name = self.expect_ident();
                    let prefix = self.package.clone();
                    self.parse_message(&prefix, &name, schema);
                }
                Tok::Ident(ref kw) if kw == "enum" => {
                    self.next();
                    let name = self.expect_ident();
                    let prefix = self.package.clone();
                    self.parse_enum(&prefix, &name, schema);
                }
                Tok::Semi => {
                    self.next();
                }
                other => panic!("unexpected top-level token in .proto: {other:?}"),
            }
        }
    }

    fn parse_enum(&mut self, prefix: &str, name: &str, schema: &mut ProtoSchema) {
        let fq = if prefix.is_empty() {
            name.to_owned()
        } else {
            format!("{prefix}.{name}")
        };
        assert_eq!(self.next(), Some(Tok::LBrace));
        let mut variants = BTreeMap::new();
        while let Some(tok) = self.peek().cloned() {
            match tok {
                Tok::RBrace => {
                    self.next();
                    break;
                }
                Tok::Semi => {
                    self.next();
                }
                Tok::Ident(ref kw) if kw == "option" || kw == "reserved" => {
                    self.skip_until_semi();
                }
                Tok::Ident(vname) => {
                    self.next();
                    assert_eq!(self.next(), Some(Tok::Eq));
                    let val_str = self.expect_ident();
                    let val: i32 = val_str
                        .parse()
                        .unwrap_or_else(|e| panic!("invalid enum value `{val_str}` in {fq}: {e}"));
                    // Skip optional `[...]` enum value options before `;`
                    self.skip_until_semi();
                    variants.insert(vname, val);
                }
                other => panic!("unexpected token in enum {fq}: {other:?}"),
            }
        }
        schema.enums.insert(fq, variants);
    }

    fn parse_message(&mut self, prefix: &str, name: &str, schema: &mut ProtoSchema) {
        let fq = if prefix.is_empty() {
            name.to_owned()
        } else {
            format!("{prefix}.{name}")
        };
        assert_eq!(self.next(), Some(Tok::LBrace));
        let mut msg = ProtoMessage {
            syntax: self.syntax,
            fields_by_name: BTreeMap::new(),
            reserved_tags: BTreeSet::new(),
        };

        while let Some(tok) = self.peek().cloned() {
            match tok {
                Tok::RBrace => {
                    self.next();
                    break;
                }
                Tok::Semi => {
                    self.next();
                }
                Tok::Ident(ref kw) if kw == "message" => {
                    self.next();
                    let child = self.expect_ident();
                    self.parse_message(&fq, &child, schema);
                }
                Tok::Ident(ref kw) if kw == "enum" => {
                    self.next();
                    let child = self.expect_ident();
                    self.parse_enum(&fq, &child, schema);
                }
                Tok::Ident(ref kw) if kw == "option" || kw == "extensions" => {
                    self.skip_until_semi();
                }
                Tok::Ident(ref kw) if kw == "reserved" => {
                    self.next();
                    self.parse_reserved(&mut msg.reserved_tags);
                }
                Tok::Ident(_) => {
                    let field = self.parse_field();
                    msg.fields_by_name.insert(field.name.clone(), field);
                }
                other => panic!("unexpected token in message {fq}: {other:?}"),
            }
        }

        schema.messages.insert(fq, msg);
    }

    fn parse_reserved(&mut self, reserved: &mut BTreeSet<u32>) {
        loop {
            match self.next() {
                Some(Tok::Semi) | None => break,
                Some(Tok::Comma) => {}
                Some(Tok::Str(_)) => {} // reserved field name
                Some(Tok::Ident(s)) => {
                    if let Ok(start) = s.parse::<u32>() {
                        if matches!(self.peek(), Some(Tok::Ident(kw)) if kw == "to") {
                            self.next(); // consume "to"
                            let end_s = self.expect_ident();
                            let end = end_s.parse::<u32>().unwrap_or(start);
                            for t in start..=end {
                                reserved.insert(t);
                            }
                        } else {
                            reserved.insert(start);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn parse_field(&mut self) -> ProtoField {
        let first = self.expect_ident();
        let (label, proto_type) = match first.as_str() {
            "required" => (ProtoLabel::Required, self.expect_ident()),
            "optional" => (ProtoLabel::Optional, self.expect_ident()),
            "repeated" => (ProtoLabel::Repeated, self.expect_ident()),
            _ => (ProtoLabel::Singular, first),
        };
        let name = self.expect_ident();
        assert_eq!(self.next(), Some(Tok::Eq));
        let tag_s = self.expect_ident();
        let tag: u32 = tag_s
            .parse()
            .unwrap_or_else(|e| panic!("invalid field tag `{tag_s}` for field `{name}`: {e}"));

        let mut packed_option = None;
        if matches!(self.peek(), Some(Tok::LBracket)) {
            self.next();
            let mut depth = 1usize;
            let mut opt_tokens = Vec::new();
            while depth > 0 {
                match self.next() {
                    Some(Tok::LBracket) => depth += 1,
                    Some(Tok::RBracket) => depth -= 1,
                    Some(t) => opt_tokens.push(t),
                    None => panic!("unclosed `[` on field `{name}`"),
                }
            }
            for w in opt_tokens.windows(3) {
                if let [Tok::Ident(k), Tok::Eq, Tok::Ident(v)] = w
                    && k == "packed"
                {
                    packed_option = Some(v == "true");
                }
            }
        }
        assert_eq!(self.next(), Some(Tok::Semi));
        ProtoField {
            label,
            proto_type,
            name,
            tag,
            packed_option,
        }
    }
}

impl ProtoSchema {
    fn resolve_type(&self, enclosing_msg_fq: &str, raw_type: &str) -> ResolvedProtoType {
        match raw_type {
            "string" => return ResolvedProtoType::Scalar("string"),
            "bool" => return ResolvedProtoType::Scalar("bool"),
            "int32" => return ResolvedProtoType::Scalar("int32"),
            "uint32" => return ResolvedProtoType::Scalar("uint32"),
            "int64" => return ResolvedProtoType::Scalar("int64"),
            "uint64" => return ResolvedProtoType::Scalar("uint64"),
            "bytes" => return ResolvedProtoType::Scalar("bytes"),
            _ => {}
        }

        // Qualified name directly in schema
        if self.messages.contains_key(raw_type) {
            return ResolvedProtoType::Message(raw_type.to_owned());
        }
        if self.enums.contains_key(raw_type) {
            return ResolvedProtoType::Enum(raw_type.to_owned());
        }

        // Walk enclosing scopes from innermost to package root
        let mut scope = enclosing_msg_fq;
        loop {
            let candidate = format!("{scope}.{raw_type}");
            if self.messages.contains_key(&candidate) {
                return ResolvedProtoType::Message(candidate);
            }
            if self.enums.contains_key(&candidate) {
                return ResolvedProtoType::Enum(candidate);
            }
            match scope.rsplit_once('.') {
                Some((parent, _)) => scope = parent,
                None => break,
            }
        }

        panic!("could not resolve proto type `{raw_type}` inside `{enclosing_msg_fq}`");
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ResolvedProtoType {
    Scalar(&'static str),
    Enum(String),
    Message(String),
}

// ---------------------------------------------------------------------------
// Rust `#[derive(..., Message)]` source extractor
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct RustField {
    prost_kind: String,
    is_repeated: bool,
    is_optional: bool,
    packed: Option<bool>,
    tag: u32,
    field_name: String,
    rust_type: String,
}

#[derive(Debug, Clone)]
struct RustMessage {
    struct_name: String,
    fields: Vec<RustField>,
}

fn parse_rust_messages(src: &str) -> Vec<RustMessage> {
    let lines: Vec<&str> = src.lines().collect();
    let mut out = Vec::new();
    let mut i = 0;

    while i < lines.len() {
        let trimmed = lines[i].trim();
        let has_message_derive = trimmed.starts_with("#[derive(") && trimmed.contains("Message");
        if !has_message_derive {
            i += 1;
            continue;
        }

        // Advance to `pub struct Foo {`
        i += 1;
        while i < lines.len() && !lines[i].trim().starts_with("pub struct ") {
            i += 1;
        }
        if i >= lines.len() {
            break;
        }
        let header = lines[i].trim();
        let struct_name = header
            .strip_prefix("pub struct ")
            .unwrap()
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .next()
            .unwrap()
            .to_owned();
        assert!(
            header.contains('{'),
            "expected `{{` on struct header for {struct_name}"
        );
        i += 1;

        let mut fields = Vec::new();
        let mut pending_prost: Option<String> = None;

        while i < lines.len() {
            let line = lines[i].trim();
            if line == "}" {
                i += 1;
                break;
            }
            if let Some(rest) = line.strip_prefix("#[prost(") {
                let inner = rest
                    .strip_suffix(")]")
                    .unwrap_or_else(|| panic!("expected `)]` on prost attr: {line}"));
                pending_prost = Some(inner.to_owned());
                i += 1;
                continue;
            }
            if let Some(rest) = line.strip_prefix("pub ") {
                let prost_attr = pending_prost.take().unwrap_or_else(|| {
                    panic!("missing #[prost(...)] before field `{line}` in `{struct_name}`")
                });
                let (raw_name, raw_ty) = rest
                    .split_once(':')
                    .unwrap_or_else(|| panic!("expected `:` in field `{line}` of `{struct_name}`"));
                let field_name = raw_name
                    .trim()
                    .strip_prefix("r#")
                    .unwrap_or(raw_name.trim())
                    .to_owned();
                let rust_type = raw_ty.trim().trim_end_matches(',').trim().to_owned();

                let mut prost_kind = String::new();
                let mut is_repeated = false;
                let mut is_optional = false;
                let mut packed = None;
                let mut tag = None;

                for part in prost_attr.split(',').map(str::trim) {
                    if let Some(v) = part.strip_prefix("tag = ") {
                        let unquoted = v.trim_matches('"');
                        tag = Some(unquoted.parse::<u32>().unwrap_or_else(|e| {
                            panic!("bad tag `{unquoted}` in `{struct_name}.{field_name}`: {e}")
                        }));
                    } else if let Some(v) = part.strip_prefix("packed = ") {
                        packed = Some(v.trim_matches('"') == "true");
                    } else if part == "repeated" {
                        is_repeated = true;
                    } else if part == "optional" {
                        is_optional = true;
                    } else if prost_kind.is_empty() {
                        prost_kind = part.to_owned();
                    } else {
                        panic!("unhandled prost attr token `{part}` on `{struct_name}.{field_name}`");
                    }
                }

                fields.push(RustField {
                    prost_kind,
                    is_repeated,
                    is_optional,
                    packed,
                    tag: tag.unwrap_or_else(|| {
                        panic!("missing tag in #[prost(...)] on `{struct_name}.{field_name}`")
                    }),
                    field_name,
                    rust_type,
                });
            }
            i += 1;
        }

        out.push(RustMessage {
            struct_name,
            fields,
        });
    }

    out
}

fn extract_generic_inner<'a>(ty: &'a str, wrapper: &str) -> Option<&'a str> {
    ty.strip_prefix(wrapper)
        .and_then(|s| s.strip_prefix('<'))
        .and_then(|s| s.strip_suffix('>'))
}

fn load_schema() -> ProtoSchema {
    let mut schema = ProtoSchema {
        messages: BTreeMap::new(),
        enums: BTreeMap::new(),
    };
    for path in ["proto/build.proto", "proto/analysis_v2.proto"] {
        let content = fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("failed to read vendored `{path}`: {e}"));
        let mut parser = ProtoParser::new(&content);
        parser.parse_into(&mut schema);
    }
    schema
}

// ---------------------------------------------------------------------------
// Schema-lock tests
// ---------------------------------------------------------------------------

#[test]
fn proto_rs_and_aquery_rs_match_vendored_upstream_protos() {
    let schema = load_schema();

    // Explicit 1-to-1 mapping from every Rust `Message` struct in `src/proto.rs` and
    // `src/aquery.rs` to its canonical upstream `.proto` message name.
    // Any unmapped `#[derive(..., Message)]` struct fails this test immediately!
    let proto_rs_map: BTreeMap<&str, &str> = BTreeMap::from([
        ("Target", "blaze_query.Target"),
        ("Rule", "blaze_query.Rule"),
        ("ConfiguredRuleInput", "blaze_query.ConfiguredRuleInput"),
        ("Attribute", "blaze_query.Attribute"),
        ("License", "blaze_query.License"),
        ("StringDictEntry", "blaze_query.StringDictEntry"),
        ("LabelDictUnaryEntry", "blaze_query.LabelDictUnaryEntry"),
        ("LabelListDictEntry", "blaze_query.LabelListDictEntry"),
        (
            "LabelKeyedStringDictEntry",
            "blaze_query.LabelKeyedStringDictEntry",
        ),
        ("StringListDictEntry", "blaze_query.StringListDictEntry"),
        ("FilesetEntry", "blaze_query.FilesetEntry"),
        ("SelectorList", "blaze_query.Attribute.SelectorList"),
        ("Selector", "blaze_query.Attribute.Selector"),
        ("SelectorEntry", "blaze_query.Attribute.SelectorEntry"),
        ("SourceFile", "blaze_query.SourceFile"),
        ("GeneratedFile", "blaze_query.GeneratedFile"),
        ("PackageGroup", "blaze_query.PackageGroup"),
        ("EnvironmentGroup", "blaze_query.EnvironmentGroup"),
        ("CqueryResult", "analysis.CqueryResult"),
        ("ConfiguredTarget", "analysis.ConfiguredTarget"),
        ("Configuration", "analysis.Configuration"),
    ]);

    let aquery_rs_map: BTreeMap<&str, &str> = BTreeMap::from([
        ("ActionGraphContainer", "analysis.ActionGraphContainer"),
        ("AqueryArtifact", "analysis.Artifact"),
        ("AqueryAction", "analysis.Action"),
        ("AqueryKeyValuePair", "analysis.KeyValuePair"),
        ("AqueryTarget", "analysis.Target"),
        ("RuleClass", "analysis.RuleClass"),
        ("DepSetOfFiles", "analysis.DepSetOfFiles"),
        ("AqueryConfiguration", "analysis.Configuration"),
        ("PathFragment", "analysis.PathFragment"),
    ]);

    // Documented backwards-compatible Rust field name alias for upstream Bazel's
    // `DEPRECATED_is_skylark = 10` rename (same tag 10 and type `bool`).
    let field_aliases: BTreeMap<(&str, &str), &str> =
        BTreeMap::from([(("blaze_query.Rule", "is_skylark"), "DEPRECATED_is_skylark")]);

    let mut total_structs_checked = 0usize;
    let mut total_fields_checked = 0usize;

    for (file_path, struct_map) in [
        ("src/proto.rs", &proto_rs_map),
        ("src/aquery.rs", &aquery_rs_map),
    ] {
        let src = fs::read_to_string(file_path)
            .unwrap_or_else(|e| panic!("failed to read `{file_path}`: {e}"));
        let rust_msgs = parse_rust_messages(&src);
        assert!(
            !rust_msgs.is_empty(),
            "expected prost Message structs in `{file_path}`"
        );

        let seen_names: BTreeSet<&str> = rust_msgs
            .iter()
            .map(|m| m.struct_name.as_str())
            .collect();
        let expected_names: BTreeSet<&str> = struct_map.keys().copied().collect();
        assert_eq!(
            seen_names, expected_names,
            "Message struct set in `{file_path}` drifted from schema-lock mapping"
        );

        for rmsg in &rust_msgs {
            total_structs_checked += 1;
            let fq_proto_msg = struct_map[rmsg.struct_name.as_str()];
            let pmsg = schema.messages.get(fq_proto_msg).unwrap_or_else(|| {
                panic!("mapped proto message `{fq_proto_msg}` missing from vendored `.proto`")
            });

            let mut used_tags = BTreeSet::new();
            for rfield in &rmsg.fields {
                total_fields_checked += 1;
                assert!(
                    used_tags.insert(rfield.tag),
                    "duplicate prost tag {} in `{}` (`{file_path}`)",
                    rfield.tag,
                    rmsg.struct_name
                );
                assert!(
                    !pmsg.reserved_tags.contains(&rfield.tag),
                    "field `{}.{}` uses RESERVED tag {} in `{fq_proto_msg}`",
                    rmsg.struct_name,
                    rfield.field_name,
                    rfield.tag
                );

                let proto_field_name = field_aliases
                    .get(&(fq_proto_msg, rfield.field_name.as_str()))
                    .copied()
                    .unwrap_or(rfield.field_name.as_str());

                let pfield = pmsg.fields_by_name.get(proto_field_name).unwrap_or_else(|| {
                    panic!(
                        "field `{}.{}` (`{file_path}`) does not exist in `{fq_proto_msg}`",
                        rmsg.struct_name, rfield.field_name
                    )
                });

                // 1. Exact tag match
                assert_eq!(
                    rfield.tag, pfield.tag,
                    "TAG MISMATCH on `{}.{}` vs `{fq_proto_msg}.{}`: Rust has tag {}, upstream .proto has tag {}",
                    rmsg.struct_name, rfield.field_name, pfield.name, rfield.tag, pfield.tag
                );

                // 2. Cardinality match
                let proto_repeated = pfield.label == ProtoLabel::Repeated;
                assert_eq!(
                    rfield.is_repeated, proto_repeated,
                    "CARDINALITY MISMATCH on `{}.{}` vs `{fq_proto_msg}.{}`",
                    rmsg.struct_name, rfield.field_name, pfield.name
                );

                let inner_rust_ty = if proto_repeated {
                    extract_generic_inner(&rfield.rust_type, "Vec").unwrap_or_else(|| {
                        panic!(
                            "repeated field `{}.{}` must be `Vec<T>`, got `{}`",
                            rmsg.struct_name, rfield.field_name, rfield.rust_type
                        )
                    })
                } else if rfield.is_optional {
                    extract_generic_inner(&rfield.rust_type, "Option").unwrap_or_else(|| {
                        panic!(
                            "optional field `{}.{}` must be `Option<T>`, got `{}`",
                            rmsg.struct_name, rfield.field_name, rfield.rust_type
                        )
                    })
                } else {
                    assert!(
                        extract_generic_inner(&rfield.rust_type, "Vec").is_none(),
                        "singular field `{}.{}` must not be `Vec<T>`",
                        rmsg.struct_name,
                        rfield.field_name
                    );
                    rfield.rust_type.as_str()
                };

                // 3. Wire type + nested message target match
                let resolved = schema.resolve_type(fq_proto_msg, &pfield.proto_type);
                match &resolved {
                    ResolvedProtoType::Scalar(scalar) => {
                        assert_eq!(
                            rfield.prost_kind, *scalar,
                            "WIRE TYPE MISMATCH on `{}.{}`: Rust prost has `{}`, .proto has `{scalar}`",
                            rmsg.struct_name, rfield.field_name, rfield.prost_kind
                        );
                        let expected_rust_scalar = match *scalar {
                            "string" => "String",
                            "bool" => "bool",
                            "int32" => "i32",
                            "uint32" => "u32",
                            "int64" => "i64",
                            "uint64" => "u64",
                            "bytes" => "Vec<u8>",
                            other => panic!("unhandled scalar `{other}`"),
                        };
                        assert_eq!(
                            inner_rust_ty, expected_rust_scalar,
                            "RUST TYPE MISMATCH on `{}.{}`: expected `{expected_rust_scalar}`, got `{inner_rust_ty}`",
                            rmsg.struct_name, rfield.field_name
                        );
                    }
                    ResolvedProtoType::Enum(_) => {
                        assert_eq!(
                            rfield.prost_kind, "int32",
                            "ENUM WIRE TYPE MISMATCH on `{}.{}`: expected `int32`, got `{}`",
                            rmsg.struct_name, rfield.field_name, rfield.prost_kind
                        );
                        assert_eq!(
                            inner_rust_ty, "i32",
                            "ENUM RUST TYPE MISMATCH on `{}.{}`: expected `i32`, got `{inner_rust_ty}`",
                            rmsg.struct_name, rfield.field_name
                        );
                    }
                    ResolvedProtoType::Message(target_fq) => {
                        assert_eq!(
                            rfield.prost_kind, "message",
                            "MESSAGE WIRE TYPE MISMATCH on `{}.{}`: expected `message`, got `{}`",
                            rmsg.struct_name, rfield.field_name, rfield.prost_kind
                        );
                        let mapped_target = struct_map.get(inner_rust_ty).unwrap_or_else(|| {
                            panic!(
                                "nested message type `{inner_rust_ty}` on `{}.{}` is not in schema-lock map for `{file_path}`",
                                rmsg.struct_name, rfield.field_name
                            )
                        });
                        assert_eq!(
                            *mapped_target,
                            target_fq.as_str(),
                            "NESTED MESSAGE TYPE MISMATCH on `{}.{}`: Rust `{inner_rust_ty}` maps to `{mapped_target}`, upstream .proto declares `{target_fq}`",
                            rmsg.struct_name,
                            rfield.field_name
                        );
                    }
                }

                // 4. Proto2 unpacked repeated numeric/enum check (`packed = "false"`)
                let is_packable_primitive = matches!(
                    resolved,
                    ResolvedProtoType::Scalar("int32" | "uint32" | "int64" | "uint64" | "bool")
                        | ResolvedProtoType::Enum(_)
                );
                if pmsg.syntax == ProtoSyntax::Proto2
                    && proto_repeated
                    && is_packable_primitive
                    && pfield.packed_option != Some(true)
                {
                    assert_eq!(
                        rfield.packed,
                        Some(false),
                        "PROTO2 UNPACKED REPEATED NUMERIC MISMATCH on `{}.{}`: proto2 `repeated {}` without `[packed = true]` must declare `packed = \"false\"`",
                        rmsg.struct_name,
                        rfield.field_name,
                        pfield.proto_type
                    );
                }
            }
        }
    }

    assert_eq!(total_structs_checked, 30, "expected 21 proto.rs + 9 aquery.rs structs");
    assert!(
        total_fields_checked >= 130,
        "unexpectedly low field count checked: {total_fields_checked}"
    );
}

#[test]
fn enum_discriminators_and_constants_match_build_proto_1_to_1() {
    let schema = load_schema();

    // 1. blaze_query.Target.Discriminator
    let proto_target_disc = &schema.enums["blaze_query.Target.Discriminator"];
    let rust_target_disc: BTreeMap<&str, i32> = BTreeMap::from([
        ("RULE", target::Discriminator::Rule as i32),
        ("SOURCE_FILE", target::Discriminator::SourceFile as i32),
        (
            "GENERATED_FILE",
            target::Discriminator::GeneratedFile as i32,
        ),
        (
            "PACKAGE_GROUP",
            target::Discriminator::PackageGroup as i32,
        ),
        (
            "ENVIRONMENT_GROUP",
            target::Discriminator::EnvironmentGroup as i32,
        ),
    ]);
    assert_eq!(
        proto_target_disc.len(),
        rust_target_disc.len(),
        "Target.Discriminator variant count mismatch"
    );
    for (k, &v) in proto_target_disc {
        assert_eq!(
            rust_target_disc.get(k.as_str()).copied(),
            Some(v),
            "Target.Discriminator::{k} mismatch"
        );
        assert!(
            target::Discriminator::try_from(v).is_ok(),
            "target::Discriminator::try_from({v}) failed for {k}"
        );
    }
    assert_eq!(target_type::RULE, proto_target_disc["RULE"]);
    assert_eq!(target_type::SOURCE_FILE, proto_target_disc["SOURCE_FILE"]);
    assert_eq!(
        target_type::GENERATED_FILE,
        proto_target_disc["GENERATED_FILE"]
    );
    assert_eq!(
        target_type::PACKAGE_GROUP,
        proto_target_disc["PACKAGE_GROUP"]
    );
    assert_eq!(
        target_type::ENVIRONMENT_GROUP,
        proto_target_disc["ENVIRONMENT_GROUP"]
    );

    // 2. blaze_query.Attribute.Discriminator (ALL 21 variants!)
    let proto_attr_disc = &schema.enums["blaze_query.Attribute.Discriminator"];
    let rust_attr_disc: BTreeMap<&str, (i32, i32)> = BTreeMap::from([
        (
            "INTEGER",
            (
                attribute::Discriminator::Integer as i32,
                attribute_discriminator::INTEGER,
            ),
        ),
        (
            "STRING",
            (
                attribute::Discriminator::String as i32,
                attribute_discriminator::STRING,
            ),
        ),
        (
            "LABEL",
            (
                attribute::Discriminator::Label as i32,
                attribute_discriminator::LABEL,
            ),
        ),
        (
            "OUTPUT",
            (
                attribute::Discriminator::Output as i32,
                attribute_discriminator::OUTPUT,
            ),
        ),
        (
            "STRING_LIST",
            (
                attribute::Discriminator::StringList as i32,
                attribute_discriminator::STRING_LIST,
            ),
        ),
        (
            "LABEL_LIST",
            (
                attribute::Discriminator::LabelList as i32,
                attribute_discriminator::LABEL_LIST,
            ),
        ),
        (
            "OUTPUT_LIST",
            (
                attribute::Discriminator::OutputList as i32,
                attribute_discriminator::OUTPUT_LIST,
            ),
        ),
        (
            "DISTRIBUTION_SET",
            (
                attribute::Discriminator::DistributionSet as i32,
                attribute_discriminator::DISTRIBUTION_SET,
            ),
        ),
        (
            "LICENSE",
            (
                attribute::Discriminator::License as i32,
                attribute_discriminator::LICENSE,
            ),
        ),
        (
            "STRING_DICT",
            (
                attribute::Discriminator::StringDict as i32,
                attribute_discriminator::STRING_DICT,
            ),
        ),
        (
            "FILESET_ENTRY_LIST",
            (
                attribute::Discriminator::FilesetEntryList as i32,
                attribute_discriminator::FILESET_ENTRY_LIST,
            ),
        ),
        (
            "LABEL_LIST_DICT",
            (
                attribute::Discriminator::LabelListDict as i32,
                attribute_discriminator::LABEL_LIST_DICT,
            ),
        ),
        (
            "STRING_LIST_DICT",
            (
                attribute::Discriminator::StringListDict as i32,
                attribute_discriminator::STRING_LIST_DICT,
            ),
        ),
        (
            "BOOLEAN",
            (
                attribute::Discriminator::Boolean as i32,
                attribute_discriminator::BOOLEAN,
            ),
        ),
        (
            "TRISTATE",
            (
                attribute::Discriminator::Tristate as i32,
                attribute_discriminator::TRISTATE,
            ),
        ),
        (
            "INTEGER_LIST",
            (
                attribute::Discriminator::IntegerList as i32,
                attribute_discriminator::INTEGER_LIST,
            ),
        ),
        (
            "DEPRECATED_STRING_DICT_UNARY",
            (
                attribute::Discriminator::DeprecatedStringDictUnary as i32,
                attribute_discriminator::DEPRECATED_STRING_DICT_UNARY,
            ),
        ),
        (
            "UNKNOWN",
            (
                attribute::Discriminator::Unknown as i32,
                attribute_discriminator::UNKNOWN,
            ),
        ),
        (
            "LABEL_DICT_UNARY",
            (
                attribute::Discriminator::LabelDictUnary as i32,
                attribute_discriminator::LABEL_DICT_UNARY,
            ),
        ),
        (
            "SELECTOR_LIST",
            (
                attribute::Discriminator::SelectorList as i32,
                attribute_discriminator::SELECTOR_LIST,
            ),
        ),
        (
            "LABEL_KEYED_STRING_DICT",
            (
                attribute::Discriminator::LabelKeyedStringDict as i32,
                attribute_discriminator::LABEL_KEYED_STRING_DICT,
            ),
        ),
    ]);
    assert_eq!(
        proto_attr_disc.len(),
        rust_attr_disc.len(),
        "Attribute.Discriminator variant count mismatch: proto has {}, rust has {}",
        proto_attr_disc.len(),
        rust_attr_disc.len()
    );
    for (k, &v) in proto_attr_disc {
        let (enum_v, const_v) = rust_attr_disc
            .get(k.as_str())
            .copied()
            .unwrap_or_else(|| panic!("missing Attribute.Discriminator variant `{k}` in Rust"));
        assert_eq!(enum_v, v, "attribute::Discriminator::{k} mismatch");
        assert_eq!(const_v, v, "attribute_discriminator::{k} mismatch");
        assert!(
            attribute::Discriminator::try_from(v).is_ok(),
            "attribute::Discriminator::try_from({v}) failed for {k}"
        );
    }

    // 3. blaze_query.Attribute.Tristate
    let proto_tristate = &schema.enums["blaze_query.Attribute.Tristate"];
    let rust_tristate: BTreeMap<&str, i32> = BTreeMap::from([
        ("NO", attribute::Tristate::No as i32),
        ("YES", attribute::Tristate::Yes as i32),
        ("AUTO", attribute::Tristate::Auto as i32),
    ]);
    assert_eq!(proto_tristate.len(), rust_tristate.len());
    for (k, &v) in proto_tristate {
        assert_eq!(rust_tristate.get(k.as_str()).copied(), Some(v));
    }

    // 4. blaze_query.FilesetEntry.SymlinkBehavior
    let proto_symlink = &schema.enums["blaze_query.FilesetEntry.SymlinkBehavior"];
    let rust_symlink: BTreeMap<&str, i32> = BTreeMap::from([
        ("COPY", fileset_entry::SymlinkBehavior::Copy as i32),
        (
            "DEREFERENCE",
            fileset_entry::SymlinkBehavior::Dereference as i32,
        ),
    ]);
    assert_eq!(proto_symlink.len(), rust_symlink.len());
    for (k, &v) in proto_symlink {
        assert_eq!(rust_symlink.get(k.as_str()).copied(), Some(v));
    }
}

#[test]
fn graph_rs_uses_typed_attribute_discriminator_without_raw_magic_integers() {
    let graph_src = fs::read_to_string("src/graph.rs").expect("read src/graph.rs");
    assert!(
        !graph_src.contains("match attr.r#type"),
        "src/graph.rs must not match raw integer `attr.r#type`; use `attr.discriminator()`"
    );
    assert!(
        graph_src.contains("attr.discriminator()"),
        "src/graph.rs must dispatch on typed `attr.discriminator()`"
    );
    for variant in [
        "AttributeDiscriminator::Label",
        "AttributeDiscriminator::LabelList",
        "AttributeDiscriminator::LabelListDict",
        "AttributeDiscriminator::LabelDictUnary",
        "AttributeDiscriminator::LabelKeyedStringDict",
        "AttributeDiscriminator::FilesetEntryList",
    ] {
        assert!(
            graph_src.contains(variant),
            "src/graph.rs must explicitly handle `{variant}`"
        );
    }
}

#[test]
fn cquery_ingests_all_label_bearing_discriminators_and_inline_configuration() {
    let chunk = CqueryResult {
        results: vec![ConfiguredTarget {
            target: Some(Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//app:main".into()),
                    rule_class: Some("custom_rule".into()),
                    attribute: vec![
                        Attribute {
                            name: Some("single_label".into()),
                            r#type: Some(attribute_discriminator::LABEL),
                            string_value: Some("//dep:single".into()),
                            ..Default::default()
                        },
                        Attribute {
                            name: Some("label_list".into()),
                            r#type: Some(attribute_discriminator::LABEL_LIST),
                            string_list_value: vec!["//dep:list_a".into()],
                            ..Default::default()
                        },
                        Attribute {
                            name: Some("label_list_dict".into()),
                            r#type: Some(attribute_discriminator::LABEL_LIST_DICT),
                            label_list_dict_value: vec![LabelListDictEntry {
                                key: Some("k".into()),
                                value: vec!["//dep:lld".into()],
                            }],
                            ..Default::default()
                        },
                        Attribute {
                            name: Some("label_dict_unary".into()),
                            r#type: Some(attribute_discriminator::LABEL_DICT_UNARY),
                            label_dict_unary_value: vec![LabelDictUnaryEntry {
                                key: Some("k".into()),
                                value: Some("//dep:ldu".into()),
                            }],
                            ..Default::default()
                        },
                        Attribute {
                            name: Some("label_keyed_string_dict".into()),
                            r#type: Some(attribute_discriminator::LABEL_KEYED_STRING_DICT),
                            label_keyed_string_dict_value: vec![LabelKeyedStringDictEntry {
                                key: Some("//dep:lksd".into()),
                                value: Some("val".into()),
                            }],
                            ..Default::default()
                        },
                        Attribute {
                            name: Some("fileset_entries".into()),
                            r#type: Some(attribute_discriminator::FILESET_ENTRY_LIST),
                            fileset_list_value: vec![FilesetEntry {
                                source: Some("//dep:fs_src".into()),
                                destination_directory: Some("out".into()),
                                file: vec!["//dep:fs_file".into()],
                                ..Default::default()
                            }],
                            ..Default::default()
                        },
                    ],
                    ..Default::default()
                }),
                ..Default::default()
            }),
            // Deprecated inline `analysis.Configuration` on tag 2 (id=1, checksum=4 in analysis_v2.proto)
            configuration: Some(Configuration {
                id: Some(7),
                mnemonic: Some("k8-fastbuild".into()),
                platform_name: Some("//platforms:linux".into()),
                checksum: Some("deadbeef1234".into()),
                is_tool: Some(false),
            }),
            configuration_id: None,
        }],
        configurations: vec![],
    };

    let mut wire = Vec::new();
    chunk.encode_length_delimited(&mut wire).unwrap();

    let mut reader = StreamedCqueryReader::new(Cursor::new(wire));
    let graph = BuildGraph::from_streamed_cquery(&mut reader, None).unwrap();

    let main_id = graph.node_by_label("//app:main").expect("main node");
    let dep_labels: BTreeSet<&str> = graph.nodes[main_id.0 as usize]
        .deps
        .iter()
        .map(|&d| graph.label_of(d))
        .collect();

    for expected in [
        "//dep:single",
        "//dep:list_a",
        "//dep:lld",
        "//dep:ldu",
        "//dep:lksd",
        "//dep:fs_src",
        "//dep:fs_file",
    ] {
        assert!(
            dep_labels.contains(expected),
            "missing cquery dep `{expected}` in {dep_labels:?}"
        );
    }

    // Verify inline `Configuration.checksum` (tag 4) actually affects the intrinsic hash.
    let mut chunk_b = chunk.clone();
    chunk_b.results[0].configuration.as_mut().unwrap().checksum = Some("cafebabe5678".into());
    let mut wire_b = Vec::new();
    chunk_b.encode_length_delimited(&mut wire_b).unwrap();
    let mut reader_b = StreamedCqueryReader::new(Cursor::new(wire_b));
    let graph_b = BuildGraph::from_streamed_cquery(&mut reader_b, None).unwrap();
    let main_id_b = graph_b.node_by_label("//app:main").unwrap();
    assert_ne!(
        graph.nodes[main_id.0 as usize].intrinsic_hash,
        graph_b.nodes[main_id_b.0 as usize].intrinsic_hash,
        "inline analysis.Configuration checksum change must alter intrinsic_hash"
    );
}

#[test]
fn raw_wire_tags_match_upstream_build_and_analysis_v2_protos() {
    // Hand-encode protobuf wire bytes using raw upstream tag numbers from `proto/build.proto`:
    //   Attribute:
    //     name = 1 (LEN "nums")
    //     type = 2 (VARINT 16 = INTEGER_LIST)
    //     int_list_value = 17 (unpacked proto2 VARINT 42, VARINT 99)
    fn push_varint(buf: &mut Vec<u8>, mut v: u64) {
        while v >= 0x80 {
            buf.push(((v as u8) & 0x7f) | 0x80);
            v >>= 7;
        }
        buf.push(v as u8);
    }
    fn push_str(buf: &mut Vec<u8>, tag: u32, s: &str) {
        push_varint(buf, ((tag as u64) << 3) | 2);
        push_varint(buf, s.len() as u64);
        buf.extend_from_slice(s.as_bytes());
    }
    fn push_i32(buf: &mut Vec<u8>, tag: u32, val: i32) {
        push_varint(buf, (tag as u64) << 3);
        push_varint(buf, val as u64);
    }

    let mut raw_attr = Vec::new();
    push_str(&mut raw_attr, 1, "nums");
    push_i32(&mut raw_attr, 2, attribute_discriminator::INTEGER_LIST);
    // Tag 17 (unpacked repeated int32 in proto2)
    push_i32(&mut raw_attr, 17, 42);
    push_i32(&mut raw_attr, 17, 99);

    let decoded_attr = Attribute::decode(raw_attr.as_slice()).unwrap();
    assert_eq!(decoded_attr.name.as_deref(), Some("nums"));
    assert_eq!(
        decoded_attr.discriminator(),
        Some(attribute::Discriminator::IntegerList)
    );
    assert_eq!(decoded_attr.int_list_value, vec![42, 99]);

    // Raw `analysis.ConfiguredTarget` with inline `analysis.Configuration` on tag 2:
    //   Configuration.id = 1 (VARINT 3) — previously would have caused a wire-type decode
    //   error against bogus `TargetConfiguration { checksum: string = 1 }`!
    //   Configuration.checksum = 4 (LEN "abc123")
    let mut raw_cfg = Vec::new();
    push_i32(&mut raw_cfg, 1, 3);
    push_str(&mut raw_cfg, 4, "abc123");

    let mut raw_ct = Vec::new();
    push_varint(&mut raw_ct, (2 << 3) | 2);
    push_varint(&mut raw_ct, raw_cfg.len() as u64);
    raw_ct.extend_from_slice(&raw_cfg);

    let decoded_ct = ConfiguredTarget::decode(raw_ct.as_slice()).unwrap();
    let cfg = decoded_ct.configuration.expect("inline Configuration");
    assert_eq!(cfg.id, Some(3));
    assert_eq!(cfg.checksum.as_deref(), Some("abc123"));
}
