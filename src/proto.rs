//! Streaming protobuf decoder for Bazel's `blaze_query.Target` and `analysis.CqueryResult`
//! messages produced by `bazel query/cquery --output=streamed_proto`.
//!
//! Every struct tag, wire type, modifier, and discriminator enum is mechanically locked
//! against the vendored upstream Bazel schemas in `proto/build.proto` and
//! `proto/analysis_v2.proto` by `tests/proto_schema_lock.rs` (compatible with Bazel 7, 8, and 9).

use std::io::{self, BufRead};

use prost::Message;

/// Top-level `blaze_query.Target` message.
#[derive(Clone, PartialEq, Message)]
pub struct Target {
    /// Discriminator enum (1=RULE, 2=SOURCE_FILE, 3=GENERATED_FILE, 4=PACKAGE_GROUP, 5=ENVIRONMENT_GROUP)
    #[prost(int32, optional, tag = "1")]
    pub r#type: Option<i32>,
    #[prost(message, optional, tag = "2")]
    pub rule: Option<Rule>,
    #[prost(message, optional, tag = "3")]
    pub source_file: Option<SourceFile>,
    #[prost(message, optional, tag = "4")]
    pub generated_file: Option<GeneratedFile>,
    #[prost(message, optional, tag = "5")]
    pub package_group: Option<PackageGroup>,
    #[prost(message, optional, tag = "6")]
    pub environment_group: Option<EnvironmentGroup>,
}

/// Typed enums matching `blaze_query.Target` in `proto/build.proto`.
pub mod target {
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, prost::Enumeration)]
    #[repr(i32)]
    pub enum Discriminator {
        Rule = 1,
        SourceFile = 2,
        GeneratedFile = 3,
        PackageGroup = 4,
        EnvironmentGroup = 5,
    }
}

pub mod target_type {
    use super::target::Discriminator;

    pub const RULE: i32 = Discriminator::Rule as i32;
    pub const SOURCE_FILE: i32 = Discriminator::SourceFile as i32;
    pub const GENERATED_FILE: i32 = Discriminator::GeneratedFile as i32;
    pub const PACKAGE_GROUP: i32 = Discriminator::PackageGroup as i32;
    pub const ENVIRONMENT_GROUP: i32 = Discriminator::EnvironmentGroup as i32;
}

/// Typed enums matching `blaze_query.Attribute` in `proto/build.proto`.
pub mod attribute {
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, prost::Enumeration)]
    #[repr(i32)]
    pub enum Discriminator {
        Integer = 1,
        String = 2,
        Label = 3,
        Output = 4,
        StringList = 5,
        LabelList = 6,
        OutputList = 7,
        DistributionSet = 8,
        License = 9,
        StringDict = 10,
        FilesetEntryList = 11,
        LabelListDict = 12,
        StringListDict = 13,
        Boolean = 14,
        Tristate = 15,
        IntegerList = 16,
        DeprecatedStringDictUnary = 17,
        Unknown = 18,
        LabelDictUnary = 19,
        SelectorList = 20,
        LabelKeyedStringDict = 21,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, prost::Enumeration)]
    #[repr(i32)]
    pub enum Tristate {
        No = 0,
        Yes = 1,
        Auto = 2,
    }
}

/// Integer constants matching `blaze_query.Attribute.Discriminator` in `proto/build.proto`.
pub mod attribute_discriminator {
    use super::attribute::Discriminator;

    pub const INTEGER: i32 = Discriminator::Integer as i32;
    pub const STRING: i32 = Discriminator::String as i32;
    pub const LABEL: i32 = Discriminator::Label as i32;
    pub const OUTPUT: i32 = Discriminator::Output as i32;
    pub const STRING_LIST: i32 = Discriminator::StringList as i32;
    pub const LABEL_LIST: i32 = Discriminator::LabelList as i32;
    pub const OUTPUT_LIST: i32 = Discriminator::OutputList as i32;
    pub const DISTRIBUTION_SET: i32 = Discriminator::DistributionSet as i32;
    pub const LICENSE: i32 = Discriminator::License as i32;
    pub const STRING_DICT: i32 = Discriminator::StringDict as i32;
    pub const FILESET_ENTRY_LIST: i32 = Discriminator::FilesetEntryList as i32;
    pub const LABEL_LIST_DICT: i32 = Discriminator::LabelListDict as i32;
    pub const STRING_LIST_DICT: i32 = Discriminator::StringListDict as i32;
    pub const BOOLEAN: i32 = Discriminator::Boolean as i32;
    pub const TRISTATE: i32 = Discriminator::Tristate as i32;
    pub const INTEGER_LIST: i32 = Discriminator::IntegerList as i32;
    pub const DEPRECATED_STRING_DICT_UNARY: i32 = Discriminator::DeprecatedStringDictUnary as i32;
    pub const UNKNOWN: i32 = Discriminator::Unknown as i32;
    pub const LABEL_DICT_UNARY: i32 = Discriminator::LabelDictUnary as i32;
    pub const SELECTOR_LIST: i32 = Discriminator::SelectorList as i32;
    pub const LABEL_KEYED_STRING_DICT: i32 = Discriminator::LabelKeyedStringDict as i32;
}

/// Typed enums matching `blaze_query.FilesetEntry` in `proto/build.proto`.
pub mod fileset_entry {
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, prost::Enumeration)]
    #[repr(i32)]
    pub enum SymlinkBehavior {
        Copy = 1,
        Dereference = 2,
    }
}

#[derive(Clone, PartialEq, Message)]
pub struct Rule {
    #[prost(string, optional, tag = "1")]
    pub name: Option<String>,
    #[prost(string, optional, tag = "2")]
    pub rule_class: Option<String>,
    #[prost(string, optional, tag = "3")]
    pub location: Option<String>,
    #[prost(message, repeated, tag = "4")]
    pub attribute: Vec<Attribute>,
    #[prost(string, repeated, tag = "5")]
    pub rule_input: Vec<String>,
    #[prost(string, repeated, tag = "6")]
    pub rule_output: Vec<String>,
    #[prost(string, repeated, tag = "7")]
    pub default_setting: Vec<String>,
    #[prost(bool, optional, tag = "10")]
    pub is_skylark: Option<bool>,
    #[prost(string, optional, tag = "12")]
    pub skylark_environment_hash_code: Option<String>,
    #[prost(string, repeated, tag = "13")]
    pub instantiation_stack: Vec<String>,
    #[prost(string, repeated, tag = "14")]
    pub definition_stack: Vec<String>,
    #[prost(message, repeated, tag = "15")]
    pub configured_rule_input: Vec<ConfiguredRuleInput>,
}

#[derive(Clone, PartialEq, Message)]
pub struct ConfiguredRuleInput {
    #[prost(string, optional, tag = "1")]
    pub label: Option<String>,
    #[prost(string, optional, tag = "2")]
    pub configuration_checksum: Option<String>,
    #[prost(uint32, optional, tag = "3")]
    pub configuration_id: Option<u32>,
}

#[derive(Clone, PartialEq, Message)]
pub struct Attribute {
    #[prost(string, optional, tag = "1")]
    pub name: Option<String>,
    #[prost(int32, optional, tag = "2")]
    pub r#type: Option<i32>,
    #[prost(int32, optional, tag = "3")]
    pub int_value: Option<i32>,
    #[prost(string, optional, tag = "5")]
    pub string_value: Option<String>,
    #[prost(string, repeated, tag = "6")]
    pub string_list_value: Vec<String>,
    #[prost(message, optional, tag = "7")]
    pub license: Option<License>,
    #[prost(message, repeated, tag = "8")]
    pub string_dict_value: Vec<StringDictEntry>,
    #[prost(message, repeated, tag = "9")]
    pub fileset_list_value: Vec<FilesetEntry>,
    #[prost(message, repeated, tag = "10")]
    pub label_list_dict_value: Vec<LabelListDictEntry>,
    #[prost(message, repeated, tag = "11")]
    pub string_list_dict_value: Vec<StringListDictEntry>,
    #[prost(bool, optional, tag = "13")]
    pub explicitly_specified: Option<bool>,
    #[prost(bool, optional, tag = "14")]
    pub boolean_value: Option<bool>,
    #[prost(int32, optional, tag = "15")]
    pub tristate_value: Option<i32>,
    #[prost(int32, repeated, packed = "false", tag = "17")]
    pub int_list_value: Vec<i32>,
    #[prost(message, repeated, tag = "19")]
    pub label_dict_unary_value: Vec<LabelDictUnaryEntry>,
    #[prost(message, optional, tag = "21")]
    pub selector_list: Option<SelectorList>,
    #[prost(message, repeated, tag = "22")]
    pub label_keyed_string_dict_value: Vec<LabelKeyedStringDictEntry>,
    #[prost(bool, optional, tag = "20")]
    pub nodep: Option<bool>,
}

impl Attribute {
    /// Returns the typed `blaze_query.Attribute.Discriminator` variant when `self.r#type`
    /// matches a known `proto/build.proto` discriminator.
    pub fn discriminator(&self) -> Option<attribute::Discriminator> {
        self.r#type
            .and_then(|raw| attribute::Discriminator::try_from(raw).ok())
    }
}

#[derive(Clone, PartialEq, Message)]
pub struct License {
    #[prost(string, repeated, tag = "1")]
    pub license_type: Vec<String>,
    #[prost(string, repeated, tag = "2")]
    pub exception: Vec<String>,
}

#[derive(Clone, PartialEq, Message)]
pub struct StringDictEntry {
    #[prost(string, optional, tag = "1")]
    pub key: Option<String>,
    #[prost(string, optional, tag = "2")]
    pub value: Option<String>,
}

#[derive(Clone, PartialEq, Message)]
pub struct LabelDictUnaryEntry {
    #[prost(string, optional, tag = "1")]
    pub key: Option<String>,
    #[prost(string, optional, tag = "2")]
    pub value: Option<String>,
}

#[derive(Clone, PartialEq, Message)]
pub struct LabelListDictEntry {
    #[prost(string, optional, tag = "1")]
    pub key: Option<String>,
    #[prost(string, repeated, tag = "2")]
    pub value: Vec<String>,
}

#[derive(Clone, PartialEq, Message)]
pub struct LabelKeyedStringDictEntry {
    #[prost(string, optional, tag = "1")]
    pub key: Option<String>,
    #[prost(string, optional, tag = "2")]
    pub value: Option<String>,
}

#[derive(Clone, PartialEq, Message)]
pub struct StringListDictEntry {
    #[prost(string, optional, tag = "1")]
    pub key: Option<String>,
    #[prost(string, repeated, tag = "2")]
    pub value: Vec<String>,
}

#[derive(Clone, PartialEq, Message)]
pub struct FilesetEntry {
    #[prost(string, optional, tag = "1")]
    pub source: Option<String>,
    #[prost(string, optional, tag = "2")]
    pub destination_directory: Option<String>,
    #[prost(bool, optional, tag = "7")]
    pub files_present: Option<bool>,
    #[prost(string, repeated, tag = "3")]
    pub file: Vec<String>,
    #[prost(string, repeated, tag = "4")]
    pub exclude: Vec<String>,
    #[prost(int32, optional, tag = "5")]
    pub symlink_behavior: Option<i32>,
    #[prost(string, optional, tag = "6")]
    pub strip_prefix: Option<String>,
}

#[derive(Clone, PartialEq, Message)]
pub struct SelectorList {
    #[prost(int32, optional, tag = "1")]
    pub r#type: Option<i32>,
    #[prost(message, repeated, tag = "2")]
    pub elements: Vec<Selector>,
}

#[derive(Clone, PartialEq, Message)]
pub struct Selector {
    #[prost(message, repeated, tag = "1")]
    pub entries: Vec<SelectorEntry>,
    #[prost(bool, optional, tag = "2")]
    pub has_default_value: Option<bool>,
    #[prost(string, optional, tag = "3")]
    pub no_match_error: Option<String>,
}

#[derive(Clone, PartialEq, Message)]
pub struct SelectorEntry {
    #[prost(string, optional, tag = "1")]
    pub label: Option<String>,
    #[prost(bool, optional, tag = "16")]
    pub is_default_value: Option<bool>,
    #[prost(int32, optional, tag = "2")]
    pub int_value: Option<i32>,
    #[prost(string, optional, tag = "3")]
    pub string_value: Option<String>,
    #[prost(bool, optional, tag = "4")]
    pub boolean_value: Option<bool>,
    #[prost(int32, optional, tag = "5")]
    pub tristate_value: Option<i32>,
    #[prost(string, repeated, tag = "6")]
    pub string_list_value: Vec<String>,
    #[prost(message, optional, tag = "7")]
    pub license: Option<License>,
    #[prost(message, repeated, tag = "8")]
    pub string_dict_value: Vec<StringDictEntry>,
    #[prost(message, repeated, tag = "9")]
    pub fileset_list_value: Vec<FilesetEntry>,
    #[prost(message, repeated, tag = "10")]
    pub label_list_dict_value: Vec<LabelListDictEntry>,
    #[prost(message, repeated, tag = "11")]
    pub string_list_dict_value: Vec<StringListDictEntry>,
    #[prost(int32, repeated, packed = "false", tag = "13")]
    pub int_list_value: Vec<i32>,
    #[prost(message, repeated, tag = "15")]
    pub label_dict_unary_value: Vec<LabelDictUnaryEntry>,
    #[prost(message, repeated, tag = "17")]
    pub label_keyed_string_dict_value: Vec<LabelKeyedStringDictEntry>,
}

#[derive(Clone, PartialEq, Message)]
pub struct SourceFile {
    #[prost(string, optional, tag = "1")]
    pub name: Option<String>,
    #[prost(string, optional, tag = "2")]
    pub location: Option<String>,
    #[prost(string, repeated, tag = "3")]
    pub subinclude: Vec<String>,
    #[prost(string, repeated, tag = "4")]
    pub package_group: Vec<String>,
    #[prost(string, repeated, tag = "5")]
    pub visibility_label: Vec<String>,
    #[prost(string, repeated, tag = "6")]
    pub feature: Vec<String>,
    #[prost(message, optional, tag = "8")]
    pub license: Option<License>,
    #[prost(bool, optional, tag = "9")]
    pub package_contains_errors: Option<bool>,
}

#[derive(Clone, PartialEq, Message)]
pub struct GeneratedFile {
    #[prost(string, optional, tag = "1")]
    pub name: Option<String>,
    #[prost(string, optional, tag = "2")]
    pub generating_rule: Option<String>,
    #[prost(string, optional, tag = "3")]
    pub location: Option<String>,
}

#[derive(Clone, PartialEq, Message)]
pub struct PackageGroup {
    #[prost(string, optional, tag = "1")]
    pub name: Option<String>,
    #[prost(string, repeated, tag = "2")]
    pub contained_package: Vec<String>,
    #[prost(string, repeated, tag = "3")]
    pub included_package_group: Vec<String>,
}

#[derive(Clone, PartialEq, Message)]
pub struct EnvironmentGroup {
    #[prost(string, optional, tag = "1")]
    pub name: Option<String>,
    #[prost(string, repeated, tag = "2")]
    pub environment: Vec<String>,
    #[prost(string, repeated, tag = "3")]
    pub default: Vec<String>,
}

/// `analysis.CqueryResult` emitted by `bazel cquery --output=streamed_proto`.
#[derive(Clone, PartialEq, Message)]
pub struct CqueryResult {
    #[prost(message, repeated, tag = "1")]
    pub results: Vec<ConfiguredTarget>,
    #[prost(message, repeated, tag = "2")]
    pub configurations: Vec<Configuration>,
}

/// `analysis.ConfiguredTarget` pairing a `blaze_query.Target` with its build configuration.
#[derive(Clone, PartialEq, Message)]
pub struct ConfiguredTarget {
    #[prost(message, optional, tag = "1")]
    pub target: Option<Target>,
    #[prost(message, optional, tag = "2")]
    pub configuration: Option<Configuration>,
    #[prost(uint32, optional, tag = "3")]
    pub configuration_id: Option<u32>,
}

/// `analysis.Configuration` in `CqueryResult.configurations` (and deprecated inline `ConfiguredTarget.configuration`).
#[derive(Clone, PartialEq, Message)]
pub struct Configuration {
    #[prost(uint32, optional, tag = "1")]
    pub id: Option<u32>,
    #[prost(string, optional, tag = "2")]
    pub mnemonic: Option<String>,
    #[prost(string, optional, tag = "3")]
    pub platform_name: Option<String>,
    #[prost(string, optional, tag = "4")]
    pub checksum: Option<String>,
    #[prost(bool, optional, tag = "5")]
    pub is_tool: Option<bool>,
}

/// Maximum allowed protobuf message frame size (64 MiB) to prevent OOM on corrupt varints.
pub const MAX_PROTO_FRAME_BYTES: usize = 64 * 1024 * 1024;

/// Streaming reader for Bazel's `cquery --output=streamed_proto` format.
pub struct StreamedCqueryReader<R: BufRead> {
    reader: R,
    buf: Vec<u8>,
}

impl<R: BufRead> StreamedCqueryReader<R> {
    pub fn new(reader: R) -> Self {
        Self {
            reader,
            buf: Vec::with_capacity(64 * 1024),
        }
    }

    /// Reads the next `CqueryResult` chunk, returning `Ok(None)` on clean EOF.
    pub fn next_result(&mut self) -> io::Result<Option<CqueryResult>> {
        let len = match read_checked_frame_len(&mut self.reader)? {
            Some(l) => l,
            None => return Ok(None),
        };
        self.buf.resize(len, 0);
        self.reader.read_exact(&mut self.buf)?;
        let res = CqueryResult::decode(&self.buf[..])
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        Ok(Some(res))
    }

    /// Reads up to `max_frames` raw length-delimited `CqueryResult` payloads for parallel decode.
    pub fn read_raw_batch(
        &mut self,
        max_frames: usize,
        frames: &mut Vec<Vec<u8>>,
    ) -> io::Result<usize> {
        frames.clear();
        for _ in 0..max_frames {
            let len = match read_checked_frame_len(&mut self.reader)? {
                Some(l) => l,
                None => break,
            };
            let mut payload = vec![0u8; len];
            self.reader.read_exact(&mut payload)?;
            frames.push(payload);
        }
        Ok(frames.len())
    }
}

/// Streaming reader for Bazel's `--output=streamed_proto` format.
///
/// Each message on the wire is prefixed by a protobuf base-128 varint length,
/// followed by that many bytes of a serialized `blaze_query.Target`.
/// Reuses a single internal byte buffer to minimize allocations.
pub struct StreamedProtoReader<R: BufRead> {
    reader: R,
    buf: Vec<u8>,
}

impl<R: BufRead> StreamedProtoReader<R> {
    pub fn new(reader: R) -> Self {
        Self {
            reader,
            buf: Vec::with_capacity(64 * 1024),
        }
    }

    /// Reads the next `Target` message, returning `Ok(None)` on clean EOF.
    pub fn next_target(&mut self) -> io::Result<Option<Target>> {
        let len = match read_checked_frame_len(&mut self.reader)? {
            Some(l) => l,
            None => return Ok(None),
        };
        self.buf.resize(len, 0);
        self.reader.read_exact(&mut self.buf)?;
        let target = Target::decode(&self.buf[..])
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        Ok(Some(target))
    }

    /// Reads up to `max_frames` raw length-delimited protobuf payloads into `frames`
    /// for parallel decoding across Rayon workers.
    pub fn read_raw_batch(&mut self, max_frames: usize, frames: &mut Vec<Vec<u8>>) -> io::Result<usize> {
        frames.clear();
        for _ in 0..max_frames {
            let len = match read_checked_frame_len(&mut self.reader)? {
                Some(l) => l,
                None => break,
            };
            let mut payload = vec![0u8; len];
            self.reader.read_exact(&mut payload)?;
            frames.push(payload);
        }
        Ok(frames.len())
    }
}

fn read_checked_frame_len<R: BufRead>(reader: &mut R) -> io::Result<Option<usize>> {
    let Some(raw_len) = read_varint(reader)? else {
        return Ok(None);
    };
    let len = usize::try_from(raw_len).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("streamed_proto frame length {raw_len} overflows usize"),
        )
    })?;
    if len > MAX_PROTO_FRAME_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("streamed_proto frame length {len} exceeds {MAX_PROTO_FRAME_BYTES} byte cap"),
        ));
    }
    Ok(Some(len))
}

/// Reads an unsigned base-128 varint from `reader`.
/// Returns `Ok(None)` if EOF is reached before the first byte.
fn read_varint<R: BufRead>(reader: &mut R) -> io::Result<Option<u64>> {
    let mut result: u64 = 0;
    let mut shift: u32 = 0;
    let mut byte = [0u8; 1];

    loop {
        match reader.read(&mut byte)? {
            0 => {
                if shift == 0 {
                    return Ok(None);
                }
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "truncated varint in streamed_proto",
                ));
            }
            1 => {
                let b = byte[0];
                if shift == 63 && b > 1 {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "varint overflow in streamed_proto",
                    ));
                }
                result |= ((b & 0x7f) as u64) << shift;
                if (b & 0x80) == 0 {
                    return Ok(Some(result));
                }
                shift += 7;
                if shift >= 64 {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "varint overflow in streamed_proto",
                    ));
                }
            }
            _ => unreachable!(),
        }
    }
}

/// Encodes a `Target` in Bazel's `streamed_proto` length-delimited format.
/// Useful for tests and fixtures.
pub fn encode_streamed_target(target: &Target, out: &mut Vec<u8>) {
    target
        .encode_length_delimited(out)
        .expect("encoding to Vec<u8> cannot fail");
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn roundtrip_streamed_proto() {
        let t1 = Target {
            r#type: Some(target_type::RULE),
            rule: Some(Rule {
                name: Some("//pkg:lib".to_string()),
                rule_class: Some("rust_library".to_string()),
                rule_input: vec!["//pkg:lib.rs".to_string()],
                ..Default::default()
            }),
            ..Default::default()
        };
        let t2 = Target {
            r#type: Some(target_type::SOURCE_FILE),
            source_file: Some(SourceFile {
                name: Some("//pkg:lib.rs".to_string()),
                location: Some("/workspace/pkg/lib.rs:1:1".to_string()),
                ..Default::default()
            }),
            ..Default::default()
        };

        let mut wire = Vec::new();
        encode_streamed_target(&t1, &mut wire);
        encode_streamed_target(&t2, &mut wire);

        let mut reader = StreamedProtoReader::new(Cursor::new(wire));
        assert_eq!(reader.next_target().unwrap(), Some(t1));
        assert_eq!(reader.next_target().unwrap(), Some(t2));
        assert_eq!(reader.next_target().unwrap(), None);
    }
}
