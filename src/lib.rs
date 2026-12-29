//! `bazel-delta`: Absurdly fast Bazel 8 & 9 target determinator and `bazel-diff` alternative
//! designed for supermassive repositories.

pub mod aquery;
pub mod baseline;
pub mod bazel;
pub mod bzlmod;
pub mod cache;
pub mod cquery_index;
pub mod fs_atomic;
pub mod git;
pub mod glob;
pub mod graph;
pub mod hasher;
pub mod index_build;
pub mod intern;
pub mod label;
pub mod merkle;
pub mod mq_impact;
pub mod policy;
pub mod proto;
pub mod skr1;
pub mod snapshot;
pub mod tcb;
pub mod tgr1;
pub mod tgr1_contract;
pub mod wire;
