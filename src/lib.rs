//! `bazel-delta`: Absurdly fast Bazel 8 & 9 target determinator and `bazel-diff` alternative
//! designed for supermassive repositories.

pub mod bazel;
pub mod bzlmod;
pub mod cache;
pub mod git;
pub mod glob;
pub mod graph;
pub mod hasher;
pub mod intern;
pub mod label;
pub mod mq_impact;
pub mod proto;
pub mod snapshot;
