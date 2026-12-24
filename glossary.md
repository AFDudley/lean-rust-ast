# Glossary (`lean-rust-ast`)

Domain vocabulary for `lean-rust-ast`, stated in Attempto Controlled English
(ACE-OWL). Strictly scoped to Rust 2021 AST syntax, deterministic rendering,
and kernel-checked structural certificates.

| term | ace-owl | definition | source |
|---|---|---|---|
| **rust module** (n) | `Every rust-module is a declaration.` | Top-level Rust module AST pairing a comment header with an ordered list of `RustItem` declarations (`RustAst.RustModule`). | `README.md` |
| **rust item** (n) | `Every rust-item is a declaration.` | Top-level Rust declaration (`const`, `struct`, `enum`, `fn`, or `use`) rendered deterministically by `renderRustItemLines`. | `RustAst/Ast.lean` |
| **rust type** (n) | `Every rust-type is a type.` | Closed Rust 2021 type expression rendered by `renderRustTy` (`()`, primitives, references, slices, arrays, tuples, `Vec`, `Option`, `Result`, named types). | `RustAst/Ast.lean` |
| **unsafe function** (n) | `Every unsafe-function is a declaration.` | Top-level Rust `fn` item carrying the `.unsafe_` qualifier, forbidden by `RustModule.isSafe` and `safeModule_no_unsafe`. | `RustAst/Ast.lean` |
| **module certificate** (n) | `Every module-certificate is a proof.` | Kernel-checked `ModuleCert` proving a `RustModule` renders no top-level `unsafe fn` and includes every required declaration name. | `RustAst/Cert.lean` |
