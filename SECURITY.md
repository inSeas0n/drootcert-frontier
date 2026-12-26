# Security Policy (`drootcert-frontier`)

`DroOtCert` is a self-contained Pure-`Init` Lean `4.37.0` formal verification repository and zero-dependency Python standard-library reference implementation grounded in `arXiv:2608.03075` and `arXiv:1505.05116`.

## Security & Operational Guarantees
- **Zero External Network / Package Dependencies:** The Python reference engine (`python/droot_engine.py`) uses strictly the Python standard library (`0` third-party runtime packages, `0` dynamic code execution, `0` `eval`/`exec`/`pickle`/`ctypes`/`shell=True`).
- **Snapshot-Only Read-Only Audits:** `python/channel1_connectome_audit.py` copies local telemetry stores into a disposable `TemporaryDirectory`, opens SQLite strictly via `file:...?mode=ro&immutable=1` with `PRAGMA query_only = ON`, and asserts pre/post SHA-256 invariance (`0` writes).
- **Kernel-Verified Proofs:** Every public Lean theorem is checked under `-DwarningAsError=true -Dwarn.sorry=true` with axioms strictly `<= {propext}` and replayed across `5/5` independent Lean 4 kernels.

## Reporting Issues
Please report any proof soundness issue, numerical defect, or documentation discrepancy directly to **Jordan D. Endres** (`jdendres93@gmail.com`).
