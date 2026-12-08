# Newton Polygons, Exact $p$-Adic Trace Towers, and Multiplicities of Real and Complex Seidel Matrices

[![Verify Exact Z/Q/Cyclotomic Python & Lean 4.36.0](https://github.com/lluiseriksson/seidel-newton-polygons-trace-towers/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/seidel-newton-polygons-trace-towers/actions/workflows/ci.yml)

Companion exact verification repository (pure-$\mathbb{Z}/\mathbb{Q}/\mathbb{Z}[i]/\mathbb{Z}[\omega]/\mathbb{Z}[\zeta_5]$ AST-audited zero-float verifier, `14,670` exact assertions, `6/6` adversarial `pytest`, `36/36` choice-free standalone Mathlib-free Lean 4.36.0 theorems) for:

> **Newton Polygons, Exact $p$-Adic Trace Towers, and Multiplicities of Real and Complex Seidel Matrices**
> Lluis Eriksson (2026)

## Reproduce Everything

```bash
python scripts/verify_seidel_newton.py
pytest -v
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
