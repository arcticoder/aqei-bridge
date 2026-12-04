# aqei-bridge

A Lean 4 formalisation of causal-stability questions for the averaged quantum energy inequality (AQEI) setting: the convex cone of admissible stress-energy functionals, discrete causal posets, and a chain-complex H₁ proxy invariant. It is a work in progress.

## Status

- The Lean sources (`lean/src/AqeiBridge/`) declare about 160 theorems and lemmas.
- 9 uses of `sorry` (incomplete proofs) remain, in 2 of 37 Lean files. Any theorem whose proof depends on them is not yet complete.
- I have not built the project in this write-up. Run `lake build` in `lean/` to check what compiles now.
- The bridge conjecture and the global causality conjecture are stated in `lean/src/AqeiBridge/Conjecture.lean` and `docs/conjecture.md`. They are open questions, not results.

Treat the repo's docs (`docs/TODO.md`, `docs/TODO-BLOCKED.md`) as the authoritative list of what remains open.

## Relationship to companion repos

| Repo | Role |
|---|---|
| this repo | Lean 4 formalisation, conjecture statements, causal-poset and H₁-proxy definitions |
| [aqei-numerical-validation](https://github.com/arcticoder/aqei-numerical-validation) | Numerical checks, H₁ stability tests and Mathematica AQEI search |
| [energy-tensor-cone](https://github.com/arcticoder/energy-tensor-cone) | Cone convexity and extreme-point work that this repo builds on |

The numerical results in the companion repo are heuristic evidence. They are not Lean proofs.

## Conjectures

- **Bridge conjecture:** causal futures J⁺(p) keep the same H₁ invariant under AQEI-admissible stress-energy perturbations.
- **Global causality conjecture:** absence of closed timelike curves is a topological invariant of causal posets under the same perturbations.

Both are open. The Lean statements in `Conjecture.lean` are the targets.

## Repository layout

```
aqei-bridge/
├── lean/                       Lean 4 project (lakefile.lean, lean-toolchain)
│   └── src/AqeiBridge/         Modules: AQEI_Cone, CausalPoset, CausalStability,
│                               DiscreteCausalPoset, DiscreteHomologyProxy,
│                               PosetHomologyProxy, Chambers, Conjecture, and others
├── python/
│   ├── orchestrator.py         Workflow driver for the pipeline stages
│   └── analyze_candidates.py   Turns Mathematica candidate output into Lean skeletons
├── papers/                     Manuscript drafts
├── docs/                       TODO lists, architecture, conjecture statements, history
├── tests/                      Lean build and typecheck scripts
└── run_tests.sh               Master test script
```

## Building and testing

```bash
cd lean && lake build          # needs the Lean toolchain in lean-toolchain
cd .. && ./run_tests.sh        # Lean-only test script
```

To regenerate Lean skeletons from the Mathematica candidates, first run the search in `aqei-numerical-validation`, then:

```bash
python python/analyze_candidates.py --input /path/to/top_candidates.json
```

## Licence

MIT. See [LICENSE](LICENSE).
