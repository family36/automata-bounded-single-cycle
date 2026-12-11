# Lean formalization

This folder contains a Lean 4 (version 4.36.0) + Mathlib (tag `v4.36.0`) formalization of the main theorem:

- For every $n \ge 4$, every bijective Boolean automata network on $\{0,1\}^n$ of maximum in-degree at most $3$ (loops counted) is an even permutation and therefore has no Hamiltonian cycle ($d_{\min}(n,2) \ge 4$).
- For $n = 4$ and $n = 5$, there exist Hamiltonian Boolean automata networks of maximum in-degree at most $4$ (so $d_{\min}(4,2) = d_{\min}(5,2) = 4$).

## Files

- `Formal/Problems/AutomataBoundedSingleCycle.lean` (55 lines): the specification `MainStatement` and definitions (`DependsOn`, `inDeg`, `IsHamiltonian`).
- `Formal/Proofs/AutomataBoundedSingleCycle.lean` (73 lines): top-level `theorem Formal.Proofs.AutomataBoundedSingleCycle.main : MainStatement`.

| Module (`Formal.Proofs.*`) | Lines | Contents |
|---|---:|---|
| `ABSC.Basic` | 617 | State representation, permutation signs and weight parity |
| `ABSC.Witnesses` | 219 | Both Hamiltonian witnesses ($n=4$ and $n=5$) |
| `ABSC.SingleAND` | 610 | Active graphs, restrictions and slice signs |
| `ABSC.QuadCore` | 1,830 | Quadratic forms, local types and low rank |
| `ABSC.RankTwo` | 1,629 | Four-point fibers and shared inputs |
| `ABSC.PureTypeI` | 2,685 | Reduction to type I and evenness |
| `AutomataBoundedSingleCycle` | 73 | Transport to the statement on Boolean states |
| **Total** | **7,663** | **Seven proof modules** |

## Build and axiom check

```sh
cd lean
lake exe cache get     # download prebuilt Mathlib
lake build Formal.Proofs.AutomataBoundedSingleCycle
```

Check axioms:

```lean
import Formal.Proofs.AutomataBoundedSingleCycle
#print axioms Formal.Proofs.AutomataBoundedSingleCycle.main
-- 'Formal.Proofs.AutomataBoundedSingleCycle.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide`, or custom axioms are used.
