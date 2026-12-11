# Independent verifier programs

The programs in this folder were written in isolated verification contexts directly from the problem definitions and mathematical claims. They require Python 3.10 or later (standard library only).

Run from the repository root:

| Command | What it checks |
|---|---|
| `python verify/verify_dmin_4_5_independent.py` | Independent reimplementation of the complete $n=4$ and $n=5$ searches using algebraic normal forms, balancedness of nonzero coordinate sums, and direct cycle decomposition. Also independently verifies both Hamiltonian witnesses at $n=4$ and $n=5$ ($d \le 4$). |
| `python verify/skeptic_dirA_check.py` | Independent check of intermediate algebraic claims in the proof, including the 3-variable balanced Boolean function classification and the displacement patterns of all 24 permutations on 4 points. |
