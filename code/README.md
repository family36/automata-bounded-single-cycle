# Running the code

All scripts require Python 3.10 or later and use only the Python standard library.

Run from the repository root:

| Command | What it checks |
|---|---|
| `python code/check_f4_f5_d3.py` | Complete search over $\mathcal{F}(n,2,3)$ after symmetry normalization for $n = 4$ (98,448 bijections) and $n = 5$ (3,470,507 bijections across 6 first-coordinate orbits). Confirms zero odd permutations. |
| `python code/exhaustive_f6_3reg.py` | Enumerates connected strictly $3$-regular support hypergraphs on $n = 6$ (6 isomorphism classes; 26,401 bijections). Confirms zero odd permutations (testing Theorem 1.1 conditional on Corollary 3.2 and block factorization). |
| `python code/exhaustive_f7_3reg.py` | Enumerates connected strictly $3$-regular support hypergraphs on $n = 7$ (15 isomorphism classes; 101,880 bijections). Confirms zero odd permutations. |
