# Bijective Boolean automata networks of maximum in-degree at most three are even

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25111352.svg)](https://doi.org/10.5281/zenodo.25111352)

**Author** Keita Yamamoto · **DOI** [10.5281/zenodo.25111352](https://doi.org/10.5281/zenodo.25111352)

Read the [paper](paper/main.pdf) or see the [LaTeX source](paper/main.tex).

## In plain words

Consider a network of $n$ binary switches ($0$ or $1$) that updates all switches synchronously at each step by a fixed rule $F : \{0,1\}^n \to \{0,1\}^n$. The *maximum in-degree* is the largest number of switches that any single switch looks at (including itself). A network is *Hamiltonian* if it cycles through all $2^n$ states in one single loop before returning to the start.

Aracena, Bridoux, Gadouleau, Gómez, Perrot, Richard and Theyssier (*Natural Computing*, 2026; arXiv:2511.11174) asked for $d_{\min}(n,2)$, the smallest maximum in-degree that admits a Hamiltonian Boolean network on $n$ switches. A single cycle on $2^n$ states is an *odd* permutation. We prove that whenever $n \ge 4$ and every switch looks at at most $3$ switches, every reversible (bijective) network is necessarily an *even* permutation — so no single cycle can exist.

## Results

- **Main theorem (all $n \ge 4$).** Every bijective Boolean automata network $F : \{0,1\}^n \to \{0,1\}^n$ with maximum in-degree at most $3$ (self-loops counted) is an even permutation of $\{0,1\}^n$.
- **Consequence for Hamiltonian networks.** Since a single $2^n$-cycle is an odd permutation, no such network is Hamiltonian, giving $d_{\min}(n,2) \ge 4$ for every $n \ge 4$.
- **Exact values in small dimensions.** Combined with explicit $d=4$ Hamiltonian witnesses (a binary counter for $n=4$ and Bridoux's 2024 loopless construction for $n=5$), this yields $d_{\min}(4,2) = d_{\min}(5,2) = 4$. (For $n=3$, $d_{\min}(3,2) = 3$ is known.)

## Verification

- **Lean 4 formalization.** The full theorem (evenness and non-Hamiltonicity for all $n \ge 4$ with maximum in-degree $\le 3$, plus both $d \le 4$ Hamiltonian witnesses at $n=4,5$) is formalized in Lean 4.36.0 with Mathlib `v4.36.0` across 7 proof modules (7,663 lines) with zero `sorry`, zero `native_decide`, and only the standard axioms `[propext, Classical.choice, Quot.sound]`. See [`lean/`](lean/README.md).
- **Finite computations.** Complete searches over $\mathcal{F}(n,2,3)$ for $n=4$ (98,448 normalized bijections) and $n=5$ (3,470,507 bijections) were confirmed by two independent implementations (`code/` and `verify/`). Connected strictly $3$-regular support hypergraph classes were also exhaustively checked for $n=6$ (26,401 bijections) and $n=7$ (101,880 bijections).
- **Independent skeptic audits.** Separate verifier sessions audited the informal proof, manuscript, citations, Lean specification alignment, and computations.

## AI use

AI agents (Antigravity / Gemini, Claude Code with Claude Opus 5.5, and OpenAI Codex CLI v0.172.0 with `gpt-6.2-astra`) carried out problem selection, literature search, computational exploration, informal proof drafting, Lean 4 formalization, independent verification, and manuscript preparation. The human author did not verify the proofs or computations line by line, reviewed the work through Japanese explanations, and takes responsibility for the content. See Section 7 of the paper for details.

## Files and citation

- [Paper (PDF)](paper/main.pdf) and [LaTeX source](paper/main.tex)
- [Code and reproduction commands](code/README.md)
- [Independent verifier programs](verify/README.md)
- [Lean 4 formalization](lean/README.md)
- [SHA-256 manifest](SHA256SUMS) for all payload files. Run `sha256sum -c SHA256SUMS` from the repository root.
- [Citation metadata](CITATION.cff) and [license](LICENSE). Code and Lean files are under the MIT license; documents and data are under CC BY 4.0.

Earlier papers in this series: [super-dependent-sbox](https://github.com/family36/super-dependent-sbox), [dependency-matrices](https://github.com/family36/dependency-matrices), and [isomorphic-min-indegree](https://github.com/family36/isomorphic-min-indegree).
