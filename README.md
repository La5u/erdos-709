# Erdős Problem #709

[Paper (PDF)](paper/erdos709.pdf) · [LaTeX source](paper/erdos709.tex) · [Problem statement](https://www.erdosproblems.com/709)

Let $f(n)$ be the least positive integer $k$ such that, for every $n$-element set $A\subseteq\{2,3,\ldots\}$, every interval of $k\max A$ consecutive integers contains pairwise distinct multiples of the members of $A$.

## Results

1. **Upper bound.** For every $n\ge1$, $f(n)\le 2^{10}(n\Lambda_n^2)^{1/3}$, where $\Lambda_n$ is the supremum of the largest eigenvalue of the GCD matrix $(\gcd(a,b)/\sqrt{ab})_{a,b\in B}$ over positive integer sets $B$ of size at most $n$. The spectral GCD bound gives $f(n)\le n^{1/3+o(1)}$. The proof combines a residue second moment, a midpoint count, and Hall's marriage theorem on dyadic bands.
2. **Arithmetic Kakeya equivalence.** The bound $f(n)=n^{o(1)}$ is equivalent to Bourgain's mild arithmetic Kakeya conjecture in the liminf formulation. If $F_k(N)$ is the least size of an integer set containing a $k$-term progression of each step from $1$ to $N$, the conjecture says that the following holds for every $\eta>0$.

   $$
   \liminf_{N\to\infty}\frac{\log F_{\lceil N^\eta\rceil}(N)}{\log N}\ge 1.
   $$

On 14 September 2026, Sam Korsky reported an unreviewed GPT Astra claim of the same $n^{1/3+o(1)}$ upper bound using Chen–Korsky's Lemma 2.1, the Bondarenko–Seip GCD-sum estimate, and an additional counting argument. The comment included no proof. The paper gives the full argument and the release includes a Lean 4 formalization of the finite upper bound with an explicit majorant. [Erdős Problem #709 discussion](https://www.erdosproblems.com/forum/thread/709)

Chen–Korsky's Theorem 1.3 gives $f(n)\ge\exp(((\log 2)/2-o(1))\log n/\log\log n)$, which rules out a polylogarithmic upper bound. [Chen–Korsky (2026)](https://arxiv.org/abs/2607.26450v2)

## Lean verification

[Lean source](lean/Erdos709.lean) · [Pinned toolchain](lean/lean-toolchain)

Lean 4 v4.36.0 formalizes the following results given an upper bound $G$ on the normalized GCD sums.

- The spectral estimate for nonnegative vectors with majorant $G(1+2\sqrt{\lceil\log_4 n\rceil})^2$ (`Erdos709.gcd_spectral_bound`).
- The rich-residue estimate at $\alpha=1/256$ and $M=|V|\le|D|$ (`Erdos709.rich_residue_energy_bound`).
- The midpoint bound with the explicit spectral majorant (`Erdos709.midpoint_band_bound`).
- The existence of a bounded integer multiplier guaranteeing a matching (`Erdos709.erdos709_upper_bound`), and the matching guarantee with the corresponding real right endpoint (`Erdos709.erdos709_distinct_multiples`).

The following are outside the formalization.

- Theorem 2, the arithmetic Kakeya equivalence in both directions.
- The Bondarenko–Seip estimate and the resulting $n^{1/3+o(1)}$ asymptotic.
- Theorem 1 with the true $\Lambda_n$ and the definition of $f(n)$ itself.
- Theorem 2.2 for general richness threshold $\alpha$ and set size $M$.

The formalization has zero `sorry` and uses only `propext`, `Classical.choice`, and `Quot.sound`.

With [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
cd lean
lake exe cache get
lake build Erdos709
lake env lean Erdos709.lean
```

The last command prints the axiom dependencies of all five declarations.

## AI assistance

AI tools, including OpenAI Codex and Anthropic Claude, assisted with mathematical exploration, proof development, the Lean formalization, and preparation of the manuscript.
