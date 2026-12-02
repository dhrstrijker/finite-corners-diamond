# Specialist Review & Outreach Notes — `finite-corners-diamond`

> **Note to author before sending:** Zenodo DOIs (`10.5281/zenodo.24733799` and companion `10.5281/zenodo.24733795`) are minted and GitHub Actions CI is green on `https://github.com/dhrstrijker/finite-corners-diamond`. Keep the tone modest and transparent: emphasize the Lean 4 kernel trust boundary and welcome pointers to any prior literature.

---

## 1. Draft Note for Ben Green & Zach Hunter (Additive Combinatorics)

**Recipients (verified from arXiv primary `.tex` sources):**
- **Ben Green:** `ben.green@maths.ox.ac.uk` (University of Oxford, `arXiv:2102.11702`)
- **Zach Hunter:** `zach.hunter@math.ethz.ch` (ETH Zürich, `arXiv:2209.10012`, `arXiv:2406.12290`, `arXiv:2507.05231`)

**Attachment:** `paper/main.pdf` (8-page standalone PDF)

**Subject:** Elementary (2√3)^n corner-free sets in F_2^n x F_2^n (beyond FunSearch) + Lean 4 formalization

---

Dear Prof. Green / Zach,

Following up on the elementary Euclidean-ball / isolated-point construction for corners in $[N]^2$ (`corners-diamond`), I wanted to share a companion 8-page note that transfers the same mechanism to arbitrary finite abelian groups $H$ — yielding the corner analogue of Elsholtz–Hunter–Proske–Sauermann (arXiv:2406.12290, Theorem 1.3):

1. **Pen-and-paper transfer theorem (`paper/main.pdf`, Theorem 1.1):** Combining a 3-line three-sections parallelogram identity, the Euclidean ball cap bound $I_2(B_D) \ge (\sqrt{3}/2)^{D+1}/(13\sqrt{D})$, a 3-line half-cube lattice-ball bound $|B(x,\rho)\cap\mathbb{Z}^D| \le 2\omega_D(\rho^2+D/4)^{D/2}$ (avoiding $D^{3/2}$ radius blow-up), a finite first moment over Construction A lattices $\Lambda_a$, and Fubini/slicing over $L'/\Lambda_a \cong H$ gives
   $$r_\angle(\mathbb{Z}_m^n) \;\ge\; \frac{(\sqrt{3}/2)^n\,m^{2n-2}}{25500\,n^{5/2}} \qquad (\forall m, n \ge 2)$$
   (and $\theta(G) \ge (\sqrt{3}/2)^{d(G)}|G|^2$ for every finite abelian $G$). Over $\mathbb{F}_2^n$ this gives per-coordinate rate $2\sqrt{3} \approx 3.46410$ (exceeding FunSearch's $137^{1/4} \approx 3.42121$ from $n = 2496$, or $n = 2331$ with a 6-line Chebyshev half-cube refinement), and over $\mathbb{F}_3^n$ it gives $9\sqrt{3}/2 \approx 7.79423$ (vs. $53^{1/2} \approx 7.28011$, from $n = 401$ / $373$). Naturally this stays strictly below $4$ and does not decide CFTZ's upper-bound question $\Theta(H_{\mathrm{cor},\mathbb{F}_2}) < 4$.
2. **End-to-end Lean 4 formalization (`FiniteCorners`, Theorem 1.3):** Using a Voronoi-free, Gamma-free, torus-Fubini-free, zero-coprimality isolated-point projection (`projGroup`), we formally verified in Lean 4.33.1 + Mathlib (zero `sorry`, standard axioms only, replayed via `leanchecker`) that $r_\angle(\mathbb{Z}_m^{2\ell}) \ge (\sqrt{3}/2)^{2\ell} m^{4\ell-2} / (2120000 (2\ell)^4)$ for all $m,\ell \ge 2$, together with explicit FunSearch-beating corollaries over $\mathbb{F}_2^{2\ell}$ and $\mathbb{F}_3^{2\ell}$.

**Transparency & trust boundary:** This preprint and repository were prepared with AI assistance, are not yet peer-reviewed, and are still undergoing my own final human verification. The formal theorems pinned in `lean/Statements.lean` are purely Lean 4 kernel-verified (depending only on the Lean 4 kernel, Mathlib, and inspecting the two-line `CornerFreeGroup` definition in `Defs.lean`), whereas the sharper $25500\,n^{5/2}$ bound, odd $n$, general $G$, and NOF corollary in `paper/main.pdf` are pen-and-paper arguments checked by `verify/verify_finite_corners.py` and remain subject to human review.

Repository: https://github.com/dhrstrijker/finite-corners-diamond (Zenodo DOI: https://doi.org/10.5281/zenodo.24733799)
Companion $[N]^2$ repository: https://github.com/dhrstrijker/corners-diamond (Zenodo DOI: https://doi.org/10.5281/zenodo.24733795)

I would be very grateful for any feedback — especially if you spot any gap in the pen-and-paper half-cube proof or know of prior work reaching rate $2\sqrt{3}$ in $\mathbb{F}_2^n$ or $(\sqrt{3}/2)m^2$ in $\mathbb{Z}_m^n$.

Best regards,
Dylan Strijker

---

## 2. Draft Note for CFTZ Authors & Josh Alman / Jarosław Błasiok (TCS / NOF Complexity)

**Recipients (verified from raw arXiv `.tex` sources `2111.08262` and `2302.11476`):**
- **Matthias Christandl:** `christandl@math.ku.dk` (University of Copenhagen)
- **Omar Fawzi:** `omar.fawzi@ens-lyon.fr` (ENS Lyon)
- **Hoang Ta:** `duy-hoang.ta@ens-lyon.fr` (ENS Lyon)
- **Jeroen Zuiddam:** `j.zuiddam@uva.nl` (University of Amsterdam)
- **Josh Alman:** `josh@cs.columbia.edu` (Columbia University)
- **Jarosław Błasiok:** `jb4451@columbia.edu` (Columbia University)

**Attachment:** `paper/main.pdf` (8-page standalone PDF)

**Subject:** Elementary corner-free lower bound Theta(H_{cor,F_2}) >= 2*sqrt(3) and 0.2075n 3-party NOF Eval protocol (+ Lean 4)

---

Dear Professors Christandl, Fawzi, Ta, Zuiddam, Alman, and Błasiok,

I am writing to share a short, elementary preprint that improves the known asymptotic lower bounds on corner-free sets in finite abelian groups $G^n$ and the resulting $3$-party Number-on-Forehead (NOF) communication upper bounds for $\mathsf{Eval}_{\mathbb{Z}_m^n}$:

- **Main bound (`paper/main.pdf`, Theorem 1.1 & Corollary 1.2):** For every $m, n \ge 2$,
  $$r_\angle(\mathbb{Z}_m^n) \;\ge\; \frac{(\sqrt{3}/2)^n\,m^{2n-2}}{25500\,n^{5/2}},$$
  giving $\Theta(H_{\mathrm{cor},\mathbb{F}_2}) \ge 2\sqrt{3} \approx 3.46410$ (versus $39^{1/3} \approx 3.39121$ in CFTZ and $137^{1/4} \approx 3.42121$ from FunSearch), $\Theta(H_{\mathrm{cor},\mathbb{F}_3}) \ge 9\sqrt{3}/2 \approx 7.79423$ (versus $7$ and $53^{1/2} \approx 7.28011$), and $\Theta(H_{\mathrm{cor},\mathbb{Z}_m}) \ge (\sqrt{3}/2)m^2 \approx 0.8660\,m^2$ for every $m \ge 2$ (versus $m^{5/3}$).
- **3-Party NOF $\mathsf{Eval}$:** Pushing this through CFTZ's coloring reduction yields $D_3(\mathsf{Eval}_{\mathbb{Z}_m^n}) \le (1 - \frac{1}{2}\log_2 3 + o(1))n \approx 0.20752\,n$ bits for every fixed $m \ge 2$, independent of $m$ (versus $0.2382\,n$ in CFTZ and $0.2255\,n$ from FunSearch's 137-set over $\mathbb{F}_2^n$).
- **Lean 4 verification (`FiniteCorners`, Theorem 1.3):** An alternative Voronoi-free, zero-coprimality isolated-point proof for even dimensions $n = 2\ell \ge 4$ (with weaker polynomial factor $2120000\,(2\ell)^4$) is formally verified end-to-end in Lean 4.33.1 + Mathlib and replayed through `leanchecker`, including explicit FunSearch-beating theorems over $\mathbb{F}_2^{2\ell}$ and $\mathbb{F}_3^{2\ell}$.
- **Scope & transparency:** Our construction is non-explicit (two averaging steps), overtakes $137^{n/4}$ only asymptotically (from $n = 2496$ uniformly, or $n = 2331$ with a Chebyshev refinement), and leaves $\Theta(H_{\mathrm{cor},\mathbb{F}_2}) < 4$ open. (In Section 4 we also note exact small-dimension values $M_2(\mathbb{F}_2^2)=11$ and $M_2(\mathbb{F}_2^3)=39$, confirming CFTZ's $\beta$ lower bounds at $n=2,3$ are tight.) Full disclosure: this work was prepared with AI assistance, is not yet peer-reviewed, and is still undergoing final human review; the formal Lean 4 theorems in `lean/Statements.lean` are purely kernel-verified, while the pen-and-paper $n^{5/2}$ bound and NOF corollary in `paper/main.pdf` remain subject to human review.

Repository: https://github.com/dhrstrijker/finite-corners-diamond (Zenodo DOI: https://doi.org/10.5281/zenodo.24733799)

I would greatly appreciate any comments, corrections, or pointers to related work in the communication complexity literature.

Best regards,
Dylan Strijker

---

## 3. Draft Note for the DeepMind FunSearch Team

**Recipients (corresponding authors of Romera-Paredes et al., *Nature* 625 (2024), 468–475 — fill in official correspondence addresses from the *Nature* article):**
- **Bernardino Romera-Paredes, Pushmeet Kohli, Alhussein Fawzi** (Google DeepMind) — plus **Omar Fawzi** (`omar.fawzi@ens-lyon.fr`)

**Attachment:** `paper/main.pdf` (8-page standalone PDF)

**Subject:** Elementary lattice-transfer construction surpassing FunSearch's asymptotic corner-free rates over F_2^n and F_3^n (+ Lean 4)

---

Dear Bernardino, Alhussein, Pushmeet, and Omar,

I hope this message finds you well. Inspired in part by FunSearch's remarkable combinatorial-degeneration constructions for the corners problem ($137$ in $\mathbb{F}_2^4$, rate $137^{1/4} \approx 3.4212$, and $53$ in $\mathbb{F}_3^2$, rate $53^{1/2} \approx 7.2801$), I am sharing a short preprint and Lean 4 formalization establishing higher asymptotic rates by an elementary Euclidean-ball lattice transfer:

- **Asymptotic rates (`paper/main.pdf`, Theorem 1.1):** For all $m, n \ge 2$, $r_\angle(\mathbb{Z}_m^n) \ge (\sqrt{3}/2)^n m^{2n-2} / (25500\,n^{5/2})$, yielding per-coordinate rate $2\sqrt{3} \approx 3.46410$ over $\mathbb{F}_2^n$ and $9\sqrt{3}/2 \approx 7.79423$ over $\mathbb{F}_3^n$ (and $(\sqrt{3}/2)m^2$ for every $m \ge 2$).
- **Exact finite-dimension complementarity:** Our bound is asymptotic and non-explicit (overtaking $137^{n/4}$ at $n = 2496$ uniformly, or $n = 2331$ with a Chebyshev half-cube refinement, and $53^{n/2}$ at $n = 401$ / $373$). In fixed small dimensions, FunSearch's explicit sets remain very interesting: we note in Section 4 that while single-potential and two-potential maxima coincide up to $\mathbb{F}_2^3$ ($M_1 = M_2 = 11, 39$), FunSearch's $137$-set in $\mathbb{F}_2^4$ is a genuine two-potential degeneration that is *not* single-potential peelable (every point is an apex), and whether $M_2(\mathbb{F}_2^4) \ge 145$ (which would surpass $(2\sqrt{3})^4 = 144$!) remains an appealing open target for search methods.
- **Lean 4 kernel verification (`FiniteCorners`, Theorem 1.3):** An end-to-end Voronoi-free proof for even dimensions $n = 2\ell \ge 4$ is formally verified in Lean 4.33.1 + Mathlib (`leanchecker`-replayed, zero `sorry`), including explicit theorems `beats_funsearch_f2` and `beats_funsearch_f3`.
- **Transparency:** This repository and preprint were prepared with AI assistance, are not yet peer-reviewed, and are still undergoing final human review; the formal Lean 4 theorems in `lean/Statements.lean` depend only on the Lean 4 kernel, Mathlib, and the two-line `CornerFreeGroup` definition, while the pen-and-paper $n^{5/2}$ bound remains subject to human review.

Repository: https://github.com/dhrstrijker/finite-corners-diamond (Zenodo DOI: https://doi.org/10.5281/zenodo.24733799)

I would be very grateful for any comments or pointers to related work.

Best regards,
Dylan Strijker
