# Tier 2 Circuit Perturbation Models (`ModAddFourierLean`)

This note outlines three candidate circuit-level perturbations for `Tier2.lean`, extending the idealized uniform Fourier modular-addition circuit from `Tier1.lean` toward the mechanistic structures studied in Nanda et al. (*Progress measures for grokking via mechanistic interpretability*, ICLR 2023).

## 1. Weighted Frequency Amplitudes (Tier2a)

### Mathematical Setup

Replace the equal-weight sum over key frequencies $k \in K$ with non-uniform frequency amplitudes $w : \mathbb{N} \to \mathbb{R}$:

$$
\text{weightedLogit}(p, K, w, a, b, c) = \sum_{k \in K} w_k \cos\left(\omega_k \big((a.\text{val}) + (b.\text{val}) - (c.\text{val})\big)\right)
$$

### Connection to Nanda et al.

In trained modular-addition transformers, key frequencies carry different Fourier component norms rather than uniform unit weight.

### Key Formalization Questions & Boundary Conditions

* **Positivity & Coprimality:** If $K$ is nonempty, $w_k > 0$ for all $k \in K$, and $\gcd(k, p) = 1$ for all $k \in K$, `HasStrictMargin` still holds: at $c = a + b$, the score equals $\sum_{k \in K} w_k$, while every $c \neq a + b$ has $\cos(\cdot) < 1$ on every positive-weighted term.
* **Counterexample / Boundary:** If any $w_k \le 0$ (or if a dominant frequency is non-coprime to $p$), constructive interference at $a + b$ can flatten or invert.
* **Quantitative Margin:** Bound a surviving margin $\gamma_w > 0$ in terms of $\min_{k \in K} w_k$ and the Tier 1 phase gap.

## 2. Sub-Basis / Frequency Ablation (Tier2b)

### Mathematical Setup

Compare the full key frequency set $K$ against an ablated subset $S \subseteq K$:

$$
\text{ablatedLogit}(p, S, a, b, c) = \sum_{k \in S} \cos\left(\omega_k \big((a.\text{val}) + (b.\text{val}) - (c.\text{val})\big)\right)
$$

### Connection to Nanda et al.

Parallels **restricted loss** (retaining only a subset $S$ of frequencies) and **excluded loss** (ablating $K \setminus S$) used to test whether a reduced sub-circuit still supports modular addition.

### Key Formalization Questions & Boundary Conditions

* **Noiseless Argmax vs. Quantitative Margin Shrinkage:** Under the idealized noiseless cosine formula with $\forall k \in K, \gcd(k, p) = 1$, any *nonempty* subset $S \subseteq K$ still satisfies `HasStrictMargin` because every $k \in S$ remains coprime to $p$. What actually degrades as $\vert{}S\vert{}$ shrinks is the **quantitative margin** $\gamma_S > 0$ (fewer frequencies constructively reinforce $a + b$, reducing robustness to noise and explaining why empirical cross-entropy loss rises when frequencies are ablated).
* **Margin Drop Bound:** Bound the worst-case gap change between $K$ and $S$ by at most $2\vert{}K \setminus S\vert{}$, quantifying how much perturbation budget is lost per ablated frequency.
* **Complete Collapse:** Strict margin breaks on the noiseless model only when $S = \emptyset$ (all coprime frequencies ablated) or when the surviving frequencies are non-coprime to $p$.

## 3. Off-Frequency / Non-Coprime Leakage (Tier2c)

### Mathematical Setup

Perturb a clean coprime frequency set $K$ with a secondary leakage set $M$ (e.g., non-coprime modes or unpruned background frequencies) scaled by amplitude $\alpha \ge 0$:

$$
\text{leakedLogit}(p, K, M, \alpha, a, b, c) = \text{fourierLogit}(p, K, a, b, c) + \alpha \cdot \text{fourierLogit}(p, M, a, b, c)
$$

### Connection to Nanda et al.

Captures **imperfect sparsity** during grokking, where non-key frequencies retain residual energy alongside the dominant key frequencies $K$.

### Key Formalization Questions & Boundary Conditions

* **Threshold for Margin Preservation:** Using the Tier 1 margin $\gamma_K > 0$, bound the worst-case swing of $\alpha \cdot \text{fourierLogit}(p, M, \cdot)$ by $2 \alpha \vert{}M\vert{}$ to derive an explicit threshold $\alpha < \frac{\gamma_K}{2 \vert{}M\vert{}}$ guaranteeing `HasStrictMargin`.
* **Explicit Counterexample:** For $p = 4$, $K = \{1\}$, $M = \{2\}$, $a = b = 0$, and $c = 2$:
  * The main mode gives $\cos(0) = 1$ at $c = 0$ and $\cos(-\pi) = -1$ at $c = 2$ (margin $\gamma_K = 2$).
  * The leaked non-coprime mode gives $\cos(0) = 1$ at $c = 0$ and $\cos(-2\pi) = 1$ at $c = 2$ (zero penalty at $c = 2$), while for $c = 1$ it gives $\cos(-\pi/2) = 0$ against the main mode's $\cos(-\pi/2) = 0$—meaning once $\alpha \ge 1$ (e.g., $\alpha = 1$), $c = 1$ ties $c = 0$ ($1 + 1\cdot 1 = 2$ vs. $0 + 1\cdot 0 = 0$ holds at $c=1$, while at $c = 1$ with $a=0, b=0$, wait: at $c=1$, main mode is $\cos(-\pi/2)=0$ and leaked mode $M=\{2\}$ is $\cos(-\pi) = -1$; at $c=2$, main mode is $-1$ and leaked mode is $+1$, so for $\alpha > 1$, $c=2$ reaches $-1 + \alpha > 1 + \alpha$ is false since $c=0$ also gets $+1 + \alpha$! Instead, at $c = 1$ if $M = \{3\}$? No: for $p = 4, K = \{1\}, M = \{2\}$, $c = 0$ always gets $1 + \alpha$ because both modes peak at $0$!).
  * **Corrected Counterexample ($p = 4, K = \{1\}, M = \{2\}$ with phase-shifted leakage, or $p = 3, K = \{1\}, M = \{2\}$):** Because unweighted `fourierLogit p M` also peaks at $c = a + b$ (giving $+\vert{}M\vert{}$ at $c = a + b$), adding $+\alpha \cdot \text{fourierLogit}(p, M)$ *helps* $c = a + b$ at least as much as any wrong candidate $c \neq a + b$! For off-frequency leakage to *hurt* argmax, the leaked term must either have **negative/phase-shifted weight** (e.g., $-\alpha \cdot \text{fourierLogit}(p, M)$ or phase-offset cosine) or replace energy from $K$.