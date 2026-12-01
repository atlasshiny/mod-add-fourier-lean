## ```fourierLogit_hasStrictMargin``` original hypothesis tightening

Originally, fourierLogit_hasStrictMargin only required p : ℕ, [Fact (0 < p)], K : Finset ℕ, and hK : K.Nonempty

Without hcop, the statement wasn't strong enough to rule out aliasing at a wrong candidate $c \neq a + b$—for example, with $p = 4$, $K = \{2\}$, $a = b = 0$, and $c = 2$, the phase difference aligns with a multiple of $2\pi$ and breaks the strict margin. Adding hcop : ∀ k ∈ K, Nat.Coprime k p closed that gap.