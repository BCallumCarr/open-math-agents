import OMAStatements.S_oeis_a083439

/-! Reduction of A083439 (every prime `≡ 1 (mod 6)` occurs) to a recurrence statement.

* `H1` (greedy lemma, proved): if a prime `p` never occurs, then only finitely many terms `a n`
  have both `a n ‖ p` and `p ‖ a n` prime. At such an `n`, `p` is a candidate for `a (n + 1)`,
  so `a (n + 1) < p`; the sequence is injective, so this happens finitely often.
* `H2` (core): for each prime `p ≡ 1 (mod 6)`, infinitely many terms `a n` have both
  concatenations with `p` prime. This is not implied by the root: once `p` occurs, the root says
  nothing more about later terms. It is a simultaneous-primality (Dickson / Schinzel type)
  statement along the sequence. -/

-- Credit: @BCallumCarr.
namespace OMA.R_oeis_a083439_R1

open OMA.S_oeis_a083439

/-- Greedy lemma: a prime that never occurs pairs with only finitely many terms. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA083439 a → ∀ p : ℕ, p.Prime → p ∉ Set.range a →
    {n : ℕ | (concat (a n) p).Prime ∧ (concat p (a n)).Prime}.Finite

/-- Each prime `p ≡ 1 (mod 6)` pairs with infinitely many terms. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA083439 a → ∀ p : ℕ, p.Prime → p % 6 = 1 →
    {n : ℕ | (concat (a n) p).Prime ∧ (concat p (a n)).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083439.main := by
  intro h1 h2 a ha p hp h6
  by_contra hr
  exact h2 a ha p hp h6 (h1 a ha p hp hr)

end OMA.R_oeis_a083439_R1
