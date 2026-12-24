import OMAReductions.R_oeis_a339869_R1
import Mathlib

/-! Split at the least squarefree composite above 1. -/

namespace OMA.R_oeis_a339869_R1_H2_R1
def H1 : Prop := ∀ n k : ℕ, 1 < n → ¬ n.Prime → Squarefree n → n = 6 → k * Nat.totient n ≠ n - 1
def H2 : Prop := ∀ n k : ℕ, 1 < n → ¬ n.Prime → Squarefree n → n ≠ 6 → k * Nat.totient n ≠ n - 1
theorem main : H1 → H2 → OMA.R_oeis_a339869_R1.H2 := by
  intro h1 h2 n k hn hnp hsf
  by_cases h : n = 6
  · exact h1 n k hn hnp hsf h
  · exact h2 n k hn hnp hsf h
end OMA.R_oeis_a339869_R1_H2_R1
