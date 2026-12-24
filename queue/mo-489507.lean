import OMAStatements.S_mo_489507
import Mathlib
namespace OMA_H_O
open OMA.S_mo_489507
theorem geo (q : ℕ) : (x - y) * row q = x^(q+1) - y^(q+1) := by
  induction q with
  | zero => simp [row]
  | succ q ih => rw [row]; linear_combination y * ih
theorem key (t : ℕ) (T : Poly) (q R S : ℕ) (h1 : S ≤ R) (h2 : t ≤ S) :
    Positive t T (x^R * y^S * row q * T) := by
  induction q generalizing R S with
  | zero => simpa [row] using Positive.dom (T := T) R S h1 h2
  | succ q ih =>
    rcases h1.lt_or_eq with h | rfl
    · rw [show x^R * y^S * row (q+1) * T = x^(R+q+1) * y^S * T + x^R * y^(S+1) * row q * T by rw [row]; ring]
      exact Positive.add (Positive.dom _ _ (by omega) h2) (ih R (S+1) h (by omega))
    · exact Positive.diff (S+q+2) S _ (by omega) h2 (by linear_combination x^S * y^S * T * geo (q+1))
end OMA_H_O
theorem OMA.solution : type_of% @OMA.S_mo_489507.main := by
  intro m c r s b q p _ h1 h2
  convert OMA_H_O.key (c 0) (OMA.S_mo_489507.tailMon m c) q (r+p+b) (s+p+b) (by omega) (by omega) using 1
  ring
