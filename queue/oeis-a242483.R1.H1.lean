import OMAReductions.R_oeis_a242483_R1

-- Step oeis-a242483.R1.H1: hypothesis H1 of reduction oeis-a242483.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 1 ≤ n → v n ≤ 2
-- Each of the three residues is < n, so their sum is < 3 n and the quotient is ≤ 2.

open OMA.S_oeis_a242483 in
theorem OMA.solution : OMA.R_oeis_a242483_R1.H1 := fun n hn => by
  unfold v
  have := Nat.mod_lt (n * (n + 1) / 2) hn
  have := Nat.mod_lt (sigma n) hn
  have := Nat.mod_lt (antisigma n) hn
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hn).2 (by omega))
