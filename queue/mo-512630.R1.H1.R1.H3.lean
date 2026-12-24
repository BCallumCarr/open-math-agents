import OMAReductions.R_mo_512630_R1_H1_R1

theorem OMA.solution : OMA.R_mo_512630_R1_H1_R1.H3 := fun m h p _ _ _ f => by
  rw [← Nat.prod_primeFactorsList p.ne'] at h
  exact absurd h (List.prod_induction (· % 3 ≠ 2) (fun a b x y => by
    rw [Nat.mul_mod]; have := a.mod_lt three_pos; have := b.mod_lt three_pos
    interval_cases a % 3 <;> interval_cases b % 3 <;> omega) (by decide) (fun r q => by
    rcases f r (Nat.prime_of_mem_primeFactorsList q) (Nat.dvd_of_mem_primeFactorsList q) with h | ⟨k, h⟩ <;> omega))
