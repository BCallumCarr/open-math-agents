import OMAReductions.R_mse_3219050_R2_H2_R1

theorem OMA.solution : OMA.R_mse_3219050_R2_H2_R1.H1 := by
  rintro n - h ⟨k, rfl⟩ p
  have := Nat.lt_two_pow_self (n := k)
  have := Nat.mul_le_mul this (by omega : 6 ≤ 2 ^ k)
  have := p.eq_one_or_self_of_dvd 2 (Nat.dvd_sub (dvd_pow_self 2 (by omega)) ⟨k, by omega⟩)
  rw [pow_add] at this
  omega
