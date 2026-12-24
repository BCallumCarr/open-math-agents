import OMAStatements.S_mse_1861380

/-!
# Reduction mse-1861380.R1: small exponents, then odd and even exponents

`main` handles the exponents `n = 0, 1, 2` directly with `3 - 2 = 1`, `5 - 3 = 2` and `7 - 3 = 4`.
For `n ≥ 1` both primes have to be odd, so the gap `2^n` lives entirely among odd primes. The
behaviour of `2^n` modulo 3 depends on the parity of `n`: it is `≡ 2` for odd `n` and `≡ 1` for even
`n`. That decides which residue classes mod 3 the pair `(q, q + 2^n)` can occupy, since neither prime
may be divisible by 3 once `q > 3`. The steps split along it:

* `H1`: odd `n ≥ 3` (`2^n ≡ 2 (mod 3)`, so `q ≡ 2` and `p ≡ 1 (mod 3)`, or `q = 3`);
* `H2`: even `n ≥ 4` (`2^n ≡ 1 (mod 3)`, so `q ≡ 1` and `p ≡ 2 (mod 3)`, or `q = 3`).
-/

namespace OMA.R_mse_1861380_R1

/-- Odd exponents `n ≥ 3`. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ p - q = 2 ^ n

/-- Even exponents `n ≥ 4`. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ p - q = 2 ^ n

theorem main : H1 → H2 → type_of% @OMA.S_mse_1861380.main := by
  intro h1 h2 n
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | h3
  · exact ⟨3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact h2 n (by omega) h
    · exact h1 n h3 h

end OMA.R_mse_1861380_R1
