import OMAStatements.S_oeis_a007770
import Mathlib

/-! Reduction of happy primes to primes with a prescribed sum of squared digits.

* `H1` (core, a known theorem): every large `m` is the sum of the squared decimal digits of some
  prime. This is a consequence of the local limit theorem of Martin, Mauduit and Rivat for the
  sum-of-squared-digits function along primes (mean `57/2` per digit, congruence modulus `1`):
  take the number of digits `k` with `m` near `57k/2`.
* `H2` (elementary): `sumSqDigits (10^k) = 1`.

`main`: a prime `p` with `sumSqDigits p = 10^k` is happy (`p ↦ 10^k ↦ 1`), and distinct `k` give
distinct `p`. `H1` is not an instance of the root: it asks for every large value, not for values
whose trajectory reaches `1`. -/

-- Credit: @BCallumCarr.
namespace OMA.R_oeis_a007770_R2

open OMA.S_oeis_a007770

/-- Every sufficiently large `m` is the sum of the squares of the decimal digits of a prime. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m → ∃ p : ℕ, p.Prime ∧ sumSqDigits p = m

/-- The powers of ten have digit-square sum `1`. -/
def H2 : Prop :=
  ∀ k : ℕ, sumSqDigits (10 ^ k) = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007770.main := by
  rintro ⟨N₀, hN⟩ h2
  have hsub : Set.range (fun j : ℕ => 10 ^ (N₀ + j)) ⊆
      sumSqDigits '' {p : ℕ | p.Prime ∧ IsHappy p} := by
    rintro _ ⟨j, rfl⟩
    have hle : N₀ ≤ 10 ^ (N₀ + j) :=
      (Nat.lt_pow_self (by norm_num : 1 < 10)).le.trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    obtain ⟨p, hp, hpm⟩ := hN _ hle
    refine ⟨p, ⟨hp, hp.one_lt.le, 2, ?_⟩, hpm⟩
    show sumSqDigits (sumSqDigits p) = 1
    rw [hpm, h2]
  refine Set.Infinite.of_image sumSqDigits (Set.Infinite.mono hsub ?_)
  exact Set.infinite_range_of_injective fun a b h =>
    by simpa using Nat.pow_right_injective (by norm_num : 2 ≤ 10) h

end OMA.R_oeis_a007770_R2
