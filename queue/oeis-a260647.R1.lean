import OMAStatements.S_oeis_a260647
import Mathlib

/-! Reduction of primes that are sums of two distinct positive triangular numbers to a
half-dimensional sieve statement.

* `H1` (Fermat–Euler): an `n` with no prime factor `≡ 3 (mod 4)` is a sum of two squares.
* `H2` (algebra): for a prime `p > 3`, `4p + 1 = u² + v²` gives `p = T(i) + T(j)` with
  `0 < i < j`. Order `u > v`, write `u = v + 2i + 1`, `j = v + i`; then
  `2p = v² + 2vi + v + 2i² + 2i`. The cases `v = 0` (`p = i(i+1)`) and `i = 0`
  (`2p = v(v+1)`) force `p ≤ 3`.
* `H3` (core): infinitely many primes `p` such that `4p + 1` has no prime factor `≡ 3 (mod 4)`.
  This is the shape the half-dimensional sieve gives (Iwaniec 1972, Motohashi 1970), and it is
  stronger than the root: a sum of two squares may carry squares of primes `≡ 3 (mod 4)`. -/

-- Credit: @BCallumCarr.
namespace OMA.R_oeis_a260647_R1

open OMA.S_oeis_a260647

/-- An `n` with no prime factor `≡ 3 (mod 4)` is a sum of two squares. -/
def H1 : Prop :=
  ∀ n : ℕ, (∀ q : ℕ, q.Prime → q ∣ n → q % 4 ≠ 3) → ∃ u v : ℕ, n = u ^ 2 + v ^ 2

/-- For a prime `p > 3`, a representation `4p + 1 = u² + v²` makes `p` a sum of two
distinct positive triangular numbers. -/
def H2 : Prop :=
  ∀ p u v : ℕ, p.Prime → 3 < p → 4 * p + 1 = u ^ 2 + v ^ 2 →
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ p = triangular i + triangular j

/-- Infinitely many primes `p` such that `4p + 1` has no prime factor `≡ 3 (mod 4)`. -/
def H3 : Prop :=
  {p : ℕ | p.Prime ∧ ∀ q : ℕ, q.Prime → q ∣ 4 * p + 1 → q % 4 ≠ 3}.Infinite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a260647.main := by
  intro h1 h2 h3
  refine (h3.sdiff (Set.toFinite {0, 1, 2, 3})).mono ?_
  rintro p ⟨⟨hp, hq⟩, hp3⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp3
  obtain ⟨u, v, huv⟩ := h1 _ hq
  exact ⟨hp, h2 p u v hp (by omega) huv⟩

end OMA.R_oeis_a260647_R1
