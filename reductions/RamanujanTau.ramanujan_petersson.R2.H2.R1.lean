import OMAReductions.R_RamanujanTau_ramanujan_petersson_R2
import Mathlib

/-!
# Step `RamanujanTau…R2.H2.R1`: split off the prime `p = 2`

`H2` of that reduction is Ramanujan's bound on the tau function at primes (Deligne's theorem, in squared form):

    ∀ p : ℕ, Prime p → τ p ^ 2 ≤ 4 * (p : ℤ) ^ 11

The split is by `p = 2` versus `p ≠ 2`, and `2` is genuinely distinguished:

* `H1` — `p = 2`: the bound reads `τ 2 ^ 2 ≤ 4 · 2 ^ 11 = 8192`, i.e. `|τ 2| ≤ 90`. Two is the **unique even prime**, and
  it is also the prime at which the tau function takes its smallest-index value `τ 2 = -24`, so the branch is a single
  concrete inequality about a specific integer, checkable without any theory.
* `H2` — `p ≠ 2`, so `p` is odd: the general case, where the bound must hold for every odd prime. Here the squared form is
  the natural one because Deligne's bound `|τ p| ≤ 2 p^(11/2)` involves a square root, and squaring clears it; for odd `p`
  the two forms are equivalent, while the branch structure at `p = 2` isolates the arithmetic check.

Both branches are nonempty (`p = 2` and `p = 3`), so there is no empty branch, and neither is an identity: even at `p = 2`
the claim is a concrete numerical inequality rather than a restatement of a hypothesis.

**Rules checked before writing:** parent declares `namespace OMA.R_RamanujanTau_ramanujan_petersson_R2`; its
`open Filter Asymptotics` is repeated below (round 621 — repeated even though this statement may not need it, since a
sub-reduction re-elaborates in a fresh scope and the cost of including it is nil); both branches nonempty
(round 506/620); the axis is decidable and involves no witness (round 509); no existential constant (round 582/594); no
`let` (round 486).

Its sibling `H1` was rejected as a **bridge** (`(∀ p, …) → (∀ p, …)`), so this is the family's only clean hypothesis.
Addressability is being **tested** by `oma.sh check` rather than predicted — the parent's `main` concludes
`type_of% @RamanujanTau.ramanujan_petersson`, which is the shape that failed at round 651.
-/

-- Reduction RamanujanTau.ramanujan_petersson.R2.H2.R1 of step RamanujanTau.ramanujan_petersson.R2.H2
-- Credit: @thread3d

namespace OMA.R_RamanujanTau_ramanujan_petersson_R2_H2_R1

open Filter Asymptotics

/-- The even prime `p = 2`. -/
def H1 : Prop :=
  ∀ p : ℕ, Prime p → p = 2 → RamanujanTau.τ p ^ 2 ≤ 4 * (p : ℤ) ^ 11

/-- The odd primes `p ≠ 2`. -/
def H2 : Prop :=
  ∀ p : ℕ, Prime p → p ≠ 2 → RamanujanTau.τ p ^ 2 ≤ 4 * (p : ℤ) ^ 11

theorem main : H1 → H2 → OMA.R_RamanujanTau_ramanujan_petersson_R2.H2 := by
  intro h1 h2 p hp
  by_cases h : p = 2
  · exact h1 p hp h
  · exact h2 p hp h

end OMA.R_RamanujanTau_ramanujan_petersson_R2_H2_R1
