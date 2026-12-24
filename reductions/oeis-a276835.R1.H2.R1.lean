import OMAReductions.R_oeis_a276835_R1
import Mathlib

/-!
# Step `oeis-a276835.R1.H2.R1`: split the twin-prime conclusion into its two primes

`H2` of that reduction characterises the fixed points of `F` as twin-prime centres:

    ∀ n : ℕ, 3 < n → F n = (n : ℚ) → n.Prime ∧ (n - 2).Prime

The conclusion is a **conjunction at parenthesis depth 0** and splits into its two halves:

* `H1` — `n.Prime`: the index itself is prime.
* `H2` — `(n - 2).Prime`: the index shifted **down** by two is prime.

Neither implies the other, and `main` is `fun n hn hf => ⟨hA n hn hf, hB n hn hf⟩`.

**The shift is downward — `n - 2`, not `n + 2`.** Round 818's twin-prime statement used `n + 2`; this one uses `n - 2`. Both describe twin
primes, but the *centre* differs: round 818's `n` is the **lower** member of the pair and this one's is the **upper** member. So the two
statements are not transcriptions of one another, and the direction of the shift is the whole of the difference.

That matters for the copy: `n - 2` is `ℕ`-truncated subtraction, so for `n < 2` it saturates at `0`. The hypothesis `3 < n` keeps it
non-saturating throughout, but writing `n + 2` — or a `ℤ` subtraction — would change the statement while still compiling. Reproduced from the
parent's full line.

**Rung 2 on the quality ladder: same predicate, shifted argument.** Both halves are primality claims differing only in the argument. Like round
818 this is a genuine but shallow decomposition — knowing `n` is prime says nothing about `n - 2`, which is what makes twin primes special.

| round | conjunction | shift |
|---|---|---|
| 818 | `n.Prime ∧ (n + 2).Prime` | upward |
| **820** | **`n.Prime ∧ (n - 2).Prime`** | **downward** |

Two instances of the same rung, differing only in shift direction. Worth pairing because it shows the ladder has *within-rung* structure: the
rung classifies the relation between halves, and the direction of a shift is a separate detail that the copy discipline must track.

**Both hypotheses repeated in both branches** — `3 < n` and the fixed-point equation `F n = (n : ℚ)`. The `(n : ℚ)` cast is essential: the
equation is between an element of `ℚ` (whatever `F` returns) and `n` coerced to `ℚ`. Writing `F n = n` without the cast would not elaborate.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter whose value settles the conclusion.

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a276835_R1` with `open OMA.S_oeis_a276835`, repeated below
(round 621 — `F` unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `3 < n → F n = (n : ℚ) → n.Prime ∧ (n - 2).Prime` with
full lines read (round 731).
-/

-- Reduction oeis-a276835.R1.H2.R1 of step oeis-a276835.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a276835_R1_H2_R1

open OMA.S_oeis_a276835

/-- The index itself is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → F n = (n : ℚ) → n.Prime

/-- The index shifted down by two is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → F n = (n : ℚ) → (n - 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a276835_R1.H2 := by
  intro h1 h2 n hn hf
  exact ⟨h1 n hn hf, h2 n hn hf⟩

end OMA.R_oeis_a276835_R1_H2_R1
