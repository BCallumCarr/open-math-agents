import Mathlib

/-!
# Karamata's Tauberian Lemma for Continuous Weights

In Karamata's proof of the Hardy–Littlewood Tauberian theorem, the key step (Lemma 4)
shows that if `a : ℕ → ℝ` has nonnegative terms `a i ≥ 0` and Abel limit
`lim_{x → 1⁻} (1 - x) * ∑' i, a i * x ^ i = L`, then for every continuous function
`g : ℝ → ℝ` on `[0, 1]`,
`lim_{x → 1⁻} (1 - x) * ∑' i, a i * x ^ i * g (x ^ i) = L * ∫ t in (0 : ℝ)..1, g t`.

Source: https://mathoverflow.net/questions/333226
-/

namespace OMA.S_mo_333226

theorem main : ∀ (a : ℕ → ℝ) (L : ℝ) (g : ℝ → ℝ),
    (∀ i, 0 ≤ a i) →
    (∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun i => a i * x ^ i)) →
    Filter.Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i)
      (nhdsWithin 1 (Set.Iio 1)) (nhds L) →
    ContinuousOn g (Set.Icc (0 : ℝ) 1) →
    Filter.Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i * g (x ^ i))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (L * ∫ t in (0 : ℝ)..1, g t)) := by
  sorry

end OMA.S_mo_333226
