import Mathlib

/-!
# A Cartan reduction can fail over a compact complex base

Source: https://mathoverflow.net/questions/224547
Paper: https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/AG/AG-25.pdf
(§1 and Lemma 4.1 with its two corollaries).

The question asks whether a regular holomorphic section of the adjoint bundle over a compact
base suffices for a reduction to a Cartan subgroup without simple connectedness. In
Grothendieck's setting the complex Lie group may be disconnected, and a Cartan subgroup is
connected. The unconditional implication fails even for a complex Lie group with semisimple
Lie algebra (the zero Lie algebra).

We exhibit the multiplication-by-two covering of the complex torus
`ℂ / (ℤ + ℤi)`. Its finite kernel acts by translations. A quotient covering by a discrete
group is a principal bundle for that group. Over a complex manifold the covering carries the
pullback complex atlas, and its local principal trivializations are holomorphic in that atlas.
The adjoint representation of the finite group is on the zero vector space. Its adjoint bundle
has the zero section, which is holomorphic and regular: the characteristic polynomial is 1,
and its coefficient at the Lie algebra rank 0 is 1. The Cartan subgroup is the trivial group
and its normalizer is the whole group. A reduction to the trivial group would give a continuous
section of the covering. The covering has no such section.

In this example the orbit argument does produce a reduction to the stabilizer. The stabilizer
of the regular element is the whole finite group, so it is larger than the connected Cartan.
For a connected complex semisimple group, the paper's regular elements are regular semisimple.
There the invariant adjoint quotient has single orbits on its regular semisimple fibers, and
the stabilizer is a maximal torus. The question's argument works in that connected setting.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_224547

abbrev Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

def doubling : Torus →+ Torus := nsmulAddMonoidHom 2

abbrev ZeroLieSpace := Fin 0 → ℂ

theorem main :
    letI : LieRing ZeroLieSpace := LieRing.ofAssociativeRing
    letI : LieAlgebra ℂ ZeroLieSpace := LieAlgebra.ofAssociativeAlgebra
    ∃ charts : ChartedSpace ℂ Torus,
      letI := charts
      IsManifold 𝓘(ℂ) ω Torus ∧ CompactSpace Torus ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω doubling ∧
      IsAddQuotientCoveringMap doubling doubling.ker ∧
      Finite doubling.ker ∧ LieAlgebra.IsSemisimple ℂ ZeroLieSpace ∧
      (∃ s : Torus → ZeroLieSpace,
        ContMDiff 𝓘(ℂ) 𝓘(ℂ, ZeroLieSpace) ω s ∧ ∀ x, LieAlgebra.IsRegular ℂ (s x)) ∧
      ¬ ∃ t : Torus → Torus, Continuous t ∧ Function.RightInverse t doubling := by
  sorry

end OMA.S_mo_224547
