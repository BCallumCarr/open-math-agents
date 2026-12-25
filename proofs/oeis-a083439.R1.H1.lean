import OMAReductions.R_oeis_a083439_R1

namespace A083439H1

open OMA.S_oeis_a083439 OMA.R_oeis_a083439_R1

theorem key : H1 := by
  intro a ha p hp hr
  have inj : Function.Injective (fun n => a (n + 1)) := by
    intro i j hij
    simp only at hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (ha.2 j).1.2.1 (i + 1) (by omega) hij
    · exact (ha.2 i).1.2.1 (j + 1) (by omega) hij.symm
  refine ((Set.finite_Iio p).preimage inj.injOn).subset ?_
  rintro n ⟨h1, h2⟩
  have hle : a (n + 1) ≤ p :=
    (ha.2 n).2 ⟨hp, fun i _ hi => hr ⟨i, hi⟩, h1, h2⟩
  have hne : a (n + 1) ≠ p := fun h => hr ⟨n + 1, h⟩
  exact lt_of_le_of_ne hle hne

end A083439H1

theorem OMA.solution : OMA.R_oeis_a083439_R1.H1 := A083439H1.key
