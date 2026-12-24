import OMAStatements.S_mo_445856

open OMA.S_mo_445856.SecondArithmetic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445856.main) := fun h => by
  let q : Sentence := .exSet (.exSet (.neg (.setEq 0 (Fin.succ (0 : Fin 1)))))
  have hq (S : Family) : Models S q ↔ ∃ X ∈ S, ∃ Y ∈ S, Y ≠ X := by simp [q, Models, Formula.holds]
  have c (c : ℕ) X (e : oracle X = fun _ => Part.some c) r : TuringReducible (oracle X) (oracle r) :=
    e ▸ (Partrec.const' (Part.some c)).turingReducible
  obtain ⟨r, hr⟩ := (h (.eq .zero .zero) q).1 fun S _ _ r _ => (hq _).2
    ⟨∅, fun I hI _ hr => hI.2.1 r hr _ (c 0 _ (by funext; simp [oracle]) r), Set.univ,
      fun I hI _ hr => hI.2.1 r hr _ (c 1 _ (by funext; simp [oracle]) r), Set.univ_nonempty.ne_empty⟩
  obtain ⟨X, hX, Y, hY, hne⟩ := (hq _).1 (hr {r} (Set.countable_singleton r) (by simp) rfl)
  simp_all
