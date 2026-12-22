module

public import Novikov.SerreClass.Based

@[expose] public section

noncomputable section

namespace Novikov.Serre

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

theorem face_consistent {α : Type*} {q : ℕ} (T : Fin (q + 2) → Bool → (Fin (q + 1) → unitInterval) → α)
    (h : ∀ (j i : Fin (q + 1)), j ≤ i → ∀ (ε ε' : Bool) (y : Fin q → unitInterval),
      T j.castSucc ε (faceInclusion i ε' y) = T i.succ ε' (faceInclusion j ε y))
    (j j' : Fin (q + 2)) (ε ε' : Bool) (a : Fin (q + 2) → unitInterval) (ha : a j = endPoint ε)
    (ha' : a j' = endPoint ε') : T j ε (j.removeNth a) = T j' ε' (j'.removeNth a) := by
  have key : ∀ (j i : Fin (q + 1)), j ≤ i → ∀ (ε ε' : Bool) (a : Fin (q + 2) → unitInterval),
      a j.castSucc = endPoint ε → a i.succ = endPoint ε' →
      T j.castSucc ε (j.castSucc.removeNth a) = T i.succ ε' (i.succ.removeNth a) := by
    intro j i hji ε ε' a h1 h2
    let w : Fin q → unitInterval := j.removeNth (i.succ.removeNth a)
    have r1 : (i.succ.removeNth a) j = endPoint ε := by
      have : i.succ.succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hji)
      change a (i.succ.succAbove j) = _
      rw [this, h1]
    have e1 : i.succ.removeNth a = faceInclusion j ε w := (faceInclusion_removeNth j ε _ r1).symm
    have e2 : a = faceInclusion i.succ ε' (faceInclusion j ε w) := by
      rw [← e1]
      exact (faceInclusion_removeNth i.succ ε' a h2).symm
    have e3 : j.castSucc.removeNth a = faceInclusion i ε' w := by
      conv_lhs => rw [e2, faceInclusion_comm hji ε ε' w]
      exact removeNth_faceInclusion _ _ _
    rw [e1, e3]
    exact h j i hji ε ε' w
  have lt : ∀ (j j' : Fin (q + 2)), j < j' → ∀ (ε ε' : Bool) (a : Fin (q + 2) → unitInterval),
      a j = endPoint ε → a j' = endPoint ε' →
      T j ε (j.removeNth a) = T j' ε' (j'.removeNth a) := by
    intro j j' hjj ε ε' a h1 h2
    have hv : (j : ℕ) < j' := hjj
    have hj : (j : ℕ) < q + 1 := by have := j'.isLt; omega
    have hj' : (j' : ℕ) - 1 < q + 1 := by have := j'.isLt; omega
    have e1 : (⟨j, hj⟩ : Fin (q + 1)).castSucc = j := Fin.ext rfl
    have e2 : (⟨j' - 1, hj'⟩ : Fin (q + 1)).succ = j' := by
      refine Fin.ext ?_
      simp
      omega
    have hle : (⟨j, hj⟩ : Fin (q + 1)) ≤ ⟨j' - 1, hj'⟩ := by
      change (j : ℕ) ≤ (j' : ℕ) - 1
      omega
    have := key _ _ hle ε ε' a (by rw [e1]; exact h1) (by rw [e2]; exact h2)
    rwa [e1, e2] at this
  rcases lt_trichotomy j j' with c | rfl | c
  · exact lt j j' c ε ε' a ha ha'
  · obtain rfl : ε = ε' := endPoint_injective (ha.symm.trans ha')
    rfl
  · exact (lt j' j c ε' ε a ha' ha).symm

theorem IsSerreFibration.lift_faces {P : C(E, B)} (hP : IsSerreFibration P) {p q : ℕ}
    (f : C((Fin p → unitInterval) × (Fin (q + 1) → unitInterval), B))
    (w : Cube E (q + 1))
    (G : Fin (q + 1) → Bool → C((Fin p → unitInterval) × (Fin q → unitInterval), E))
    (G0 : ∀ j ε y, G j ε (0, y) = face j ε w y)
    (Gc : ∀ (j j' : Fin (q + 1)) (ε ε' : Bool) (a : Fin p → unitInterval)
      (y : Fin (q + 1) → unitInterval), y j = endPoint ε → y j' = endPoint ε' →
      G j ε (a, j.removeNth y) = G j' ε' (a, j'.removeNth y))
    (wp : ∀ y, P (w y) = f (0, y))
    (Gp : ∀ j ε a y, P (G j ε (a, y)) = f (a, faceInclusion j ε y)) :
    ∃ h : C((Fin p → unitInterval) × (Fin (q + 1) → unitInterval), E),
      (∀ z, P (h z) = f z) ∧ (∀ y, h (0, y) = w y) ∧
      ∀ j ε a y, h (a, faceInclusion j ε y) = G j ε (a, y) := by
  classical
  let g : (Fin p → unitInterval) × (Fin (q + 1) → unitInterval) → E := fun z =>
    if h : ∃ s : Fin (q + 1) × Bool, z.2 s.1 = endPoint s.2 then
      G h.choose.1 h.choose.2 (z.1, h.choose.1.removeNth z.2)
    else w z.2
  have gface : ∀ (z) (j : Fin (q + 1)) (ε : Bool), z.2 j = endPoint ε →
      g z = G j ε (z.1, j.removeNth z.2) := by
    intro z j ε h
    have hex : ∃ s : Fin (q + 1) × Bool, z.2 s.1 = endPoint s.2 := ⟨(j, ε), h⟩
    simp only [g, dite_eq_left hex]
    exact Gc _ _ _ _ _ _ hex.choose_spec h
  have g0 : ∀ z, z.1 = 0 → g z = w z.2 := by
    intro z hz
    by_cases hex : ∃ s : Fin (q + 1) × Bool, z.2 s.1 = endPoint s.2
    · obtain ⟨⟨j, ε⟩, h⟩ := hex
      rw [gface z j ε h, hz]
      refine (G0 j ε _).trans ?_
      exact congrArg w (faceInclusion_removeNth j ε z.2 h)
    · simp only [g, dite_eq_right hex]
  have gc : ContinuousOn g (boxSet p (q + 1)) := by
    let S : Option (Fin (q + 1) × Bool) → Set ((Fin p → unitInterval) × (Fin (q + 1) → unitInterval))
      | none => {z | z.1 = 0}
      | some s => {z | z.2 s.1 = endPoint s.2}
    have Sc : ∀ s, IsClosed (S s) := by
      rintro (_ | s)
      · exact isClosed_eq continuous_fst continuous_const
      · exact isClosed_eq ((continuous_apply s.1).comp continuous_snd) continuous_const
    have gS : ∀ s, ContinuousOn g (S s) := by
      rintro (_ | ⟨j, ε⟩)
      · exact (w.continuous.comp continuous_snd).continuousOn.congr fun z hz => g0 z hz
      · have c : Continuous fun z : (Fin p → unitInterval) × (Fin (q + 1) → unitInterval) =>
            G j ε (z.1, j.removeNth z.2) :=
          (G j ε).continuous.comp (continuous_fst.prodMk (continuous_pi fun k =>
            (continuous_apply (j.succAbove k)).comp continuous_snd))
        exact c.continuousOn.congr fun z hz => gface z j ε hz
    have sub : boxSet p (q + 1) ⊆ ⋃ s, S s := by
      rintro z (h | ⟨j, h | h⟩)
      · exact Set.mem_iUnion.mpr ⟨none, h⟩
      · exact Set.mem_iUnion.mpr ⟨some (j, false), h⟩
      · exact Set.mem_iUnion.mpr ⟨some (j, true), h⟩
    exact ((locallyFinite_of_finite S).continuousOn_iUnion Sc gS).mono sub
  have gp : ∀ z ∈ boxSet p (q + 1), P (g z) = f z := by
    intro z hz
    by_cases hex : ∃ s : Fin (q + 1) × Bool, z.2 s.1 = endPoint s.2
    · obtain ⟨⟨j, ε⟩, h⟩ := hex
      rw [gface z j ε h, Gp]
      exact congrArg f (Prod.ext rfl (faceInclusion_removeNth j ε z.2 h))
    · rcases hz with h | ⟨j, h | h⟩
      · rw [g0 z h, wp]
        exact congrArg f (Prod.ext h.symm rfl)
      · exact absurd ⟨(j, false), h⟩ hex
      · exact absurd ⟨(j, true), h⟩ hex
  obtain ⟨h, h1, h2⟩ := hP.lift_box p (q + 1) f g gc gp
  refine ⟨h, h1, fun y => ?_, fun j ε a y => ?_⟩
  · rw [h2 _ (show (0 : Fin p → unitInterval) = 0 ∨ _ from Or.inl rfl)]
    exact g0 _ rfl
  · have hf : faceInclusion j ε y j = endPoint ε := by
      rw [faceInclusion_apply, Fin.insertNth_apply_same]
    have mem : (a, faceInclusion j ε y) ∈ boxSet p (q + 1) := by
      refine Or.inr ⟨j, ?_⟩
      cases ε
      · exact Or.inl hf
      · exact Or.inr hf
    rw [h2 _ mem, gface _ j ε hf, removeNth_faceInclusion]

end Novikov.Serre
