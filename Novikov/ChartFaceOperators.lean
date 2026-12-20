module

public import Novikov.ChartDuplicate

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr

theorem push_omitAxis_unique (π : Gr.Reidx) (i j : ℤ)
    (hπ : ∀ a, π a = j ↔ a=i) (f : Gr ℝ) :
    Gr.push π (Gr.omitAxis i f) = Gr.omitAxis j (Gr.push π f) := by
  ext K
  rw [Gr.push_apply,Gr.omitAxis_apply]
  by_cases hj : j ∈ K
  · rw [ite_eq_left hj]
    apply Finset.sum_eq_zero
    intro I hI
    have he := (Gr.Reidx.mem_lifts.mp hI).2
    obtain ⟨a,ha,haj⟩ := Finset.mem_image.mp (he ▸ hj)
    rw [Gr.omitAxis_apply,ite_eq_left (((hπ a).mp haj) ▸ ha)]
  · rw [ite_eq_right hj,Gr.push_apply]
    apply Finset.sum_congr rfl
    intro I hI
    have hnot : i ∉ I := by
      intro hi
      apply hj
      rw [← (Gr.Reidx.mem_lifts.mp hI).2,← (hπ i).mpr rfl]
      exact Finset.mem_image_of_mem _ hi
    rw [Gr.omitAxis_apply,ite_eq_right hnot]

theorem push_ins_monomial (π : Gr.Reidx) (i j : ℤ)
    (hπ : ∀ a, π a = j ↔ a=i) (I : Finset ℤ) :
    Gr.push π (Gr.ins i (monomialForm I)) = Gr.ins j (Gr.push π (monomialForm I)) := by
  induction I using Finset.induction_on_min with
  | empty => simp [monomialForm_empty,Gr.one_eq_scalar,Gr.ins_scalar]
  | insert a I hmin ih =>
    rw [monomialForm_insert_min a I hmin]
    simp only [Gr.ins_mul,map_add,map_mul,ih,← Gr.bar_push,Gr.push_dv]
    have h : Gr.push π (Gr.ins i (Gr.dv a : Gr ℝ)) = Gr.ins j (Gr.dv (π a) : Gr ℝ) := by
      by_cases hia : i=a
      · subst a; simp [Gr.ins_dv,(hπ i).mpr rfl]
      · have hj : j ≠ π a := fun he => hia ((hπ a).mp he.symm).symm
        simp [Gr.ins_dv,hia,hj]
    rw [h]

theorem push_ins_supported (π : Gr.Reidx) (i j : ℤ)
    (hπ : ∀ a, π a = j ↔ a=i) (S : Finset ℤ) (f : Gr ℝ) (hf : supportedOn S f) :
    Gr.push π (Gr.ins i f) = Gr.ins j (Gr.push π f) := by
  rw [supportedOn_expansion S f hf]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro I hI
  simp only [map_mul,Gr.ins_mul,Gr.ins_scalar,zero_mul,zero_add,Gr.bar_scalar,Gr.push_scalar,push_ins_monomial π i j hπ]

theorem duplicateReidx_newAxis {n : ℕ} (j : Fin n) (i : ℤ) :
    duplicateReidx j i = (n:ℤ) ↔ i=(n+1:ℕ) := by
  unfold duplicateReidx
  rw [Gr.Reidx.degen_apply]
  split_ifs <;> omega

theorem duplicateReidx_axisMem {n : ℕ} (j : Fin n) (i : ℤ) :
    duplicateReidx j i ∈ chartAxes n ↔ i ∈ chartAxes (n+1) := by
  simp only [chartAxes,Finset.mem_Ico]
  unfold duplicateReidx
  rw [Gr.Reidx.degen_apply]
  split_ifs <;> omega

theorem duplicate_moveCuts {n : ℕ} (j : Fin n) (v : ℤ→ℝ) :
    moveCuts (chartAxes (n+1)) (n+1:ℕ) (v ∘ duplicateReidx j) =
      (moveCuts (chartAxes n) (n:ℤ) v) ∘ duplicateReidx j := by
  funext i
  have h := (duplicateReidx_newAxis j (n+1:ℕ)).mpr rfl
  simp only [moveCuts,Function.comp_apply,h,duplicateReidx_newAxis,duplicateReidx_axisMem]

theorem duplicate_motionFormHom {n : ℕ} (j : Fin n) (S : Finset ℤ) (f : Gr ℝ) (hf : supportedOn S f) :
    Gr.push (duplicateReidx j) (motionFormHom (chartAxes (n+1)) (n+1:ℕ) f) =
      motionFormHom (chartAxes n) (n:ℤ) (Gr.push (duplicateReidx j) f) := by
  apply ringHom_ext_supported S ((Gr.push (duplicateReidx j)).comp (motionFormHom (chartAxes (n+1)) (n+1:ℕ)))
    ((motionFormHom (chartAxes n) (n:ℤ)).comp (Gr.push (duplicateReidx j))) _ _ f hf
  · intro a
    simp [motionFormHom_scalar]
  · intro i hi
    have h : duplicateReidx j ((n:ℤ)+1) = (n:ℤ) := by simpa using (duplicateReidx_newAxis j (n+1:ℕ)).mpr rfl
    simp only [RingHom.comp_apply,motionFormHom_dv,Gr.push_dv]
    by_cases he : i=(n+1:ℕ)
    · subst i; simp [h]
    · have he' : duplicateReidx j i ≠ (n:ℤ) := fun h => he ((duplicateReidx_newAxis j i).mp h)
      rw [ite_eq_right he,ite_eq_right he']
      by_cases hS : i ∈ chartAxes (n+1)
      · rw [ite_eq_left hS,ite_eq_left ((duplicateReidx_axisMem j i).mpr hS)]
        simp [h]
      · rw [ite_eq_right hS,ite_eq_right (fun h => hS ((duplicateReidx_axisMem j i).mp h)),Gr.push_dv]

theorem duplicate_motionPullback {n : ℕ} (j : Fin n) (S : Finset ℤ) (f : LocalForm)
    (hf : ∀ v, supportedOn S (f v)) (v : ℤ→ℝ) :
    Gr.push (duplicateReidx j) (motionPullback (chartAxes (n+1)) (n+1:ℕ) f (v ∘ duplicateReidx j)) =
      motionPullback (chartAxes n) (n:ℤ) (Gr.pull (duplicateReidx j) f) v := by
  rw [motionPullback_eval,motionPullback_eval,duplicate_moveCuts]
  rw [duplicate_motionFormHom j S _ (hf _)]
  rfl

end Novikov.PathCalculus
