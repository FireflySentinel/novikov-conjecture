module

public import Novikov.PathExtractionDerivatives

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

theorem shearCuts_smooth (i j : ℤ) (c : ℝ) {f : (ℤ→ℝ)→ℝ} (hf : Gr.CD ∞ f) :
    Gr.CD ∞ (f ∘ shearCuts i j c) := by
  intro S v
  refine hf.contDiff_comp (γ:=fun w : S→ℝ=>shearCuts i j c (updateFinset v S w)) (insert i S) v ?_ ?_
  · intro w k hk
    have h : k ≠ i ∧ k∉S := by simpa using hk
    simp [shearCuts,updateFinset,h.1,h.2]
  · intro k hk
    by_cases h : k=i
    · subst k
      simp only [shearCuts,update_self]
      exact (Gr.contDiff_updateFinset_apply S v i).add (contDiff_const.mul (Gr.contDiff_updateFinset_apply S v j))
    · simp only [shearCuts,update_of_ne h]
      exact Gr.contDiff_updateFinset_apply S v k

theorem shearPullback_smooth (i j : ℤ) (c : ℝ) {f : LocalForm} (hf : Gr.GCD ∞ f) :
    Gr.GCD ∞ (shearPullback i j c f) := by
  have h : Gr.GCD ∞ (f ∘ shearCuts i j c) := fun I=>shearCuts_smooth i j c (hf I)
  exact h.add (Gr.GCD.smul (Gr.CD.const c) ((Gr.GCD.const (Gr.dv j)).mul (gcd_ins i h)))

theorem gpd_shearCuts_other (i j k : ℤ) (hi : k ≠ i) (hj : k ≠ j) (c : ℝ) (f : LocalForm) :
    Gr.gpd k (f ∘ shearCuts i j c) = (Gr.gpd k f) ∘ shearCuts i j c := by
  funext v; ext I
  simp only [Gr.gpd_apply,Function.comp_apply,Gr.pd,shearCuts,update_of_ne hi]
  congr 1
  funext x
  rw [update_of_ne hi.symm,update_of_ne hj.symm,update_comm hi]

theorem gpd_shearPullback_other (i j k : ℤ) (hi : k ≠ i) (hj : k ≠ j) (c : ℝ) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.gpd k (shearPullback i j c f) = shearPullback i j c (Gr.gpd k f) := by
  let g := f ∘ shearCuts i j c
  let h : LocalForm := fun v=>Gr.dv j*Gr.ins i (g v)
  have hg : Gr.GCD ∞ g := fun I=>shearCuts_smooth i j c (hf I)
  have hh : Gr.GCD ∞ h := (Gr.GCD.const (Gr.dv j)).mul (gcd_ins i hg)
  funext v
  change Gr.gpd k (g+fun w=>c • h w) v= _
  rw [gpd_add k (hg.of_le (by simp)) ((Gr.GCD.smul (Gr.CD.const c) hh).of_le (by simp))]
  have he : Gr.gpd k (fun w=>c • h w) v=c • Gr.gpd k h v := by
    ext I
    simp only [Gr.gpd_apply,Gr.smul_apply,smul_eq_mul]
    unfold Gr.pd
    rw [deriv_const_mul_field]
  rw [he]
  have hD : Gr.gpd k (fun _=>(Gr.dv j : Gr ℝ)) v=0 := by ext I; simp [Gr.gpd_apply,Gr.pd_const]
  have hD' : Gr.gpd k h v=Gr.dv j*Gr.ins i (Gr.gpd k g v) := by
    unfold h
    rw [Gr.gpd_mul (Gr.GCD.const _) ((gcd_ins i hg).of_le (by simp)),hD,zero_mul,zero_add,gpd_ins_eq]
  rw [hD']
  change Gr.gpd k (f ∘ shearCuts i j c) v+c • (Gr.dv j*Gr.ins i (Gr.gpd k (f ∘ shearCuts i j c) v))= _
  rw [gpd_shearCuts_other i j k hi hj]
  rfl

theorem shearSequence_smooth (l : List (ℤ×ℤ×ℝ)) {f : LocalForm} (hf : Gr.GCD ∞ f) : Gr.GCD ∞ (shearSequence l f) := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact shearPullback_smooth _ _ _ ih

theorem gpd_shearSequence_other (l : List (ℤ×ℤ×ℝ)) (k : ℤ)
    (hl : ∀ a∈l,k ≠ a.1 ∧ k ≠ a.2.1) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.gpd k (shearSequence l f) = shearSequence l (Gr.gpd k f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Gr.gpd k (shearPullback a.1 a.2.1 a.2.2 (shearSequence l f))=shearPullback a.1 a.2.1 a.2.2 (shearSequence l (Gr.gpd k f))
    rw [gpd_shearPullback_other _ _ _ (hl a (by simp)).1 (hl a (by simp)).2 _ _ (shearSequence_smooth l hf),ih (fun b hb=>hl b (by simp [hb]))]

theorem localDerivs_shearSequence_other (r : List ℤ) (l : List (ℤ×ℤ×ℝ))
    (hl : ∀ k∈r,∀ a∈l,k ≠ a.1 ∧ k ≠ a.2.1) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    localDerivs r (shearSequence l f) = shearSequence l (localDerivs r f) := by
  induction r with
  | nil => rfl
  | cons k r ih =>
    rw [localDerivs,ih (fun i hi=>hl i (by simp [hi])),gpd_shearSequence_other l k (hl k (by simp)) _ (localDerivs_smooth r f hf)]
    rfl

theorem cumulativeShears_axes (n : ℤ) (m : ℕ) : ∀ a∈cumulativeShears n m,n ≤ a.1 ∧ n ≤ a.2.1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cumulativeShears]
  | one => simp [cumulativeShears]
  | more m _ ih =>
    intro a ha
    simp only [cumulativeShears,List.mem_append,List.mem_singleton] at ha
    rcases ha with ha|rfl
    · exact ih a ha
    · exact ⟨by dsimp; omega,by dsimp; omega⟩

end Novikov.PathCalculus
