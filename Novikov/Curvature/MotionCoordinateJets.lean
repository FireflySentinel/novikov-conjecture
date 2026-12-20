module

public import Novikov.Curvature.CoordinateJets
public import Novikov.Curvature.FieldDirectionalJets
public import Novikov.Curvature.MotionBeta

@[expose] public section

open Finset Set Filter Novikov.PathCalculus
open scoped ContDiff BigOperators

namespace Novikov

noncomputable section

theorem directionalJets_append {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l m : List E) (f : E→F) : directionalJets (l++m) f = directionalJets m (directionalJets l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => exact ih _

theorem formCoordinateDerivs_chartProjectionJets {d : ℕ} (l : List ℤ) (f : (Fin d→ℝ)→ℝ)
    (hf : ContDiff ℝ ∞ f) (w : ℤ→ℝ) :
    formCoordinateDerivs l (fun w=>f (chartProjection d w)) w =
    directionalJets (l.reverse.map (chartAxisDirection d)) f (chartProjection d w) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    let g := directionalJets (l.reverse.map (chartAxisDirection d)) f
    have hg : Differentiable ℝ g := (directionalJets_smooth _ _ hf).differentiable (by simp)
    rw [formCoordinateDerivs,show formCoordinateDerivs l (fun w=>f (chartProjection d w)) = fun w=>g (chartProjection d w) from funext ih,pd_chartProjection g hg]
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,directionalJets_append]
    rfl

def motionProjection (n : ℕ) (w : ℤ→ℝ) : Fin (n+1)→ℝ := chartProjection (n+1) (moveCuts (chartAxes n) (n:ℤ) w)

def motionAxisDirection (n : ℕ) (i : ℤ) : Fin (n+1)→ℝ := if i=(n:ℤ) then cutMotion else chartAxisDirection (n+1) i

theorem motionProjection_apply (n : ℕ) (w : ℤ→ℝ) (j : Fin (n+1)) :
    motionProjection n w j = (if j.val=n then 0 else w (j.val:ℤ))-w (n:ℤ) := by
  unfold motionProjection chartProjection moveCuts
  by_cases h : j.val=n
  · simp [h]
  · have h' : (j.val:ℤ)≠(n:ℤ) := by exact_mod_cast h
    have hj : (j.val:ℤ)∈chartAxes n := Finset.mem_Ico.mpr ⟨by positivity,by omega⟩
    simp [h,h',hj]

theorem motionProjection_update (n : ℕ) (w : ℤ→ℝ) (i : ℤ) (q : ℝ) :
    motionProjection n (Function.update w i q) = motionProjection n w+(q-w i)•motionAxisDirection n i := by
  funext j
  simp only [Pi.add_apply,Pi.smul_apply]
  rw [motionProjection_apply,motionProjection_apply]
  by_cases hi : i=(n:ℤ)
  · subst i
    by_cases hj : j.val=n
    · simp [hj,motionAxisDirection,cutMotion]; ring
    · simp [hj,motionAxisDirection,cutMotion]
  · have hni : (n:ℤ)≠i := Ne.symm hi
    rw [show motionAxisDirection n i=chartAxisDirection (n+1) i from by simp [motionAxisDirection,hi]]
    by_cases h : 0 ≤ i ∧ i < ((n+1:ℕ):ℤ)
    · let k : Fin (n+1) := ⟨i.toNat,by omega⟩
      have hk : (k.val:ℤ)=i := by dsimp [k]; omega
      have hkn : k.val≠n := by intro e; exact hi (by rw [← hk,e])
      rw [chartAxisDirection,dite_eq_left h]
      change _ = (if j.val=n then 0 else w (j.val:ℤ))-w (n:ℤ)+(q-w i)*cutBasis k j
      by_cases hj : j=k
      · subst j; simp [hk,hkn,Function.update_of_ne hni,cutBasis]
      · have hj' : (j.val:ℤ)≠i := by rw [← hk]; intro he; exact hj (Fin.ext (by exact_mod_cast he))
        simp [Function.update_of_ne hj',Function.update_of_ne hni,cutBasis,Pi.single_eq_of_ne hj]
    · rw [chartAxisDirection,dite_eq_right h]
      have hj : (j.val:ℤ)≠i := by intro he; exact h ⟨by rw [←he]; positivity,by rw [←he]; exact_mod_cast j.isLt⟩
      simp [Function.update_of_ne hni,Function.update_of_ne hj]

theorem pd_motionProjection (n : ℕ) (f : (Fin (n+1)→ℝ)→ℝ) (hf : Differentiable ℝ f) (i : ℤ) (w : ℤ→ℝ) :
    Gr.pd i (fun w=>f (motionProjection n w)) w = fderiv ℝ f (motionProjection n w) (motionAxisDirection n i) := by
  let v := motionProjection n w
  let a := motionAxisDirection n i
  have hline : HasDerivAt (fun q=>motionProjection n (Function.update w i q)) a (w i) := by
    have h := (hasDerivAt_const (w i) v).add (((hasDerivAt_id (w i)).sub_const (w i)).smul_const a)
    simp only [id_eq,one_smul,zero_add] at h
    have he : ((fun _ : ℝ=>v)+fun q=>(q-w i)•a) = fun q=>motionProjection n (Function.update w i q) :=
      funext fun q=>(motionProjection_update n w i q).symm
    rwa [he] at h
  exact ((hf v).hasFDerivAt.comp_hasDerivAt_of_eq (w i) hline (by simp [v])).deriv

theorem formCoordinateDerivs_motionProjectionJets (n : ℕ) (l : List ℤ) (f : (Fin (n+1)→ℝ)→ℝ) (hf : ContDiff ℝ ∞ f) (w : ℤ→ℝ) :
    formCoordinateDerivs l (fun w=>f (motionProjection n w)) w = directionalJets (l.reverse.map (motionAxisDirection n)) f (motionProjection n w) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    let g := directionalJets (l.reverse.map (motionAxisDirection n)) f
    have hg : Differentiable ℝ g := (directionalJets_smooth _ _ hf).differentiable (by simp)
    rw [formCoordinateDerivs,show formCoordinateDerivs l (fun w=>f (motionProjection n w)) = fun w=>g (motionProjection n w) from funext ih,pd_motionProjection n g hg]
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,directionalJets_append]
    rfl

end
end Novikov
