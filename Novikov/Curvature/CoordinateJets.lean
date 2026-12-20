module

public import Novikov.Curvature.ConnectionContinuity
public import Novikov.Curvature.RegularityJets

@[expose] public section

open Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

def chartProjection (d : ℕ) (w : ℤ→ℝ) : Fin d→ℝ := fun i => w (i.val:ℤ)

def chartAxisDirection (d : ℕ) (i : ℤ) : Fin d→ℝ :=
  if h : 0 ≤ i ∧ i < (d:ℤ) then cutBasis (⟨i.toNat,by omega⟩ : Fin d) else 0

@[simp] theorem chartProjection_cutCoordinates {d : ℕ} (v : Fin d→ℝ) : chartProjection d (cutCoordinates v)=v := by
  funext i
  exact cutCoordinates_axis v i

theorem chartProjection_update_inside {d : ℕ} (w : ℤ→ℝ) (i : Fin d) (q : ℝ) :
    chartProjection d (Function.update w (i.val:ℤ) q) = Function.update (chartProjection d w) i q := by
  funext j
  by_cases h : j=i
  · subst j; simp [chartProjection]
  · have h' : (j.val:ℤ)≠(i.val:ℤ) := fun h'=>h (Fin.ext (by exact_mod_cast h'))
    simp [chartProjection,Function.update_of_ne h,Function.update_of_ne h']

theorem pd_chartProjection {d : ℕ} (f : (Fin d→ℝ)→ℝ) (hf : Differentiable ℝ f) (i : ℤ) (w : ℤ→ℝ) :
    Gr.pd i (fun w => f (chartProjection d w)) w = fderiv ℝ f (chartProjection d w) (chartAxisDirection d i) := by
  by_cases hi : 0 ≤ i ∧ i < (d:ℤ)
  · let j : Fin d := ⟨i.toNat,by omega⟩
    have hj : (j.val:ℤ)=i := by dsimp [j]; omega
    have he : (fun q => f (chartProjection d (Function.update w i q))) = fun q => f (Function.update (chartProjection d w) j q) := by
      funext q
      rw [← hj,chartProjection_update_inside]
    unfold Gr.pd chartAxisDirection
    rw [dite_eq_left hi,he]
    have hwi : w i=chartProjection d w j := by simp [chartProjection,hj]
    rw [hwi,CurvatureParameters.deriv_update_line]
    let v := chartProjection d w
    have hline : HasDerivAt (fun q : ℝ => v+q•cutBasis j) (cutBasis j) 0 := by
      have h := (hasDerivAt_const (0:ℝ) v).add ((hasDerivAt_id (0:ℝ)).smul_const (cutBasis j))
      simp only [id_eq,one_smul,zero_add] at h
      have he : ((fun _ : ℝ => v)+fun q=>q•cutBasis j) = fun q=>v+q•cutBasis j := by funext q; rfl
      rwa [he] at h
    exact ((hf v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).deriv
  · have he : (fun q => f (chartProjection d (Function.update w i q))) = fun _ => f (chartProjection d w) := by
      funext q
      congr 1
      funext j
      have hn : (j.val:ℤ)≠i := by intro h; apply hi; rw [← h]; exact ⟨by positivity,by exact_mod_cast j.isLt⟩
      simp [chartProjection,Function.update_of_ne hn]
    unfold Gr.pd chartAxisDirection
    rw [dite_eq_right hi,he,deriv_const,map_zero]

theorem formCoordinateDerivs_chartProjection {d : ℕ} (l : List ℤ) (f : (Fin d→ℝ)→ℝ)
    (hf : ContDiff ℝ ∞ f) (w : ℤ→ℝ) :
    formCoordinateDerivs l (fun w=>f (chartProjection d w)) w =
    iteratedFDeriv ℝ l.length f (chartProjection d w) (fun i=>chartAxisDirection d (l.get i)) := by
  induction l generalizing w with
  | nil => simp [formCoordinateDerivs,iteratedFDeriv_zero_apply]
  | cons i l ih =>
    let u : Fin l.length→(Fin d→ℝ) := fun j=>chartAxisDirection d (l.get j)
    let g (v : Fin d→ℝ) := iteratedFDeriv ℝ l.length f v u
    have hd := hf.differentiable_iteratedFDeriv (m:=l.length) (by exact_mod_cast ENat.natCast_lt_top l.length)
    have hg : Differentiable ℝ g := fun v => (hd v).continuousMultilinear_apply_const u
    have he : formCoordinateDerivs l (fun w=>f (chartProjection d w)) = fun w => g (chartProjection d w) := funext ih
    rw [formCoordinateDerivs,he,pd_chartProjection g hg]
    change _ = iteratedFDeriv ℝ (l.length+1) f (chartProjection d w) (fun i' => chartAxisDirection d ((i::l).get i'))
    rw [(hd (chartProjection d w)).iteratedFDeriv_succ_apply_left']
    rfl

end
end Novikov
