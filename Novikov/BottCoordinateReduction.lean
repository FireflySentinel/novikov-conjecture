module

public import Novikov.BottExactClass

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix

namespace Novikov.Cut

open BottPeriodicity

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R] [ContinuousStar R] [NormedStarGroup R]

theorem continuous_collapseCoord {n : ℕ} (j : Fin n) : Continuous (collapseCoord j) := by
  apply continuous_pi
  intro k
  by_cases h : k=j
  · simp [collapseCoord,h,continuous_const]
  · simp [collapseCoord,h,continuous_apply]

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [NormedStarGroup R] in
theorem collapseStar_continuous {n : ℕ} (j : Fin n) : Continuous ⇑(collapseStar (R:=R) j) :=
  ContinuousMap.continuous_precomp _

omit [StarModule ℂ R] [NormedStarGroup R] in
theorem collapseStar_smul {n : ℕ} (j : Fin n) (c : ℂ) (f : C(Sigma n,R)) :
    collapseStar j (c•f)=c•collapseStar j f := by ext; rfl

theorem continuous_splitLast (n : ℕ) : Continuous (splitLast n) :=
  (continuous_apply (Fin.last n)).prodMk (continuous_pi fun k=>continuous_apply k.castSucc)

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [ContinuousStar R] in
@[simp] theorem joinStar_apply {n : ℕ} (f : C(Sphere,C(Sigma n,R))) (x : Sigma (n+1)) :
    joinStar n f x = f (x (Fin.last n)) (fun k=>x k.castSucc) := rfl

omit [NormedAlgebra ℂ R] [StarModule ℂ R] in
theorem collapseStar_join_previous {n : ℕ} (j : Fin n) :
    (collapseStar (R:=R) j.castSucc).comp (joinStar n) =
      (joinStar n).comp (functionStarMap Sphere (collapseStar (R:=R) j) (collapseStar_continuous j)) := by
  ext f x
  change f ((collapseCoord j.castSucc x) (Fin.last n))
      (fun k=>collapseCoord j.castSucc x k.castSucc) =
    f (x (Fin.last n)) (collapseCoord j (fun k=>x k.castSucc))
  have hlast : collapseCoord j.castSucc x (Fin.last n)=x (Fin.last n) := by
    unfold collapseCoord
    rw [ite_eq_right (by intro h; have he := congrArg Fin.val h; simp at he; omega)]
  rw [hlast]
  congr 1
  funext k
  unfold collapseCoord
  simp

theorem collapseStar_beta_previous {n : ℕ} (j : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (x : Witt C(Sigma n,R)) :
    Witt.map (collapseStar (R:=R) j.castSucc) (betaStep n hδ x) =
      betaStep n hδ (Witt.map (collapseStar j) x) := by
  have hnat := DFunLike.congr_fun (betaExterior_natural (collapseStar (R:=R) j)
    (collapseStar_continuous j) (collapseStar_smul j) hδ) x
  change Witt.map (functionStarMap Sphere (collapseStar j) (collapseStar_continuous j))
    (betaExterior _ hδ x) = betaExterior _ hδ (Witt.map (collapseStar j) x) at hnat
  unfold betaStep
  simp only [AddMonoidHom.comp_apply]
  rw [← AddMonoidHom.comp_apply,← Witt.map_comp,collapseStar_join_previous,
    Witt.map_comp,AddMonoidHom.comp_apply,hnat]

omit [NormedAlgebra ℂ R] [StarModule ℂ R] in
theorem collapseStar_join_last (n : ℕ) :
    (collapseStar (R:=R) (Fin.last n)).comp (joinStar n) =
      ((joinStar n).comp (constantStar Sphere C(Sigma n,R))).comp
        (evaluationStar Sphere C(Sigma n,R) OnePoint.infty) := by
  ext f x
  change f ((collapseCoord (Fin.last n) x) (Fin.last n))
    (fun k=>collapseCoord (Fin.last n) x k.castSucc) =
      f OnePoint.infty (fun k=>x k.castSucc)
  simp only [collapseCoord]
  congr 1
  funext k
  simp

theorem collapseStar_beta_last (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (x : Witt C(Sigma n,R)) :
    Witt.map (collapseStar (R:=R) (Fin.last n)) (betaStep n hδ x)=0 := by
  have h0 := DFunLike.congr_fun (betaExterior_at_infinity C(Sigma n,R) hδ) x
  unfold betaStep
  simp only [AddMonoidHom.comp_apply]
  rw [← AddMonoidHom.comp_apply,← Witt.map_comp,collapseStar_join_last,Witt.map_comp,AddMonoidHom.comp_apply]
  change Witt.map _ (Witt.map (evaluationStar Sphere C(Sigma n,R) OnePoint.infty)
    (betaExterior _ hδ x)) = 0
  change Witt.map (evaluationStar Sphere C(Sigma n,R) OnePoint.infty) (betaExterior _ hδ x)=0 at h0
  rw [h0,map_zero]

theorem reducePartial_beta (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (x : Witt C(Sigma n,R)) :
    ∀ k ≤ n, reducePartial (n+1) k (betaStep n hδ x)=
      betaStep n hδ (reducePartial n k x) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hkn : k < n := by omega
    have hkn' : k < n+1 := by omega
    rw [reducePartial,dite_eq_left hkn',reducePartial,dite_eq_left hkn]
    simp only [AddMonoidHom.comp_apply]
    rw [ih (by omega)]
    unfold reduceCoord
    simp only [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,map_sub]
    rw [← collapseStar_beta_previous (⟨k,hkn⟩:Fin n) hδ]
    rfl

theorem fullyReduced_beta (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (x : Witt C(Sigma n,R)) :
    fullyReduced (n+1) (betaStep n hδ x) = betaStep n hδ (fullyReduced n x) := by
  unfold fullyReduced
  rw [reducePartial,dite_eq_left (Nat.lt_succ_self n)]
  simp only [AddMonoidHom.comp_apply]
  rw [reducePartial_beta n hδ x n le_rfl]
  unfold reduceCoord
  simp only [AddMonoidHom.sub_apply,AddMonoidHom.id_apply]
  rw [show (⟨n,Nat.lt_succ_self n⟩:Fin (n+1))=Fin.last n from rfl,collapseStar_beta_last,sub_zero]

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [NormedStarGroup R] in
theorem fullyReduced_constant {n : ℕ} (hn : 0 < n) (x : Witt R) :
    fullyReduced n (Witt.map (constantStar (Sigma n) R) x)=0 := by
  have hcoll (j : Fin n) : (collapseStar (R:=R) j).comp (constantStar (Sigma n) R)=constantStar (Sigma n) R := by
    ext a p; rfl
  have hred1 : reducePartial n 1 (Witt.map (constantStar (Sigma n) R) x)=0 := by
    rw [reducePartial,dite_eq_left hn,reducePartial]
    unfold reduceCoord
    change Witt.map (constantStar (Sigma n) R) x -
      Witt.map (collapseStar (R:=R) (⟨0,hn⟩:Fin n)) (Witt.map (constantStar (Sigma n) R) x)=0
    rw [← AddMonoidHom.comp_apply,← Witt.map_comp,hcoll,sub_self]
  have h (k : ℕ) : reducePartial n (k+1) (Witt.map (constantStar (Sigma n) R) x)=0 := by
    induction k with
    | zero => exact hred1
    | succ k ih =>
      rw [reducePartial]
      split
      · simp only [AddMonoidHom.comp_apply,ih,map_zero]
      · exact ih
  cases n with
  | zero => omega
  | succ n => exact h n

end Novikov.Cut
