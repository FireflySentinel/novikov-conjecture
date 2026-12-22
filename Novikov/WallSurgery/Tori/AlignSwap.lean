module

public import Novikov.WallSurgery.Tori.AlignParts

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter

namespace Novikov.WallSurgery.Tori

def stabProj {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (P : C(X, V →L[ℝ] V)) (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] : C(X, (V × W) →L[ℝ] (V × W)) :=
  ⟨fun x => (P x).prodMap (ContinuousLinearMap.id ℝ W), continuous_clm_apply.2 fun _ =>
    (P.continuous.clm_apply continuous_const).prodMk continuous_const⟩

theorem stabProj_apply {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (P : C(X, V →L[ℝ] V)) (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (x : X) (p : V × W) :
    stabProj P W x p = (P x p.1, p.2) := rfl

section Swap

variable {E U' V' U V CA CB Xt S X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U'] [NormedSpace ℝ U']
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup CA] [NormedSpace ℝ CA]
  [NormedAddCommGroup CB] [NormedSpace ℝ CB] [NormedAddCommGroup Xt] [NormedSpace ℝ Xt]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [TopologicalSpace X]

theorem exists_swapIso (A : X → Frame E V' U' CA) (B : X → Frame E V U CB)
    (θ : S ≃L[ℝ] CA × U) (ι : Xt ≃L[ℝ] CB)
    (P₁ : C(X, (V' × U' × Xt) →L[ℝ] V' × U' × Xt)) (P₂ : C(X, (V × S) →L[ℝ] V × S))
    (hP₁ : ∀ q z, P₁ q z = ((A q).proj z.1, z.2)) (hP₂ : ∀ q z, P₂ q z = ((B q).proj z.1, z.2))
    (hc : ∀ q₀, ContinuousAt (fun q => (A q).swHom (B q) θ ι) q₀ ∧
      ContinuousAt (fun q => (A q).swInv (B q) θ ι) q₀) :
    ∃ ψ : PIso P₁ P₂, (∀ q, ψ.hom q = (A q).swHom (B q) θ ι) ∧
      ∀ q, ψ.inv q = (A q).swInv (B q) θ ι := by
  refine ⟨{ hom := ⟨fun q => (A q).swHom (B q) θ ι, continuous_iff_continuousAt.2 fun q => (hc q).1⟩
            inv := ⟨fun q => (A q).swInv (B q) θ ι, continuous_iff_continuousAt.2 fun q => (hc q).2⟩
            inv_hom := fun q ⟨v, u, t⟩ => ?_
            hom_inv := fun q ⟨w, e⟩ => ?_
            hom_proj := fun q ⟨v, u, t⟩ => ?_
            inv_proj := fun q ⟨w, e⟩ => ?_ }, fun _ => rfl, fun _ => rfl⟩
  · exact (Frame.swInv_swHom _ _ _ _ v u t).trans (hP₁ q (v, u, t)).symm
  · exact (Frame.swHom_swInv _ _ _ _ w e).trans (hP₂ q (w, e)).symm
  · exact (congrArg ((A q).swHom (B q) θ ι) (hP₁ q (v, u, t))).trans
      (Frame.swHom_proj _ _ _ _ v (u, t))
  · exact (congrArg ((A q).swInv (B q) θ ι) (hP₂ q (w, e))).trans (Frame.swInv_proj _ _ _ _ w e)

theorem continuousAt_swap_of_chart (A : X → Frame E V' U' CA) (B : X → Frame E V U CB)
    (θ : S ≃L[ℝ] CA × U) (ι : Xt ≃L[ℝ] CB) [FiniteDimensional ℝ E] [FiniteDimensional ℝ U']
    [FiniteDimensional ℝ V'] [FiniteDimensional ℝ V] [FiniteDimensional ℝ S]
    [FiniteDimensional ℝ Xt] (q₀ : X) (L : X → (E ≃L[ℝ] E))
    (h₁ : ContinuousAt (fun q => ((A q).precomp (L q)).toFun) q₀)
    (h₂ : ContinuousAt (fun q => ((A q).precomp (L q)).inv) q₀)
    (h₃ : ContinuousAt (fun q => ((B q).precomp (L q)).toFun) q₀)
    (h₄ : ContinuousAt (fun q => ((B q).precomp (L q)).inv) q₀) :
    ContinuousAt (fun q => (A q).swHom (B q) θ ι) q₀ ∧
      ContinuousAt (fun q => (A q).swInv (B q) θ ι) q₀ := by
  have hpre : ∀ q, ((A q).precomp (L q)).swHom ((B q).precomp (L q)) θ ι =
      (A q).swHom (B q) θ ι := fun q =>
    Frame.swHom_congr _ _ _ _ _ _ (L q : E →L[ℝ] E) rfl (fun _ _ _ => rfl) fun _ _ _ => rfl
  have hprei : ∀ q, ((A q).precomp (L q)).swInv ((B q).precomp (L q)) θ ι =
      (A q).swInv (B q) θ ι := by
    intro q
    refine ContinuousLinearMap.ext fun ⟨w, e⟩ => ?_
    have h : ((A q).precomp (L q)).inv ((θ e).1) =
        ((L q).symm ((A q).inv ((θ e).1)).1, ((A q).inv ((θ e).1)).2) := rfl
    rw [Frame.swInv_apply, Frame.swInv_apply, h]
    change (_, _, ι.symm ((B q).toFun ((L q) (-(L q).symm ((A q).inv ((θ e).1)).1), w,
      (θ e).2))) = _
    rw [map_neg, (L q).apply_symm_apply]
  exact ⟨(Frame.continuousAt_swHom θ ι h₁ h₄).congr (Eventually.of_forall hpre),
    (Frame.continuousAt_swInv θ ι h₂ h₃).congr (Eventually.of_forall hprei)⟩

end Swap

end Novikov.WallSurgery.Tori
