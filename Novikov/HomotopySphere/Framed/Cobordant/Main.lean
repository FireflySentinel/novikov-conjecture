module

public import Novikov.HomotopySphere.Framed.Cobordant.MainBase
public import Novikov.HomotopySphere.Framed.Cobordant.MainTangent
public import Novikov.HomotopySphere.Framed.Cobordant.MainTransport
public import Novikov.HomotopySphere.Framed.Cobordant.MainSignConstant
public import Novikov.HomotopySphere.Framed.Cobordant.MainTwist
public import Novikov.HomotopySphere.Framed.Cobordant.MainCharts
public import Novikov.HomotopySphere.Framed.Cobordant.MainLocalDiffeo
public import Novikov.HomotopySphere.Framed.Cobordant.MainLowerSign
public import Novikov.HomotopySphere.Framed.Cobordant.MainPositiveCharts
public import Novikov.HomotopySphere.Framed.Cobordant.MainFitLower
public import Novikov.HomotopySphere.Framed.Cobordant.MainFitUpper
public import Novikov.HomotopySphere.Framed.Cobordant.MainParam
public import Novikov.HomotopySphere.Framed.Cobordant.MainTubePositive
public import Novikov.HomotopySphere.Framed.Cobordant.MainCorrection
public import Novikov.HomotopySphere.Framed.Cobordant.MainNormalLinear
public import Novikov.HomotopySphere.Framed.Cobordant.MainCollarEstimate
public import Novikov.HomotopySphere.Framed.Cobordant.MainGlobalEstimate
public import Novikov.HomotopySphere.Framed.Cobordant.MainNear
public import Novikov.HomotopySphere.Framed.Cobordant.MainEnds
public import Novikov.HomotopySphere.Framed.Cobordant.MainFamily
public import Novikov.HomotopySphere.Framed.Cobordant.MainBoundarySign
public import Novikov.HomotopySphere.Framed.Cobordant.MainBoundaryCycle

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace
open CategoryTheory AlgebraicTopology
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.HomotopySphere

universe u


open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding)

set_option maxHeartbeats 40000000 in
theorem exists_framedEmbedding_of_hCobordism {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n}
    (c : HCobordism M₀ M₁) (F : FramedEmbedding M₀ (n + 2)) :
    ∃ G : FramedEmbedding M₁ (n + 2),
      (Quotient.mk _ (pontryaginThomLoop G) : StableStem n) =
        Quotient.mk _ (pontryaginThomLoop F) := by
  have h1inf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  set i₀ : M₀.space → c.total := ⇑c.inl with hi₀
  set i₁ : M₁.space → c.total := ⇑c.inr with hi₁
  set j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := fun x => F.cubeTube (x, 0) with hj₀def
  have hj₀ : ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ j₀ :=
    F.contMDiff_cubeTube.comp (contMDiff_id.prodMk contMDiff_const)
  have hj₀inj : Function.Injective j₀ := fun x y h =>
    congrArg Prod.fst (F.isOpenEmbedding_cubeTube.injective h)
  have hj₀d : ∀ x (v : TangentSpace (closedModel n) x),
      mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j₀ x v = 0 → v = 0 :=
    CobordantStep.hj₀d c F h1inf
  obtain ⟨E⟩ := Framed.exists_collaredEmbedding (n := n) (N := n + (n + 2)) (by omega)
    (M₀ := M₀.space) (M₁ := M₁.space) (W := c.total) (i₀ := i₀) (i₁ := i₁)
    c.inl_isSmoothEmbedding c.inr_isSmoothEmbedding
    (by rw [c.boundary_total]; exact subset_union_left)
    (by rw [c.boundary_total]; exact subset_union_right) c.disjoint_range hj₀ hj₀inj hj₀d
    (fun x => cubeCoords_mem_cubeInterior _ _)
  set T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) :=
    ambientEquiv (n + (n + 2)) with hT
  have hinner : ∀ a b : (Fin (n + (n + 2)) → ℝ) × ℝ, ⟪T a, T b⟫ =
      ⟪(EuclideanSpace.equiv (Fin (n + (n + 2))) ℝ).symm a.1,
        (EuclideanSpace.equiv (Fin (n + (n + 2))) ℝ).symm b.1⟫ + a.2 * b.2 :=
    inner_ambientEquiv _
  set yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ) with hyV
  set tV : (AmbientSpace (n + (n + 2))) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin (n + (n + 2)) → ℝ) ℝ).comp
      (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ) with htV
  have hTyt : ∀ u : (AmbientSpace (n + (n + 2))), T (yV u, tV u) = u := fun u => T.apply_symm_apply u
  have hyT : ∀ a, yV (T a) = a.1 := fun a => by
    change (T.symm (T a)).1 = a.1
    rw [T.symm_apply_apply]
  have htT : ∀ a, tV (T a) = a.2 := fun a => by
    change (T.symm (T a)).2 = a.2
    rw [T.symm_apply_apply]
  set f : c.total → (AmbientSpace (n + (n + 2))) := fun w => T (E.embed w) with hf
  have hfs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) ∞ f :=
    T.contDiff.contMDiff.comp E.contMDiff_embed
  have hfinj : Function.Injective f := T.injective.comp E.injective_embed
  have hfc : Continuous f := hfs.continuous
  set D : c.total → (Fin (n + 1) → ℝ) →L[ℝ] (AmbientSpace (n + (n + 2))) := fun w =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w with hD
  have hfimm : ∀ w (v : TangentSpace (manifoldModel (n + 1)) w),
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w v = 0 → v = 0 := by
    intro w v hv
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, (Fin (n + (n + 2)) → ℝ) × ℝ)) w
      T.differentiableAt.mdifferentiableAt ((E.contMDiff_embed w).mdifferentiableAt h1inf)
    change mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) (T ∘ E.embed) w v = 0 at hv
    rw [h1, mfderiv_eq_fderiv, T.fderiv] at hv
    exact E.immersion w v (T.injective (hv.trans (map_zero T).symm))
  have hDinj : ∀ w, Function.Injective (D w) := fun w =>
    (injective_iff_map_eq_zero _).2 fun v hv => hfimm w v hv
  set Pt : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (AmbientSpace (n + (n + 2))) := fun w =>
    (LinearMap.range (D w).toLinearMap).starProjection with hPt
  have hPtc : Continuous Pt :=
    continuous_normalProjection_range hfs hfimm D fun _ _ => rfl
  set P : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (AmbientSpace (n + (n + 2))) := fun w => (LinearMap.range (D w).toLinearMap)ᗮ.starProjection
    with hP
  have hPPt : ∀ w, P w = ContinuousLinearMap.id ℝ (AmbientSpace (n + (n + 2))) - Pt w := fun w =>
    Submodule.starProjection_orthogonal _
  have hPc : Continuous P := by
    rw [show P = fun w => ContinuousLinearMap.id ℝ (AmbientSpace (n + (n + 2))) - Pt w from funext hPPt]
    exact continuous_const.sub hPtc
  have hPidem : ∀ w, P w * P w = P w := fun w =>
    (LinearMap.range (D w).toLinearMap)ᗮ.isIdempotentElem_starProjection
  have hPrange : ∀ w, range (P w) = ((LinearMap.range (D w).toLinearMap)ᗮ : Set (AmbientSpace (n + (n + 2)))) := by
    intro w
    have h := (LinearMap.range (D w).toLinearMap)ᗮ.range_starProjection
    exact congrArg SetLike.coe h
  have hVfin : finrank ℝ (AmbientSpace (n + (n + 2))) = n + (n + 2) + 1 := by
    rw [← T.toLinearEquiv.finrank_eq, finrank_prod, finrank_fin_fun, finrank_self]
  have hNfin : ∀ w, finrank ℝ (LinearMap.range (D w).toLinearMap)ᗮ = n + 2 := by
    intro w
    have h := (LinearMap.range (D w).toLinearMap).finrank_add_finrank_orthogonal
    have h1 : finrank ℝ (LinearMap.range (D w).toLinearMap) = n + 1 := by
      rw [LinearMap.finrank_range_of_inj (hDinj w), finrank_fin_fun]
    rw [h1, hVfin] at h
    omega
  have htan : ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
      [IsManifold (closedModel n) ∞ X] (cl : X × EuclideanHalfSpace 1 → c.total),
      IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) cl →
      ∀ (j : X → Fin (n + (n + 2)) → ℝ),
      ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ j →
      (∀ x (v : TangentSpace (closedModel n) x),
        mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j x v = 0 → v = 0) →
      (∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ → (E.embed (cl (x, s))).1 = j x) →
      ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ → ∀ u : (AmbientSpace (n + (n + 2))),
        u ∈ LinearMap.range (D (cl (x, s))).toLinearMap ↔
          yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j x) :=
    CobordantStep.htan c F h1inf E hTyt hyT hfs hDinj
  have hcoll₀ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₀ (x, s)) = (j₀ x, s.1 0) := fun x s hs => E.embed_collar₀ x s hs.le
  have hcoll₁ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₁ (x, s)) = (E.j₁ x, 1 - s.1 0) := fun x s hs => E.embed_collar₁ x s hs.le
  have htan₀ := htan E.collar₀ E.isSmooth₀ j₀ hj₀ hj₀d fun x s hs => by rw [hcoll₀ x s hs]
  have htan₁ := htan E.collar₁ E.isSmooth₁ E.j₁ E.contMDiff_j₁ E.immersion_j₁ fun x s hs => by
    rw [hcoll₁ x s hs]
  have h00 : (halfLine 0 le_rfl).1 0 = 0 := rfl
  have hz₀ : (halfLine 0 le_rfl).1 0 < E.δ := E.δ_pos
  have hf₀ : ∀ x, f (i₀ x) = T (j₀ x, 0) := fun x => by
    rw [← E.collar₀_zero x]
    change T (E.embed _) = _
    rw [hcoll₀ x _ hz₀]
    rfl
  have hf₁ : ∀ x, f (i₁ x) = T (E.j₁ x, 1) := fun x => by
    rw [← E.collar₁_zero x]
    change T (E.embed _) = _
    rw [hcoll₁ x _ hz₀]
    change T (E.j₁ x, 1 - 0) = _
    rw [sub_zero]
  have hnormal : ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
      (w : c.total) (j : X → Fin (n + (n + 2)) → ℝ) (x : X),
      (∀ u : (AmbientSpace (n + (n + 2))), u ∈ LinearMap.range (D w).toLinearMap ↔
        yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j x)) →
      ∀ a ∈ (LinearMap.range (D w).toLinearMap)ᗮ, tV a = 0 :=
    CobordantStep.hnormal c F E hinner hTyt hyT
  set ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) :=
    EuclideanSpace.equiv (Fin (n + 2)) ℝ with hek
  set H₀ : M₀.space → (AmbientSpace (n + (n + 2))) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) := fun x =>
    (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))).comp
      ((fderiv ℝ F.datum.map (j₀ x)).comp yV) with hH₀
  have hj₀dom : ∀ x, j₀ x ∈ F.datum.dom := fun x => ⟨(x, 0), rfl⟩
  have hF0d : ∀ x, HasFDerivAt F.datum.map (fderiv ℝ F.datum.map (j₀ x)) (j₀ x) := fun x =>
    ((F.contDiffOn_datum_map.contDiffAt (F.datum.isOpen_dom.mem_nhds
      (hj₀dom x))).differentiableAt h1inf).hasFDerivAt
  set Dv : M₀.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := fun x =>
    fderiv ℝ (fun v => F.cubeTube (x, v)) 0 with hDv
  have hDvd : ∀ x, DifferentiableAt ℝ (fun v => F.cubeTube (x, v)) 0 := by
    intro x
    have h : ContMDiff 𝓘(ℝ, Fin (n + 2) → ℝ) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞
        (fun v => F.cubeTube (x, v)) :=
      F.contMDiff_cubeTube.comp (contMDiff_const.prodMk contMDiff_id)
    exact (contMDiff_iff_contDiff.1 h).differentiable h1inf 0
  have hDmapDv : ∀ x a, fderiv ℝ F.datum.map (j₀ x) (Dv x a) = a := by
    intro x a
    have h1 : F.datum.map ∘ (fun v => F.cubeTube (x, v)) = id :=
      funext fun v => F.datum_map_cubeTube (x, v)
    have h2 := (hF0d x).comp (f := fun v => F.cubeTube (x, v)) 0 (hDvd x).hasFDerivAt
    rw [h1] at h2
    exact DFunLike.congr_fun (h2.unique (hasFDerivAt_id (0 : Fin (n + 2) → ℝ))) a
  have hDmapj : ∀ x v, fderiv ℝ F.datum.map (j₀ x)
      (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j₀ x v) = 0 := by
    intro x v
    have h1 : F.datum.map ∘ j₀ = fun _ => 0 := funext fun y => F.datum_map_cubeTube (y, 0)
    have h2 := mfderiv_comp (I' := 𝓘(ℝ, Fin (n + (n + 2)) → ℝ)) x
      (hF0d x).differentiableAt.mdifferentiableAt ((hj₀ x).mdifferentiableAt h1inf)
    rw [h1, mfderiv_const, mfderiv_eq_fderiv] at h2
    exact (DFunLike.congr_fun h2 v).symm
  have htan₀0 : ∀ x (u : (AmbientSpace (n + (n + 2)))), u ∈ LinearMap.range (D (i₀ x)).toLinearMap ↔
      yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j₀ x) := by
    intro x u
    rw [← E.collar₀_zero x]
    exact htan₀ x _ hz₀ u
  have htan₁0 : ∀ x (u : (AmbientSpace (n + (n + 2)))), u ∈ LinearMap.range (D (i₁ x)).toLinearMap ↔
      yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) E.j₁ x) := by
    intro x u
    rw [← E.collar₁_zero x]
    exact htan₁ x _ hz₀ u
  have hH₀tan : ∀ x, ∀ t ∈ LinearMap.range (D (i₀ x)).toLinearMap, H₀ x t = 0 := by
    intro x t ht
    obtain ⟨v, hv⟩ := (htan₀0 x t).1 ht
    change ek.symm (fderiv ℝ F.datum.map (j₀ x) (yV t)) = 0
    rw [← hv, hDmapj, map_zero]
  have hH₀surj : ∀ x, Surjective (H₀ x) := by
    intro x a
    refine ⟨T (Dv x (ek a), 0), ?_⟩
    change ek.symm (fderiv ℝ F.datum.map (j₀ x) (yV (T (Dv x (ek a), 0)))) = a
    rw [hyT, hDmapDv, ek.symm_apply_apply]
  set Had : M₀.space → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2))) := fun x =>
    ContinuousLinearMap.adjoint (H₀ x) with hHad
  have hHadinj : ∀ x, Function.Injective (Had x) := by
    intro x
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨t, rfl⟩ := hH₀surj x a
    refine inner_self_eq_zero.1 (show ⟪H₀ x t, H₀ x t⟫ = 0 from ?_)
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change ⟪t, Had x (H₀ x t)⟫ = 0
    rw [ha, inner_zero_right]
  set A₀ : M₀.space → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2))) := fun x =>
    (Had x).comp (Ring.inverse (Framed.gram (Had x))) with hA₀
  have hHA : ∀ x a, H₀ x (A₀ x a) = a := by
    intro x a
    have h1 : (H₀ x).comp (Had x) = Framed.gram (Had x) := by
      change _ = (ContinuousLinearMap.adjoint (Had x)).comp (Had x)
      rw [hHad]
      dsimp only
      rw [ContinuousLinearMap.adjoint_adjoint]
    change ((H₀ x).comp (Had x)) (Ring.inverse (Framed.gram (Had x)) a) = a
    rw [h1]
    change (Framed.gram (Had x) * Ring.inverse (Framed.gram (Had x))) a = a
    rw [Ring.mul_inverse_cancel _ (Framed.isUnit_gram (hHadinj x))]
    rfl
  have hA₀mem : ∀ x a, A₀ x a ∈ (LinearMap.range (D (i₀ x)).toLinearMap)ᗮ := by
    intro x a t ht
    change ⟪t, Had x (Ring.inverse (Framed.gram (Had x)) a)⟫ = 0
    rw [ContinuousLinearMap.adjoint_inner_right, hH₀tan x t ht, inner_zero_left]
  have hA₀inj : ∀ x, Function.Injective (A₀ x) := fun x a b h => by
    rw [← hHA x a, ← hHA x b, h]
  have hA₀range : ∀ x, range (A₀ x) = range (P (i₀ x)) := by
    intro x
    rw [hPrange]
    have hle : LinearMap.range (A₀ x).toLinearMap ≤ (LinearMap.range (D (i₀ x)).toLinearMap)ᗮ := by
      rintro _ ⟨a, rfl⟩
      exact hA₀mem x a
    have heq : LinearMap.range (A₀ x).toLinearMap = (LinearMap.range (D (i₀ x)).toLinearMap)ᗮ := by
      refine Submodule.eq_of_le_of_finrank_le hle ?_
      rw [hNfin, LinearMap.finrank_range_of_inj (show Function.Injective (A₀ x).toLinearMap from
        hA₀inj x), finrank_euclideanSpace_fin]
    exact congrArg SetLike.coe heq
  have hj₀c : Continuous j₀ := hj₀.continuous
  have hH₀c : Continuous H₀ := by
    refine continuous_const.clm_comp (Continuous.clm_comp ?_ continuous_const)
    exact (F.contDiffOn_datum_map.continuousOn_fderiv_of_isOpen F.datum.isOpen_dom
      (by simp)).comp_continuous hj₀c hj₀dom
  have hHadc : Continuous Had := ContinuousLinearMap.adjoint.continuous.comp hH₀c
  have hA₀c : Continuous A₀ := continuous_comp_inverse_gram hHadc hHadinj
  have hA₀frame : Framed.IsFrameOf (fun x => P (i₀ x)) A₀ := ⟨hA₀c, hA₀inj, hA₀range⟩
  obtain ⟨Hi, hHi⟩ : ∃ H : C(unitInterval × c.total, c.total), (∀ x, H (0, x) = i₀ (c.inl.invFun x)) ∧
      ∀ x, H (1, x) = x := by
    obtain ⟨H⟩ := c.inl.right_inv
    exact ⟨H.toContinuousMap, fun x => H.apply_zero x, fun x => H.apply_one x⟩
  obtain ⟨J, hJ⟩ : ∃ J : C(unitInterval × M₀.space, M₀.space), (∀ x, J (0, x) = c.inl.invFun (i₀ x)) ∧
      ∀ x, J (1, x) = x := by
    obtain ⟨J⟩ := c.inl.left_inv
    exact ⟨J.toContinuousMap, fun x => J.apply_zero x, fun x => J.apply_one x⟩
  obtain ⟨B, hB, hB₀⟩ : ∃ B : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2))),
      Framed.IsFrameOf P B ∧ ∀ x, B (i₀ x) = A₀ x := by
    refine Framed.exists_frame_extension (X := c.total) (M := M₀.space) hPc hPidem
      (c := fun p => E.collar₀ (p.1, halfLine p.2 p.2.2.1)) (O := univ)
      (Y := M₀.space × EuclideanHalfSpace 1) (d := E.collar₀) E.isSmooth₀.isOpenEmbedding
      (ι := fun p => (p.1, halfLine p.2 p.2.2.1)) (fun _ _ => rfl) (h := Prod.fst)
      (t := fun y => projIcc 0 1 zero_le_one (y.2.1 0)) continuous_fst
      (continuous_projIcc.comp (Framed.continuous_height.comp continuous_snd))
      (fun p => ⟨rfl, ?_⟩) (δ := 1) one_pos (K := univ ×ˢ {s | s.1 0 ≤ 1})
      (isCompact_univ.prod (Framed.isCompact_height_le 1)) (fun y hy => ?_)
      (fun _ => mem_univ _) (i := i₀) c.inl.toFun.continuous (fun x => E.collar₀_zero x)
      c.inl.invFun Hi hHi.1 hHi.2 J hJ.1 hJ.2 hA₀frame
    · change projIcc (0 : ℝ) 1 zero_le_one (p.2 : ℝ) = p.2
      exact projIcc_val zero_le_one p.2
    · have h : 1 < y.2.1 0 := not_le.1 fun h => hy ⟨mem_univ _, h⟩
      change (1 : ℝ) ≤ (projIcc (0 : ℝ) 1 zero_le_one (y.2.1 0) : ℝ)
      rw [projIcc_of_right_le _ h.le]
  have hBmem : ∀ w a, B w a ∈ (LinearMap.range (D w).toLinearMap)ᗮ := by
    intro w a
    have h : B w a ∈ range (P w) := hB.range_eq w ▸ mem_range_self a
    rwa [hPrange] at h
  set b₀ : M₀.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := fun x =>
    yV.comp ((A₀ x).comp (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))))
    with hb₀
  set b₁ : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := fun x =>
    yV.comp ((B (i₁ x)).comp
      (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))) with hb₁
  have hb₁c : Continuous b₁ :=
    continuous_const.clm_comp ((hB.continuous.comp c.inr.toFun.continuous).clm_comp
      continuous_const)
  have htB₀ : ∀ x a, tV (B (i₀ x) a) = 0 := fun x a =>
    hnormal (i₀ x) j₀ x (htan₀0 x) _ (hBmem _ a)
  have htB₁ : ∀ x a, tV (B (i₁ x) a) = 0 := fun x a =>
    hnormal (i₁ x) E.j₁ x (htan₁0 x) _ (hBmem _ a)
  have hcompl : ∀ (w : c.total) (a : EuclideanSpace ℝ (Fin (n + 2))),
      B w a ∈ LinearMap.range (D w).toLinearMap → a = 0 := by
    intro w a h
    have h1 := hBmem w a _ h
    have h2 : B w a = 0 := inner_self_eq_zero.1 h1
    exact hB.injective w (h2.trans (map_zero _).symm)
  have hb₁n : ∀ x (v : TangentSpace (closedModel n) x) a,
      (show Fin (n + (n + 2)) → ℝ from
        mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) E.j₁ x v) + b₁ x a = 0 → a = 0 := by
    intro x v a h
    have h1 : B (i₁ x) (ek.symm a) ∈ LinearMap.range (D (i₁ x)).toLinearMap := by
      rw [htan₁0]
      refine ⟨-v, ?_⟩
      change _ = b₁ x a
      rw [map_neg]
      exact neg_eq_of_add_eq_zero_right h
    have h2 := hcompl _ _ h1
    exact ek.symm.injective (h2.trans (map_zero _).symm)
  set S := appendCoordinates n (n + 2) with hS
  obtain ⟨b', ρ, hb's, hρ, hρ1, hline, hΨe, hΨc, hΨd⟩ := Framed.exists_smooth_tube S
    E.contMDiff_j₁ E.injective_j₁ E.immersion_j₁ E.j₁_mem hb₁c hb₁n
  set Ψ : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := fun p =>
    E.j₁ p.1 + b' p.1 (Framed.cubeBox (n + 2) 0 ρ p.2) with hΨ
  set cc := (isOpenEmbedding_cubeCoords (n + (n + 2))).toOpenPartialHomeomorph
    (cubeCoords (n + (n + 2))) with hcc
  have hcctarget : ∀ y ∈ Framed.cubeInterior (n + (n + 2)), y ∈ range (cubeCoords (n + (n + 2))) := by
    intro y hy
    have h : ∀ i, ∃ z, Real.sigmoid z = y i := fun i => by
      have h1 := hy i (mem_univ i)
      rw [← Real.range_sigmoid] at h1
      exact h1
    choose z hz using h
    exact ⟨z, funext hz⟩
  have hccright : ∀ y ∈ Framed.cubeInterior (n + (n + 2)), cubeCoords (n + (n + 2)) (cc.symm y) = y :=
    fun y hy => (isOpenEmbedding_cubeCoords _).toOpenPartialHomeomorph_right_inv _ (hcctarget y hy)
  set tube : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := fun p => cc.symm (Ψ p)
    with htube
  have hcctube : ∀ p, cubeCoords (n + (n + 2)) (tube p) = Ψ p := fun p => hccright _ (hΨc p)
  have htubee : IsOpenEmbedding tube := by
    have h : cubeCoords (n + (n + 2)) ∘ tube = Ψ := funext hcctube
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · refine (isOpenEmbedding_cubeCoords _).isInducing.continuous_iff.2 ?_
      rw [h]
      exact hΨe.continuous
    · refine Injective.of_comp (f := cubeCoords (n + (n + 2))) ?_
      rw [h]
      exact hΨe.injective
    · intro U hU
      have h1 : tube '' U = cubeCoords (n + (n + 2)) ⁻¹' (Ψ '' U) := by
        rw [← h, image_comp, (cubeCoords_injective _).preimage_image]
      rw [h1]
      exact (hΨe.isOpenMap _ hU).preimage (isOpenEmbedding_cubeCoords _).continuous
  have hccs : ∀ y ∈ Framed.cubeInterior (n + (n + 2)), ContDiffAt ℝ ∞ cc.symm y := by
    intro y hy
    set z := cc.symm y with hz
    have hzy : cubeCoords (n + (n + 2)) z = y := hccright y hy
    have hmem : y ∈ cc.target := by
      rw [hcc, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact hcctarget y hy
    refine cc.contDiffAt_symm (f₀' := (cubeCoordsDeriv (n + (n + 2)) z).toContinuousLinearEquivOfDetNeZero
      (det_cubeCoordsDeriv_pos _ _).ne') hmem ?_ (contDiff_cubeCoords _).contDiffAt
    exact hasFDerivAt_cubeCoords _ _
  have htubes : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ))
      𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ tube := by
    have h1 : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ))
        𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ Ψ := by
      have h2 : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ))
          𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ fun p : M₁.space × (Fin (n + 2) → ℝ) => E.j₁ p.1 :=
        E.contMDiff_j₁.comp contMDiff_fst
      have h3 : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ))
          𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ fun p : M₁.space × (Fin (n + 2) → ℝ) =>
            b' p.1 (Framed.cubeBox (n + 2) 0 ρ p.2) :=
        (hb's.comp contMDiff_fst).clm_apply
          ((Framed.contDiff_cubeBox _ _).contMDiff.comp contMDiff_snd)
      exact fun p => (h2 p).add (h3 p)
    exact fun p => (hccs _ (hΨc p)).contMDiffAt.comp p (h1 p)
  have hmax : ∀ x : M₁.space, chartAt (Fin n → ℝ) x ∈
      IsManifold.maximalAtlas (closedModel n) ∞ M₁.space := fun x =>
    IsManifold.chart_mem_maximalAtlas x
  have hΨchart : ∀ (x : M₁.space) (v : Fin (n + 2) → ℝ),
      ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, x ∈ φ.source →
      ContDiffAt ℝ ∞ (fun q : (Fin n → ℝ) × (Fin (n + 2) → ℝ) => Ψ (φ.symm q.1, q.2))
        (φ x, v) := by
    intro x v φ hφ hx
    have h1 : ContDiffAt ℝ ∞ (fun q : (Fin n → ℝ) × (Fin (n + 2) → ℝ) =>
        E.j₁ (φ.symm q.1)) (φ x, v) :=
      ContDiffAt.comp (g := E.j₁ ∘ φ.symm) (f := Prod.fst) (φ x, v)
        ((Framed.contDiffOn_comp_chart_symm E.contMDiff_j₁ hφ).contDiffAt
          (φ.open_target.mem_nhds (φ.map_source hx))) contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (b' ∘ φ.symm) (φ x) := (contMDiffOn_iff_contDiffOn.1
      (hb's.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ))).contDiffAt
        (φ.open_target.mem_nhds (φ.map_source hx))
    exact h1.add ((ContDiffAt.comp (g := b' ∘ φ.symm) (f := Prod.fst) (φ x, v) h2
      contDiffAt_fst).clm_apply (ContDiffAt.comp (g := Framed.cubeBox (n + 2) 0 ρ) (f := Prod.snd)
        (φ x, v) (Framed.contDiff_cubeBox _ _).contDiffAt contDiffAt_snd))
  have hcubeR : ∀ (y : Fin (n + (n + 2)) → ℝ), y ∈ Framed.cubeInterior (n + (n + 2)) →
      Function.Injective (fderiv ℝ cc.symm y) := by
    intro y hy
    have h1 : cubeCoords (n + (n + 2)) ∘ cc.symm =ᶠ[𝓝 y] id := by
      filter_upwards [Framed.isOpen_cubeInterior.mem_nhds hy] with w hw
      exact hccright w hw
    have h2 := ((contDiff_cubeCoords (n + (n + 2))).differentiable h1inf (cc.symm y)).hasFDerivAt.comp
      y ((hccs y hy).differentiableAt h1inf).hasFDerivAt
    have h3 := h2.unique ((hasFDerivAt_id y).congr_of_eventuallyEq h1)
    intro a b hab
    have h4 := DFunLike.congr_fun h3 a
    have h5 := DFunLike.congr_fun h3 b
    change (fderiv ℝ (cubeCoords (n + (n + 2))) (cc.symm y)) (fderiv ℝ cc.symm y a) = a at h4
    change (fderiv ℝ (cubeCoords (n + (n + 2))) (cc.symm y)) (fderiv ℝ cc.symm y b) = b at h5
    rw [← h4, ← h5, hab]
  have htubeld : IsLocalDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ))
      𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ tube :=
    CobordantStep.htubeld c F h1inf E b' ρ hΨc hΨd htubee hccs htubes hmax hΨchart hcubeR
  set e₀ : M₀.space ≃ₜ range j₀ := (hj₀c.isClosedEmbedding hj₀inj).isEmbedding.toHomeomorph
    with he₀
  set e₁ : M₁.space ≃ₜ range E.j₁ :=
    (E.contMDiff_j₁.continuous.isClosedEmbedding E.injective_j₁).isEmbedding.toHomeomorph with he₁
  have : CompactSpace (range j₀) := e₀.compactSpace
  have : CompactSpace (range E.j₁) := e₁.compactSpace
  set η : c.total ≃ₜ range f := (hfc.isClosedEmbedding hfinj).isEmbedding.toHomeomorph with hη
  have : CompactSpace (range f) := η.compactSpace
  set N₀ := transported M₀ e₀ with hN₀
  set N₁ := transported M₁ e₁ with hN₁
  have he₀s : ∀ z, j₀ (e₀.symm z) = z.1 := fun z => congrArg Subtype.val (e₀.apply_symm_apply z)
  have he₁s : ∀ z, E.j₁ (e₁.symm z) = z.1 := fun z => congrArg Subtype.val (e₁.apply_symm_apply z)
  set γu : ℤ := relativeGeneratorSign.{u} n with hγu
  have hγ2 : γu * γu = 1 := by
    rcases Int.isUnit_iff.1 (isUnit_relativeGeneratorSign.{u} n) with h | h <;> rw [hγu, h] <;> rfl
  set s₁ : M₁.space → ℤ := fun x =>
    chartSign N₁ (transportChart M₁ e₁ (chartAt (Fin n → ℝ) x)) (e₁ x)
        (mem_transportChart_source M₁ e₁ (mem_chart_source _ x)) *
      (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ (chartAt (Fin n → ℝ) x) x)
        (b₁ x)) : ℤ) with hs₁
  have htransport : ∀ (φ ψ : OpenPartialHomeomorph M₁.space (Fin n → ℝ)),
      φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space →
      ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space →
      ∀ (x : M₁.space) (hx : x ∈ φ.source) (hx' : x ∈ ψ.source),
        chartSign N₁ (transportChart M₁ e₁ ψ) (e₁ x) (mem_transportChart_source M₁ e₁ hx') *
          (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ ψ x) (b₁ x)) : ℤ) =
        chartSign N₁ (transportChart M₁ e₁ φ) (e₁ x) (mem_transportChart_source M₁ e₁ hx) *
          (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x)) : ℤ) :=
    CobordantStep.htransport c F E B
  have hs₁φ : ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, ∀ (x : M₁.space)
      (hx : x ∈ φ.source), s₁ x =
        chartSign N₁ (transportChart M₁ e₁ φ) (e₁ x) (mem_transportChart_source M₁ e₁ hx) *
          (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x)) : ℤ) :=
    fun φ hφ x hx => htransport φ _ hφ (hmax x) x hx (mem_chart_source _ x)
  have hΔ₁ : ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, ∀ x ∈ φ.source,
      Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x) ≠ 0 := by
    intro φ hφ x hx
    have h := hline x φ hφ hx 0 (left_mem_Icc.2 zero_le_one)
    rwa [zero_smul, add_zero] at h
  have hsignunit : ∀ a : ℝ, a ≠ 0 → IsUnit (SignType.sign a : ℤ) := by
    intro a ha
    rcases lt_or_gt_of_ne ha with h | h
    · rw [sign_neg h]
      exact isUnit_one.neg
    · rw [sign_pos h]
      exact isUnit_one
  have hs₁u : ∀ x, IsUnit (s₁ x) := fun x =>
    (isUnit_chartSign N₁ _ _ _).mul (hsignunit _ (hΔ₁ _ (hmax x) x (mem_chart_source _ x)))
  have hs₁lc : IsLocallyConstant s₁ :=
    CobordantStep.hs₁lc c F E B hb₁c hmax hs₁φ hΔ₁
  set τ : range E.j₁ → ℤ := fun z => γu * s₁ (e₁.symm z) with hτ
  have hτlc : IsLocallyConstant τ := (hs₁lc.comp_continuous e₁.symm.continuous).comp (γu * ·)
  have hτu : ∀ z, IsUnit (τ z) := fun z => (isUnit_relativeGeneratorSign.{u} n).mul (hs₁u _)
  set z₀ := fundamentalCycle M₀ e₀ with hz₀def
  set z₁ := fundamentalCycle M₁ e₁ with hz₁def
  obtain ⟨Tw, hTw⟩ : ∃ Tw : (m : ℕ) → Chains ℤ (range E.j₁) m →ₗ[ℤ] Chains ℤ (range E.j₁) m,
      ∀ (m : ℕ) (σ : SingularSimplex (range E.j₁) m) (a : ℤ),
        Tw m (Finsupp.single σ a) = τ (σ (vertex 0)) • Finsupp.single σ a := by
    refine ⟨fun m => Finsupp.linearCombination ℤ fun σ : SingularSimplex (range E.j₁) m =>
      τ (σ (vertex 0)) • Finsupp.single σ 1, fun m σ a => ?_⟩
    change Finsupp.linearCombination ℤ _ (Finsupp.single σ a) = _
    rw [Finsupp.linearCombination_single, smul_comm, Finsupp.smul_single_one]
  set tw := Tw n with htw
  set z₁' := tw z₁ with hz₁'
  have htwb : ∀ (m : ℕ) (a : Chains ℤ (range E.j₁) (m + 1)),
      Chains.boundary ℤ m (Tw (m + 1) a) = Tw m (Chains.boundary ℤ m a) := by
    intro m a
    have h : (Chains.boundary ℤ m).comp (Tw (m + 1)) = (Tw m).comp (Chains.boundary ℤ m) := by
      refine Chains.hom_ext fun σ => ?_
      have hconst : ∀ i : Fin (m + 2), τ ((σ.comp (facet i)) (vertex 0)) = τ (σ (vertex 0)) :=
        fun i => (hτlc.comp_continuous σ.continuous).apply_eq_of_preconnectedSpace _ _
      have h1 : Tw (m + 1) (Chains.generator σ) = τ (σ (vertex 0)) • Chains.generator σ :=
        hTw (m + 1) σ 1
      change Chains.boundary ℤ m (Tw (m + 1) (Chains.generator σ)) =
        Tw m (Chains.boundary ℤ m (Chains.generator σ))
      rw [h1, map_zsmul, Chains.boundary_generator, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : Tw m (Chains.generator (σ.comp (facet i))) =
          τ (σ (vertex 0)) • Chains.generator (σ.comp (facet i)) := by
        rw [← hconst i]
        exact hTw m (σ.comp (facet i)) 1
      rw [map_zsmul, h2]
      exact smul_comm _ _ _
    exact DFunLike.congr_fun h a
  have hz₁'mem : z₁' ∈ (singularComplex ℤ (range E.j₁)).cycles n := by
    have h : ∀ (m : ℕ) (z : Chains ℤ (range E.j₁) m),
        z ∈ (singularComplex ℤ (range E.j₁)).cycles m →
        Tw m z ∈ (singularComplex ℤ (range E.j₁)).cycles m := by
      intro m z hz
      cases m with
      | zero => exact Complex.mem_cycles_zero _ _
      | succ m =>
        change Chains.boundary ℤ m (Tw (m + 1) z) = 0
        change Chains.boundary ℤ m z = 0 at hz
        rw [htwb, hz, map_zero]
    exact h n z₁ (fundamentalCycle_mem M₁ e₁)
  have htwpoint : ∀ z : range E.j₁, pointClass n z₁' hz₁'mem z =
      τ z • pointClass n z₁ (fundamentalCycle_mem M₁ e₁) z :=
    CobordantStep.htwpoint c F E B hτlc Tw hTw hz₁'mem
  have hDv0 : ∀ x (u : (AmbientSpace (n + (n + 2)))), u ∈ (LinearMap.range (D (i₀ x)).toLinearMap)ᗮ → tV u = 0 := fun x =>
    hnormal (i₀ x) j₀ x (htan₀0 x)
  have hb₀A : ∀ y a, fderiv ℝ F.datum.map (j₀ y) (b₀ y a) = a := by
    intro y a
    have h := congrArg ek (hHA y (ek.symm a))
    change ek (ek.symm (fderiv ℝ F.datum.map (j₀ y) (yV (A₀ y (ek.symm a))))) =
      ek (ek.symm a) at h
    rwa [ek.apply_symm_apply, ek.apply_symm_apply] at h
  have hΔ₀shear : ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₀.space, ∀ y ∈ φ.source,
      Framed.splitDet S (Framed.chartDeriv j₀ φ y) (b₀ y) =
        Framed.splitDet S (Framed.chartDeriv j₀ φ y) (Dv y) :=
    CobordantStep.hΔ₀shear c F hj₀ hj₀d hDmapDv hDmapj hb₀A
  have hΔ₀ : ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₀.space, IsPositiveChart M₀ φ →
      ∀ y ∈ φ.source, 0 < Framed.splitDet S (Framed.chartDeriv j₀ φ y) (b₀ y) :=
    CobordantStep.hΔ₀ c F h1inf hj₀ hj₀inj E hj₀c b' ρ hγ2 hΔ₀shear
  set δ' : ℝ := E.δ / 2 with hδ'
  have hδ'0 : 0 < δ' := half_pos E.δ_pos
  have hδ'lt : δ' < E.δ := half_lt_self E.δ_pos
  set collar₀' : range j₀ × EuclideanHalfSpace 1 → range f := fun p =>
    η (E.collar₀ (e₀.symm p.1, p.2)) with hcollar₀'
  set collar₁' : range E.j₁ × EuclideanHalfSpace 1 → range f := fun p =>
    η (E.collar₁ (e₁.symm p.1, p.2)) with hcollar₁'
  have hco₀ : IsOpenEmbedding collar₀' := η.isOpenEmbedding.comp
    (E.isSmooth₀.isOpenEmbedding.comp
      (e₀.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id))
  have hco₁ : IsOpenEmbedding collar₁' := η.isOpenEmbedding.comp
    (E.isSmooth₁.isOpenEmbedding.comp
      (e₁.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id))
  set Fo : range f → (Fin (n + (n + 2)) → ℝ) × ℝ := fun w => T.symm w.1 with hFo
  set Bo : range f → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ := fun w =>
    (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ).comp
      ((B (η.symm w)).comp (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))))
    with hBo
  have hBoc : Continuous Bo :=
    continuous_const.clm_comp ((hB.continuous.comp η.symm.continuous).clm_comp continuous_const)
  have hFoη : ∀ y, Fo (η y) = E.embed y := fun y => T.symm_apply_apply _
  set d₀ : Framed.BoundaryData n (n + 2) (Fin (n + (n + 2)) → ℝ) (range f) (range j₀) :=
    { collar := collar₀'
      isOpenEmbedding_collar := hco₀
      j := Subtype.val
      base := 0
      slope := 1
      normal := fun z => b₀ (e₀.symm z)
      cycle := z₀
      cycle_mem := fundamentalCycle_mem M₀ e₀ } with hd₀
  set d₁ : Framed.BoundaryData n (n + 2) (Fin (n + (n + 2)) → ℝ) (range f) (range E.j₁) :=
    { collar := collar₁'
      isOpenEmbedding_collar := hco₁
      j := Subtype.val
      base := 1
      slope := -1
      normal := fun z => b₁ (e₁.symm z)
      cycle := z₁'
      cycle_mem := hz₁'mem } with hd₁
  set γunit : ℤˣ := (isUnit_relativeGeneratorSign.{u} n).unit with hγunit
  have hγunitv : (γunit : ℤ) = γu := rfl
  have hfit₀ : d₀.Fits Fo Bo δ' S γunit :=
    CobordantStep.hfit₀ c F h1inf hj₀ hj₀inj hj₀d E hfinj hfc hcoll₀ htan₀ hj₀c B hB₀ htB₀ hcompl
      he₀s hΔ₀ hδ'lt hco₀ hFoη hγunitv
  have hfit₁ : d₁.Fits Fo Bo δ' S γunit :=
    CobordantStep.hfit₁ c F h1inf E hfinj hfc hcoll₁ htan₁ B hb₁c htB₁ hcompl hmax he₁s hs₁φ hΔ₁
      hsignunit Tw hz₁'mem htwpoint hδ'lt hco₁ hFoη hγunitv
  set ι₀ : C(range j₀, range f) := ⟨fun z => collar₀' (z, halfLine 0 le_rfl),
    hco₀.continuous.comp (continuous_id.prodMk continuous_const)⟩ with hι₀
  set ι₁ : C(range E.j₁, range f) := ⟨fun z => collar₁' (z, halfLine 0 le_rfl),
    hco₁.continuous.comp (continuous_id.prodMk continuous_const)⟩ with hι₁
  have hι₀e : ∀ x, ι₀ (e₀ x) = η (i₀ x) := fun x => by
    change η (E.collar₀ (e₀.symm (e₀ x), halfLine 0 le_rfl)) = _
    rw [e₀.symm_apply_apply, E.collar₀_zero]
  have hι₁e : ∀ x, ι₁ (e₁ x) = η (i₁ x) := fun x => by
    change η (E.collar₁ (e₁.symm (e₁ x), halfLine 0 le_rfl)) = _
    rw [e₁.symm_apply_apply, E.collar₁_zero]
  have hrange : ∀ z : range f, η.symm z ∈ (manifoldModel (n + 1)).boundary c.total →
      z ∈ range ι₀ ∪ range ι₁ := by
    intro z hz
    rw [c.boundary_total] at hz
    rcases hz with ⟨x, hx⟩ | ⟨x, hx⟩
    · refine Or.inl ⟨e₀ x, (hι₀e x).trans ?_⟩
      change η (c.inl x) = z
      rw [hx, η.apply_symm_apply]
    · refine Or.inr ⟨e₁ x, (hι₁e x).trans ?_⟩
      change η (c.inr x) = z
      rw [hx, η.apply_symm_apply]
  have hbclosed : IsClosed ((manifoldModel (n + 1)).boundary c.total) := by
    rw [c.boundary_total]
    exact ((isCompact_range c.inl.toFun.continuous).union
      (isCompact_range c.inr.toFun.continuous)).isClosed
  have hchartint : ∀ y : c.total, y ∉ (manifoldModel (n + 1)).boundary c.total →
      ∃ r > (0 : ℝ), ball (extChartAt (manifoldModel (n + 1)) y y) r ⊆
          (extChartAt (manifoldModel (n + 1)) y).target ∩
            interior (range (manifoldModel (n + 1))) ∧
        ∀ a ∈ ball (extChartAt (manifoldModel (n + 1)) y y) r,
          (extChartAt (manifoldModel (n + 1)) y).symm a ∉
            (manifoldModel (n + 1)).boundary c.total :=
    CobordantStep.hchartint c F hbclosed
  have hparamD : ∀ (y : c.total) (a : Fin (n + 1) → ℝ),
      a ∈ (extChartAt (manifoldModel (n + 1)) y).target ∩
        interior (range (manifoldModel (n + 1))) →
      DifferentiableAt ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) y).symm) a ∧
      LinearMap.range (fderiv ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) y).symm) a).toLinearMap =
        LinearMap.range (D ((extChartAt (manifoldModel (n + 1)) y).symm a)).toLinearMap ∧
      Function.Injective (fderiv ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) y).symm) a) :=
    CobordantStep.hparamD c F h1inf E hfs hfimm
  set Jm : Fin 2 → Set (Fin (n + (n + 2)) → ℝ) := ![range j₀, range E.j₁] with hJm
  have : ∀ i, CompactSpace (Jm i) := Fin.forall_fin_two.2
    ⟨inferInstanceAs (CompactSpace (range j₀)), inferInstanceAs (CompactSpace (range E.j₁))⟩
  let dd : ∀ i, Framed.BoundaryData n (n + 2) (Fin (n + (n + 2)) → ℝ) (range f) (Jm i) :=
    fun i => match i with
      | 0 => d₀
      | 1 => d₁
  let ι : ∀ i, C(Jm i, range f) := fun i => match i with
    | 0 => ι₀
    | 1 => ι₁
  have hparam : ∀ z : range f, z ∉ ⋃ i, range (ι i) →
      ∃ π : (Fin (n + 1) → ℝ) → ↥((⋃ i, range (ι i))ᶜ),
        Framed.IsParam (Framed.splitFrame S : (Fin (n + (n + 2)) → ℝ) × ℝ →L[ℝ]
          (Fin (n + 1) → ℝ) × (Fin (n + 2) → ℝ)) Fo Bo π ∧ (π 0).1 = z :=
    CobordantStep.hparam c F hj₀inj E hfs hfinj hfc hj₀c B hcompl hco₀ hco₁ hι₀e hι₁e hrange
      hchartint hparamD
  have hsep : ∀ i i' : Fin 2, i ≠ i' → ∀ x x' (s s' : EuclideanHalfSpace 1), s.1 0 ≤ δ' →
      s'.1 0 ≤ δ' → (dd i).collar (x, s) ≠ (dd i').collar (x', s') := by
    have key : ∀ x x' (s s' : EuclideanHalfSpace 1), s.1 0 ≤ δ' → s'.1 0 ≤ δ' →
        collar₀' (x, s) ≠ collar₁' (x', s') := by
      intro x x' s s' hs hs' h
      have h1 := congrArg (fun w => (Fo w).2) h
      change (Fo (η (E.collar₀ (e₀.symm x, s)))).2 = (Fo (η (E.collar₁ (e₁.symm x', s')))).2 at h1
      rw [hFoη, hFoη, hcoll₀ _ _ (hs.trans_lt hδ'lt), hcoll₁ _ _ (hs'.trans_lt hδ'lt)] at h1
      change s.1 0 = 1 - s'.1 0 at h1
      have := E.δ_lt
      linarith only [h1, hs, hs', this, hδ'lt]
    intro i i' hi
    match i, i', hi with
    | 0, 0, hi => exact absurd rfl hi
    | 0, 1, _ => exact fun x x' s s' hs hs' => key x x' s s' hs hs'
    | 1, 0, _ => exact fun x x' s s' hs hs' h => key x' x s' s hs' hs h.symm
    | 1, 1, hi => exact absurd rfl hi
  have hrel := Framed.boundary_relation (M := fun i : Fin 2 => ↥(Jm i)) dd (F := Fo) (B := Bo)
    hBoc (δ := δ') hδ'0 (S := S) (γ := γunit) (Fin.forall_fin_two.2 ⟨hfit₀, hfit₁⟩) hsep ι
    (Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩) hparam
  rw [Fin.sum_univ_two] at hrel
  have hrel' : (inducedMap ℤ ι₀).homologyMap n
        ((singularComplex ℤ (range j₀)).cycleClass z₀ (fundamentalCycle_mem M₀ e₀)) =
      (inducedMap ℤ ι₁).homologyMap n
        ((singularComplex ℤ (range E.j₁)).cycleClass z₁' hz₁'mem) := by
    change (((1 : ℤˣ)) : ℤ) • (inducedMap ℤ ι₀).homologyMap n
          ((singularComplex ℤ (range j₀)).cycleClass z₀ (fundamentalCycle_mem M₀ e₀)) +
        (((-1 : ℤˣ)) : ℤ) • (inducedMap ℤ ι₁).homologyMap n
          ((singularComplex ℤ (range E.j₁)).cycleClass z₁' hz₁'mem) = 0 at hrel
    rw [Units.val_one, Units.val_neg, Units.val_one, one_smul, neg_smul, one_smul,
      add_neg_eq_zero] at hrel
    exact hrel
  have hηi₀ : ∀ x, η (i₀ x) = ι₀ (e₀ x) := fun x => (hι₀e x).symm
  have hηi₁ : ∀ x, η (i₁ x) = ι₁ (e₁ x) := fun x => (hι₁e x).symm
  have hfc₀ : ∀ a : integralHomology M₀.space n,
      integralHomologyCongr (X := c.total.carrier |> TopCat.of) (Y := TopCat.of (range f)) η n
          (integralHomologyMap (TopCat.ofHom c.inl.toFun) n a) =
        integralHomologyMap (TopCat.ofHom ι₀) n
          (integralHomologyCongr (X := M₀.space) (Y := TopCat.of (range j₀)) e₀ n a) := fun a =>
    integralHomologyCongr_natural (X := M₀.space) (Y := TopCat.of (range j₀))
      (X' := TopCat.of c.total.carrier) (Y' := TopCat.of (range f)) e₀ η
      (TopCat.ofHom c.inl.toFun) (TopCat.ofHom ι₀) hηi₀ n a
  have hfc₁ : ∀ a : integralHomology M₁.space n,
      integralHomologyCongr (X := c.total.carrier |> TopCat.of) (Y := TopCat.of (range f)) η n
          (integralHomologyMap (TopCat.ofHom c.inr.toFun) n a) =
        integralHomologyMap (TopCat.ofHom ι₁) n
          (integralHomologyCongr (X := M₁.space) (Y := TopCat.of (range E.j₁)) e₁ n a) := fun a =>
    integralHomologyCongr_natural (X := M₁.space) (Y := TopCat.of (range E.j₁))
      (X' := TopCat.of c.total.carrier) (Y' := TopCat.of (range f)) e₁ η
      (TopCat.ofHom c.inr.toFun) (TopCat.ofHom ι₁) hηi₁ n a
  have hz01 : (inducedMap ℤ ι₀).homologyMap n
        ((singularComplex ℤ (range j₀)).cycleClass z₀ (fundamentalCycle_mem M₀ e₀)) =
      (inducedMap ℤ ι₁).homologyMap n
        ((singularComplex ℤ (range E.j₁)).cycleClass z₁ (fundamentalCycle_mem M₁ e₁)) := by
    have h := congrArg (integralHomologyCongr (X := TopCat.of c.total.carrier)
      (Y := TopCat.of (range f)) η n) c.map_fundamentalClass
    rw [hfc₀, hfc₁] at h
    have h' := congrArg (integralAbsoluteHomologyEquiv (TopCat.of (range f)) n) h
    rw [integralAbsoluteHomologyEquiv_natural, integralAbsoluteHomologyEquiv_natural] at h'
    exact (congrArg _ (cycleClass_fundamentalCycle M₀ e₀)).trans
      (h'.trans (congrArg _ (cycleClass_fundamentalCycle M₁ e₁)).symm)
  have hz11 : (singularComplex ℤ (range E.j₁)).cycleClass z₁ (fundamentalCycle_mem M₁ e₁) =
      (singularComplex ℤ (range E.j₁)).cycleClass z₁' hz₁'mem :=
    CobordantStep.hz11 c e₁ η ι₁ hfc₁ (fundamentalCycle_mem M₁ e₁) hz₁'mem (hz01.symm.trans hrel')
  have hτ1 : ∀ z : range E.j₁, τ z = 1 :=
    CobordantStep.hτ1 c F E B Tw hz₁'mem htwpoint hz11
  have hs₁γ : ∀ x, s₁ x = γu := by
    intro x
    have h := hτ1 (e₁ x)
    change γu * s₁ (e₁.symm (e₁ x)) = 1 at h
    rw [e₁.symm_apply_apply] at h
    have h' := congrArg (γu * ·) h
    simpa only [← mul_assoc, hγ2, one_mul, mul_one] using h'
  have hposchart : ∀ x : M₁.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space,
      x ∈ φ.source ∧ ∀ (y : M₁.space) (hy : y ∈ φ.source),
        chartSign N₁ (transportChart M₁ e₁ φ) (e₁ y) (mem_transportChart_source M₁ e₁ hy) =
          γu :=
    CobordantStep.hposchart c F hj₀inj E hfinj hfc hj₀c B hmax hγ2 Tw hz₁'mem hco₀ hco₁
  have hpositive : ∀ x : M₁.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space,
      x ∈ φ.source ∧ IsPositiveChart M₁ φ ∧
        0 < (fderiv ℝ (tubeInChart tube φ) (Fin.append (φ x) 0)).det :=
    CobordantStep.hpositive c F h1inf E B b' ρ hb's hρ hline hccright hccs hγ2 hs₁φ hΔ₁ hs₁γ
      hposchart
  set G : FramedEmbedding M₁ (n + 2) := ⟨tube, ⟨htubee, htubeld⟩, hpositive⟩ with hG
  refine ⟨G, ?_⟩
  have hGcube : G.cubeTube = Ψ := funext hcctube
  have hGmap : ∀ x v, G.datum.map (Ψ (x, v)) = v := fun x v => by
    rw [← hGcube]
    exact G.datum_map_cubeTube (x, v)
  have hj₁dom : ∀ x, E.j₁ x ∈ G.datum.dom := fun x => by
    change E.j₁ x ∈ range G.cubeTube
    refine ⟨(x, 0), ?_⟩
    rw [hGcube]
    change E.j₁ x + b' x (Framed.cubeBox (n + 2) 0 ρ 0) = E.j₁ x
    rw [Framed.cubeBox_zero, map_zero, add_zero]
  have hG1d : ∀ x, HasFDerivAt G.datum.map (fderiv ℝ G.datum.map (E.j₁ x)) (E.j₁ x) := fun x =>
    ((G.contDiffOn_datum_map.contDiffAt (G.datum.isOpen_dom.mem_nhds
      (hj₁dom x))).differentiableAt h1inf).hasFDerivAt
  have hG10 : ∀ x, G.datum.map (E.j₁ x) = 0 := fun x => by
    have h : Ψ (x, 0) = E.j₁ x := by
      change E.j₁ x + b' x (Framed.cubeBox (n + 2) 0 ρ 0) = E.j₁ x
      rw [Framed.cubeBox_zero, map_zero, add_zero]
    rw [← h, hGmap]
  set L1 : M₁.space → (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := fun x =>
    fderiv ℝ G.datum.map (E.j₁ x) with hL1
  set cρ : ℝ := 2 * ρ * (1 / 4) with hcρ
  have hcρ0 : 0 < cρ := by positivity
  have hbox0d : ∀ a : Fin (n + 2) → ℝ, Framed.cubeBoxDeriv ρ (0 : Fin (n + 2) → ℝ) a = cρ • a := by
    intro a
    funext i
    change (2 * ρ) * ((Real.sigmoid 0 * (1 - Real.sigmoid 0)) * a i) = cρ * a i
    rw [Real.sigmoid_zero, hcρ]
    ring
  have hL1b' : ∀ x a, L1 x (b' x a) = cρ⁻¹ • a := by
    intro x a
    have hbd : HasFDerivAt (fun v => Ψ (x, v)) ((b' x).comp (Framed.cubeBoxDeriv ρ 0)) 0 := by
      have h := (b' x).hasFDerivAt.comp 0 (Framed.hasFDerivAt_cubeBox (0 : Fin (n + 2) → ℝ) ρ 0)
      exact h.const_add (E.j₁ x)
    have h0 : Ψ (x, 0) = E.j₁ x := by
      change E.j₁ x + b' x (Framed.cubeBox (n + 2) 0 ρ 0) = E.j₁ x
      rw [Framed.cubeBox_zero, map_zero, add_zero]
    have h1 := hG1d x
    rw [← h0] at h1
    have h2 := h1.comp (f := fun v => Ψ (x, v)) 0 hbd
    have h3 : G.datum.map ∘ (fun v => Ψ (x, v)) = id := funext fun v => hGmap x v
    rw [h3, h0] at h2
    have h4 := DFunLike.congr_fun (h2.unique (hasFDerivAt_id (0 : Fin (n + 2) → ℝ))) (cρ⁻¹ • a)
    change L1 x (b' x (Framed.cubeBoxDeriv ρ 0 (cρ⁻¹ • a))) = cρ⁻¹ • a at h4
    rwa [hbox0d, smul_smul, mul_inv_cancel₀ hcρ0.ne', one_smul] at h4
  have hL1j : ∀ x v, L1 x (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) E.j₁ x v) = 0 := by
    intro x v
    have h1 : G.datum.map ∘ E.j₁ = fun _ => 0 := funext fun y => hG10 y
    have h2 := mfderiv_comp (I' := 𝓘(ℝ, Fin (n + (n + 2)) → ℝ)) x
      (hG1d x).differentiableAt.mdifferentiableAt ((E.contMDiff_j₁ x).mdifferentiableAt h1inf)
    rw [h1, mfderiv_const, mfderiv_eq_fderiv] at h2
    exact (DFunLike.congr_fun h2 v).symm
  have hL1c : Continuous L1 :=
    (G.contDiffOn_datum_map.continuousOn_fderiv_of_isOpen G.datum.isOpen_dom
      (by simp)).comp_continuous E.contMDiff_j₁.continuous hj₁dom
  set γ : ℝ → M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := fun t x =>
    (L1 x).comp (b₁ x + t • (b' x - b₁ x)) with hγ
  have hγinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Function.Injective (γ t x) :=
    CobordantStep.hγinj c F E B b' ρ hline htubee hmax htubeld hpositive hcρ0 hL1b' hL1j
  set θ : ℝ → M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := fun l x =>
    if l ≤ 1 / 2 then γ (2 * l) x
    else ((2 - 2 * l) * cρ⁻¹ + (2 * l - 1)) • ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)
    with hθ
  have hγ1 : ∀ x, γ 1 x = cρ⁻¹ • ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ) := by
    intro x
    refine ContinuousLinearMap.ext fun a => ?_
    change L1 x (b₁ x a + (1 : ℝ) • (b' x a - b₁ x a)) = cρ⁻¹ • a
    rw [one_smul, add_sub_cancel, hL1b']
  have hθinj : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x, Function.Injective (θ l x) := by
    intro l hl x
    simp only [hθ]
    split_ifs with h
    · exact hγinj (2 * l) ⟨by linarith only [hl.1], by linarith only [h]⟩ x
    · have h0 : 0 < (2 - 2 * l) * cρ⁻¹ + (2 * l - 1) := by
        have h1 : 0 < 2 * l - 1 := by linarith only [not_le.1 h]
        have h2 : 0 ≤ (2 - 2 * l) * cρ⁻¹ :=
          mul_nonneg (by linarith only [hl.2]) (inv_nonneg.2 hcρ0.le)
        linarith only [h1, h2]
      exact smul_right_injective _ h0.ne'
  have hθc : Continuous fun p : ℝ × M₁.space => θ p.1 p.2 :=
    CobordantStep.hθc c F E B hb₁c b' ρ hb's htubee htubeld hpositive hL1c hγ1
  set lam : EuclideanHalfSpace 1 → ℝ := fun s => max (min (s.1 0 / δ') 1) 0 with hlam
  have hlamc : Continuous lam :=
    ((Framed.continuous_height.div_const δ').min continuous_const).max continuous_const
  have hlamI : ∀ s, lam s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  have hθ1 : ∀ x, θ 1 x = ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ) := by
    intro x
    have h : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hθ, ite_eq_right h]
    rw [show (2 - 2 * (1 : ℝ)) * cρ⁻¹ + (2 * 1 - 1) = 1 by ring, one_smul]
  set κc : c.total → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := fun w =>
    ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ) + extend E.collar₁
      (fun q => θ (lam q.2) q.1 - ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) 0 w with hκc
  have hκcont : Continuous κc := by
    refine continuous_const.add (Framed.continuous_extend_of_eq_zero E.isSmooth₁.isOpenEmbedding
      ?_ (K := univ ×ˢ {s | s.1 0 ≤ δ'}) (isCompact_univ.prod (Framed.isCompact_height_le _))
      fun q hq => ?_)
    · exact (hθc.comp ((hlamc.comp continuous_snd).prodMk continuous_fst)).sub continuous_const
    · have h : δ' ≤ q.2.1 0 := (not_le.1 fun h => hq ⟨mem_univ _, h⟩).le
      have h1 : lam q.2 = 1 := by
        change max (min (q.2.1 0 / δ') 1) 0 = 1
        rw [min_eq_right ((one_le_div hδ'0).2 h), max_eq_left zero_le_one]
      rw [h1, hθ1, sub_self]
  have hκv : ∀ w, Function.Injective (κc w) := by
    intro w
    by_cases hw : w ∈ range E.collar₁
    · obtain ⟨q, rfl⟩ := hw
      have h : κc (E.collar₁ q) = θ (lam q.2) q.1 := by
        change _ + extend E.collar₁ (fun q => θ (lam q.2) q.1 -
          ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) 0 (E.collar₁ q) = _
        rw [E.isSmooth₁.isOpenEmbedding.injective.extend_apply, add_sub_cancel]
      rw [h]
      exact hθinj _ (hlamI _) _
    · have h : κc w = ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ) := by
        change _ + extend E.collar₁ (fun q => θ (lam q.2) q.1 -
          ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) 0 w = _
        rw [extend_apply' _ _ _ hw]
        exact add_zero _
      rw [h]
      exact injective_id
  set LB : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + 2) → ℝ) := fun w =>
    (ek : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (Fin (n + 2) → ℝ)).comp
      ((Framed.leftInverseMap (B w)).comp (P w)) with hLB
  set L : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + 2) → ℝ) := fun w => (κc w).comp (LB w) with hL
  have hLBc : Continuous LB := by
    refine continuous_const.clm_comp (Continuous.clm_comp ?_ hPc)
    exact continuous_iff_continuousAt.2 fun w =>
      Framed.continuousAt_leftInverseMap hB.continuous.continuousAt (hB.injective w)
  have hLc : Continuous L := hκcont.clm_comp hLBc
  have hLBB : ∀ w u, P w u = u → B w (Framed.leftInverseMap (B w) u) = u := by
    intro w u hu
    have h : u ∈ range (B w) := by
      rw [hB.range_eq]
      exact ⟨u, hu⟩
    obtain ⟨a, ha⟩ := h
    rw [← ha, Framed.leftInverseMap_apply_self (hB.injective w)]
  have hPfix : ∀ w u, u ∈ (LinearMap.range (D w).toLinearMap)ᗮ → P w u = u := fun w u hu =>
    Submodule.starProjection_eq_self_iff.2 hu
  have hPzero : ∀ w u, u ∈ LinearMap.range (D w).toLinearMap → P w u = 0 := fun w u hu =>
    Submodule.starProjection_orthogonal_apply_eq_zero hu
  have hPdec : ∀ w u, u - P w u ∈ LinearMap.range (D w).toLinearMap := by
    intro w u
    have h : u - P w u = Pt w u := by
      rw [hPPt]
      change u - (u - Pt w u) = Pt w u
      abel
    rw [h]
    exact Submodule.starProjection_apply_mem _ _
  have hPmem : ∀ w u, P w u ∈ (LinearMap.range (D w).toLinearMap)ᗮ := fun w u =>
    Submodule.starProjection_apply_mem _ _
  have hLzero : ∀ w u, u ∈ LinearMap.range (D w).toLinearMap → L w u = 0 := by
    intro w u hu
    change κc w (ek (Framed.leftInverseMap (B w) (P w u))) = 0
    rw [hPzero w u hu, map_zero, map_zero, map_zero]
  have hLinj : ∀ w u, P w u = u → L w u = 0 → u = 0 := by
    intro w u hu h
    change κc w (ek (Framed.leftInverseMap (B w) (P w u))) = 0 at h
    rw [hu] at h
    have h1 : ek (Framed.leftInverseMap (B w) u) = 0 := hκv w (h.trans (map_zero _).symm)
    have h2 : Framed.leftInverseMap (B w) u = 0 := ek.injective (h1.trans (map_zero _).symm)
    rw [← hLBB w u hu, h2, map_zero]
  have hLBadd : ∀ w u, LB w u = LB w (P w u) := by
    intro w u
    change ek (Framed.leftInverseMap (B w) (P w u)) =
      ek (Framed.leftInverseMap (B w) (P w (P w u)))
    rw [hPfix w _ (hPmem w u)]
  have hκ₀ : ∀ x, κc (i₀ x) = ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ) :=
    CobordantStep.hκ₀ c F E hcoll₀ hcoll₁ hz₀ B b' ρ htubee htubeld hδ'0 hδ'lt hpositive hθ1
  have hLi₀ : ∀ x u, L (i₀ x) u = fderiv ℝ F.datum.map (j₀ x) (yV u) :=
    CobordantStep.hLi₀ c F E hH₀tan hHA B hB₀ b' ρ htubee htubeld hpositive hLBB hPfix hPdec hPmem
      hLBadd hκ₀
  have hκ₁ : ∀ x, κc (i₁ x) = (L1 x).comp (b₁ x) := by
    intro x
    change _ + extend E.collar₁ (fun q => θ (lam q.2) q.1 -
      ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) 0 (i₁ x) = _
    rw [← E.collar₁_zero x, E.isSmooth₁.isOpenEmbedding.injective.extend_apply, add_sub_cancel]
    have h1 : lam (halfLine 0 le_rfl) = 0 := by
      change max (min (0 / δ') 1) 0 = 0
      rw [zero_div, min_eq_left zero_le_one, max_self]
    change θ (lam (halfLine 0 le_rfl)) x = _
    rw [h1]
    have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hθ, ite_eq_left h2, mul_zero, hγ, zero_smul, add_zero]
  have hLi₁ : ∀ x u, L (i₁ x) u = L1 x (yV u) :=
    CobordantStep.hLi₁ c F E htan₁0 B b' ρ htubee htubeld hpositive hL1j hLBB hPfix hPdec hPmem
      hLBadd hκ₁
  obtain ⟨κ, hκ, hlow⟩ := Framed.exists_normal_lower_bound (Q := P) hPc hLc hLinj
  have hκ2 : 0 < κ / 2 := half_pos hκ
  have hend : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X]
      (cl : X × EuclideanHalfSpace 1 → c.total), Continuous cl → ∀ (i : X → c.total),
      (∀ x, cl (x, halfLine 0 le_rfl) = i x) → ∀ (height : c.total → ℝ), Continuous height →
      (∀ w, 0 ≤ height w) → (∀ w, height w = 0 → w ∈ range i) →
      (∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ → height (cl (x, s)) = s.1 0) →
      IsOpenMap cl →
      ∃ τ > (0 : ℝ), ∀ w, height w < τ → ∃ x s, s.1 0 < E.δ / 4 ∧ cl (x, s) = w ∧
        ‖L w - L (i x)‖ ≤ κ / 2 :=
    CobordantStep.hend c F E B b' ρ htubee htubeld hpositive hLc κ hκ2
  have htVf : ∀ w, tV (f w) = (E.embed w).2 := fun w => htT _
  have hyVf : ∀ w, yV (f w) = (E.embed w).1 := fun w => hyT _
  have htVc : Continuous fun w => tV (f w) := tV.continuous.comp hfc
  obtain ⟨τ₀, hτ₀, hτ₀c⟩ := hend E.collar₀ E.isSmooth₀.isOpenEmbedding.continuous i₀
    E.collar₀_zero (fun w => tV (f w)) htVc (fun w => by
      rw [htVf]
      exact (E.snd_mem w).1)
    (fun w h => E.mem_range_of_snd_eq_zero w (by rwa [htVf] at h))
    (fun x s hs => by rw [htVf, hcoll₀ x s hs]) E.isSmooth₀.isOpenEmbedding.isOpenMap
  obtain ⟨τ₁, hτ₁, hτ₁c⟩ := hend E.collar₁ E.isSmooth₁.isOpenEmbedding.continuous i₁
    E.collar₁_zero (fun w => 1 - tV (f w)) (continuous_const.sub htVc) (fun w => by
      rw [htVf]
      exact sub_nonneg.2 (E.snd_mem w).2)
    (fun w h => E.mem_range_of_snd_eq_one w (by
      rw [htVf] at h
      linarith only [h]))
    (fun x s hs => by rw [htVf, hcoll₁ x s hs, sub_sub_cancel])
    E.isSmooth₁.isOpenEmbedding.isOpenMap
  have hdom₁ : ∀ x, E.j₁ x ∈ G.datum.dom := hj₁dom
  obtain ⟨η₀, hη₀, hest₀⟩ := exists_estimate_end (V := AmbientSpace (n + (n + 2))) hj₀c F.datum.isOpen_dom
    (F.contDiffOn_datum_map.of_le (by exact_mod_cast le_top)) hj₀dom
    (fun x => F.datum_map_cubeTube (x, 0)) yV hκ2
  obtain ⟨η₁, hη₁, hest₁⟩ := exists_estimate_end (V := AmbientSpace (n + (n + 2))) E.contMDiff_j₁.continuous
    G.datum.isOpen_dom (G.contDiffOn_datum_map.of_le (by exact_mod_cast le_top)) hdom₁ hG10 yV hκ2
  set τ : ℝ := min (min τ₀ τ₁) (1 / 4) / 2 with hτdef
  have hτ : 0 < τ := half_pos (lt_min (lt_min hτ₀ hτ₁) (by norm_num))
  have hτ0 : τ + τ ≤ τ₀ := by
    have h1 := min_le_left (min τ₀ τ₁) (1 / 4 : ℝ)
    have h2 := min_le_left τ₀ τ₁
    rw [hτdef]
    linarith only [h1, h2]
  have hτ1 : τ + τ ≤ τ₁ := by
    have h1 := min_le_left (min τ₀ τ₁) (1 / 4 : ℝ)
    have h2 := min_le_right τ₀ τ₁
    rw [hτdef]
    linarith only [h1, h2]
  have hτ4 : τ ≤ 1 / 8 := by
    have h1 := min_le_right (min τ₀ τ₁) (1 / 4 : ℝ)
    rw [hτdef]
    linarith only [h1]
  set Kint : Set c.total := {w | τ ≤ tV (f w) ∧ tV (f w) ≤ 1 - τ} with hKint
  have hKintc : IsCompact Kint :=
    ((isClosed_le continuous_const htVc).inter (isClosed_le htVc continuous_const)).isCompact
  have hKintb : ∀ y ∈ Kint, y ∉ (manifoldModel (n + 1)).boundary c.total := by
    intro y hy h
    rw [c.boundary_total] at h
    rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
    · have h1 := hy.1
      rw [← hx] at h1
      change τ ≤ tV (f (i₀ x)) at h1
      rw [hf₀, htT] at h1
      exact h1.not_gt hτ
    · have h1 := hy.2
      rw [← hx] at h1
      change tV (f (i₁ x)) ≤ 1 - τ at h1
      rw [hf₁, htT] at h1
      change (1 : ℝ) ≤ 1 - τ at h1
      linarith only [h1, hτ]
  have hlocal : ∀ y : Kint, ∃ (O : Set (AmbientSpace (n + (n + 2)))) (Gy : (AmbientSpace (n + (n + 2))) → Fin (n + 2) → ℝ) (η' : ℝ), IsOpen O ∧
      f y.1 ∈ O ∧ 0 < η' ∧ ContinuousOn Gy O ∧
      ∀ w u, P w u = u → ‖u‖ < η' → f w + u ∈ O → ‖Gy (f w + u) - L w u‖ ≤ κ * ‖u‖ :=
    CobordantStep.hlocal c F E hfs hfinj hfc B b' ρ htubee htubeld hchartint hparamD hpositive hLc
      hLzero κ hκ τ₀ τ₁ hKintb
  choose Oi Gi ηi hOio hOiy hηi hGic hesti using hlocal
  obtain ⟨t, ht⟩ := hKintc.elim_finite_subcover (fun y : Kint => f ⁻¹' Oi y)
    (fun y => (hOio y).preimage hfc) fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hOiy ⟨y, hy⟩⟩
  set O : Bool ⊕ t → Set (AmbientSpace (n + (n + 2))) := fun i => match i with
    | Sum.inl false => {z | yV z ∈ F.datum.dom ∧ |tV z| < τ}
    | Sum.inl true => {z | yV z ∈ G.datum.dom ∧ |tV z - 1| < τ}
    | Sum.inr y => Oi y.1 ∩ {z | τ / 2 < tV z ∧ tV z < 1 - τ / 2} with hOdef
  set Gs : Bool ⊕ t → (AmbientSpace (n + (n + 2))) → Fin (n + 2) → ℝ := fun i => match i with
    | Sum.inl false => fun z => F.datum.map (yV z)
    | Sum.inl true => fun z => G.datum.map (yV z)
    | Sum.inr y => Gi y.1 with hGsdef
  have hOo : ∀ i, IsOpen (O i) := by
    rintro ((_ | _) | y)
    · exact (F.datum.isOpen_dom.preimage yV.continuous).inter
        (isOpen_lt tV.continuous.abs continuous_const)
    · exact (G.datum.isOpen_dom.preimage yV.continuous).inter
        (isOpen_lt (tV.continuous.sub continuous_const).abs continuous_const)
    · exact (hOio y.1).inter ((isOpen_lt continuous_const tV.continuous).inter
        (isOpen_lt tV.continuous continuous_const))
  have hGsc : ∀ i, ContinuousOn (Gs i) (O i) := by
    rintro ((_ | _) | y)
    · exact F.datum.continuousOn_map.comp yV.continuous.continuousOn fun z hz => hz.1
    · exact G.datum.continuousOn_map.comp yV.continuous.continuousOn fun z hz => hz.1
    · exact (hGic y.1).mono inter_subset_left
  have hcov : ∀ w, ∃ i, f w ∈ O i :=
    CobordantStep.hcov c F E hcoll₀ hcoll₁ hj₀dom B b' ρ htubee htubeld hpositive hj₁dom κ htVf hyVf
      τ₀ hτ₀c τ₁ hτ₁c hτ hτ0 hτ1 Oi t ht
  set ηmin : ℝ := min (min η₀ η₁) (τ / (‖tV‖ + 1)) with hηmin
  have hηmin0 : 0 < ηmin := lt_min (lt_min hη₀ hη₁) (div_pos hτ (by positivity))
  obtain ⟨ηs, hηs, hηsm, hηsi⟩ : ∃ ηs > (0 : ℝ), ηs ≤ ηmin ∧ ∀ y ∈ t, ηs ≤ ηi y := by
    have h : ∀ s : Finset Kint, ∃ e > (0 : ℝ), e ≤ ηmin ∧ ∀ y ∈ s, e ≤ ηi y := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => exact ⟨ηmin, hηmin0, le_rfl, fun y hy => absurd hy (Finset.notMem_empty y)⟩
      | insert a s _ ih =>
        obtain ⟨e, he, hem, hes⟩ := ih
        refine ⟨min e (ηi a), lt_min he (hηi a), (min_le_left _ _).trans hem, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hes y hy)
    exact h t
  have htVu : ∀ u : (AmbientSpace (n + (n + 2))), ‖u‖ < ηs → |tV u| < τ := by
    intro u hu
    have h1 : ‖u‖ < τ / (‖tV‖ + 1) := hu.trans_le (hηsm.trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 := tV.le_opNorm u
    rw [Real.norm_eq_abs] at h2
    exact lt_of_le_of_lt h2 (lt_of_le_of_lt (by
      rw [mul_add, mul_one, mul_comm ‖u‖]
      exact le_add_of_nonneg_right (norm_nonneg u)) h1)
  have hest : ∀ i w u, P w u = u → ‖u‖ < ηs → f w + u ∈ O i →
      ‖Gs i (f w + u) - L w u‖ ≤ κ * ‖u‖ :=
    CobordantStep.hest c F E hcoll₀ hcoll₁ htan₀ hnormal B b' ρ htubee htubeld hpositive hPmem hLi₀
      hLi₁ κ hyVf τ₀ hτ₀c τ₁ hτ₁c η₀ hest₀ η₁ hest₁ hτ0 hτ1 Oi Gi ηi hesti t ηs hηsm hηsi htVu
  obtain ⟨U, Γ, hUo, hfU, hΓc, hzero, honly, hUO⟩ := Framed.exists_glued
    (f := f) (isCompact_range hfc).isClosed (Q := P) (L := L) hκ hlow hOo hGsc hcov hest
  have hnear : ∀ z : (AmbientSpace (n + (n + 2))), z ∈ thickening ηs (range f) → 0 ≤ tV z → tV z ≤ 1 →
      ∃ w u, P w u = u ∧ ‖u‖ < ηs ∧ z = f w + u :=
    CobordantStep.hnear c F h1inf hj₀ E hinner hTyt hfc hcoll₀ hcoll₁ hz₀ htan₀0 htan₁0 B b' ρ
      htubee htubeld hchartint hparamD hpositive hPfix ηs
  set W' : Set ((Fin (n + (n + 2)) → ℝ) × ℝ) := T ⁻¹' (U ∩ thickening ηs (range f)) with hW'
  have hW'o : IsOpen W' := (hUo.inter isOpen_thickening).preimage T.continuous
  set G' : (Fin (n + (n + 2)) → ℝ) × ℝ → Fin (n + 2) → ℝ := fun p => Γ (T p) with hG'
  have hG'c : ContinuousOn G' W' :=
    hΓc.comp T.continuous.continuousOn fun p hp => hp.1
  have hfmem : ∀ w, f w ∈ U ∩ thickening ηs (range f) := fun w =>
    ⟨hfU (mem_range_self w), self_subset_thickening hηs _ (mem_range_self w)⟩
  have hΓf : ∀ w, Γ (f w) = 0 := by
    intro w
    have h := (hzero w 0 (map_zero _) (by rwa [norm_zero]) (by
      rw [add_zero]
      exact (hfmem w).1)).2 rfl
    rwa [add_zero] at h
  have hZmem : ∀ p ∈ W', p.2 ∈ Icc (0 : ℝ) 1 → G' p = 0 → ∃ w, T p = f w := by
    intro p hp hpt h0
    have htp : tV (T p) = p.2 := htT p
    obtain ⟨w, u, hu, hn, he⟩ := hnear (T p) hp.2 (htp ▸ hpt.1) (htp ▸ hpt.2)
    have hu0 : u = 0 := (hzero w u hu hn (he ▸ hp.1)).1 (by
      rw [← he]
      exact h0)
    exact ⟨w, by rw [he, hu0, add_zero]⟩
  have hsnd : ∀ (p : (Fin (n + (n + 2)) → ℝ) × ℝ) (w : c.total), T p = f w →
      p = E.embed w := fun p w h => T.injective h
  have honly₀ : ∀ y : Fin (n + (n + 2)) → ℝ, (y, (0 : ℝ)) ∈ W' →
      G' (y, 0) = F.datum.map y ∧ y ∈ F.datum.dom :=
    CobordantStep.honly₀ c F E hyT htT B b' ρ htubee htubeld hpositive τ₀ τ₁ hτ hτ4 Oi Gi t ηs U Γ
      honly hUO
  have honly₁ : ∀ y : Fin (n + (n + 2)) → ℝ, (y, (1 : ℝ)) ∈ W' →
      G' (y, 1) = G.datum.map y ∧ y ∈ G.datum.dom :=
    CobordantStep.honly₁ c F E hyT htT B b' ρ htubee htubeld hpositive τ₀ τ₁ hτ hτ4 Oi Gi t ηs U Γ
      honly hUO
  have hcls : F.datum.cls = G.datum.cls :=
    CobordantStep.hcls c F E hcoll₀ hcoll₁ hz₀ hf₀ hf₁ b' ρ htubee htubeld hpositive hGcube ηs U Γ
      hW'o hG'c hfmem hΓf hZmem hsnd honly₀ honly₁
  exact G.cls_datum.symm.trans (hcls.symm.trans F.cls_datum)

theorem pontryaginThomSet_eq_of_hCobordant {n : ℕ} (M₀ M₁ : OrientedHomotopySphere.{u} n)
    (h : HCobordant M₀ M₁) : pontryaginThomSet M₀ = pontryaginThomSet M₁ := by
  have sub : ∀ {N₀ N₁ : OrientedHomotopySphere.{u} n}, HCobordism N₀ N₁ →
      pontryaginThomSet N₀ ⊆ pontryaginThomSet N₁ := by
    rintro N₀ N₁ c _ ⟨F, rfl⟩
    obtain ⟨G, hG⟩ := exists_framedEmbedding_of_hCobordism c F
    exact ⟨G, hG⟩
  obtain ⟨c⟩ := h
  exact Subset.antisymm (sub c) (sub c.symm)

end Novikov.HomotopySphere
