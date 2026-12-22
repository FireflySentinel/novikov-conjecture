module

public import Novikov.WallSurgery.Odd.FingerStraightSetup

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology MulOpposite
open Novikov.SmoothCobordism (HandleSphere CompactManifold)
open Novikov.SmoothCobordism.Slide
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation)
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "w" => (1 : π →* ℤˣ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

theorem exists_finger_move {χ : π →* ℤˣ} (P : DegreeOneNormalMap.{u} χ U A ξ k z) (y : Cover U P.map)
    (j g : F₂ × F₁ → P.manifold)
    (hj : ContMDiff 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1)) ∞ j)
    (hg : ContMDiff 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1)) ∞ g)
    (hji : ∀ v, j v ∈ (manifoldModel (2*k+1)).interior P.manifold)
    (hgi : ∀ v, g v ∈ (manifoldModel (2*k+1)).interior P.manifold)
    (hj0 : j 0 = y.1.1) (hg0 : g 0 = y.1.1) (C : (F₂ × F₁) →L[ℝ] F₂ × F₁) (hC : 0 < C.det)
    (hD : ∀ v, (show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from
        mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1)) g 0) v =
      (show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from
        mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1)) j 0) (C v))
    (hjinj : Injective (mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1)) j 0))
    (K : Set P.manifold) (hK : IsClosed K) (hyK : y.1.1 ∉ K) :
    ∃ (H : Isotopy P.manifold P.manifold) (Γ : C(I × Cover U P.map, Cover U P.map)),
      (∀ t, ContMDiff (manifoldModel (2*k+1)) (manifoldModel (2*k+1)) ∞ (H.slice t) ∧
        ContMDiff (manifoldModel (2*k+1)) (manifoldModel (2*k+1)) ∞ (H.slice t).symm) ∧
      ContMDiff ((𝓡∂ 1).prod (manifoldModel (2*k+1))) (manifoldModel (2*k+1)) ∞
        (fun q : I × P.manifold => H.slice q.1 q.2) ∧
      (∀ x, H.slice 0 x = x) ∧
      (∃ O : Set P.manifold, IsOpen O ∧ K ⊆ O ∧ ∀ t, ∀ x ∈ O, H.slice t x = x) ∧
      (∀ t x, (manifoldModel (2*k+1)).IsInteriorPoint x →
        (manifoldModel (2*k+1)).IsInteriorPoint (H.slice t x)) ∧
      (∀ t y, (Γ (t,y)).1.1 = H.slice t y.1.1) ∧ (∀ y, Γ (0,y) = y) ∧
      (∀ t (g : π) y, Γ (t,g • y) = g • Γ (t,y)) ∧
      (∀ᶠ v in 𝓝 0, H.slice 1 (j v) = g v) ∧ Γ (1,y) = y := by
  have cov : IsCoveringMap (Cover.base U P.map) :=
    (Even.Cover.isQuotientCoveringMap_base U P.map).isCoveringMap
  let jN (v : F₂ × F₁) : ManifoldInterior (manifoldModel (2*k+1)) P.manifold :=
    ManifoldInterior.mk (j v) (hji v)
  let gN (v : F₂ × F₁) : ManifoldInterior (manifoldModel (2*k+1)) P.manifold :=
    ManifoldInterior.mk (g v) (hgi v)
  have hjN (v) : ContMDiffAt 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2*k+1) → ℝ) ∞ jN v :=
    ManifoldInterior.contMDiffAt_iff_val.mpr (hj v)
  have hgN (v) : ContMDiffAt 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2*k+1) → ℝ) ∞ gN v :=
    ManifoldInterior.contMDiffAt_iff_val.mpr (hg v)
  have e0 : gN 0 = jN 0 := ManifoldInterior.val_injective (hg0.trans hj0.symm)
  let L (p : ManifoldInterior (manifoldModel (2*k+1)) P.manifold) :
      (Fin (2*k+1) → ℝ) →L[ℝ] (Fin (2*k+1) → ℝ) :=
    mfderiv 𝓘(ℝ, Fin (2*k+1) → ℝ) (manifoldModel (2*k+1)) ManifoldInterior.val p
  have hL (p) : Injective (L p) :=
    ((ManifoldInterior.isLocalDiffeomorphAt_val p).mfderivToContinuousLinearEquiv
      (by simp)).injective
  have hchain (φ : F₂ × F₁ → ManifoldInterior (manifoldModel (2*k+1)) P.manifold)
      (hφ : ContMDiffAt 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2*k+1) → ℝ) ∞ φ 0) (v : F₂ × F₁) :
      (show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1))
        (ManifoldInterior.val ∘ φ) 0) v =
      L (φ 0) ((show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from
        mfderiv 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2*k+1) → ℝ) φ 0) v) := by
    have h := mfderiv_comp (0 : F₂ × F₁)
      ((ManifoldInterior.isLocalDiffeomorphAt_val (φ 0)).contMDiffAt.mdifferentiableAt
        (by simp)) (hφ.mdifferentiableAt (by simp))
    exact DFunLike.congr_fun h v
  have hdim : Module.finrank ℝ (F₂ × F₁) = Module.finrank ℝ (Fin (2*k+1) → ℝ) := by
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,
      Module.finrank_fin_fun]
    omega
  have hgC (v : F₂ × F₁) : (show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from
        mfderiv 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2*k+1) → ℝ) gN 0) v =
      (show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from
        mfderiv 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2*k+1) → ℝ) jN 0) (C v) := by
    have h1 := hchain jN (hjN 0) (C v)
    have h2 := hchain gN (hgN 0) v
    refine hL (jN 0) ?_
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ (hD v)
    rw [← e0]
    exact h2.symm
  have hjd : Injective (mfderiv 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2*k+1) → ℝ) jN 0) := fun x y h => by
    refine hjinj ?_
    have h1 := hchain jN (hjN 0) x
    have h2 := hchain jN (hjN 0) y
    exact h1.trans ((congrArg (L (jN 0)) h).trans h2.symm)
  let V : Set (ManifoldInterior (manifoldModel (2*k+1)) P.manifold) :=
    ManifoldInterior.val ⁻¹' Kᶜ
  have hV : IsOpen V := hK.isOpen_compl.preimage ManifoldInterior.continuous_val
  let q := jN 0
  have hqV : q ∈ V := by
    intro h
    exact hyK (hj0 ▸ h)
  let c := chartAt (Fin (2*k+1) → ℝ) q
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (c.isOpen_inter_preimage_symm hV) (c q)
    ⟨c.map_source (mem_chart_source _ q),by
      change c.symm (c q) ∈ V
      rw [c.left_inv (mem_chart_source _ q)]
      exact hqV⟩
  let B : Set (ManifoldInterior (manifoldModel (2*k+1)) P.manifold) :=
    c.source ∩ c ⁻¹' ball (c q) ε
  have hB : IsOpen B := c.isOpen_inter_preimage isOpen_ball
  have hBV : B ⊆ V := fun y hy => by
    have h := (hball hy.2).2
    change c.symm (c y) ∈ V at h
    rwa [c.left_inv hy.1] at h
  have hqB : q ∈ B := ⟨mem_chart_source _ q,mem_ball_self hε⟩
  obtain ⟨F',hFs,hF0,hFc,hFB,hFg⟩ := exists_germ_move (EM := Fin (2*k+1) → ℝ)
    (V := F₂ × F₁) hdim (j := jN) (g := gN) (Eventually.of_forall hjN) (Eventually.of_forall hgN)
    hjd e0 C hC hgC hB hqB
  obtain ⟨H,Γ,hHs,hJ,hH0,hHv,hfix,hi,hΓb,hΓ0,hΓg⟩ :=
    exists_coverIsotopy (U := U) (m := 2*k) P.map F' hFs hF0 hFc
  have hqy : q.val = y.1.1 := hj0
  have hFq : F'.slice 1 q = q := by
    have h := mem_of_mem_nhds hFg
    exact h.trans e0
  have hBmap (s : I) (y) (hy : y ∈ B) : F'.slice s y ∈ B := by
    by_cases h : F'.slice s y = y
    · rwa [h]
    by_contra hc
    have h2 : F'.slice s (F'.slice s y) = F'.slice s y := by
      by_contra hne
      refine hc (hFB (subset_closure ⟨s,?_⟩))
      rw [hF0]
      exact hne
    exact h ((F'.slice s).injective h2)
  have hΓy : Γ (1,y) = y := by
    let δ : C(I,P.manifold) := ⟨fun s => (F'.slice s q).val,
      ManifoldInterior.continuous_val.comp (continuous_snd.comp
        (F'.toHomeomorph.continuous.comp (continuous_id.prodMk continuous_const)))⟩
    have hδq (s : I) : F'.slice s q ∈ B := hBmap s q hqB
    have hconv (ww : I × I) : (1 - (ww.1:ℝ)) • c (F'.slice ww.2 q) + (ww.1:ℝ) • c q ∈
        ball (c q) ε :=
      convex_ball (c q) ε (hδq ww.2).2 (mem_ball_self hε) (sub_nonneg.2 ww.1.2.2) ww.1.2.1
        (sub_add_cancel _ _)
    have hηc : Continuous fun ww : I × I =>
        (c.symm ((1 - (ww.1:ℝ)) • c (F'.slice ww.2 q) + (ww.1:ℝ) • c q)).val := by
      have h1 : Continuous fun ww : I × I => c (F'.slice ww.2 q) := by
        refine c.continuousOn.comp_continuous ?_ fun ww => (hδq ww.2).1
        exact continuous_snd.comp (F'.toHomeomorph.continuous.comp
          (continuous_snd.prodMk continuous_const))
      refine ManifoldInterior.continuous_val.comp (c.continuousOn_symm.comp_continuous
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul h1).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
        fun ww => (hball (hconv ww)).1)
    have hhom : δ.HomotopicRel (ContinuousMap.const I q.val) {0,1} := by
      refine ⟨{ toFun := fun ww => (c.symm ((1 - (ww.1:ℝ)) • c (F'.slice ww.2 q) +
                  (ww.1:ℝ) • c q)).val
                continuous_toFun := hηc
                map_zero_left := fun s => ?_
                map_one_left := fun s => ?_
                prop' := fun t s hs => ?_ }⟩
      · change (c.symm ((1 - ((0:I):ℝ)) • c (F'.slice s q) + ((0:I):ℝ) • c q)).val = _
        rw [Set.Icc.coe_zero,sub_zero,one_smul,zero_smul,add_zero,c.left_inv (hδq s).1]
        rfl
      · change (c.symm ((1 - ((1:I):ℝ)) • c (F'.slice s q) + ((1:I):ℝ) • c q)).val = q.val
        rw [Set.Icc.coe_one,sub_self,zero_smul,zero_add,one_smul,
          c.left_inv (mem_chart_source _ q)]
      · have h : F'.slice s q = q := by
          rcases hs with rfl | rfl
          · rw [hF0]
            rfl
          · exact hFq
        change (c.symm ((1 - (t:ℝ)) • c (F'.slice s q) + (t:ℝ) • c q)).val =
          (F'.slice s q).val
        rw [h,← add_smul,sub_add_cancel,one_smul,c.left_inv (mem_chart_source _ q)]
    let β : C(I, Cover U P.map) := ⟨fun s => Γ (s,y),
      Γ.continuous.comp (continuous_id.prodMk continuous_const)⟩
    exact lift_apply_one_eq cov β (ContinuousMap.const I y) (hΓ0 y) δ
      (ContinuousMap.const I q.val) (fun s => by
        change (Γ (s,y)).1.1 = (F'.slice s q).val
        rw [hΓb,← hqy]
        exact hHv s q) (fun _ => hqy.symm) hhom
  have hO : K ⊆ (ManifoldInterior.val '' F'.support)ᶜ := by
    rintro x hx ⟨p,hp,rfl⟩
    exact hBV (hFB hp) hx
  refine ⟨H,Γ,hHs,hJ,hH0,⟨_,(hFc.image ManifoldInterior.continuous_val).isClosed.isOpen_compl,
    hO,fun t x hx => hfix t x hx⟩,hi,hΓb,hΓ0,hΓg,?_,hΓy⟩
  · filter_upwards [hFg] with v hv
    exact (hHv 1 (jN v)).trans (congrArg ManifoldInterior.val hv)


end Novikov.WallSurgery.Odd
