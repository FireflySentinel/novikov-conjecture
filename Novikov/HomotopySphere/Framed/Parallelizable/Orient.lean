module

public import Novikov.HomotopySphere.PontryaginThom
public import Novikov.HomotopySphere.Framed.Orientation
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel IsSmoothOpenEmbedding)

def appendEquiv (n k : ℕ) : ((Fin n → ℝ) × (Fin k → ℝ)) ≃L[ℝ] (Fin (n + k) → ℝ) :=
  ((LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin k) ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)).toContinuousLinearEquiv

theorem appendEquiv_apply {n k : ℕ} (a : Fin n → ℝ) (b : Fin k → ℝ) :
    appendEquiv n k (a, b) = Fin.append a b := by
  funext i
  change Sum.elim a b (finSumFinEquiv.symm i) = Fin.append a b i
  induction i using Fin.addCases with
  | left i => rw [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Fin.append_left]
  | right i => rw [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, Fin.append_right]

theorem appendEquiv_symm_apply {n k : ℕ} (w : Fin (n + k) → ℝ) :
    (appendEquiv n k).symm w =
      (fun i => w (Fin.castAdd k i), fun j => w (Fin.natAdd n j)) := by
  apply (appendEquiv n k).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, appendEquiv_apply]
  exact (Fin.append_castAdd_natAdd (f := w)).symm

def coordinateReflection (m : ℕ) [NeZero m] : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    if i = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ

theorem det_coordinateReflection (m : ℕ) [NeZero m] :
    (coordinateReflection m : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)).det = -1 := by
  have h : LinearMap.toMatrix' (coordinateReflection m : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)).toLinearMap =
      Matrix.diagonal fun i => if i = 0 then (-1 : ℝ) else 1 := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    change (if i = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ)
      ((Pi.single j 1 : Fin m → ℝ) i) = _
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same, ite_eq_left rfl]
      split_ifs <;> rfl
    · rw [Pi.single_eq_of_ne hij, ite_eq_right hij, map_zero]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', h, Matrix.det_diagonal,
    Finset.prod_ite_eq' Finset.univ (0 : Fin m) fun _ => (-1 : ℝ)]
  exact ite_eq_left (Finset.mem_univ _)

theorem det_conj_prodMap_id {n k : ℕ} (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (B : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) :
    ((appendEquiv n k : ((Fin n → ℝ) × (Fin k → ℝ)) →L[ℝ] (Fin (n + k) → ℝ)).comp
      ((A.prodMap B).comp ((appendEquiv n k).symm :
        (Fin (n + k) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)))).det = A.det * B.det := by
  refine (LinearMap.det_conj (A.toLinearMap.prodMap B.toLinearMap)
    (appendEquiv n k).toLinearEquiv).trans ?_
  exact LinearMap.det_prodMap _ _

variable {n k : ℕ} (M : OrientedHomotopySphere.{u} n)

theorem OrientedHomotopySphere.pathConnectedSpace (hn : 1 ≤ n) : PathConnectedSpace M.space := by
  obtain ⟨e⟩ := M.homotopyEquivSphere
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ (by omega : 0 < n)
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
  obtain ⟨H⟩ := e.left_inv
  have hx : ∀ x : M.space, Joined (e.invFun (e.toFun x)) x := fun x =>
    ⟨(H.evalAt x).cast rfl rfl⟩
  refine ⟨⟨e.invFun (Classical.arbitrary _)⟩, fun x y => ?_⟩
  exact (hx x).symm.trans
    (((PathConnectedSpace.joined (e.toFun x) (e.toFun y)).map e.invFun.continuous).trans (hx y))

theorem mem_maximalAtlas_restr_trans
    {φ : OpenPartialHomeomorph M.space (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (r : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    (φ.trans (OpenPartialHomeomorph.ofSet U hU)).trans
        r.toHomeomorph.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas (closedModel n) ∞ M.space := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · refine r.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hφ).mono fun x hx => ?_)
    exact hx.1.1
  · refine ((contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
      (r.symm.contDiff.contMDiff.contMDiffOn (s := r.symm ⁻¹' φ.target)) Subset.rfl).mono
      fun y hy => ?_
    simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target] at hy
    exact hy.2.2

variable {M}

theorem contDiffOn_tubeInChart_of_maximalAtlas
    {tube : M.space × (Fin k → ℝ) → (Fin (n + k) → ℝ)}
    (h : IsSmoothOpenEmbedding ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, Fin (n + k) → ℝ) tube)
    {φ : OpenPartialHomeomorph M.space (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space) :
    ContDiffOn ℝ ∞ (tubeInChart tube φ) {w | ((appendEquiv n k).symm w).1 ∈ φ.target} := by
  refine contMDiffOn_iff_contDiffOn.mp ?_
  have e : tubeInChart tube φ = tube ∘ fun w =>
      (φ.symm ((appendEquiv n k).symm w).1, ((appendEquiv n k).symm w).2) := by
    funext w
    rw [comp_apply, appendEquiv_symm_apply]
    rfl
  rw [e]
  refine h.isLocalDiffeomorph.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin k → ℝ)).comp
        ((appendEquiv n k).symm : (Fin (n + k) → ℝ) →L[ℝ]
          (Fin n → ℝ) × (Fin k → ℝ))).contDiff.contMDiff.contMDiffOn fun _ hw => hw
  · exact ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin k → ℝ)).comp
      ((appendEquiv n k).symm : (Fin (n + k) → ℝ) →L[ℝ]
        (Fin n → ℝ) × (Fin k → ℝ))).contDiff.contMDiff.contMDiffOn

theorem isOpen_tubeDomain (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) :
    IsOpen {w : Fin (n + k) → ℝ | ((appendEquiv n k).symm w).1 ∈ φ.target} :=
  φ.open_target.preimage (continuous_fst.comp (appendEquiv n k).symm.continuous)

theorem det_fderiv_tubeInChart_ne_zero {tube : M.space × (Fin k → ℝ) → (Fin (n + k) → ℝ)}
    (h : IsSmoothOpenEmbedding ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, Fin (n + k) → ℝ) tube)
    {φ : OpenPartialHomeomorph M.space (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space) {x : M.space}
    (hx : x ∈ φ.source) :
    (fderiv ℝ (tubeInChart tube φ) (appendEquiv n k (φ x, 0))).det ≠ 0 := by
  set w₀ := appendEquiv n k (φ x, 0) with hw₀
  have hs : (appendEquiv n k).symm w₀ = (φ x, 0) := (appendEquiv n k).symm_apply_apply _
  have hw₀m : w₀ ∈ {w : Fin (n + k) → ℝ | ((appendEquiv n k).symm w).1 ∈ φ.target} := by
    change ((appendEquiv n k).symm w₀).1 ∈ φ.target
    rw [hs]
    exact φ.map_source hx
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hg : DifferentiableAt ℝ (tubeInChart tube φ) w₀ :=
    ((contDiffOn_tubeInChart_of_maximalAtlas h hφ).contDiffAt
      ((isOpen_tubeDomain φ).mem_nhds hw₀m)).differentiableAt h1
  have hL := h.isLocalDiffeomorph (x, 0)
  set G : (Fin (n + k) → ℝ) → (Fin (n + k) → ℝ) := fun y =>
    appendEquiv n k (φ (hL.localInverse y).1, (hL.localInverse y).2) with hG
  have hpair : ∀ w, tubeInChart tube φ w =
      tube (φ.symm ((appendEquiv n k).symm w).1, ((appendEquiv n k).symm w).2) := by
    intro w
    rw [appendEquiv_symm_apply]
    rfl
  have hval : tubeInChart tube φ w₀ = tube (x, 0) := by
    rw [hpair, hs, φ.left_inv hx]
  have hinv : hL.localInverse (tube (x, 0)) = (x, 0) :=
    hL.localInverse_left_inv hL.localInverse_mem_target
  have hGd : DifferentiableAt ℝ G (tubeInChart tube φ w₀) := by
    rw [hval]
    have hi := hL.contMDiffAt_localInverse
    have hφd : ContMDiffAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ φ
        (hL.localInverse (tube (x, 0))).1 := by
      rw [hinv]
      exact (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hx)
    have ha : ContDiffAt ℝ ∞ (fun y => φ (hL.localInverse y).1) (tube (x, 0)) :=
      (hφd.comp (tube (x, 0)) (contMDiffAt_fst.comp (tube (x, 0)) hi)).contDiffAt
    have hb : ContDiffAt ℝ ∞ (fun y => (hL.localInverse y).2) (tube (x, 0)) :=
      (contMDiffAt_snd.comp (tube (x, 0)) hi).contDiffAt
    exact ((appendEquiv n k).differentiableAt).comp _
      ((ha.differentiableAt h1).prodMk (hb.differentiableAt h1))
  have hcont : ContinuousAt (fun w => (φ.symm ((appendEquiv n k).symm w).1,
      ((appendEquiv n k).symm w).2)) w₀ := by
    refine ContinuousAt.prodMk ?_
      (continuous_snd.comp (appendEquiv n k).symm.continuous).continuousAt
    refine ContinuousAt.comp (g := φ.symm) ?_
      (continuous_fst.comp (appendEquiv n k).symm.continuous).continuousAt
    exact φ.continuousAt_symm hw₀m
  have hid : G ∘ tubeInChart tube φ =ᶠ[𝓝 w₀] id := by
    have h2 : ∀ᶠ w in 𝓝 w₀, (φ.symm ((appendEquiv n k).symm w).1,
        ((appendEquiv n k).symm w).2) ∈ hL.localInverse.target := by
      refine hcont.preimage_mem_nhds (hL.localInverse.open_target.mem_nhds ?_)
      rw [hs, φ.left_inv hx]
      exact hL.localInverse_mem_target
    filter_upwards [h2, (isOpen_tubeDomain φ).mem_nhds hw₀m] with w hw hw'
    change G (tubeInChart tube φ w) = w
    rw [hG, hpair]
    dsimp only
    rw [hL.localInverse_left_inv hw, φ.right_inv hw']
    exact (appendEquiv n k).apply_symm_apply w
  have hc := fderiv_comp w₀ hGd hg
  rw [hid.fderiv_eq, fderiv_id] at hc
  have hd := congrArg LinearMap.det (congrArg ContinuousLinearMap.toLinearMap hc)
  rw [ContinuousLinearMap.coe_id, LinearMap.det_id, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp] at hd
  intro h0
  change LinearMap.det (fderiv ℝ (tubeInChart tube φ) w₀).toLinearMap = 0 at h0
  rw [h0, mul_zero] at hd
  exact one_ne_zero hd

theorem det_fderiv_tubeInChart_pos_iff {tube : M.space × (Fin k → ℝ) → (Fin (n + k) → ℝ)}
    (h : IsSmoothOpenEmbedding ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, Fin (n + k) → ℝ) tube)
    {φ ψ : OpenPartialHomeomorph M.space (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space)
    (hψ : ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space)
    (hpφ : IsPositiveChart M φ) (hpψ : IsPositiveChart M ψ) {x : M.space} (hx : x ∈ φ.source)
    (hx' : x ∈ ψ.source) :
    0 < (fderiv ℝ (tubeInChart tube φ) (appendEquiv n k (φ x, 0))).det ↔
      0 < (fderiv ℝ (tubeInChart tube ψ) (appendEquiv n k (ψ x, 0))).det := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have htrans : ∀ (α β : OpenPartialHomeomorph M.space (Fin n → ℝ)),
      α ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space →
      β ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space → x ∈ α.source → x ∈ β.source →
      DifferentiableAt ℝ (α.symm.trans β) (α x) := by
    intro α β hα hβ ha hb
    have hm : ContMDiffOn (closedModel n) (closedModel n) ∞ (α.symm.trans β)
        (α.symm.trans β).source :=
      (contMDiffOn_of_mem_maximalAtlas hβ).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hα).mono fun _ hz => hz.1) fun _ hz => hz.2
    have hmem : α x ∈ (α.symm.trans β).source := by
      refine ⟨α.map_source ha, ?_⟩
      change α.symm (α x) ∈ β.source
      rwa [α.left_inv ha]
    exact ((contMDiffOn_iff_contDiffOn.mp hm).contDiffAt
      ((α.symm.trans β).open_source.mem_nhds hmem)).differentiableAt h1
  set D := fderiv ℝ (φ.symm.trans ψ) (φ x) with hD
  set D' := fderiv ℝ (ψ.symm.trans φ) (ψ x) with hD'
  have hval : (φ.symm.trans ψ) (φ x) = ψ x := congrArg ψ (φ.left_inv hx)
  have hdet : D.det ≠ 0 := by
    have hid : (ψ.symm.trans φ) ∘ (φ.symm.trans ψ) =ᶠ[𝓝 (φ x)] id := by
      have a1 : ∀ᶠ z in 𝓝 (φ x), z ∈ φ.target :=
        φ.open_target.mem_nhds (φ.map_source hx)
      have a2 : ∀ᶠ z in 𝓝 (φ x), φ.symm z ∈ ψ.source :=
        (φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds
          (by rw [φ.left_inv hx]; exact ψ.open_source.mem_nhds hx')
      filter_upwards [a1, a2] with z hz hz'
      change φ (ψ.symm (ψ (φ.symm z))) = z
      rw [ψ.left_inv hz', φ.right_inv hz]
    have hc := fderiv_comp (φ x) (g := ψ.symm.trans φ) (f := φ.symm.trans ψ)
      (by rw [hval]; exact htrans ψ φ hψ hφ hx' hx) (htrans φ ψ hφ hψ hx hx')
    rw [hid.fderiv_eq, fderiv_id, hval] at hc
    have hd := congrArg LinearMap.det (congrArg ContinuousLinearMap.toLinearMap hc)
    rw [ContinuousLinearMap.coe_id, LinearMap.det_id, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at hd
    intro h0
    change LinearMap.det D.toLinearMap = 0 at h0
    rw [h0, mul_zero] at hd
    exact one_ne_zero hd
  have hpos : 0 < D.det := det_pos_of_isPositiveChart hpφ hpψ x hx hx' hdet
  set L : (Fin (n + k) → ℝ) → (Fin (n + k) → ℝ) := fun w =>
    appendEquiv n k ((φ.symm.trans ψ) ((appendEquiv n k).symm w).1,
      ((appendEquiv n k).symm w).2) with hL
  set w₀ := appendEquiv n k (φ x, 0) with hw₀
  have hs : (appendEquiv n k).symm w₀ = (φ x, 0) := (appendEquiv n k).symm_apply_apply _
  have hLw : L w₀ = appendEquiv n k (ψ x, 0) := by
    change appendEquiv n k ((φ.symm.trans ψ) ((appendEquiv n k).symm w₀).1,
      ((appendEquiv n k).symm w₀).2) = _
    rw [hs, hval]
  have hLd : HasFDerivAt L ((appendEquiv n k : ((Fin n → ℝ) × (Fin k → ℝ)) →L[ℝ]
      (Fin (n + k) → ℝ)).comp ((D.prodMap (ContinuousLinearMap.id ℝ (Fin k → ℝ))).comp
      ((appendEquiv n k).symm : (Fin (n + k) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)))) w₀ := by
    refine (appendEquiv n k : ((Fin n → ℝ) × (Fin k → ℝ)) →L[ℝ]
      (Fin (n + k) → ℝ)).hasFDerivAt.comp w₀ ?_
    have hbase : HasFDerivAt (φ.symm.trans ψ) D ((appendEquiv n k).symm w₀).1 := by
      rw [hs]
      exact (htrans φ ψ hφ hψ hx hx').hasFDerivAt
    exact (hbase.prodMap ((appendEquiv n k).symm w₀)
      (hasFDerivAt_id _)).comp w₀ ((appendEquiv n k).symm : (Fin (n + k) → ℝ) →L[ℝ]
        (Fin n → ℝ) × (Fin k → ℝ)).hasFDerivAt
  have heq : tubeInChart tube φ =ᶠ[𝓝 w₀] tubeInChart tube ψ ∘ L := by
    have a1 : ∀ᶠ w in 𝓝 w₀, ((appendEquiv n k).symm w).1 ∈ φ.target := by
      refine (isOpen_tubeDomain φ).mem_nhds ?_
      change ((appendEquiv n k).symm w₀).1 ∈ φ.target
      rw [hs]
      exact φ.map_source hx
    have a2 : ∀ᶠ w in 𝓝 w₀, φ.symm ((appendEquiv n k).symm w).1 ∈ ψ.source := by
      have hc : ContinuousAt (fun w => φ.symm ((appendEquiv n k).symm w).1) w₀ := by
        refine ContinuousAt.comp (g := φ.symm) ?_
          (continuous_fst.comp (appendEquiv n k).symm.continuous).continuousAt
        rw [hs]
        exact φ.continuousAt_symm (φ.map_source hx)
      refine hc.preimage_mem_nhds (ψ.open_source.mem_nhds ?_)
      rw [hs, φ.left_inv hx]
      exact hx'
    filter_upwards [a1, a2] with w hw hw'
    have e : ∀ (α : OpenPartialHomeomorph M.space (Fin n → ℝ)) (v : Fin (n + k) → ℝ),
        tubeInChart tube α v =
          tube (α.symm ((appendEquiv n k).symm v).1, ((appendEquiv n k).symm v).2) := by
      intro α v
      rw [appendEquiv_symm_apply]
      rfl
    have hs' : (appendEquiv n k).symm (L w) =
        ((φ.symm.trans ψ) ((appendEquiv n k).symm w).1, ((appendEquiv n k).symm w).2) :=
      (appendEquiv n k).symm_apply_apply _
    rw [comp_apply, e, e, hs']
    change _ = tube (ψ.symm (ψ (φ.symm ((appendEquiv n k).symm w).1)), _)
    rw [ψ.left_inv hw']
  have hg : DifferentiableAt ℝ (tubeInChart tube ψ) (L w₀) := by
    rw [hLw]
    refine ((contDiffOn_tubeInChart_of_maximalAtlas h hψ).contDiffAt
      ((isOpen_tubeDomain ψ).mem_nhds ?_)).differentiableAt h1
    change ((appendEquiv n k).symm (appendEquiv n k (ψ x, 0))).1 ∈ ψ.target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ψ.map_source hx'
  have hc := (hg.hasFDerivAt.comp w₀ hLd).fderiv
  rw [heq.fderiv_eq, hc, hLw]
  have hd : ∀ A B : (Fin (n + k) → ℝ) →L[ℝ] (Fin (n + k) → ℝ),
      (A.comp B).det = A.det * B.det := fun A B => LinearMap.det_comp _ _
  rw [hd, det_conj_prodMap_id, show (ContinuousLinearMap.id ℝ (Fin k → ℝ)).det = 1 from
    LinearMap.det_id, mul_one]
  exact mul_pos_iff_of_pos_right hpos

variable (M)

theorem exists_framedEmbedding_of_isSmoothOpenEmbedding (hn : 1 ≤ n) (hk : 1 ≤ k)
    (tube : M.space × (Fin k → ℝ) → (Fin (n + k) → ℝ))
    (h : IsSmoothOpenEmbedding ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, Fin (n + k) → ℝ) tube) :
    ∃ (G : FramedEmbedding M k) (r : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)),
      ∀ p, G.tube p = tube (p.1, r p.2) := by
  have : NeZero k := ⟨by omega⟩
  have := M.pathConnectedSpace hn
  choose φ hφ hxφ _ hpos using fun x => exists_isPositiveChart hn M x
  set d : M.space → ℝ := fun x =>
    (fderiv ℝ (tubeInChart tube (φ x)) (appendEquiv n k (φ x x, 0))).det with hd
  have hd0 : ∀ x, d x ≠ 0 := fun x => det_fderiv_tubeInChart_ne_zero h (hφ x) (hxφ x)
  have hlc : IsLocallyConstant fun x => decide (0 < d x) := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.mpr fun x => ?_
    set e : M.space → ℝ := fun y =>
      (fderiv ℝ (tubeInChart tube (φ x)) (appendEquiv n k (φ x y, 0))).det with he
    have hec : ContinuousOn e (φ x).source := by
      have h1 : ContinuousOn (fderiv ℝ (tubeInChart tube (φ x)))
          {w | ((appendEquiv n k).symm w).1 ∈ (φ x).target} :=
        (contDiffOn_tubeInChart_of_maximalAtlas h (hφ x)).continuousOn_fderiv_of_isOpen
          (isOpen_tubeDomain (φ x)) (mod_cast le_top)
      have h2 : ContinuousOn (fun y => appendEquiv n k (φ x y, 0)) (φ x).source :=
        (appendEquiv n k).continuous.comp_continuousOn
          ((φ x).continuousOn.prodMk continuousOn_const)
      refine ContinuousLinearMap.continuous_det.comp_continuousOn (h1.comp h2 fun y hy => ?_)
      change ((appendEquiv n k).symm (appendEquiv n k (φ x y, 0))).1 ∈ (φ x).target
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (φ x).map_source hy
    have hec' : ContinuousAt e x := hec.continuousAt ((φ x).open_source.mem_nhds (hxφ x))
    have he0 : e x ≠ 0 := hd0 x
    have hsign : ∀ᶠ y in 𝓝 x, (0 < e y ↔ 0 < e x) := by
      rcases lt_or_gt_of_ne he0 with hneg | hp
      · filter_upwards [hec'.eventually (eventually_lt_nhds hneg)] with y hy
        exact iff_of_false (not_lt.mpr hy.le) (not_lt.mpr hneg.le)
      · filter_upwards [hec'.eventually (eventually_gt_nhds hp)] with y hy
        exact iff_of_true hy hp
    filter_upwards [hsign, (φ x).open_source.mem_nhds (hxφ x)] with y hy hys
    refine decide_eq_decide.mpr ?_
    exact (det_fderiv_tubeInChart_pos_iff h (hφ y) (hφ x) (hpos y) (hpos x) (hxφ y) hys).trans hy
  have happ : ∀ x, Fin.append (φ x x) (0 : Fin k → ℝ) = appendEquiv n k (φ x x, 0) := fun x =>
    (appendEquiv_apply _ _).symm
  obtain ⟨x₀⟩ : Nonempty M.space := PathConnectedSpace.nonempty
  have hconst : ∀ x, (0 < d x ↔ 0 < d x₀) := fun x =>
    decide_eq_decide.mp (hlc.apply_eq_of_preconnectedSpace x x₀)
  by_cases h0 : 0 < d x₀
  · refine ⟨⟨tube, h, fun x => ⟨φ x, hφ x, hxφ x, hpos x, ?_⟩⟩,
      ContinuousLinearEquiv.refl ℝ _, fun _ => rfl⟩
    rw [happ]
    exact (hconst x).mpr h0
  set R : ((Fin n → ℝ) × (Fin k → ℝ)) ≃L[ℝ] ((Fin n → ℝ) × (Fin k → ℝ)) :=
    (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).prodCongr (coordinateReflection k) with hR
  set r : (Fin k → ℝ) ≃ₘ⟮𝓘(ℝ, Fin k → ℝ), 𝓘(ℝ, Fin k → ℝ)⟯ (Fin k → ℝ) :=
    (coordinateReflection k).toDiffeomorph with hr
  set tube' : M.space × (Fin k → ℝ) → (Fin (n + k) → ℝ) := tube ∘ Prod.map id r with ht'
  have h' : IsSmoothOpenEmbedding ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, Fin (n + k) → ℝ) tube' := by
    set ρ := (Diffeomorph.refl (closedModel n) M.space ∞).prodCongr r with hρ
    have e : tube' = tube ∘ ρ := rfl
    refine ⟨?_, fun p => ?_⟩
    · rw [e]
      exact h.isOpenEmbedding.comp ρ.toHomeomorph.isOpenEmbedding
    · rw [e]
      exact IsLocalDiffeomorphAt.comp (hf := ρ.isLocalDiffeomorph p)
        (hg := h.isLocalDiffeomorph (ρ p))
  refine ⟨⟨tube', h', fun x => ⟨φ x, hφ x, hxφ x, hpos x, ?_⟩⟩, coordinateReflection k,
    fun _ => rfl⟩
  rw [happ]
  set w₀ := appendEquiv n k (φ x x, 0) with hw₀
  set A : (Fin (n + k) → ℝ) →L[ℝ] (Fin (n + k) → ℝ) :=
    (appendEquiv n k : ((Fin n → ℝ) × (Fin k → ℝ)) →L[ℝ] (Fin (n + k) → ℝ)).comp
      (((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap
        (coordinateReflection k : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ))).comp
      ((appendEquiv n k).symm : (Fin (n + k) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ))) with hA
  have hs : (appendEquiv n k).symm w₀ = (φ x x, 0) := (appendEquiv n k).symm_apply_apply _
  have hAw : A w₀ = w₀ := by
    change appendEquiv n k (((appendEquiv n k).symm w₀).1,
      coordinateReflection k ((appendEquiv n k).symm w₀).2) = w₀
    rw [hs, map_zero]
  have e : tubeInChart tube' (φ x) = tubeInChart tube (φ x) ∘ A := by
    funext w
    have e1 : ∀ (t : M.space × (Fin k → ℝ) → (Fin (n + k) → ℝ)) (v : Fin (n + k) → ℝ),
        tubeInChart t (φ x) v =
          t ((φ x).symm ((appendEquiv n k).symm v).1, ((appendEquiv n k).symm v).2) := by
      intro t v
      rw [appendEquiv_symm_apply]
      rfl
    have e2 : (appendEquiv n k).symm (A w) = (((appendEquiv n k).symm w).1,
        coordinateReflection k ((appendEquiv n k).symm w).2) :=
      (appendEquiv n k).symm_apply_apply _
    rw [comp_apply, e1, e1, e2]
    rfl
  have hg : DifferentiableAt ℝ (tubeInChart tube (φ x)) (A w₀) := by
    rw [hAw]
    refine ((contDiffOn_tubeInChart_of_maximalAtlas h (hφ x)).contDiffAt
      ((isOpen_tubeDomain (φ x)).mem_nhds ?_)).differentiableAt (by simp)
    change ((appendEquiv n k).symm w₀).1 ∈ (φ x).target
    rw [hs]
    exact (φ x).map_source (hxφ x)
  rw [e, fderiv_comp w₀ hg A.differentiableAt, A.fderiv, hAw]
  have hdc : ∀ B C : (Fin (n + k) → ℝ) →L[ℝ] (Fin (n + k) → ℝ),
      (B.comp C).det = B.det * C.det := fun B C => LinearMap.det_comp _ _
  rw [hdc, hA, det_conj_prodMap_id, det_coordinateReflection,
    show (ContinuousLinearMap.id ℝ (Fin n → ℝ)).det = 1 from LinearMap.det_id, one_mul]
  have hneg : d x < 0 := lt_of_le_of_ne (not_lt.mp fun hp => h0 ((hconst x).mp hp)) (hd0 x)
  change 0 < d x * -1
  linarith

end Novikov.HomotopySphere
