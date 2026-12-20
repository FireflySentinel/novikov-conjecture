module

public import Novikov.RegularZeroSet
public import Novikov.NormalOrientation
public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

noncomputable section

open Set Function Module Filter Matrix
open scoped ContDiff Topology Manifold

namespace Novikov

def frameCoordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q k : ℕ}
    (A : Matrix (Fin q) (Fin k) ℝ) (D : E →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    E →L[ℝ] (Fin k → ℝ) :=
  (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap.comp ((frameMap A.transpose).comp D)

theorem continuousOn_det_normalMatrix {P : Type*} [TopologicalSpace P] {n N k : ℕ}
    (hN : N = n + k) {s : Set P} {D : P → (Fin n → ℝ) →L[ℝ] (Fin N → ℝ)}
    {A : P → Matrix (Fin N) (Fin k) ℝ} (hD : ContinuousOn D s) (hA : ContinuousOn A s) :
    ContinuousOn (fun p => (normalMatrix hN (D p) (A p)).det) s := by
  have h : ContinuousOn (fun p => normalMatrix hN (D p) (A p)) s := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    unfold normalMatrix
    simp only [submatrix_apply, id_eq]
    cases splitIndex hN j with
    | inl l =>
      simp only [fromCols_apply_inl, LinearMap.toMatrix'_apply]
      exact (continuous_apply i).comp_continuousOn (hD.clm_apply continuousOn_const)
    | inr l =>
      simp only [fromCols_apply_inr]
      exact ((continuous_apply l).comp (continuous_apply i)).comp_continuousOn hA
  exact continuous_id.matrix_det.comp_continuousOn h

namespace RegularSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q n k : ℕ}
  (S : RegularSection E (EuclideanSpace ℝ (Fin q)) n k) (L : (Fin (n + k) → ℝ) ≃L[ℝ] E)

def chartTangent (e : OpenPartialHomeomorph S.ZeroSet (Fin n → ℝ)) (z : S.ZeroSet) :
    (Fin n → ℝ) →L[ℝ] (Fin (n + k) → ℝ) :=
  L.symm.toContinuousLinearMap.comp (fderiv ℝ (Subtype.val ∘ e.symm) (e z))

def frameDerivative (z : S.ZeroSet) (A : Matrix (Fin q) (Fin k) ℝ) :
    (Fin (n + k) → ℝ) →L[ℝ] (Fin k → ℝ) :=
  frameCoordinates A ((fderiv ℝ S.value z.1).comp L.toContinuousLinearMap)

def orientationBlock (e : OpenPartialHomeomorph S.ZeroSet (Fin n → ℝ)) (z : S.ZeroSet)
    (A : Matrix (Fin q) (Fin k) ℝ) : Matrix (Fin (n + k)) (Fin (n + k)) ℝ :=
  normalMatrix rfl (S.chartTangent L e z)
    (LinearMap.toMatrix' (S.frameDerivative L z A).toLinearMap).transpose

omit [FiniteDimensional ℝ E] in
theorem frameDerivative_mul (z : S.ZeroSet) (A : Matrix (Fin q) (Fin k) ℝ)
    (g : Matrix (Fin k) (Fin k) ℝ) :
    (LinearMap.toMatrix' (S.frameDerivative L z (A * g)).toLinearMap).transpose =
      (LinearMap.toMatrix' (S.frameDerivative L z A).toLinearMap).transpose * g := by
  have h : (S.frameDerivative L z (A * g)).toLinearMap =
      (Matrix.toLin' g.transpose).comp (S.frameDerivative L z A).toLinearMap := by
    refine LinearMap.ext fun u => ?_
    change (frameMap (A * g).transpose (fderiv ℝ S.value z.1 (L u))).ofLp =
      g.transpose *ᵥ (frameMap A.transpose (fderiv ℝ S.value z.1 (L u))).ofLp
    rw [transpose_mul, frameMap_mul]
    rfl
  rw [h, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', transpose_mul, transpose_transpose]

omit [FiniteDimensional ℝ E] in
theorem det_orientationBlock_mul (e : OpenPartialHomeomorph S.ZeroSet (Fin n → ℝ))
    (z : S.ZeroSet) (A : Matrix (Fin q) (Fin k) ℝ) (g : Matrix (Fin k) (Fin k) ℝ) :
    (S.orientationBlock L e z (A * g)).det = (S.orientationBlock L e z A).det * g.det := by
  unfold orientationBlock
  rw [S.frameDerivative_mul L, det_normalMatrix_mul]

theorem contDiffOn_val_chart {e : OpenPartialHomeomorph S.ZeroSet (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ S.ZeroSet) :
    ContDiffOn ℝ ∞ (Subtype.val ∘ e.symm) e.target :=
  contMDiffOn_iff_contDiffOn.mp
    (S.contMDiff_val.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))

theorem chartTangent_injective {e : OpenPartialHomeomorph S.ZeroSet (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ S.ZeroSet) {z : S.ZeroSet}
    (hz : z ∈ e.source) : Injective (S.chartTangent L e z) := by
  have hc : S.zeroChart z ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ S.ZeroSet :=
    IsManifold.subset_maximalAtlas (mem_range_self z)
  have hzc : z ∈ (S.zeroChart z).source := S.mem_localChart_source z
  have hv := ((S.contDiffOn_val_chart he).contDiffAt
    (e.open_target.mem_nhds (e.map_source hz))).differentiableAt (by simp)
  have hb : e.symm (e z) = z := e.left_inv hz
  have htr : ContDiffAt ℝ ∞ (S.zeroChart z ∘ e.symm) (e z) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
        ((S.zeroChart z).open_source.mem_nhds (hb.symm ▸ hzc))).comp (e z)
          ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hz))))
  have hinv : ContDiffAt ℝ ∞ (e ∘ (S.zeroChart z).symm) (S.zeroChart z z) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
        (e.open_source.mem_nhds (((S.zeroChart z).left_inv hzc).symm ▸ hz))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
            ((S.zeroChart z).open_target.mem_nhds ((S.zeroChart z).map_source hzc))))
  have hval : (S.zeroChart z ∘ e.symm) (e z) = S.zeroChart z z := congrArg (S.zeroChart z) hb
  have h₁ := (htr.differentiableAt (by simp)).hasFDerivAt
  have h₂ := (hval.symm ▸ (hinv.differentiableAt (by simp)).hasFDerivAt).comp (e z) h₁
  have hid : (e ∘ (S.zeroChart z).symm) ∘ (S.zeroChart z ∘ e.symm) =ᶠ[𝓝 (e z)] id := by
    have hcont : ContinuousAt e.symm (e z) := e.continuousAt_symm (e.map_source hz)
    have hmem : (S.zeroChart z).source ∈ 𝓝 (e.symm (e z)) :=
      (S.zeroChart z).open_source.mem_nhds (hb.symm ▸ hzc)
    filter_upwards [hcont.preimage_mem_nhds hmem, e.open_target.mem_nhds (e.map_source hz)]
      with u hu hu'
    change e ((S.zeroChart z).symm (S.zeroChart z (e.symm u))) = u
    rw [(S.zeroChart z).left_inv hu, e.right_inv hu']
  have h₃ := (h₂.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id (e z))
  have hch : HasFDerivAt (fun x => (S.chartMap z x).2)
      (fderiv ℝ (fun x => (S.chartMap z x).2) z.1) ((Subtype.val ∘ e.symm) (e z)) := by
    have h := (((S.contDiffOn_chartMap z).contDiffAt
      (S.isOpen_domain.mem_nhds z.2.1)).snd.differentiableAt (by simp)).hasFDerivAt
    rw [show (Subtype.val ∘ e.symm) (e z) = z.1 from congrArg Subtype.val hb]
    exact h
  have h₄ : HasFDerivAt (S.zeroChart z ∘ e.symm)
      ((fderiv ℝ (fun x => (S.chartMap z x).2) z.1).comp
        (fderiv ℝ (Subtype.val ∘ e.symm) (e z))) (e z) :=
    hch.comp (e z) hv.hasFDerivAt
  have hinj : Injective (fderiv ℝ (Subtype.val ∘ e.symm) (e z)) := by
    intro a b hab
    have h (c : Fin n → ℝ) := DFunLike.congr_fun h₃ c
    have hd : fderiv ℝ (S.zeroChart z ∘ e.symm) (e z) a =
        fderiv ℝ (S.zeroChart z ∘ e.symm) (e z) b := by
      rw [h₄.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]
    have ha := h a
    have hb' := h b
    rw [ContinuousLinearMap.comp_apply] at ha hb'
    rw [hd] at ha
    exact ha.symm.trans hb'
  exact L.symm.injective.comp hinj

theorem frameDerivative_chartTangent {e : OpenPartialHomeomorph S.ZeroSet (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ S.ZeroSet) {z : S.ZeroSet}
    (hz : z ∈ e.source) (A : Matrix (Fin q) (Fin k) ℝ) (a : Fin n → ℝ) :
    S.frameDerivative L z A (S.chartTangent L e z a) = 0 := by
  have hb : (Subtype.val ∘ e.symm) (e z) = z.1 := congrArg Subtype.val (e.left_inv hz)
  have hv := (((S.contDiffOn_val_chart he).contDiffAt
    (e.open_target.mem_nhds (e.map_source hz))).differentiableAt (by simp)).hasFDerivAt
  have hs := (S.differentiableAt_value z.2.1).hasFDerivAt
  rw [← hb] at hs
  have h := hs.comp (e z) hv
  have h0 : S.value ∘ (Subtype.val ∘ e.symm) = fun _ => 0 := funext fun u => (e.symm u).2.2
  rw [h0] at h
  have h' := DFunLike.congr_fun (h.unique (hasFDerivAt_const 0 (e z))) a
  rw [hb] at h'
  change fderiv ℝ S.value z.1 (fderiv ℝ (Subtype.val ∘ e.symm) (e z) a) = 0 at h'
  change (frameMap A.transpose (fderiv ℝ S.value z.1
    (L (L.symm (fderiv ℝ (Subtype.val ∘ e.symm) (e z) a))))).ofLp = 0
  rw [L.apply_symm_apply, h', map_zero]
  rfl

omit [FiniteDimensional ℝ E] in
theorem frameDerivative_surjective {z : S.ZeroSet} {A : Matrix (Fin q) (Fin k) ℝ}
    (hA : A.transpose * A = 1) (h : ‖S.projection z.1 - frameProjection A‖ < 1) :
    Surjective (S.frameDerivative L z A) := by
  let Φ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((frameMap A.transpose).comp ((S.projection z.1).comp (frameMap A))).toLinearMap
  have hΦ : Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h₁ : frameProjection A (S.projection z.1 (frameMap A c)) = 0 := by
      change frameMap A (Φ c) = 0
      rw [hc, map_zero]
    have h₂ : frameProjection A (frameMap A c) = frameMap A c := frameProjection_frameMap hA c
    have h₃ : frameProjection A ((S.projection z.1 - frameProjection A) (frameMap A c)) =
        -frameMap A c := by
      change frameProjection A (S.projection z.1 (frameMap A c) -
        frameProjection A (frameMap A c)) = -frameMap A c
      rw [map_sub, h₁, h₂, h₂, zero_sub]
    have h₄ : ‖frameMap A c‖ ≤ ‖S.projection z.1 - frameProjection A‖ * ‖frameMap A c‖ := by
      calc ‖frameMap A c‖
          = ‖frameProjection A ((S.projection z.1 - frameProjection A) (frameMap A c))‖ := by
            rw [h₃, norm_neg]
        _ ≤ 1 * ‖(S.projection z.1 - frameProjection A) (frameMap A c)‖ :=
            (frameProjection A).le_of_opNorm_le (norm_frameProjection_le hA) _
        _ ≤ ‖S.projection z.1 - frameProjection A‖ * ‖frameMap A c‖ := by
            rw [one_mul]
            exact (S.projection z.1 - frameProjection A).le_opNorm _
    have h₅ : ‖frameMap A c‖ = 0 := by
      by_contra hne
      have h₆ := mul_lt_mul_of_pos_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
      rw [one_mul] at h₆
      exact absurd (h₄.trans_lt h₆) (lt_irrefl _)
    rw [norm_frameMap hA, norm_eq_zero] at h₅
    exact h₅
  intro c
  obtain ⟨c', hc'⟩ := (LinearMap.injective_iff_surjective.mp hΦ) (WithLp.toLp 2 c)
  have hw : S.projection z.1 (S.projection z.1 (frameMap A c')) =
      S.projection z.1 (frameMap A c') :=
    DFunLike.congr_fun (S.projection_idem z.1 z.2.1) (frameMap A c')
  obtain ⟨u, hu⟩ := S.regular z.1 z.2.1 z.2.2 _ hw
  refine ⟨L.symm u, ?_⟩
  change (frameMap A.transpose (fderiv ℝ S.value z.1 (L (L.symm u)))).ofLp = c
  rw [L.apply_symm_apply, show fderiv ℝ S.value z.1 u =
    S.projection z.1 (frameMap A c') from hu]
  exact congrArg WithLp.ofLp hc'

theorem det_orientationBlock_ne_zero {e : OpenPartialHomeomorph S.ZeroSet (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ S.ZeroSet) {z : S.ZeroSet}
    (hz : z ∈ e.source) {A : Matrix (Fin q) (Fin k) ℝ} (hA : A.transpose * A = 1)
    (h : ‖S.projection z.1 - frameProjection A‖ < 1) :
    (S.orientationBlock L e z A).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, h₀⟩ := exists_mulVec_eq_zero_iff.mpr h0
  refine hv ?_
  set D := S.chartTangent L e z with hD
  set M := LinearMap.toMatrix' (S.frameDerivative L z A).toLinearMap with hM
  let w : Fin n ⊕ Fin k → ℝ := v ∘ (splitIndex rfl).symm
  have hw : D (w ∘ Sum.inl) + M.transpose *ᵥ (w ∘ Sum.inr) = 0 := by
    have h₁ := normalMatrix_mulVec rfl D M.transpose v
    exact h₁.symm.trans h₀
  have hMv (u : Fin (n + k) → ℝ) : M *ᵥ u = S.frameDerivative L z A u :=
    LinearMap.toMatrix'_mulVec _ u
  have h₁ : M *ᵥ (M.transpose *ᵥ (w ∘ Sum.inr)) = 0 := by
    have h₂ := congrArg (fun u => M *ᵥ u) hw
    simp only [mulVec_add, mulVec_zero] at h₂
    rwa [hMv (D _), S.frameDerivative_chartTangent L he hz, zero_add] at h₂
  have h₂ : M.transpose *ᵥ (w ∘ Sum.inr) = 0 := by
    refine dotProduct_self_eq_zero.mp ?_
    rw [dotProduct_mulVec, vecMul_transpose, h₁, zero_dotProduct]
  have h₃ : w ∘ Sum.inr = 0 := by
    obtain ⟨u, hu⟩ := S.frameDerivative_surjective L hA h (w ∘ Sum.inr)
    refine dotProduct_self_eq_zero.mp ?_
    conv_lhs => arg 2; rw [← hu, ← hMv]
    rw [dotProduct_mulVec, ← mulVec_transpose, h₂, zero_dotProduct]
  have h₄ : w ∘ Sum.inl = 0 := by
    refine S.chartTangent_injective L he hz ?_
    rw [h₃, mulVec_zero, add_zero] at hw
    rw [← hD, hw, map_zero]
  have h₅ : w = 0 := by
    funext i
    cases i with
    | inl a => exact congrFun h₄ a
    | inr b => exact congrFun h₃ b
  funext i
  have := congrFun h₅ (splitIndex rfl i)
  simpa [w] using this

theorem continuousOn_det_orientationBlock {e : OpenPartialHomeomorph S.ZeroSet (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ S.ZeroSet) :
    ContinuousOn (fun p : S.ZeroSet × Frame q k => (S.orientationBlock L e p.1 p.2.1).det)
      (e.source ×ˢ univ) := by
  refine continuousOn_det_normalMatrix rfl ?_ ?_
  · have h : ContinuousOn (fderiv ℝ (Subtype.val ∘ e.symm)) e.target :=
      (S.contDiffOn_val_chart he).continuousOn_fderiv_of_isOpen e.open_target (by simp)
    exact (continuousOn_const.clm_comp
      (h.comp e.continuousOn fun _ hx => e.map_source hx)).comp continuousOn_fst fun p hp => hp.1
  · have h : Continuous fun z : S.ZeroSet => fderiv ℝ S.value z.1 :=
      (S.contDiffOn_value.continuousOn_fderiv_of_isOpen S.isOpen_domain (by simp)).comp_continuous
        continuous_subtype_val fun z => z.2.1
    have hA : Continuous fun p : S.ZeroSet × Frame q k => frameMap p.2.1.transpose :=
      continuous_frameMap.comp
        ((continuous_subtype_val.comp continuous_snd).matrix_transpose)
    have hM : Continuous fun p : S.ZeroSet × Frame q k => S.frameDerivative L p.1 p.2.1 :=
      (continuous_const (y := (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap)).clm_comp
        (hA.clm_comp ((h.comp continuous_fst).clm_comp continuous_const))
    refine (Continuous.matrix_transpose (continuous_matrix fun i j => ?_)).continuousOn
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    exact (continuous_apply i).comp (hM.clm_apply continuous_const)

def IsOrientedChart (γ : C(S.ZeroSet, OrientedPlane q k)) (ε : ℝ)
    (e : OpenPartialHomeomorph S.ZeroSet (Fin n → ℝ)) : Prop :=
  e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ S.ZeroSet ∧
    ∀ z ∈ e.source, ∀ A : Frame q k, γ z = Quotient.mk _ A →
      0 < ε * (S.orientationBlock L e z A.1).det

theorem exists_positive_chartedSpace (hn : 0 < n) (γ : C(S.ZeroSet, OrientedPlane q k))
    (hγ : ∀ z, ‖S.projection z.1 - (γ z).projection‖ < 1) (ε : ℝ) (hε : ε ≠ 0) :
    ∃ cs : ChartedSpace (Fin n → ℝ) S.ZeroSet,
      (∀ e ∈ cs.atlas, ∀ e' ∈ cs.atlas, ∀ u ∈ (e.symm.trans e').source,
        0 < (fderiv ℝ (e.symm.trans e') u).det) ∧
      ∀ e ∈ cs.atlas, S.IsOrientedChart L γ ε e := by
  classical
  have hrep (e : OpenPartialHomeomorph S.ZeroSet (Fin n → ℝ)) (z : S.ZeroSet) (A B : Frame q k)
      (h : Quotient.mk (frameSetoid q k) A = Quotient.mk _ B) :
      (S.orientationBlock L e z B.1).det = (S.orientationBlock L e z A.1).det := by
    obtain ⟨g, hg, h⟩ := Quotient.exact h
    rw [h, S.det_orientationBlock_mul, (mem_specialOrthogonalGroup_iff.mp hg).2, mul_one]
  have hex (z : S.ZeroSet) : ∃ e, z ∈ e.source ∧ S.IsOrientedChart L γ ε e := by
    obtain ⟨A₀, hA₀⟩ := Quotient.exists_rep (γ z)
    have hc : S.zeroChart z ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ S.ZeroSet :=
      IsManifold.subset_maximalAtlas (mem_range_self z)
    have hzc : z ∈ (S.zeroChart z).source := S.mem_localChart_source z
    have hnorm : ‖S.projection z.1 - frameProjection A₀.1‖ < 1 := by
      have h := hγ z
      rwa [← hA₀] at h
    obtain ⟨e, he, hze, hpos⟩ : ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ S.ZeroSet,
        z ∈ e.source ∧ 0 < ε * (S.orientationBlock L e z A₀.1).det := by
      rcases (mul_ne_zero hε
        (S.det_orientationBlock_ne_zero L hc hzc A₀.2 hnorm)).lt_or_gt with h | h
      swap
      · exact ⟨_, hc, hzc, h⟩
      let g : Matrix (Fin n) (Fin n) ℝ := diagonal (update (fun _ => 1) ⟨0, hn⟩ (-1))
      have hgg : g * g = 1 := by
        rw [diagonal_mul_diagonal, ← diagonal_one]
        refine congrArg _ (funext fun i => ?_)
        rcases eq_or_ne i ⟨0, hn⟩ with rfl | hi
        · rw [update_self]
          norm_num
        · rw [update_of_ne hi, one_mul]
      have hgd : g.det = -1 := by
        rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _),
          Finset.prod_const_one, mul_one]
      let r : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
        (Matrix.toLin'OfInv hgg hgg).toContinuousLinearEquiv
      have hrr (u : Fin n → ℝ) : r.symm u = r u := rfl
      let e := (S.zeroChart z).transHomeomorph r.toHomeomorph
      have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ S.ZeroSet := by
        refine (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨?_, ?_⟩
        · exact r.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc)
        · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
            r.symm.contDiff.contMDiff.contMDiffOn fun u hu => hu
      refine ⟨e, he, hzc, ?_⟩
      have ht : S.chartTangent L e z = (S.chartTangent L (S.zeroChart z) z).comp
          r.toContinuousLinearMap := by
        have hbase : r.symm (e z) = S.zeroChart z z := r.symm_apply_apply _
        have hd := (((S.contDiffOn_val_chart hc).contDiffAt
          ((S.zeroChart z).open_target.mem_nhds ((S.zeroChart z).map_source hzc))
          ).differentiableAt (by simp)).hasFDerivAt
        rw [← hbase] at hd
        have h := hd.comp (e z) r.symm.hasFDerivAt
        have h' : HasFDerivAt (Subtype.val ∘ e.symm)
            ((fderiv ℝ (Subtype.val ∘ (S.zeroChart z).symm) (S.zeroChart z z)).comp
              r.symm.toContinuousLinearMap) (e z) := by
          rw [hbase] at h
          exact h
        unfold chartTangent
        rw [h'.fderiv]
        rfl
      have hb := det_normalMatrix_comp rfl (S.chartTangent L (S.zeroChart z) z)
        r.toContinuousLinearMap
        (LinearMap.toMatrix' (S.frameDerivative L z A₀.1).toLinearMap).transpose
      have hrd : r.toContinuousLinearMap.det = -1 := by
        change LinearMap.det (Matrix.toLin' g) = -1
        rw [LinearMap.det_toLin', hgd]
      rw [hrd, mul_neg_one, ← ht] at hb
      change 0 < ε * (normalMatrix rfl (S.chartTangent L e z) _).det
      rw [hb, mul_neg]
      exact neg_pos.mpr h
    let W : Set (S.ZeroSet × Frame q k) := (e.source ×ˢ univ) ∩
      (fun p => ε * (S.orientationBlock L e p.1 p.2.1).det) ⁻¹' Ioi 0
    have hW : IsOpen W :=
      (continuousOn_const.mul (S.continuousOn_det_orientationBlock L he)).isOpen_inter_preimage
        (e.open_source.prod isOpen_univ) isOpen_Ioi
    obtain ⟨U, O, hU, hO, hzU, hAO, hUO⟩ := isOpen_prod_iff.mp hW z A₀ ⟨⟨hze, mem_univ _⟩, hpos⟩
    let N : Set S.ZeroSet := U ∩ γ ⁻¹' (Quotient.mk (frameSetoid q k) '' O)
    have hN : IsOpen N :=
      hU.inter ((isOpenQuotientMap_orientedPlane.isOpenMap O hO).preimage γ.continuous)
    refine ⟨e.restr N, ?_, ?_, fun z' hz' A hA => ?_⟩
    · rw [e.restr_source' N hN]
      exact ⟨hze, hzU, A₀, hAO, hA₀⟩
    · exact restr_mem_maximalAtlas _ he hN
    · rw [e.restr_source' N hN] at hz'
      obtain ⟨-, hz'U, B, hBO, hB⟩ := hz'
      have h := (hUO (show (z', B) ∈ U ×ˢ O from ⟨hz'U, hBO⟩)).2
      change 0 < ε * (S.orientationBlock L e z' A.1).det
      rw [hrep e z' B A (hB.trans hA)]
      exact h
  choose c hcs hc using hex
  refine ⟨{ atlas := {e | S.IsOrientedChart L γ ε e}, chartAt := c, mem_chart_source := hcs,
            chart_mem_atlas := hc },
    fun e he e' he' u hu => ?_, fun e he => he⟩
  replace he : S.IsOrientedChart L γ ε e := he
  replace he' : S.IsOrientedChart L γ ε e' := he'
  obtain ⟨hue, hu'⟩ := hu
  set z := e.symm u with hz
  have hze : z ∈ e.source := e.map_target hue
  have hze' : z ∈ e'.source := hu'
  have hez : e z = u := e.right_inv hue
  obtain ⟨A, hA⟩ := Quotient.exists_rep (γ z)
  have htr : ContDiffAt ℝ ∞ (e' ∘ e.symm) u :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he'.1).contMDiffAt
        (e'.open_source.mem_nhds hze')).comp u
          ((contMDiffOn_symm_of_mem_maximalAtlas he.1).contMDiffAt
            (e.open_target.mem_nhds hue)))
  have ht : S.chartTangent L e z = (S.chartTangent L e' z).comp (fderiv ℝ (e' ∘ e.symm) u) := by
    have h₁ := (htr.differentiableAt (by simp)).hasFDerivAt
    have hv : (e' ∘ e.symm) u = e' z := rfl
    have h₂ := (((S.contDiffOn_val_chart he'.1).contDiffAt
      (e'.open_target.mem_nhds (e'.map_source hze'))).differentiableAt (by simp)).hasFDerivAt
    rw [← hv] at h₂
    have h := h₂.comp u h₁
    have heq : (Subtype.val ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 u] Subtype.val ∘ e.symm := by
      have hcont : ContinuousAt e.symm u := e.continuousAt_symm hue
      filter_upwards [hcont.preimage_mem_nhds (e'.open_source.mem_nhds hze')] with w hw
      change (e'.symm (e' (e.symm w))).1 = (e.symm w).1
      rw [e'.left_inv hw]
    have h' := (h.congr_of_eventuallyEq heq.symm).fderiv
    unfold chartTangent
    rw [hez, h']
    rfl
  have hb := det_normalMatrix_comp rfl (S.chartTangent L e' z) (fderiv ℝ (e' ∘ e.symm) u)
    (LinearMap.toMatrix' (S.frameDerivative L z A.1).toLinearMap).transpose
  rw [← ht] at hb
  have h₁ := he.2 z hze A hA.symm
  have h₂ := he'.2 z hze' A hA.symm
  change 0 < (fderiv ℝ (e' ∘ e.symm) u).det
  change (S.orientationBlock L e z A.1).det =
    (S.orientationBlock L e' z A.1).det * (fderiv ℝ (e' ∘ e.symm) u).det at hb
  rw [hb, ← mul_assoc] at h₁
  exact pos_of_mul_pos_right h₁ h₂.le

end RegularSection

end Novikov
