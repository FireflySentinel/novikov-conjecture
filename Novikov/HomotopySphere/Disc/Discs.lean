module

public import Novikov.HomotopySphere.Disc.Glue
public import Novikov.HomotopySphere.Disc.Orientation

@[expose] public section

noncomputable section

open CategoryTheory Function Set Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel IsSmoothOpenEmbedding openUnitBall)
open Framed.SumLemma (inversion norm_inversion inversion_ne_zero inversion_inversion)

variable {n : ℕ}

def discCoords (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm

def discChart {M : OrientedHomotopySphere.{u} n} {d : openUnitBall n → M.space}
    (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d) :
    OpenPartialHomeomorph (Fin n → ℝ) M.space :=
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  (discCoords n).toHomeomorph.toOpenPartialHomeomorph.trans
    (((openUnitBall n).openPartialHomeomorphSubtypeCoe this).symm.trans
      (hd.isOpenEmbedding.toOpenPartialHomeomorph d))

section DiscChart

variable {M : OrientedHomotopySphere.{u} n} {d : openUnitBall n → M.space}
  (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d)

theorem discChart_source : (discChart hd).source = discCoords n ⁻¹' ball 0 1 := by
  ext y
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  have t := (openUnitBall n).openPartialHomeomorphSubtypeCoe_target this
  constructor
  · intro h
    have h' : discCoords n y ∈ ((openUnitBall n).openPartialHomeomorphSubtypeCoe this).target :=
      h.2.1
    rw [t] at h'
    exact h'
  · intro h
    refine ⟨trivial, ?_, trivial⟩
    change discCoords n y ∈ ((openUnitBall n).openPartialHomeomorphSubtypeCoe this).target
    rw [t]
    exact h

theorem discChart_apply {y : Fin n → ℝ} (hy : discCoords n y ∈ openUnitBall n) :
    discChart hd y = d ⟨discCoords n y, hy⟩ := by
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  change d (((openUnitBall n).openPartialHomeomorphSubtypeCoe this).symm (discCoords n y)) = _
  refine congrArg d (Subtype.ext ?_)
  exact ((openUnitBall n).openPartialHomeomorphSubtypeCoe this).right_inv (by simpa using hy)

theorem discChart_coords (z : openUnitBall n) :
    discChart hd ((discCoords n).symm z.1) = d z := by
  have h : discCoords n ((discCoords n).symm z.1) ∈ openUnitBall n := by
    rw [(discCoords n).apply_symm_apply]
    exact z.2
  rw [discChart_apply hd h]
  exact congrArg d (Subtype.ext ((discCoords n).apply_symm_apply _))

theorem mem_discChart_source (z : openUnitBall n) :
    (discCoords n).symm z.1 ∈ (discChart hd).source := by
  rw [discChart_source, mem_preimage, (discCoords n).apply_symm_apply]
  exact z.2

theorem discChart_target : (discChart hd).target = range d := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hy := (discChart hd).map_target hx
    have h := (discChart hd).right_inv hx
    rw [discChart_source] at hy
    rw [discChart_apply hd hy] at h
    exact ⟨_, h⟩
  · rintro _ ⟨z, rfl⟩
    rw [← discChart_coords hd z]
    exact (discChart hd).map_source (mem_discChart_source hd z)

theorem contMDiffOn_discChart :
    ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ (discChart hd) (discChart hd).source := by
  intro y hy
  have hy' : discCoords n y ∈ openUnitBall n := by rwa [discChart_source] at hy
  classical
  set g : (Fin n → ℝ) → openUnitBall n := fun w =>
    if h : discCoords n w ∈ openUnitBall n then ⟨_, h⟩ else ballCenter n with hg
  have ho : ∀ᶠ w in 𝓝 y, discCoords n w ∈ openUnitBall n :=
    (discCoords n).continuous.continuousAt.eventually_mem ((openUnitBall n).isOpen.mem_nhds hy')
  have hgs : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) (𝓡 n) ∞ g y := by
    refine contMDiffAt_opens ?_
    refine (discCoords n).contDiff.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ho] with w hw
    exact congrArg Subtype.val (dite_eq_left hw)
  refine (((hd.isLocalDiffeomorph.contMDiff _).comp y hgs).congr_of_eventuallyEq ?_)
    |>.contMDiffWithinAt
  filter_upwards [ho] with w hw
  rw [discChart_apply hd hw]
  exact congrArg d (dite_eq_left hw).symm

theorem contMDiffOn_discChart_symm :
    ContMDiffOn (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ (discChart hd).symm (discChart hd).target := by
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  obtain ⟨g, hg, hgs⟩ := exists_smooth_inverse hd
  intro x hx
  rw [discChart_target] at hx
  obtain ⟨z, rfl⟩ := hx
  have c : ContMDiffAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun x => (discCoords n).symm (g x : EuclideanSpace ℝ (Fin n))) (d z) :=
    (discCoords n).symm.contDiff.contMDiff.contMDiffAt.comp (d z)
      (contMDiff_subtype_val.contMDiffAt.comp (d z) (hgs z))
  refine (c.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hd.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self z)] with x hx
  obtain ⟨w, rfl⟩ := hx
  have h := (discChart hd).left_inv (mem_discChart_source hd w)
  rw [discChart_coords] at h
  rw [h, hg]

theorem discChart_symm_mem_maximalAtlas :
    (discChart hd).symm ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space :=
  OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ (contMDiffOn_discChart_symm hd)
    (contMDiffOn_discChart hd)

theorem isPreconnected_discChart_symm_source : IsPreconnected (discChart hd).symm.source := by
  change IsPreconnected (discChart hd).target
  have : PreconnectedSpace (openUnitBall n) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
  rw [discChart_target]
  exact isPreconnected_range hd.isOpenEmbedding.continuous

end DiscChart

def euclideanReflection (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem discCoords_coordinateReflection [NeZero n] (y : Fin n → ℝ) :
    discCoords n (coordinateReflection n y) = euclideanReflection n (discCoords n y) := by
  refine PiLp.ext fun i => ?_
  change (if i = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ) (y i) =
    (if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (y i)
  split_ifs <;> rfl

theorem euclideanReflection_euclideanReflection [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    euclideanReflection n (euclideanReflection n v) = v := by
  refine PiLp.ext fun i => ?_
  change (if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    ((if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (v i)) = v i
  split_ifs <;> simp

def ballReflect [NeZero n] (z : openUnitBall n) : openUnitBall n :=
  ⟨euclideanReflection n z.1, mem_ball_zero_iff.2 (by
    rw [LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.1 z.2)⟩

theorem ballReflect_ballReflect [NeZero n] (z : openUnitBall n) : ballReflect (ballReflect z) = z :=
  Subtype.ext (euclideanReflection_euclideanReflection _)

theorem ballReflect_center [NeZero n] : ballReflect (ballCenter n) = ballCenter n :=
  Subtype.ext (map_zero _)

theorem norm_ballReflect [NeZero n] (z : openUnitBall n) :
    ‖(ballReflect z : EuclideanSpace ℝ (Fin n))‖ = ‖(z : EuclideanSpace ℝ (Fin n))‖ :=
  (euclideanReflection n).norm_map _

theorem contMDiff_ballReflect [NeZero n] : ContMDiff (𝓡 n) (𝓡 n) ∞ (ballReflect (n := n)) :=
  fun z => contMDiffAt_opens
    ((euclideanReflection n).toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp z
      contMDiff_subtype_val.contMDiffAt)

theorem ballFlip_ballReflect [NeZero n] {z : openUnitBall n}
    (h : (z : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    ballFlip (ballReflect z) = ballReflect (ballFlip z) := by
  have h' : (ballReflect z : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    rw [← norm_pos_iff, norm_ballReflect, norm_pos_iff]
    exact h
  refine Subtype.ext ?_
  rw [coe_ballFlip h']
  change inversion (euclideanReflection n z.1) = euclideanReflection n (ballFlip z).1
  rw [coe_ballFlip h, inversion, inversion, LinearIsometryEquiv.norm_map, map_smul]

theorem isSmoothOpenEmbedding_comp_ballReflect [NeZero n] {M : OrientedHomotopySphere.{u} n}
    {d : openUnitBall n → M.space} (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d) :
    IsSmoothOpenEmbedding (𝓡 n) (closedModel n) (d ∘ ballReflect) := by
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  obtain ⟨g, hg, hgs⟩ := exists_smooth_inverse hd
  have hc : Continuous (ballReflect (n := n)) := contMDiff_ballReflect.continuous
  set h : openUnitBall n ≃ₜ openUnitBall n :=
    { toFun := ballReflect
      invFun := ballReflect
      left_inv := ballReflect_ballReflect
      right_inv := ballReflect_ballReflect
      continuous_toFun := hc
      continuous_invFun := hc } with hh
  refine isSmoothOpenEmbedding_of_inverse (hd.isOpenEmbedding.comp h.isOpenEmbedding)
    (hd.isLocalDiffeomorph.contMDiff.comp contMDiff_ballReflect) (ballReflect ∘ g)
    (fun a => ?_) fun a => ?_
  · change ballReflect (g (d (ballReflect a))) = a
    rw [hg, ballReflect_ballReflect]
  · exact (contMDiff_ballReflect _).comp _ (hgs (ballReflect a))

def IsPositiveDisc {M : OrientedHomotopySphere.{u} n} {d : openUnitBall n → M.space}
    (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d) : Prop :=
  IsPositiveChart M (discChart hd).symm

theorem isPositiveChart_congr {M : OrientedHomotopySphere.{u} n}
    {φ ψ : OpenPartialHomeomorph M.space (Fin n → ℝ)} (hs : ψ.source ⊆ φ.source)
    (he : EqOn ψ φ ψ.source) (h : IsPositiveChart M φ) : IsPositiveChart M ψ := by
  rw [isPositiveChart_iff]
  intro y hy
  have e : fderiv ℝ (φ.symm.trans ψ) (φ y) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    have h' : φ.symm.trans ψ =ᶠ[𝓝 (φ y)] id := by
      have hc : ContinuousAt φ.symm (φ y) := φ.continuousAt_symm (φ.map_source (hs hy))
      have hm : ψ.source ∈ 𝓝 (φ.symm (φ y)) := by
        rw [φ.left_inv (hs hy)]
        exact ψ.open_source.mem_nhds hy
      filter_upwards [φ.open_target.mem_nhds (φ.map_source (hs hy)), hc.preimage_mem_nhds hm]
        with z hz hz'
      change ψ (φ.symm z) = z
      rw [he hz', φ.right_inv hz]
    rw [h'.fderiv_eq, fderiv_id]
  have hdet : (ContinuousLinearMap.id ℝ (Fin n → ℝ)).det = 1 := LinearMap.det_id
  rw [chartSign_eq_mul_sign M φ ψ y (hs hy) hy (by rw [e, hdet]; exact one_ne_zero), e, hdet,
    sign_one]
  exact (one_mul _).trans ((isPositiveChart_iff M φ).1 h y (hs hy))

theorem isPositiveDisc_or_reflect [NeZero n] {M : OrientedHomotopySphere.{u} n}
    {d : openUnitBall n → M.space} (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d) :
    IsPositiveDisc hd ∨ IsPositiveDisc (isSmoothOpenEmbedding_comp_ballReflect hd) := by
  have hm : d (ballCenter n) ∈ (discChart hd).symm.source := by
    change d (ballCenter n) ∈ (discChart hd).target
    rw [discChart_target]
    exact mem_range_self _
  rcases isPositiveChart_or_reflect M (discChart hd).symm
    (isPreconnected_discChart_symm_source hd) _ hm with h | h
  · exact Or.inl h
  refine Or.inr (isPositiveChart_congr ?_ ?_ h)
  · intro x hx
    change x ∈ (discChart (isSmoothOpenEmbedding_comp_ballReflect hd)).target at hx
    rw [discChart_target] at hx
    change x ∈ (discChart hd).target
    rw [discChart_target]
    exact range_comp_subset_range _ _ hx
  · intro x hx
    change x ∈ (discChart (isSmoothOpenEmbedding_comp_ballReflect hd)).target at hx
    rw [discChart_target] at hx
    obtain ⟨z, rfl⟩ := hx
    have h₁ := (discChart (isSmoothOpenEmbedding_comp_ballReflect hd)).left_inv
      (mem_discChart_source _ z)
    have h₂ := (discChart hd).left_inv (mem_discChart_source hd (ballReflect z))
    rw [discChart_coords] at h₁ h₂
    change (discChart (isSmoothOpenEmbedding_comp_ballReflect hd)).symm ((d ∘ ballReflect) z) =
      coordinateReflection n ((discChart hd).symm (d (ballReflect z)))
    rw [h₁, h₂]
    apply (discCoords n).injective
    rw [discCoords_coordinateReflection, (discCoords n).apply_symm_apply,
      (discCoords n).apply_symm_apply]
    exact (euclideanReflection_euclideanReflection _).symm

theorem exists_positiveDisc [NeZero n] (M : OrientedHomotopySphere.{u} n) (p : M.space)
    {U : Set M.space} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ (d : openUnitBall n → M.space) (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d),
      d (ballCenter n) = p ∧ range d ⊆ U ∧ IsPositiveDisc hd := by
  obtain ⟨φ, hφ, hpφ, hφU, hφp⟩ := exists_positiveChart M p hU hp
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) (φ.map_source hpφ)
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  set a : openUnitBall n → (Fin n → ℝ) := fun z => φ p + (r / (n + 1 : ℝ)) • (discCoords n).symm z.1
    with ha
  have hbound : ∀ v : EuclideanSpace ℝ (Fin n), ‖(discCoords n).symm v‖ ≤ ‖v‖ := fun v =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le v i
  have hs : 0 < r / (n + 1 : ℝ) := by positivity
  have hsr : r / (n + 1 : ℝ) ≤ r := div_le_self hr.le (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  have hat : ∀ z, a z ∈ φ.target := fun z => by
    refine hsub (mem_ball_iff_norm.2 ?_)
    change ‖φ p + (r / (n + 1 : ℝ)) • (discCoords n).symm z.1 - φ p‖ < r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    have hz : ‖(discCoords n).symm z.1‖ < 1 :=
      (hbound _).trans_lt (mem_ball_zero_iff.1 z.2)
    exact (mul_lt_of_lt_one_right hs hz).trans_le hsr
  set d : openUnitBall n → M.space := fun z => φ.symm (a z) with hd'
  have hac : ContMDiff (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ a := by
    have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin n) =>
        φ p + (r / (n + 1 : ℝ)) • (discCoords n).symm v :=
      contDiff_const.add ((discCoords n).symm.contDiff.const_smul _)
    exact h.contMDiff.comp contMDiff_subtype_val
  have hds : ContMDiff (𝓡 n) (closedModel n) ∞ d :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp_contMDiff hac hat
  set b : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) :=
    ((Homeomorph.smulOfNeZero (r / (n + 1 : ℝ)) hs.ne').trans
      (Homeomorph.addLeft (φ p))).toOpenPartialHomeomorph with hb
  have hao : IsOpenEmbedding a :=
    ((Homeomorph.smulOfNeZero (r / (n + 1 : ℝ)) hs.ne').trans
      (Homeomorph.addLeft (φ p))).isOpenEmbedding.comp
      ((discCoords n).symm.toHomeomorph.isOpenEmbedding.comp
        (openUnitBall n).isOpen.isOpenEmbedding_subtypeVal)
  have hdo : IsOpenEmbedding d := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hds.continuous (fun z w h => ?_)
      fun V hV => ?_
    · exact hao.injective (φ.symm.injOn (hat z) (hat w) h)
    · have e : d '' V = φ.symm '' (a '' V) := by rw [image_image]
      rw [e]
      refine φ.symm.isOpen_image_of_subset_source (hao.isOpenMap _ hV) ?_
      rintro _ ⟨z, -, rfl⟩
      exact hat z
  set c : M.space → (Fin n → ℝ) := fun x => (r / (n + 1 : ℝ))⁻¹ • (φ x - φ p) with hc
  have hca : ∀ z, c (d z) = (discCoords n).symm z.1 := fun z => by
    change (r / (n + 1 : ℝ))⁻¹ • (φ (φ.symm (a z)) - φ p) = _
    rw [φ.right_inv (hat z)]
    change (r / (n + 1 : ℝ))⁻¹ • (φ p + (r / (n + 1 : ℝ)) • (discCoords n).symm z.1 - φ p) = _
    rw [add_sub_cancel_left, inv_smul_smul₀ hs.ne']
  classical
  set g : M.space → openUnitBall n := fun x =>
    if h : discCoords n (c x) ∈ openUnitBall n then ⟨_, h⟩ else ballCenter n with hg
  have hgd : ∀ z, g (d z) = z := fun z => by
    have h : discCoords n (c (d z)) ∈ openUnitBall n := by
      rw [hca, (discCoords n).apply_symm_apply]
      exact z.2
    refine (dite_eq_left h).trans (Subtype.ext ?_)
    change discCoords n (c (d z)) = z.1
    rw [hca, (discCoords n).apply_symm_apply]
  have hφd : ∀ z, d z ∈ φ.source := fun z => φ.map_target (hat z)
  have hgs : ∀ z, ContMDiffAt (closedModel n) (𝓡 n) ∞ g (d z) := fun z => by
    have hcs : ContMDiffAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ c (d z) := by
      have h₁ := (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_source.mem_nhds (hφd z))
      have h₂ : ContDiff ℝ ∞ fun v : Fin n → ℝ => (r / (n + 1 : ℝ))⁻¹ • (v - φ p) :=
        (contDiff_id.sub contDiff_const).const_smul _
      exact h₂.contMDiff.contMDiffAt.comp (d z) h₁
    have hmem : ∀ᶠ x in 𝓝 (d z), discCoords n (c x) ∈ openUnitBall n := by
      have h₁ : ContinuousAt (fun x => discCoords n (c x)) (d z) :=
        (discCoords n).continuous.continuousAt.comp hcs.continuousAt
      refine h₁.eventually_mem ((openUnitBall n).isOpen.mem_nhds ?_)
      rw [hca, (discCoords n).apply_symm_apply]
      exact z.2
    refine contMDiffAt_opens ?_
    refine ((discCoords n).contDiff.contMDiff.contMDiffAt.comp (d z) hcs).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with x hx
    exact congrArg Subtype.val (dite_eq_left hx)
  have hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d :=
    isSmoothOpenEmbedding_of_inverse hdo hds g hgd hgs
  have h0 : d (ballCenter n) = p := by
    change φ.symm (φ p + (r / (n + 1 : ℝ)) • (discCoords n).symm 0) = p
    rw [map_zero, smul_zero, add_zero, φ.left_inv hpφ]
  have hdU : range d ⊆ U := by
    rintro _ ⟨z, rfl⟩
    exact hφU (hφd z)
  refine ⟨d, hd, h0, hdU, ?_⟩
  have hm : ∀ x ∈ (discChart hd).symm.source, x ∈ φ.source ∧ (discChart hd).symm x = c x := by
    intro x hx
    change x ∈ (discChart hd).target at hx
    rw [discChart_target] at hx
    obtain ⟨z, rfl⟩ := hx
    refine ⟨hφd z, ?_⟩
    have h := (discChart hd).left_inv (mem_discChart_source hd z)
    rw [discChart_coords] at h
    rw [h, hca]
  set ψ := (discChart hd).symm with hψ
  rw [IsPositiveDisc, isPositiveChart_iff]
  intro x hx
  obtain ⟨hxφ, -⟩ := hm x hx
  have e : fderiv ℝ (φ.symm.trans ψ) (φ x) =
      (r / (n + 1 : ℝ))⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    have h' : φ.symm.trans ψ =ᶠ[𝓝 (φ x)]
        fun v => (r / (n + 1 : ℝ))⁻¹ • (v - φ p) := by
      have hcont : ContinuousAt φ.symm (φ x) := φ.continuousAt_symm (φ.map_source hxφ)
      have hmem : ψ.source ∈ 𝓝 (φ.symm (φ x)) := by
        rw [φ.left_inv hxφ]
        exact ψ.open_source.mem_nhds hx
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hxφ), hcont.preimage_mem_nhds hmem]
        with v hv hv'
      change ψ (φ.symm v) = _
      rw [(hm _ hv').2]
      change (r / (n + 1 : ℝ))⁻¹ • (φ (φ.symm v) - φ p) = _
      rw [φ.right_inv hv]
    rw [h'.fderiv_eq]
    exact (((hasFDerivAt_id (φ x)).sub_const (φ p)).const_smul (r / (n + 1 : ℝ))⁻¹).fderiv
  have hdet : 0 < ((r / (n + 1 : ℝ))⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det := by
    change 0 < LinearMap.det ((r / (n + 1 : ℝ))⁻¹ • (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ))
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  rw [chartSign_eq_mul_sign M φ ψ x hxφ hx (by rw [e]; exact hdet.ne'), e, sign_pos hdet]
  exact (one_mul _).trans ((isPositiveChart_iff M φ).1 hφp x hxφ)

def coordinateInversion (y : Fin n → ℝ) : Fin n → ℝ :=
  (discCoords n).symm (inversion (discCoords n y))

theorem norm_discCoords (y : Fin n → ℝ) : ‖discCoords n y‖ = √(∑ i, y i ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Real.norm_eq_abs, sq_abs]
  rfl

theorem exists_hasFDerivAt_coordinateInversion {y : Fin n → ℝ} (h0 : discCoords n y ≠ 0)
    (h1 : ‖discCoords n y‖ < 1) :
    ∃ A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), HasFDerivAt coordinateInversion A y ∧ A.det < 0 := by
  set s := ∑ i, y i ^ 2 with hs
  have hr : ‖discCoords n y‖ = √s := norm_discCoords y
  have hr0 : 0 < √s := hr ▸ norm_pos_iff.2 h0
  have hr1 : √s < 1 := hr ▸ h1
  have hs0 : 0 < s := Real.sqrt_pos.1 hr0
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs0.le
  set c := (√s)⁻¹ - 1 with hc
  have hc0 : 0 < c := sub_pos.2 ((one_lt_inv₀ hr0).2 hr1)
  set ds : (Fin n → ℝ) →L[ℝ] ℝ := ∑ i, (2 * y i) • ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin n => ℝ) i with hds
  have h₁ : HasFDerivAt (fun z : Fin n → ℝ => ∑ i, z i ^ 2) ds y := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
      (x := y)).pow 2
    simpa using h
  set dc : (Fin n → ℝ) →L[ℝ] ℝ := (-((√s) ^ 2)⁻¹ * (1 / (2 * √s))) • ds with hdc
  have h₂ : HasFDerivAt (fun z : Fin n → ℝ => (√(∑ i, z i ^ 2))⁻¹ - 1) dc y := by
    have h := (hasDerivAt_inv hr0.ne').comp_hasFDerivAt y (h₁.sqrt hs0.ne')
    rw [hdc, ← smul_smul]
    exact h.sub_const 1
  set A := c • ContinuousLinearMap.id ℝ (Fin n → ℝ) + dc.smulRight y with hA
  have h₃ : HasFDerivAt (fun z : Fin n → ℝ => ((√(∑ i, z i ^ 2))⁻¹ - 1) • z) A y :=
    h₂.smul (hasFDerivAt_id y)
  refine ⟨A, h₃.congr_of_eventuallyEq ?_, ?_⟩
  · have hne : ∀ᶠ z in 𝓝 y, discCoords n z ≠ 0 :=
      (discCoords n).continuous.continuousAt.eventually_ne h0
    filter_upwards [hne] with z hz
    have hz0 : ‖discCoords n z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    change (discCoords n).symm (((1 - ‖discCoords n z‖) / ‖discCoords n z‖) • discCoords n z) = _
    rw [map_smul, (discCoords n).symm_apply_apply, ← norm_discCoords]
    congr 1
    field_simp
  · have hm : LinearMap.toMatrix' A.toLinearMap =
        c • (1 + vecMulVec y (fun j => dc (Pi.single j 1) / c)) := by
      ext a b
      rw [LinearMap.toMatrix'_apply]
      change c * (Pi.single b 1 : Fin n → ℝ) a + dc (Pi.single b 1) * y a = _
      simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul, one_apply,
        Pi.single_apply]
      split_ifs <;> field_simp
    have hb : ∀ b, dc (Pi.single b 1) = -((√s) ^ 2)⁻¹ * (1 / (2 * √s)) * (2 * y b) := by
      intro b
      have h : ds (Pi.single b 1) = 2 * y b := by
        rw [hds, _root_.sum_apply, Finset.sum_eq_single b]
        · simp
        · intro i _ hi
          simp [hi]
        · simp
      rw [hdc, _root_.smul_apply, h, smul_eq_mul]
    change LinearMap.det A.toLinearMap < 0
    rw [← LinearMap.det_toMatrix', hm, det_smul, Fintype.card_fin, vecMulVec_eq (Fin 1),
      det_one_add_replicateCol_mul_replicateRow]
    have e : (fun j => dc (Pi.single j 1) / c) ⬝ᵥ y = -((√s) * c)⁻¹ := by
      have h : ∀ j, dc (Pi.single j 1) / c * y j =
          -((√s) ^ 2)⁻¹ * (1 / √s) / c * y j ^ 2 := fun j => by
        rw [hb]
        field_simp
      rw [dotProduct, Finset.sum_congr rfl fun j _ => h j, ← Finset.mul_sum, ← hs, hsq]
      field_simp
    rw [e]
    have hrc : √s * c = 1 - √s := by
      rw [hc, mul_sub, mul_inv_cancel₀ hr0.ne', mul_one]
    rw [hrc]
    refine mul_neg_of_pos_of_neg (pow_pos hc0 n) ?_
    have h1r : 0 < 1 - √s := sub_pos.2 hr1
    have h₄ : 1 < (1 - √s)⁻¹ := (one_lt_inv₀ h1r).2 (by linarith)
    linarith

theorem exists_flip_iff_exists_sphere {X Y : Type*} (d₁ : openUnitBall n → X)
    (d₂ : openUnitBall n → Y) (a : X) (b : Y) :
    (∃ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 ∧ d₁ z = a ∧ d₂ (ballFlip z) = b) ↔
      ∃ (s : SmoothCobordism.HandleSphere n) (t : ℝ) (z w : openUnitBall n), t ∈ Ioo (0 : ℝ) 1 ∧
        (z : EuclideanSpace ℝ (Fin n)) = t • (s : EuclideanSpace ℝ (Fin n)) ∧
        (w : EuclideanSpace ℝ (Fin n)) = (1 - t) • (s : EuclideanSpace ℝ (Fin n)) ∧
        d₁ z = a ∧ d₂ w = b := by
  constructor
  · rintro ⟨z, hz, ha, hb⟩
    have hpos : 0 < ‖(z : EuclideanSpace ℝ (Fin n))‖ := norm_pos_iff.2 hz
    have hlt : ‖(z : EuclideanSpace ℝ (Fin n))‖ < 1 := mem_ball_zero_iff.1 z.2
    refine ⟨⟨‖(z : EuclideanSpace ℝ (Fin n))‖⁻¹ • (z : EuclideanSpace ℝ (Fin n)),
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hz)⟩,
      ‖(z : EuclideanSpace ℝ (Fin n))‖, z, ballFlip z, ⟨hpos, hlt⟩,
      (smul_inv_smul₀ hpos.ne' _).symm, ?_, ha, hb⟩
    rw [coe_ballFlip hz, inversion, smul_smul, div_eq_mul_inv]
  · rintro ⟨s, r, z, w, hr, hz, hw, ha, hb⟩
    have hs : ‖(s : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
    have hzn : ‖(z : EuclideanSpace ℝ (Fin n))‖ = r := by
      rw [hz, norm_smul, hs, mul_one, Real.norm_of_nonneg hr.1.le]
    have hz0 : (z : EuclideanSpace ℝ (Fin n)) ≠ 0 := norm_pos_iff.1 (hzn.symm ▸ hr.1)
    refine ⟨z, hz0, ha, ?_⟩
    have e : ballFlip z = w := by
      refine Subtype.ext ?_
      rw [coe_ballFlip hz0, inversion, hzn, hw, hz, smul_smul, div_mul_cancel₀ _ hr.1.ne']
    rw [e]
    exact hb

end Novikov.HomotopySphere
