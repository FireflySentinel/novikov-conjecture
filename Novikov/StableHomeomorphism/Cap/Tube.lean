module

public import Novikov.StableHomeomorphism.Cap.Ends
public import Novikov.StableHomeomorphism.Cap.Charts
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Real MeasureTheory
open scoped Manifold ContDiff

namespace Novikov.Cap

open SmoothCobordism (closedModel IsSmoothOpenEmbedding openUnitBall)
open HomotopySphere

variable {m : ℕ}

theorem mul_pos_of_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {g : X → ℝ} (hg : ContinuousOn g s) (h0 : ∀ x ∈ s, g x ≠ 0) {a b : X} (ha : a ∈ s)
    (hb : b ∈ s) : 0 < g a * g b := by
  refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (mul_ne_zero (h0 a ha) (h0 b hb)).symm
  have h : (0 : ℝ) ∈ uIcc (g a) (g b) := by
    rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_uIcc.2 (Or.inr ⟨h2.le, h1.le⟩)
    · exact mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩)
  have hI : IsPreconnected (g '' s) := hs.image g hg
  obtain ⟨c, hc, he⟩ := hI.ordConnected.uIcc_subset (mem_image_of_mem g ha)
    (mem_image_of_mem g hb) h
  exact h0 c hc he

def euclid (m : ℕ) (x : Fin m → ℝ) : ℝ := ‖discCoords m x‖

theorem continuous_euclid : Continuous (euclid m) := (discCoords m).continuous.norm

theorem euclid_zero : euclid m 0 = 0 := by simp [euclid]

theorem euclid_smul (a : ℝ) (x : Fin m → ℝ) : euclid m (a • x) = |a| * euclid m x := by
  rw [euclid, euclid, map_smul, norm_smul, Real.norm_eq_abs]

theorem euclid_nonneg (x : Fin m → ℝ) : 0 ≤ euclid m x := norm_nonneg _

def ballSet (m : ℕ) (r : ℝ) : Set (Fin m → ℝ) := {x | euclid m x < r}

theorem isOpen_ballSet (r : ℝ) : IsOpen (ballSet m r) :=
  isOpen_lt continuous_euclid continuous_const

theorem ballSet_eq (r : ℝ) : ballSet m r = discCoords m ⁻¹' ball 0 r := by
  ext x
  rw [mem_preimage, mem_ball_zero_iff]
  rfl

theorem isPreconnected_ballSet (r : ℝ) : IsPreconnected (ballSet m r) := by
  have h : ballSet m r = (discCoords m).symm '' ball 0 r := by
    rw [ballSet_eq]
    exact (congrFun (discCoords m).toHomeomorph.image_symm _).symm
  rw [h]
  exact (convex_ball _ _).isPreconnected.image _ (discCoords m).symm.continuous.continuousOn

theorem zero_mem_ballSet {r : ℝ} (hr : 0 < r) : (0 : Fin m → ℝ) ∈ ballSet m r := by
  change euclid m 0 < r
  rwa [euclid_zero]

theorem exists_ballSet_subset {U : Set (Fin m → ℝ)} (hU : IsOpen U) (h : (0 : Fin m → ℝ) ∈ U) :
    ∃ ε > 0, ballSet m ε ⊆ U := by
  have ho : IsOpen ((discCoords m).symm ⁻¹' U) := hU.preimage (discCoords m).symm.continuous
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 ho 0 (by rwa [mem_preimage, map_zero])
  refine ⟨ε, hε, fun x hx => ?_⟩
  have := hsub (mem_ball_zero_iff.2 hx)
  rwa [mem_preimage, (discCoords m).symm_apply_apply] at this

theorem euclid_reflection [NeZero m] (x : Fin m → ℝ) :
    euclid m (coordinateReflection m x) = euclid m x := by
  rw [euclid, discCoords_coordinateReflection, LinearIsometryEquiv.norm_map]
  rfl

theorem reflection_reflection [NeZero m] (x : Fin m → ℝ) :
    coordinateReflection m (coordinateReflection m x) = x := by
  apply (discCoords m).injective
  rw [discCoords_coordinateReflection, discCoords_coordinateReflection,
    euclideanReflection_euclideanReflection]

section Disc

variable {S : OrientedHomotopySphere.{0} m} {a : openUnitBall m → S.space}
  (ha : IsSmoothOpenEmbedding (𝓡 m) (closedModel m) a)

theorem isSmoothChart_discChart :
    IsSmoothChart 𝓘(ℝ, Fin m → ℝ) (closedModel m) (discChart ha) :=
  ⟨contMDiffOn_discChart ha, contMDiffOn_discChart_symm ha⟩

theorem discChart_source_eq : (discChart ha).source = ballSet m 1 := by
  rw [discChart_source, ballSet_eq]

def positiveChart (h : IsPositiveDisc ha) : PositiveChart S where
  chart := discChart ha
  smooth := contMDiffOn_discChart ha
  smooth_symm := contMDiffOn_discChart_symm ha
  positive := h
  zero_mem := by
    rw [discChart_source_eq]
    exact zero_mem_ballSet one_pos

end Disc

section Pieces

variable {P : Type} [TopologicalSpace P] [ChartedSpace (Fin (m + 1) → ℝ) P]
  {ι : P → UnitAddTorus (Fin (m + 1))} {S S₁ S₂ : OrientedHomotopySphere.{0} m}

theorem exists_endMapChart (E : End ι S) [Nonempty (S.space × ℝ)] :
    ∃ J : OpenPartialHomeomorph (S.space × ℝ) P,
      IsSmoothChart (endModel m) (closedModel (m + 1)) J ∧ J.source = univ ∧ ⇑J = E.map := by
  set J := E.embedding.isOpenEmbedding.toOpenPartialHomeomorph E.map with hJ
  have hJc : ⇑J = E.map := by simp [hJ]
  obtain ⟨g, hg, hgs⟩ := exists_smooth_inverse E.embedding
  refine ⟨J, ⟨?_, ?_⟩, by simp [hJ], hJc⟩
  · rw [hJc]
    exact E.embedding.isLocalDiffeomorph.contMDiff.contMDiffOn
  · intro z hz
    rw [E.embedding.isOpenEmbedding.toOpenPartialHomeomorph_target] at hz
    obtain ⟨p, rfl⟩ := hz
    refine ((hgs p).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [E.embedding.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self p)]
      with w hw
    obtain ⟨q, rfl⟩ := hw
    rw [hg]
    exact E.embedding.isOpenEmbedding.toOpenPartialHomeomorph_left_inv E.map

theorem exists_endChart (E : End ι S) {A : OpenPartialHomeomorph (Fin m → ℝ) S.space}
    (hA : IsSmoothChart 𝓘(ℝ, Fin m → ℝ) (closedModel m) A) :
    ∃ B : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P,
      IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) B ∧
        B.source = A.source ×ˢ univ ∧ ∀ p, B p = E.map (A p.1, p.2) := by
  have : Nonempty (S.space × ℝ) := ⟨(A 0, 0)⟩
  obtain ⟨J, hJs, hJsrc, hJc⟩ := exists_endMapChart E
  have hB : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (endModel m)
      (A.prod (OpenPartialHomeomorph.refl ℝ)) := by
    refine ⟨?_, ?_⟩
    · rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hA.smooth.prodMap contMDiffOn_id
    · rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hA.smooth_symm.prodMap contMDiffOn_id
  refine ⟨(A.prod (OpenPartialHomeomorph.refl ℝ)).trans J, hB.trans hJs, ?_, fun p => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, hJsrc, preimage_univ, inter_univ]
    rfl
  · change J (A p.1, p.2) = _
    rw [hJc]

theorem contMDiffAt_level (E₂ : End ι S₂) {θ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P}
    (hθs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) θ) {g₂ : P → S₂.space × ℝ}
    (hg₂s : ∀ p, ContMDiffAt (closedModel (m + 1)) (endModel m) ∞ g₂ (E₂.map p))
    {p : (Fin m → ℝ) × ℝ} (hp : p ∈ θ.source) (hpN : θ p ∈ range E₂.map) :
    ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) (endModel m) ∞ (fun q => g₂ (θ q)) p := by
  obtain ⟨q, hq⟩ := hpN
  refine ContMDiffAt.comp p ?_ (hθs.contMDiffAt hp)
  rw [← hq]
  exact hg₂s q

theorem levelChart_symm {Λ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) ((Fin m → ℝ) × ℝ)}
    {R : (Fin m → ℝ) × ℝ → ℝ} (hΛc : ∀ p, Λ p = (p.1, R p)) {q : (Fin m → ℝ) × ℝ}
    (hq : q ∈ Λ.target) :
    Λ.symm q = (q.1, (Λ.symm q).2) ∧ R (q.1, (Λ.symm q).2) = q.2 := by
  have h1 := Λ.right_inv hq
  rw [hΛc] at h1
  have h2 : Λ.symm q = (q.1, (Λ.symm q).2) := Prod.ext (congrArg Prod.fst h1 :) rfl
  refine ⟨h2, ?_⟩
  rw [← h2]
  exact congrArg Prod.snd h1

theorem map_levelChart (E₂ : End ι S₂) {θ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P}
    {g₂ : P → S₂.space × ℝ} (hg₂ : ∀ p, g₂ (E₂.map p) = p)
    {Λ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) ((Fin m → ℝ) × ℝ)}
    (hΛc : ∀ p, Λ p = (p.1, (g₂ (θ p)).2)) (hΛN : ∀ p ∈ Λ.source, θ p ∈ range E₂.map)
    {q : (Fin m → ℝ) × ℝ} (hq : q ∈ Λ.target) :
    E₂.map ((g₂ (θ (Λ.symm q))).1, q.2) = θ (Λ.symm q) := by
  obtain ⟨p, hp⟩ := hΛN _ (Λ.map_target hq)
  have h2 : (g₂ (θ (Λ.symm q))).2 = q.2 := by
    have h1 := Λ.right_inv hq
    rw [hΛc] at h1
    exact congrArg Prod.snd h1
  rw [← hp, hg₂] at h2 ⊢
  rw [← h2]

theorem exists_pushedChart [IsManifold (closedModel (m + 1)) ∞ P] [T2Space P]
    (hι : IsOpenEmbedding ι) (E₁ : End ι S₁) (E₂ : End ι S₂)
    (hdisj : Disjoint E₁.region E₂.region)
    {F : Set (UnitAddTorus (Fin (m + 1)))} (hF : IsClosed F)
    (hF₁ : Disjoint F E₁.region) (hF₂ : Disjoint F E₂.region)
    (hW : IsPreconnected (ι ⁻¹' (E₁.hull 0 ∪ E₂.hull 0 ∪ F)ᶜ))
    {θ₁ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P}
    (hθ₁s : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) θ₁)
    (hθ₁src : θ₁.source = ballSet m 1 ×ˢ univ) {A₁ : (Fin m → ℝ) → S₁.space}
    (hθ₁c : ∀ p, θ₁ p = E₁.map (A₁ p.1, p.2)) (y₂ : S₂.space) :
    ∃ θ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P,
      IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) θ ∧
      θ.source = ballSet m 1 ×ˢ univ ∧
      (∀ x u, u ≤ 0 → θ (x, u) = E₁.map (A₁ x, u)) ∧
      (∀ x u, 0 < u → ι (θ (x, u)) ∉ E₁.hull 0 ∪ E₂.hull 0 ∪ F) ∧
      θ (0, 1 / 2) = E₂.map (y₂, 1 / 2) := by
  set W : Set P := ι ⁻¹' (E₁.hull 0 ∪ E₂.hull 0 ∪ F)ᶜ with hWdef
  have hWo : IsOpen W :=
    (((E₁.isCompact_hull' 0).isClosed.union (E₂.isCompact_hull' 0).isClosed).union
      hF).isOpen_compl.preimage hι.continuous
  have hpoint₁ : ∀ x u, ι (θ₁ (x, u)) = E₁.point (A₁ x, u) := fun x u => by
    rw [hθ₁c]
    rfl
  have hθ₁region : ∀ x u, ι (θ₁ (x, u)) ∈ E₁.region := fun x u => by
    rw [hpoint₁]
    exact Or.inr (mem_range_self _)
  have hθ₁W : ∀ x u, 0 < u → θ₁ (x, u) ∈ W := by
    intro x u hu
    change ι (θ₁ (x, u)) ∈ (E₁.hull 0 ∪ E₂.hull 0 ∪ F)ᶜ
    rintro ((h | h) | h)
    · rw [hpoint₁, E₁.point_mem_hull_iff hι] at h
      exact (not_lt.2 h) hu
    · exact disjoint_left.1 hdisj (hθ₁region x u) (E₂.hull_subset_region 0 h)
    · exact disjoint_left.1 hF₁ h (hθ₁region x u)
  have hqW : E₂.map (y₂, 1 / 2) ∈ W := by
    change E₂.point (y₂, 1 / 2) ∈ (E₁.hull 0 ∪ E₂.hull 0 ∪ F)ᶜ
    have hr : E₂.point (y₂, 1 / 2) ∈ E₂.region := Or.inr (mem_range_self _)
    rintro ((h | h) | h)
    · exact disjoint_left.1 hdisj (E₁.hull_subset_region 0 h) hr
    · rw [E₂.point_mem_hull_iff hι] at h
      norm_num at h
    · exact disjoint_left.1 hF₂ h hr
  obtain ⟨H, hHpq, K₀, hK₀, hK₀W, hHfix⟩ := isMovable_of_isPreconnected
    (F := Fin (m + 1) → ℝ) hWo hW (hθ₁W 0 (1 / 2) (by norm_num)) hqW
  have hHW : ∀ z ∈ W, H z ∈ W := by
    intro z hz
    by_contra h
    have h1 : H (H z) = H z := hHfix _ fun hc => h (hK₀W hc)
    have h2 : H z = z := H.injective h1
    rw [h2] at h
    exact h hz
  have hHid : ∀ z ∉ W, H z = z := fun z hz => hHfix z fun hc => hz (hK₀W hc)
  set HH : OpenPartialHomeomorph P P := H.toHomeomorph.toOpenPartialHomeomorph with hHH
  have hHHs : IsSmoothChart (closedModel (m + 1)) (closedModel (m + 1)) HH :=
    ⟨H.contMDiff.contMDiffOn, H.symm.contMDiff.contMDiffOn⟩
  refine ⟨θ₁.trans HH, hθ₁s.trans hHHs, ?_, fun x u hu => ?_, fun x u hu => ?_, hHpq⟩
  · rw [← hθ₁src, OpenPartialHomeomorph.trans_source]
    exact inter_eq_left.2 fun p _ => mem_univ _
  · rw [← hθ₁c (x, u)]
    change H (θ₁ (x, u)) = _
    refine hHid _ fun h => h (Or.inl (Or.inl ?_))
    rw [hpoint₁, E₁.point_mem_hull_iff hι]
    exact hu
  · exact hHW _ (hθ₁W x u hu)

theorem exists_firstHit (hι : IsOpenEmbedding ι) (E₁ : End ι S₁) (E₂ : End ι S₂)
    (hdisj : Disjoint E₁.region E₂.region) {θ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P}
    (hθs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) θ) {g₂ : P → S₂.space × ℝ}
    (hg₂ : ∀ p, g₂ (E₂.map p) = p)
    (hg₂s : ∀ p, ContMDiffAt (closedModel (m + 1)) (endModel m) ∞ g₂ (E₂.map p))
    (hθmem : ∀ u : ℝ, ((0 : Fin m → ℝ), u) ∈ θ.source) (h00 : ι (θ (0, 0)) ∈ E₁.region)
    (hcore : ∀ u, 0 < u → ι (θ (0, u)) ∉ E₂.core) {y₂ : S₂.space}
    (hhalf : θ (0, 1 / 2) = E₂.map (y₂, 1 / 2)) :
    ∃ ρ us : ℝ, ∃ y : S₂.space, ρ ∈ Ioo (1 / 2 : ℝ) 1 ∧ 0 < us ∧ us ≤ 1 / 2 ∧
      θ (0, us) = E₂.map (y, ρ) ∧ (∀ w, 0 < w → w < us → ι (θ (0, w)) ∉ E₂.hull ρ) ∧
      deriv (fun u => (g₂ (θ (0, u))).2) us < 0 := by
  have : Nonempty (S₂.space × ℝ) := ⟨(y₂, 0)⟩
  set γ : ℝ → P := fun u => θ (0, u) with hγ
  have hγc : Continuous γ := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    exact (θ.continuousAt (hθmem u)).comp (continuousAt_const.prodMk continuousAt_id)
  have hg₂r : ∀ z ∈ range E₂.map, E₂.map (g₂ z) = z := by
    rintro _ ⟨p, rfl⟩
    rw [hg₂]
  set O : Set ℝ := γ ⁻¹' range E₂.map with hO
  have hOo : IsOpen O := E₂.embedding.isOpenEmbedding.isOpen_range.preimage hγc
  set h : ℝ → ℝ := fun u => (g₂ (γ u)).2 with hh
  have hhsm : ContDiffOn ℝ ∞ h O := by
    intro u hu
    have h1 := contMDiffAt_level E₂ hθs hg₂s (hθmem u) hu
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ h u :=
      contMDiffAt_snd.comp u (h1.comp u (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt)
    exact (contMDiffAt_iff_contDiffAt.1 h2).contDiffWithinAt
  set Z : Set ℝ := {u ∈ O | deriv h u = 0} with hZ
  have hnull : volume (h '' Z) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun u => fderiv ℝ h u) (fun u hu => ?_) fun u hu => ?_
    · exact ((hhsm.contDiffAt (hOo.mem_nhds hu.1)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    · have e : fderiv ℝ h u = 0 := by
        ext
        rw [fderiv_apply_one_eq_deriv, hu.2]
        rfl
      rw [e]
      change LinearMap.det ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = 0
      simp
  obtain ⟨ρ, hρI, hρZ⟩ : ∃ ρ ∈ Ioo (1 / 2 : ℝ) 1, ρ ∉ h '' Z := by
    by_contra hc
    push Not at hc
    have h1 := measure_mono (μ := volume) (show Ioo (1 / 2 : ℝ) 1 ⊆ h '' Z from hc)
    rw [hnull, Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
    norm_num at h1
  set A : Set ℝ := Icc 0 (1 / 2) ∩ (fun u => ι (γ u)) ⁻¹' E₂.hull ρ with hA
  have hAc : IsCompact A :=
    isCompact_Icc.inter_right
      ((E₂.isCompact_hull' ρ).isClosed.preimage (hι.continuous.comp hγc))
  have hhalfA : (1 / 2 : ℝ) ∈ A := by
    refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    change ι (θ (0, 1 / 2)) ∈ E₂.hull ρ
    rw [hhalf]
    exact (E₂.point_mem_hull_iff hι (p := (y₂, 1 / 2))).2 hρI.1.le
  set us := sInf A with hus
  have husA : us ∈ A := hAc.sInf_mem ⟨_, hhalfA⟩
  have husle : ∀ u ∈ A, us ≤ u := fun u hu => csInf_le hAc.bddBelow hu
  have h0A : (0 : ℝ) ∉ A := by
    intro hc
    exact disjoint_left.1 hdisj h00 (E₂.hull_subset_region ρ hc.2)
  have hus0 : 0 < us := lt_of_le_of_ne husA.1.1 fun e => h0A (e ▸ husA)
  have hus2 : us ≤ 1 / 2 := husA.1.2
  obtain ⟨ys, rs, hrs, hγus⟩ : ∃ y, ∃ r ≤ ρ, γ us = E₂.map (y, r) := by
    rcases husA.2 with hc | ⟨⟨y, r⟩, ⟨-, hr⟩, e⟩
    · exact (hcore us hus0 hc).elim
    · exact ⟨y, r, hr, (hι.injective e).symm⟩
  have husO : us ∈ O := ⟨(ys, rs), hγus.symm⟩
  have hhus : h us = rs := by
    simp only [hh, hγus, hg₂]
  have habove : ∀ u ∈ O, 0 < u → u < us → ρ < h u := by
    intro u hu hu0 huu
    by_contra hc
    have h1 : u ∈ A := by
      refine ⟨⟨hu0.le, huu.le.trans hus2⟩, ?_⟩
      change ι (γ u) ∈ E₂.hull ρ
      rw [← hg₂r _ hu]
      exact (E₂.point_mem_hull_iff hι (p := g₂ (γ u))).2 (not_lt.1 hc)
    exact (not_le.2 huu) (husle u h1)
  have hev : ∀ᶠ u in 𝓝[<] us, ρ < h u := by
    have h1 : ∀ᶠ u in 𝓝 us, u ∈ O ∧ 0 < u :=
      Filter.Eventually.and (hOo.mem_nhds husO) (lt_mem_nhds hus0)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with u hu huu
    exact habove u hu.1 hu.2 huu
  have hhd : HasDerivAt h (deriv h us) us :=
    ((hhsm.contDiffAt (hOo.mem_nhds husO)).differentiableAt (by simp)).hasDerivAt
  have hhρ : h us = ρ := by
    refine le_antisymm (hhus.trans_le hrs) ?_
    exact ge_of_tendsto (hhd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hev.mono fun u hu => hu.le)
  have hderiv : deriv h us < 0 := by
    have hne : deriv h us ≠ 0 := fun e => hρZ ⟨us, ⟨husO, e⟩, hhρ⟩
    refine lt_of_le_of_ne ?_ hne
    have h1 := hhd.tendsto_slope.mono_left (nhdsWithin_mono us fun u (hu : u ∈ Iio us) => hu.ne)
    refine le_of_tendsto h1 ?_
    filter_upwards [hev, self_mem_nhdsWithin] with u hu huu
    have huu : u < us := huu
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (by rw [hhρ]; linarith) (by linarith)
  have hrs' : rs = ρ := hhus.symm.trans hhρ
  refine ⟨ρ, us, ys, hρI, hus0, hus2, hγus.trans (by rw [hrs']), fun w hw0 hwu hc => ?_, hderiv⟩
  have h1 : w ∈ A := ⟨⟨hw0.le, hwu.le.trans hus2⟩, hc⟩
  exact (not_le.2 hwu) (husle w h1)

theorem exists_levelChart (E₂ : End ι S₂) {θ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P}
    (hθs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) θ) {g₂ : P → S₂.space × ℝ}
    (hg₂s : ∀ p, ContMDiffAt (closedModel (m + 1)) (endModel m) ∞ g₂ (E₂.map p))
    {us ρ : ℝ} {y : S₂.space} (h0θ : ((0 : Fin m → ℝ), us) ∈ θ.source)
    (hpt : θ (0, us) = E₂.map (y, ρ)) (hderiv : deriv (fun u => (g₂ (θ (0, u))).2) us < 0) :
    ∃ Λ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) ((Fin m → ℝ) × ℝ),
      IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, (Fin m → ℝ) × ℝ) Λ ∧ (0, us) ∈ Λ.source ∧
      Λ.source ⊆ θ.source ∧ (∀ p ∈ Λ.source, θ p ∈ range E₂.map) ∧
      (∀ p, Λ p = (p.1, (g₂ (θ p)).2)) ∧
      (∀ p ∈ Λ.source, ∃ d < 0, HasDerivAt (fun w => (g₂ (θ (p.1, w))).2) d p.2) ∧
      ∀ q ∈ Λ.target, (fderiv ℝ Λ.symm q).det < 0 := by
  set N : Set P := range E₂.map with hN
  have hNo : IsOpen N := E₂.embedding.isOpenEmbedding.isOpen_range
  set Ω : Set ((Fin m → ℝ) × ℝ) := θ.source ∩ θ ⁻¹' N with hΩ
  have hΩo : IsOpen Ω := θ.isOpen_inter_preimage hNo
  set R : (Fin m → ℝ) × ℝ → ℝ := fun p => (g₂ (θ p)).2 with hR
  have hRs : ContDiffOn ℝ ∞ R Ω := fun p hp =>
    (contMDiffAt_iff_contDiffAt.1
      (contMDiffAt_snd.comp p (contMDiffAt_level E₂ hθs hg₂s hp.1 hp.2))).contDiffWithinAt
  have h0Ω : ((0 : Fin m → ℝ), us) ∈ Ω := ⟨h0θ, ⟨(y, ρ), hpt.symm⟩⟩
  set Rv : (Fin m → ℝ) × ℝ → (Fin m → ℝ) × ℝ := fun p => (p.1, R p) with hRv
  have hRvs : ContDiffOn ℝ ∞ Rv Ω := contDiff_fst.contDiffOn.prodMk hRs
  set dR : (Fin m → ℝ) × ℝ → ℝ := fun p => fderiv ℝ R p (0, 1) with hdR
  have hdRc : ContinuousOn dR Ω :=
    (hRs.continuousOn_fderiv_of_isOpen hΩo (by simp)).clm_apply continuousOn_const
  have hRd : ∀ p ∈ Ω, HasFDerivAt R (fderiv ℝ R p) p := fun p hp =>
    ((hRs.contDiffAt (hΩo.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hRline : ∀ x u, (x, u) ∈ Ω → HasDerivAt (fun w => R (x, w)) (dR (x, u)) u := by
    intro x u hp
    exact HasFDerivAt.comp_hasDerivAt (f := fun w : ℝ => (x, w)) u (hRd _ hp)
      ((hasDerivAt_const u x).prodMk (hasDerivAt_id u))
  have hdR0 : dR (0, us) < 0 := by
    have e := (hRline 0 us h0Ω).deriv
    rw [← e]
    exact hderiv
  set Ω' : Set ((Fin m → ℝ) × ℝ) := Ω ∩ dR ⁻¹' Iio 0 with hΩ'
  have hΩ'o : IsOpen Ω' := hdRc.isOpen_inter_preimage hΩo isOpen_Iio
  have hL : ∀ p ∈ Ω', ∃ L : ((Fin m → ℝ) × ℝ) ≃L[ℝ] ((Fin m → ℝ) × ℝ),
      HasFDerivAt Rv (L : (Fin m → ℝ) × ℝ →L[ℝ] (Fin m → ℝ) × ℝ) p := by
    intro p hp
    set D : (Fin m → ℝ) × ℝ →L[ℝ] (Fin m → ℝ) × ℝ :=
      (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).prod (fderiv ℝ R p) with hD
    have hinj : Injective D := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨x, t⟩ := v
      have h1 : x = 0 := congrArg Prod.fst hv
      have h2 : fderiv ℝ R p (x, t) = 0 := congrArg Prod.snd hv
      have h3 : ((x, t) : (Fin m → ℝ) × ℝ) = t • (0, 1) := by
        rw [h1]
        simp
      rw [h3, map_smul, smul_eq_mul] at h2
      have h4 : t = 0 := (mul_eq_zero.1 h2).resolve_right (ne_of_lt hp.2)
      rw [h1, h4]
      rfl
    refine ⟨(LinearEquiv.ofInjectiveEndo (D : (Fin m → ℝ) × ℝ →ₗ[ℝ] (Fin m → ℝ) × ℝ)
      hinj).toContinuousLinearEquiv, ?_⟩
    have e : ((LinearEquiv.ofInjectiveEndo (D : (Fin m → ℝ) × ℝ →ₗ[ℝ] (Fin m → ℝ) × ℝ)
        hinj).toContinuousLinearEquiv : (Fin m → ℝ) × ℝ →L[ℝ] (Fin m → ℝ) × ℝ) = D := by
      ext <;> rfl
    rw [e]
    exact hasFDerivAt_fst.prodMk (hRd p hp.1)
  have h0Ω' : ((0 : Fin m → ℝ), us) ∈ Ω' := ⟨h0Ω, hdR0⟩
  obtain ⟨L₀, hL₀⟩ := hL _ h0Ω'
  obtain ⟨Λ, hΛs, hΛ0, hΛsub, hΛc⟩ := exists_smoothChart_of_contDiffAt hΩ'o h0Ω'
    (hRvs.mono inter_subset_left) L₀ hL₀
  refine ⟨Λ, hΛs, hΛ0, fun p hp => (hΛsub hp).1.1, fun p hp => (hΛsub hp).1.2,
    fun p => by rw [hΛc], fun p hp => ⟨dR p, (hΛsub hp).2, hRline p.1 p.2 (hΛsub hp).1⟩,
    fun q hq => ?_⟩
  set MΛ := fderiv ℝ Λ.symm q with hMΛ
  set p₀ : (Fin m → ℝ) × ℝ := Λ.symm q with hp₀
  have hp₀s : p₀ ∈ Λ.source := Λ.map_target hq
  have hp₀' : p₀ ∈ Ω' := hΛsub hp₀s
  set Rd := fderiv ℝ R p₀ with hRd'
  set k := dR p₀ with hk
  have hk0 : k < 0 := hp₀'.2
  set D : ℝ → (Fin m → ℝ) × ℝ →L[ℝ] (Fin m → ℝ) × ℝ := fun t =>
    (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).prod
      (t • (Rd.comp ((ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ))) +
        k • ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ) with hD
  have hsplit : ∀ (x : Fin m → ℝ) (s : ℝ), Rd (x, s) = Rd (x, 0) + k * s := by
    intro x s
    have h : ((x, s) : (Fin m → ℝ) × ℝ) = (x, 0) + s • (0, 1) := by simp
    rw [h, map_add, map_smul, smul_eq_mul, mul_comm]
  have hDinj : ∀ t, Injective (D t) := by
    intro t
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨x, s⟩ := v
    have h1 : x = 0 := congrArg Prod.fst hv
    have h2 : t * Rd (x, 0) + k * s = 0 := congrArg Prod.snd hv
    rw [h1, show ((0 : Fin m → ℝ), (0 : ℝ)) = 0 from rfl, map_zero, mul_zero, zero_add] at h2
    have h3 : s = 0 := (mul_eq_zero.1 h2).resolve_left hk0.ne
    rw [h1, h3]
    rfl
  have hDdet : ∀ t, (D t).det ≠ 0 := fun t =>
    ((LinearEquiv.ofInjectiveEndo (D t : (Fin m → ℝ) × ℝ →ₗ[ℝ] (Fin m → ℝ) × ℝ)
      (hDinj t)).isUnit_det').ne_zero
  have hDc' : Continuous fun t => (D t).det := by
    refine ContinuousLinearMap.continuous_det.comp ?_
    have h : Continuous fun t : ℝ => (ContinuousLinearMap.prodₗᵢ ℝ :
        _ ≃ₗᵢ[ℝ] (Fin m → ℝ) × ℝ →L[ℝ] (Fin m → ℝ) × ℝ)
        (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ,
        t • (Rd.comp ((ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ).comp
          (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ))) +
        k • ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ) :=
      (LinearIsometryEquiv.continuous _).comp (continuous_const.prodMk
        ((continuous_id.smul continuous_const).add continuous_const))
    exact h
  have h01 : 0 < (D 0).det * (D 1).det :=
    mul_pos_of_continuousOn isPreconnected_univ hDc'.continuousOn (fun t _ => hDdet t)
      (mem_univ 0) (mem_univ 1)
  have h0 : (D 0).det = k := by
    have e : (D 0 : (Fin m → ℝ) × ℝ →ₗ[ℝ] (Fin m → ℝ) × ℝ) =
        LinearMap.prodMap LinearMap.id (k • LinearMap.id) := by
      ext <;> simp [hD]
    change LinearMap.det (D 0 : (Fin m → ℝ) × ℝ →ₗ[ℝ] (Fin m → ℝ) × ℝ) = k
    rw [e, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul,
      LinearMap.det_id, mul_one, Module.finrank_self, pow_one]
  have h1neg : (D 1).det < 0 := by
    rw [h0] at h01
    exact neg_of_mul_pos_right h01 hk0.le
  have hRvd : HasFDerivAt Λ (D 1) p₀ := by
    have h : HasFDerivAt Rv ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).prod Rd) p₀ :=
      hasFDerivAt_fst.prodMk (hRd p₀ hp₀'.1)
    have e : D 1 = (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).prod Rd := by
      refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
      change (1 : ℝ) * Rd (v.1, 0) + k * v.2 = Rd v
      rw [one_mul]
      exact (hsplit v.1 v.2).symm
    rw [hΛc, e]
    exact h
  have hsd : HasFDerivAt Λ.symm MΛ q :=
    ((hΛs.contMDiffAt_symm hq).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hcomp : (D 1).comp MΛ = ContinuousLinearMap.id ℝ ((Fin m → ℝ) × ℝ) := by
    have h := hRvd.comp q hsd
    have he : Λ ∘ Λ.symm =ᶠ[𝓝 q] id := by
      filter_upwards [Λ.open_target.mem_nhds hq] with z hz
      exact Λ.right_inv hz
    exact (h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id _)
  have hprod : (D 1).det * MΛ.det = 1 := by
    have h := congrArg ContinuousLinearMap.det hcomp
    change LinearMap.det (((D 1 : (Fin m → ℝ) × ℝ →ₗ[ℝ] (Fin m → ℝ) × ℝ)).comp
      (MΛ : (Fin m → ℝ) × ℝ →ₗ[ℝ] (Fin m → ℝ) × ℝ)) = LinearMap.det LinearMap.id at h
    rw [LinearMap.det_comp, LinearMap.det_id] at h
    exact h
  exact neg_of_mul_pos_right (show 0 < (D 1).det * MΛ.det by
    rw [hprod]
    exact one_pos) h1neg.le

theorem exists_flatten {ρ δ : ℝ} (hδ : 0 < δ) :
    ∃ gl : ℝ → ℝ, ContDiff ℝ ∞ gl ∧ (∀ r, ρ - δ / 4 ≤ r → gl r = r) ∧
      (∀ r, r ≤ ρ - 3 * δ / 4 → gl r = ρ - δ / 2) ∧ gl (ρ - δ / 2) = ρ - δ / 2 ∧
      ∀ r < ρ + δ, gl r ∈ Ioo (ρ - δ) (ρ + δ) := by
  set c := ρ - δ / 2 with hc
  set gl : ℝ → ℝ := fun r => c + (r - c) * smoothTransition ((r - (ρ - 3 * δ / 4)) / (δ / 2))
    with hgl
  have hgls : ContDiff ℝ ∞ gl :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul
      (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hgl_hi : ∀ r, ρ - δ / 4 ≤ r → gl r = r := by
    intro r hr
    simp only [hgl]
    rw [smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by positivity)]
      linarith)]
    ring
  have hgl_lo : ∀ r, r ≤ ρ - 3 * δ / 4 → gl r = c := by
    intro r hr
    simp only [hgl]
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity)), mul_zero, add_zero]
  have hgl_mem : ∀ r < ρ + δ, gl r ∈ Ioo (ρ - δ) (ρ + δ) := by
    intro r hr
    rcases le_or_gt r (ρ - 3 * δ / 4) with h1 | h1
    · rw [hgl_lo r h1]
      exact ⟨by rw [hc]; linarith, by rw [hc]; linarith⟩
    rcases le_or_gt (ρ - δ / 4) r with h2 | h2
    · rw [hgl_hi r h2]
      exact ⟨by linarith, hr⟩
    have s0 := smoothTransition.nonneg ((r - (ρ - 3 * δ / 4)) / (δ / 2))
    have s1 := smoothTransition.le_one ((r - (ρ - 3 * δ / 4)) / (δ / 2))
    set s := smoothTransition ((r - (ρ - 3 * δ / 4)) / (δ / 2))
    have e : gl r = (1 - s) * c + s * r := by
      simp only [hgl]
      ring
    have hcI : c ∈ Icc (ρ - 3 * δ / 4) (ρ - δ / 4) := ⟨by rw [hc]; linarith, by rw [hc]; linarith⟩
    have h3 := (convex_Icc (ρ - 3 * δ / 4) (ρ - δ / 4)) hcI ⟨h1.le, h2.le⟩
      (sub_nonneg.2 s1) s0 (by ring)
    rw [smul_eq_mul, smul_eq_mul, ← e] at h3
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hglc : gl c = c := by simp only [hgl, sub_self, zero_mul, add_zero]
  exact ⟨gl, hgls, hgl_hi, hgl_lo, hglc, hgl_mem⟩

theorem exists_sliceCharts (E₂ : End ι S₂) {θ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P}
    (hθs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) θ) {g₂ : P → S₂.space × ℝ}
    (hg₂ : ∀ p, g₂ (E₂.map p) = p)
    (hg₂s : ∀ p, ContMDiffAt (closedModel (m + 1)) (endModel m) ∞ g₂ (E₂.map p))
    {Λ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) ((Fin m → ℝ) × ℝ)}
    (hΛs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, (Fin m → ℝ) × ℝ) Λ)
    (hΛsrc : Λ.source ⊆ θ.source) (hΛN : ∀ p ∈ Λ.source, θ p ∈ range E₂.map)
    (hΛc : ∀ p, Λ p = (p.1, (g₂ (θ p)).2)) {ε₀ ρ δ c : ℝ} {gl : ℝ → ℝ} (hgls : ContDiff ℝ ∞ gl)
    (hbox : ∀ x ∈ ballSet m ε₀, ∀ r < ρ + δ, (x, gl r) ∈ Λ.target) (hglc : gl c = c)
    (hcρ : c < ρ + δ) :
    ∃ Ψc : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) (S₂.space × ℝ),
    ∃ Zc : OpenPartialHomeomorph (Fin m → ℝ) S₂.space,
      IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (endModel m) Ψc ∧
      Ψc.source = ballSet m ε₀ ×ˢ Iio (ρ + δ) ∧
      (∀ q, Ψc q = ((g₂ (θ (Λ.symm (q.1, gl q.2)))).1, q.2)) ∧
      IsSmoothChart 𝓘(ℝ, Fin m → ℝ) (closedModel m) Zc ∧ Zc.source = ballSet m ε₀ ∧
      ∀ x, Zc x = (g₂ (θ (Λ.symm (x, c)))).1 := by
  have : Nonempty (S₂.space × ℝ) := ⟨((g₂ (θ 0)).1, 0)⟩
  set Yt : (Fin m → ℝ) × ℝ → S₂.space := fun q => (g₂ (θ (Λ.symm (q.1, q.2)))).1 with hYt
  have hYtθ : ∀ q ∈ Λ.target, E₂.map (Yt q, q.2) = θ (Λ.symm q) := fun q hq =>
    map_levelChart E₂ hg₂ hΛc hΛN hq
  set Sbox : Set ((Fin m → ℝ) × ℝ) := ballSet m ε₀ ×ˢ Iio (ρ + δ) with hSbox
  have hSboxo : IsOpen Sbox := (isOpen_ballSet ε₀).prod isOpen_Iio
  set Ψ₂ : (Fin m → ℝ) × ℝ → S₂.space × ℝ := fun q => (Yt (q.1, gl q.2), q.2) with hΨ₂
  have hΨmem : ∀ q ∈ Sbox, (q.1, gl q.2) ∈ Λ.target := fun q hq => hbox _ hq.1 _ hq.2
  have hΨθ : ∀ q ∈ Sbox, E₂.map (Yt (q.1, gl q.2), gl q.2) = θ (Λ.symm (q.1, gl q.2)) :=
    fun q hq => hYtθ _ (hΨmem q hq)
  have hVU : ∀ q ∈ Λ.target, Λ.symm q ∈ θ.source := fun q hq => hΛsrc (Λ.map_target hq)
  set Ψi : S₂.space × ℝ → (Fin m → ℝ) × ℝ :=
    fun z => ((Λ (θ.symm (E₂.map (z.1, gl z.2)))).1, z.2) with hΨi
  have hΨleft : ∀ q ∈ Sbox, Ψi (Ψ₂ q) = q := by
    intro q hq
    have h1 := hΨθ q hq
    have h2 := hΨmem q hq
    refine Prod.ext ?_ rfl
    change (Λ (θ.symm (E₂.map (Yt (q.1, gl q.2), gl q.2)))).1 = q.1
    rw [h1, θ.left_inv (hVU _ h2), Λ.right_inv h2]
  have hΨdata : ∀ q ∈ Sbox,
      ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) (endModel m) ∞ Ψ₂ q ∧
      ContMDiffAt (endModel m) 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞ Ψi (Ψ₂ q) ∧
      ∀ᶠ z in 𝓝 (Ψ₂ q), Ψ₂ (Ψi z) = z := by
    intro q hq
    have hm' := hΨmem q hq
    have hgq : Continuous fun q : (Fin m → ℝ) × ℝ => (q.1, gl q.2) :=
      continuous_fst.prodMk (hgls.continuous.comp continuous_snd)
    have h1 : ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) (endModel m) ∞
        (fun q : (Fin m → ℝ) × ℝ => g₂ (θ (Λ.symm (q.1, gl q.2)))) q := by
      have ha : ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞
          (fun q : (Fin m → ℝ) × ℝ => Λ.symm (q.1, gl q.2)) q :=
        (hΛs.contMDiffAt_symm hm').comp q
          (contDiff_fst.prodMk (hgls.comp contDiff_snd)).contMDiff.contMDiffAt
      have hb := contMDiffAt_level E₂ hθs hg₂s (hVU _ hm') (hΛN _ (Λ.map_target hm'))
      exact hb.comp (f := fun q : (Fin m → ℝ) × ℝ => Λ.symm (q.1, gl q.2)) q ha
    have h2 : ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) (endModel m) ∞ Ψ₂ q :=
      (contMDiffAt_fst.comp q h1).prodMk
        (contDiff_snd.contMDiff.contMDiffAt :
          ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, ℝ) ∞
            (fun p : (Fin m → ℝ) × ℝ => p.2) q)
    set z₀ := Ψ₂ q with hz₀
    set p₀ : (Fin m → ℝ) × ℝ := Λ.symm (q.1, gl q.2) with hp₀
    have hp₀θ : p₀ ∈ θ.source := hVU _ hm'
    have hEz : E₂.map (z₀.1, gl z₀.2) = θ p₀ := hΨθ q hq
    have hp₀Λ : p₀ ∈ Λ.source := Λ.map_target hm'
    have hzm : ContMDiffAt (endModel m) (closedModel (m + 1)) ∞
        (fun z : S₂.space × ℝ => E₂.map (z.1, gl z.2)) z₀ :=
      E₂.embedding.isLocalDiffeomorph.contMDiff.contMDiffAt.comp z₀
        (contMDiffAt_fst.prodMk (hgls.contMDiff.contMDiffAt.comp z₀ contMDiffAt_snd))
    have hθt : θ p₀ ∈ θ.target := θ.map_source hp₀θ
    have hsymm₀ : θ.symm (E₂.map (z₀.1, gl z₀.2)) = p₀ := by
      rw [hEz, θ.left_inv hp₀θ]
    have h3 : ContMDiffAt (endModel m) 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞
        (fun z : S₂.space × ℝ => θ.symm (E₂.map (z.1, gl z.2))) z₀ := by
      refine ContMDiffAt.comp z₀ ?_ hzm
      rw [hEz]
      exact hθs.contMDiffAt_symm hθt
    have h4 : ContMDiffAt (endModel m) 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞
        (fun z : S₂.space × ℝ => Λ (θ.symm (E₂.map (z.1, gl z.2)))) z₀ := by
      refine ContMDiffAt.comp z₀ ?_ h3
      rw [hsymm₀]
      exact hΛs.contMDiffAt hp₀Λ
    have h5 : ContMDiffAt (endModel m) 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞ Ψi z₀ := by
      have h6 : ContMDiffAt (endModel m) 𝓘(ℝ, Fin m → ℝ) ∞
          (fun z : S₂.space × ℝ => (Λ (θ.symm (E₂.map (z.1, gl z.2)))).1) z₀ :=
        contDiff_fst.contMDiff.contMDiffAt.comp z₀ h4
      have h7 : ContMDiffAt (endModel m) 𝓘(ℝ, ℝ) ∞ (fun z : S₂.space × ℝ => z.2) z₀ :=
        contMDiffAt_snd
      have h8 := h6.prodMk h7
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact h8
    refine ⟨h2, h5, ?_⟩
    have c1 : ∀ᶠ z in 𝓝 z₀, E₂.map (z.1, gl z.2) ∈ θ.target :=
      hzm.continuousAt.preimage_mem_nhds (θ.open_target.mem_nhds (hEz ▸ hθt))
    have c2 : ∀ᶠ z in 𝓝 z₀, θ.symm (E₂.map (z.1, gl z.2)) ∈ Λ.source :=
      h3.continuousAt.preimage_mem_nhds (Λ.open_source.mem_nhds (hsymm₀.symm ▸ hp₀Λ))
    filter_upwards [c1, c2] with z hz1 hz2
    set p := θ.symm (E₂.map (z.1, gl z.2)) with hp
    have hθp : θ p = E₂.map (z.1, gl z.2) := θ.right_inv hz1
    have hgp : g₂ (θ p) = (z.1, gl z.2) := by rw [hθp, hg₂]
    have hRp : (g₂ (θ p)).2 = gl z.2 := congrArg Prod.snd hgp
    have hΛp : Λ p = (p.1, gl z.2) := by
      rw [hΛc]
      exact Prod.ext rfl hRp
    refine Prod.ext ?_ rfl
    change (g₂ (θ (Λ.symm ((Λ p).1, gl z.2)))).1 = z.1
    rw [hΛp]
    change (g₂ (θ (Λ.symm (p.1, gl z.2)))).1 = z.1
    rw [← hΛp, Λ.left_inv hz2, hgp]
  obtain ⟨Ψc, hΨcs, hΨcsrc, hΨcc⟩ := exists_smoothChart_of_inverse (I := 𝓘(ℝ, (Fin m → ℝ) × ℝ))
    (J := endModel m) (a := Ψ₂) (b := Ψi) hSboxo
    (fun q hq => (hΨdata q hq).1.contMDiffWithinAt)
    (fun q hq => ⟨(hΨdata q hq).2.1, hΨleft q hq, (hΨdata q hq).2.2⟩)
  set Zf : (Fin m → ℝ) → S₂.space := fun x => Yt (x, c) with hZf
  have hxc : ∀ x ∈ ballSet m ε₀, (x, c) ∈ Sbox := fun x hx => ⟨hx, mem_Iio.2 hcρ⟩
  set Zi : S₂.space → Fin m → ℝ := fun y => (Ψi (y, c)).1 with hZi
  have hZdata : ∀ x ∈ ballSet m ε₀,
      ContMDiffAt 𝓘(ℝ, Fin m → ℝ) (closedModel m) ∞ Zf x ∧
      ContMDiffAt (closedModel m) 𝓘(ℝ, Fin m → ℝ) ∞ Zi (Zf x) ∧ Zi (Zf x) = x ∧
      ∀ᶠ y in 𝓝 (Zf x), Zf (Zi y) = y := by
    intro x hx
    obtain ⟨d1, d2, d3⟩ := hΨdata _ (hxc x hx)
    have e0 : Ψ₂ (x, c) = (Zf x, c) := by
      change (Yt (x, gl c), c) = (Yt (x, c), c)
      rw [hglc]
    rw [e0] at d2 d3
    have h1 : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) (closedModel m) ∞ Zf x := by
      have h := (contMDiffAt_fst.comp (x, c) d1).comp x
        (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_)
      change Yt (x', c) = Yt (x', gl c)
      rw [hglc]
    have h2 : ContMDiffAt (closedModel m) 𝓘(ℝ, Fin m → ℝ) ∞ Zi (Zf x) := by
      have hk : ContMDiffAt (closedModel m) (endModel m) ∞ (fun y : S₂.space => (y, c)) (Zf x) :=
        contMDiffAt_id.prodMk contMDiffAt_const
      exact (contDiff_fst.contMDiff.contMDiffAt).comp (Zf x) (d2.comp (Zf x) hk)
    have h3 : Zi (Zf x) = x := by
      have := congrArg Prod.fst (hΨleft _ (hxc x hx))
      rw [e0] at this
      exact this
    refine ⟨h1, h2, h3, ?_⟩
    have hk : ContinuousAt (fun y : S₂.space => (y, c)) (Zf x) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hk.eventually d3] with y hy
    have h4 := congrArg Prod.fst hy
    have h5 : (Ψi (y, c)).2 = c := rfl
    change Yt ((Ψi (y, c)).1, gl (Ψi (y, c)).2) = y at h4
    rw [h5, hglc] at h4
    exact h4
  have : Nonempty (Fin m → ℝ) := ⟨0⟩
  obtain ⟨Zc, hZcs, hZcsrc, hZcc⟩ := exists_smoothChart_of_inverse (I := 𝓘(ℝ, Fin m → ℝ))
    (J := closedModel m) (a := Zf) (b := Zi) (isOpen_ballSet ε₀)
    (fun x hx => (hZdata x hx).1.contMDiffWithinAt)
    (fun x hx => ⟨(hZdata x hx).2.1, (hZdata x hx).2.2.1, (hZdata x hx).2.2.2⟩)
  exact ⟨Ψc, Zc, hΨcs, hΨcsrc, fun q => congrFun hΨcc q, hZcs, hZcsrc,
    fun x => congrFun hZcc x⟩

theorem frameDet_chart_mul_pos {f : P → Fin (m + 1) → ℝ}
    (hf : IsLocalDiffeomorph (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ f)
    {θ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P}
    (hθs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) θ)
    (hθpre : IsPreconnected θ.source) {p q : (Fin m → ℝ) × ℝ} (hp : p ∈ θ.source)
    (hq : q ∈ θ.source) :
    0 < frameDet (fderiv ℝ (fun p => f (θ p)) p) *
      frameDet (fderiv ℝ (fun p => f (θ p)) q) := by
  have hfθs : ContMDiffOn 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (fun p => f (θ p)) θ.source := hf.contMDiff.comp_contMDiffOn hθs.smooth
  have hfθ : ContDiffOn ℝ ∞ (fun p => f (θ p)) θ.source := contMDiffOn_iff_contDiffOn.1 hfθs
  have hfθinj : ∀ p ∈ θ.source, Injective (fderiv ℝ (fun p => f (θ p)) p) := by
    intro p hp
    obtain ⟨Ψf, hz, hΨf⟩ := exists_partialDiffeomorph_of_isLocalDiffeomorphAt (hf (θ p))
    have hpt : θ p ∈ θ.target := θ.map_source hp
    have hval : f (θ p) = Ψf (θ p) := hΨf hz
    have hleft : Ψf.symm (Ψf (θ p)) = θ p := Ψf.toOpenPartialHomeomorph.left_inv hz
    have hGs : ContMDiffAt 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞
        (fun w => θ.symm (Ψf.symm w)) (f (θ p)) := by
      rw [hval]
      refine ContMDiffAt.comp _ ?_ (Ψf.contMDiffOn_invFun.contMDiffAt
        (Ψf.open_target.mem_nhds (Ψf.toOpenPartialHomeomorph.map_source hz)))
      change ContMDiffAt _ _ _ θ.symm (Ψf.symm (Ψf (θ p)))
      rw [hleft]
      exact hθs.contMDiffAt_symm hpt
    refine injective_fderiv_of_eventually_leftInverse (G := fun w => θ.symm (Ψf.symm w))
      ((hfθ.contDiffAt (θ.open_source.mem_nhds hp)).differentiableAt (by simp))
      ((contMDiffAt_iff_contDiffAt.1 hGs).differentiableAt (by simp)) ?_
    filter_upwards [θ.open_source.mem_nhds hp,
      (θ.continuousAt hp).preimage_mem_nhds (Ψf.open_source.mem_nhds hz)] with q hq1 hq2
    have h1 : f (θ q) = Ψf (θ q) := hΨf hq2
    have h2 : Ψf.symm (Ψf (θ q)) = θ q := Ψf.toOpenPartialHomeomorph.left_inv hq2
    change θ.symm (Ψf.symm (f (θ q))) = q
    rw [h1, h2, θ.left_inv hq1]
  have hfθdet : ∀ p ∈ θ.source, ∀ q ∈ θ.source,
      0 < frameDet (fderiv ℝ (fun p => f (θ p)) p) *
        frameDet (fderiv ℝ (fun p => f (θ p)) q) := by
    intro p hp q hq
    refine mul_pos_of_continuousOn hθpre
      (g := fun p => frameDet (fderiv ℝ (fun p => f (θ p)) p))
      (continuous_frameDet.comp_continuousOn
        (hfθ.continuousOn_fderiv_of_isOpen θ.open_source (by simp)))
      (fun p hp => frameDet_ne_zero (hfθinj p hp)) hp hq
  exact hfθdet p hp q hq

theorem jetDet_mul_jetDet_neg {f : P → Fin (m + 1) → ℝ}
    (hf : IsLocalDiffeomorph (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ f)
    (E₁ : End ι S₁) (E₂ : End ι S₂) {θ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P}
    (hθs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) θ)
    (hθpre : IsPreconnected θ.source) {A₁ : (Fin m → ℝ) → S₁.space}
    (hθlow : ∀ x u, u ≤ 0 → θ (x, u) = E₁.map (A₁ x, u))
    (h0m : ((0 : Fin m → ℝ), (-1 : ℝ)) ∈ θ.source) {g₂ : P → S₂.space × ℝ}
    (hg₂ : ∀ p, g₂ (E₂.map p) = p)
    (hg₂s : ∀ p, ContMDiffAt (closedModel (m + 1)) (endModel m) ∞ g₂ (E₂.map p))
    {Λ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) ((Fin m → ℝ) × ℝ)}
    (hΛs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, (Fin m → ℝ) × ℝ) Λ)
    (hΛsrc : Λ.source ⊆ θ.source) (hΛN : ∀ p ∈ Λ.source, θ p ∈ range E₂.map)
    (hΛc : ∀ p, Λ p = (p.1, (g₂ (θ p)).2)) {c : ℝ} (h0cT : ((0 : Fin m → ℝ), c) ∈ Λ.target)
    (hΛdet : (fderiv ℝ Λ.symm ((0 : Fin m → ℝ), c)).det < 0)
    {Zc : (Fin m → ℝ) → S₂.space} (hZcc : ∀ x, Zc x = (g₂ (θ (Λ.symm (x, c)))).1) :
    E₂.jetDet f Zc c * E₁.jetDet f A₁ (-1) < 0 := by
  have : Nonempty (S₂.space × ℝ) := ⟨((g₂ (θ 0)).1, 0)⟩
  set Yt : (Fin m → ℝ) × ℝ → S₂.space := fun q => (g₂ (θ (Λ.symm (q.1, q.2)))).1 with hYt
  have hYtθ : ∀ q ∈ Λ.target, E₂.map (Yt q, q.2) = θ (Λ.symm q) := fun q hq =>
    map_levelChart E₂ hg₂ hΛc hΛN hq
  have hVU : ∀ q ∈ Λ.target, Λ.symm q ∈ θ.source := fun q hq => hΛsrc (Λ.map_target hq)
  have hfθ : ContDiffOn ℝ ∞ (fun p => f (θ p)) θ.source :=
    contMDiffOn_iff_contDiffOn.1 (hf.contMDiff.comp_contMDiffOn hθs.smooth)
  set MΛ := fderiv ℝ Λ.symm ((0 : Fin m → ℝ), c) with hMΛ
  have hMΛneg : MΛ.det < 0 := hΛdet
  set G : ℝ × ((Fin m → ℝ) × ℝ) → Fin (m + 1) → ℝ :=
    fun w => f (E₂.map (Yt (w.2.1, c + w.1 * (w.2.2 - c)), w.2.2)) with hG
  set OG : Set (ℝ × ((Fin m → ℝ) × ℝ)) :=
    {w | (w.2.1, c + w.1 * (w.2.2 - c)) ∈ Λ.target} with hOG
  have hYts : ∀ q ∈ Λ.target,
      ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel m) ∞ Yt q := by
    intro q hq
    have hb := contMDiffAt_level E₂ hθs hg₂s (hVU _ hq) (hΛN _ (Λ.map_target hq))
    exact contMDiffAt_fst.comp q (hb.comp q (hΛs.contMDiffAt_symm hq))
  have hinner : Continuous fun w : ℝ × ((Fin m → ℝ) × ℝ) =>
      (w.2.1, c + w.1 * (w.2.2 - c)) := by fun_prop
  have hOGo : IsOpen OG := Λ.open_target.preimage hinner
  have hGs : ContDiffOn ℝ ∞ G OG := by
    intro w hw
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ((Fin m → ℝ) × ℝ)) 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞
        (fun w : ℝ × ((Fin m → ℝ) × ℝ) => (w.2.1, c + w.1 * (w.2.2 - c))) w :=
      (by fun_prop : ContDiff ℝ ∞ fun w : ℝ × ((Fin m → ℝ) × ℝ) =>
        (w.2.1, c + w.1 * (w.2.2 - c))).contMDiff.contMDiffAt
    have h2 := (hYts _ hw).comp w h1
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ((Fin m → ℝ) × ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun w : ℝ × ((Fin m → ℝ) × ℝ) => w.2.2) w :=
      (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt
    have h4 := (hf.contMDiff.comp E₂.embedding.isLocalDiffeomorph.contMDiff).contMDiffAt.comp w
      (h2.prodMk h3)
    exact (contMDiffAt_iff_contDiffAt.1 h4).contDiffWithinAt
  have hmemG : ∀ l : ℝ, (l, ((0 : Fin m → ℝ), c)) ∈ OG := by
    intro l
    change ((0 : Fin m → ℝ), c + l * (c - c)) ∈ Λ.target
    rw [sub_self, mul_zero, add_zero]
    exact h0cT
  set Gd : ℝ → ℝ := fun l => frameDet (fderiv ℝ (fun p => G (l, p)) (0, c)) with hGd
  have hGdc : Continuous Gd := by
    have key : ∀ l : ℝ, fderiv ℝ (fun p => G (l, p)) (0, c) =
        (fderiv ℝ G (l, (0, c))).comp
          (ContinuousLinearMap.inr ℝ ℝ ((Fin m → ℝ) × ℝ)) := by
      intro l
      have hd : DifferentiableAt ℝ G (l, (0, c)) :=
        (hGs.contDiffAt (hOGo.mem_nhds (hmemG l))).differentiableAt (by simp)
      have h2 : HasFDerivAt (fun p : (Fin m → ℝ) × ℝ => (l, p))
          (ContinuousLinearMap.inr ℝ ℝ ((Fin m → ℝ) × ℝ)) (0, c) :=
        (hasFDerivAt_const l _).prodMk (hasFDerivAt_id _)
      exact (hd.hasFDerivAt.comp (0, c) h2).fderiv
    have hc1 : Continuous fun l : ℝ => fderiv ℝ G (l, (0, c)) :=
      (hGs.continuousOn_fderiv_of_isOpen hOGo (by simp)).comp_continuous
        (continuous_id.prodMk continuous_const) hmemG
    have e : Gd = fun l => frameDet ((fderiv ℝ G (l, (0, c))).comp
        (ContinuousLinearMap.inr ℝ ℝ ((Fin m → ℝ) × ℝ))) := by
      funext l
      simp only [hGd, key]
    rw [e]
    exact continuous_frameDet.comp (hc1.clm_comp_const _)
  have hGdne : ∀ l ∈ Icc (0 : ℝ) 1, Gd l ≠ 0 := by
    intro l _
    set φ : (Fin m → ℝ) × ℝ → S₂.space × ℝ :=
      fun p => (Yt (p.1, c + l * (p.2 - c)), p.2) with hφ
    set ψ : S₂.space × ℝ → (Fin m → ℝ) × ℝ :=
      fun z => ((Λ (θ.symm (E₂.map (z.1, c + l * (z.2 - c))))).1, z.2) with hψ
    have hl0 : c + l * (c - c) = c := by ring
    have hφs : ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) (endModel m) ∞ φ (0, c) := by
      have h1 : ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel m) ∞
          (fun p : (Fin m → ℝ) × ℝ => Yt (p.1, c + l * (p.2 - c))) (0, c) := by
        have ha : ContDiff ℝ ∞ fun p : (Fin m → ℝ) × ℝ => (p.1, c + l * (p.2 - c)) := by
          fun_prop
        have hb : ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel m) ∞ Yt
            (((0 : Fin m → ℝ), c).1, c + l * (((0 : Fin m → ℝ), c).2 - c)) := by
          change ContMDiffAt _ _ _ Yt (0, c + l * (c - c))
          rw [hl0]
          exact hYts _ h0cT
        exact hb.comp (f := fun p : (Fin m → ℝ) × ℝ => (p.1, c + l * (p.2 - c))) (0, c)
          ha.contMDiff.contMDiffAt
      have h2 : ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, ℝ) ∞
          (fun p : (Fin m → ℝ) × ℝ => p.2) (0, c) := contDiff_snd.contMDiff.contMDiffAt
      exact h1.prodMk h2
    set p₀ : (Fin m → ℝ) × ℝ := Λ.symm (0, c) with hp₀
    have hp₀θ : p₀ ∈ θ.source := hVU _ h0cT
    have hp₀Λ : p₀ ∈ Λ.source := Λ.map_target h0cT
    have hEz : E₂.map (Yt (0, c), c) = θ p₀ := hYtθ _ h0cT
    have hφ0 : φ (0, c) = (Yt (0, c), c) := by
      change (Yt (0, c + l * (c - c)), c) = _
      rw [hl0]
    have hzm : ContMDiffAt (endModel m) (closedModel (m + 1)) ∞
        (fun z : S₂.space × ℝ => E₂.map (z.1, c + l * (z.2 - c))) (Yt (0, c), c) := by
      have ha : ContDiff ℝ ∞ fun s : ℝ => c + l * (s - c) := by fun_prop
      exact E₂.embedding.isLocalDiffeomorph.contMDiff.contMDiffAt.comp _
        (contMDiffAt_fst.prodMk (ha.contMDiff.contMDiffAt.comp _ contMDiffAt_snd))
    have hEz' : E₂.map (Yt (0, c), c + l * (c - c)) = θ p₀ := by rw [hl0, hEz]
    have h3 : ContMDiffAt (endModel m) 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞
        (fun z : S₂.space × ℝ => θ.symm (E₂.map (z.1, c + l * (z.2 - c)))) (Yt (0, c), c) := by
      refine ContMDiffAt.comp _ ?_ hzm
      rw [hEz']
      exact hθs.contMDiffAt_symm (θ.map_source hp₀θ)
    have h4 : ContMDiffAt (endModel m) 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞
        (fun z : S₂.space × ℝ => Λ (θ.symm (E₂.map (z.1, c + l * (z.2 - c))))) (Yt (0, c), c) := by
      refine ContMDiffAt.comp _ ?_ h3
      rw [hEz', θ.left_inv hp₀θ]
      exact hΛs.contMDiffAt hp₀Λ
    have hψs : ContMDiffAt (endModel m) 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞ ψ (φ (0, c)) := by
      rw [hφ0]
      have h6 : ContMDiffAt (endModel m) 𝓘(ℝ, Fin m → ℝ) ∞
          (fun z : S₂.space × ℝ => (Λ (θ.symm (E₂.map (z.1, c + l * (z.2 - c))))).1)
          (Yt (0, c), c) := contDiff_fst.contMDiff.contMDiffAt.comp _ h4
      have h7 : ContMDiffAt (endModel m) 𝓘(ℝ, ℝ) ∞ (fun z : S₂.space × ℝ => z.2)
          (Yt (0, c), c) := contMDiffAt_snd
      have h8 := h6.prodMk h7
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact h8
    have hleft : ∀ᶠ p in 𝓝 ((0 : Fin m → ℝ), c), ψ (φ p) = p := by
      have hct : Continuous fun p : (Fin m → ℝ) × ℝ => (p.1, c + l * (p.2 - c)) := by fun_prop
      have c1 : ∀ᶠ p in 𝓝 ((0 : Fin m → ℝ), c), (p.1, c + l * (p.2 - c)) ∈ Λ.target := by
        refine hct.continuousAt.preimage_mem_nhds (Λ.open_target.mem_nhds ?_)
        change ((0 : Fin m → ℝ), c + l * (c - c)) ∈ Λ.target
        rw [hl0]
        exact h0cT
      filter_upwards [c1] with p hp
      have h1 := hYtθ _ hp
      refine Prod.ext ?_ rfl
      change (Λ (θ.symm (E₂.map (Yt (p.1, c + l * (p.2 - c)), c + l * (p.2 - c))))).1 = p.1
      rw [h1, θ.left_inv (hVU _ hp), Λ.right_inv hp]
    exact frameDet_ne_zero (E₂.injective_fderiv_of_leftInverse hf hφs hψs hleft)
  have h01 : 0 < Gd 0 * Gd 1 :=
    mul_pos_of_continuousOn isPreconnected_Icc hGdc.continuousOn hGdne
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have e0 : Gd 0 = E₂.jetDet f Zc c := by
    have e : (fun p => G (0, p)) = E₂.jet f Zc := by
      funext p
      change f (E₂.map (Yt (p.1, c + 0 * (p.2 - c)), p.2)) = f (E₂.map (Zc p.1, p.2))
      rw [zero_mul, add_zero, hZcc]
    simp only [hGd, e, End.jetDet]
  have e1 : Gd 1 = frameDet (fderiv ℝ (fun p => f (θ p)) (Λ.symm (0, c))) * MΛ.det := by
    have he : (fun p => G (1, p)) =ᶠ[𝓝 ((0 : Fin m → ℝ), c)]
        (fun p => f (θ p)) ∘ Λ.symm := by
      filter_upwards [Λ.open_target.mem_nhds h0cT] with p hp
      change f (E₂.map (Yt (p.1, c + 1 * (p.2 - c)), p.2)) = f (θ (Λ.symm p))
      rw [one_mul, add_sub_cancel, hYtθ p hp]
    have hsd : HasFDerivAt Λ.symm MΛ (0, c) :=
      ((hΛs.contMDiffAt_symm h0cT).contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hmem : Λ.symm (0, c) ∈ θ.source := hVU _ h0cT
    have hfd : HasFDerivAt (fun p => f (θ p))
        (fderiv ℝ (fun p => f (θ p)) (Λ.symm (0, c))) (Λ.symm (0, c)) :=
       ((hfθ.contDiffAt (θ.open_source.mem_nhds hmem)).differentiableAt
        (by simp)).hasFDerivAt
    have h := ((hfd.comp (0, c) hsd).congr_of_eventuallyEq he).fderiv
    simp only [hGd, h, frameDet_comp]
  have hA₁det : frameDet (fderiv ℝ (fun p => f (θ p)) (0, -1)) = E₁.jetDet f A₁ (-1) := by
    have he : (fun p => f (θ p)) =ᶠ[𝓝 ((0 : Fin m → ℝ), (-1 : ℝ))] E₁.jet f A₁ := by
      have h : ∀ᶠ p in 𝓝 ((0 : Fin m → ℝ), (-1 : ℝ)), p.2 < 0 :=
        continuousAt_snd.preimage_mem_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
      filter_upwards [h] with p hp
      change f (θ p) = f (E₁.map (A₁ p.1, p.2))
      rw [show θ p = E₁.map (A₁ p.1, p.2) from hθlow p.1 p.2 hp.le]
    rw [End.jetDet, he.fderiv_eq]
  have h2 := frameDet_chart_mul_pos hf hθs hθpre (hVU _ h0cT) h0m
  rw [hA₁det] at h2
  rw [e0, e1] at h01
  have h3 : E₂.jetDet f Zc c * frameDet (fderiv ℝ (fun p => f (θ p)) (Λ.symm (0, c))) < 0 := by
    rw [← mul_assoc] at h01
    exact neg_of_mul_pos_left h01 hMΛneg.le
  have h4 : (E₂.jetDet f Zc c * E₁.jetDet f A₁ (-1)) *
      frameDet (fderiv ℝ (fun p => f (θ p)) (Λ.symm (0, c))) ^ 2 < 0 := by
    have e : (E₂.jetDet f Zc c * E₁.jetDet f A₁ (-1)) *
        frameDet (fderiv ℝ (fun p => f (θ p)) (Λ.symm (0, c))) ^ 2 =
        (E₂.jetDet f Zc c * frameDet (fderiv ℝ (fun p => f (θ p)) (Λ.symm (0, c)))) *
        (frameDet (fderiv ℝ (fun p => f (θ p)) (Λ.symm (0, c))) * E₁.jetDet f A₁ (-1)) := by ring
    rw [e]
    exact mul_neg_of_neg_of_pos h3 h2
  exact neg_of_mul_neg_left h4 (sq_nonneg _)

theorem exists_positiveReflection [NeZero m] (hm : 2 ≤ m) {f : P → Fin (m + 1) → ℝ}
    (hf : IsLocalDiffeomorph (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ f)
    (E₁ : End ι S₁) (E₂ : End ι S₂) {Zc : OpenPartialHomeomorph (Fin m → ℝ) S₂.space}
    (hZcs : IsSmoothChart 𝓘(ℝ, Fin m → ℝ) (closedModel m) Zc) {ε₀ c : ℝ} (hε₀ : 0 < ε₀)
    (hZcsrc : Zc.source = ballSet m ε₀)
    {a₁ : openUnitBall m → S₁.space} {a₂ : openUnitBall m → S₂.space}
    (ha₁ : IsSmoothOpenEmbedding (𝓡 m) (closedModel m) a₁)
    (ha₂ : IsSmoothOpenEmbedding (𝓡 m) (closedModel m) a₂)
    (pa₁ : IsPositiveDisc ha₁) (pa₂ : IsPositiveDisc ha₂)
    (hsign : 0 < E₁.jetDet f (discChart ha₁) 0 * E₂.jetDet f (discChart ha₂) 0)
    (hsignθ : E₂.jetDet f Zc c * E₁.jetDet f (discChart ha₁) (-1) < 0) :
    ∃ Dc : OpenPartialHomeomorph (Fin m → ℝ) S₂.space,
      IsSmoothChart 𝓘(ℝ, Fin m → ℝ) (closedModel m) Dc ∧ Dc.source = ballSet m ε₀ ∧
      (∀ x, Dc x = Zc (coordinateReflection m x)) ∧ IsPositiveChart S₂ Dc.symm := by
  set A₁ := discChart ha₁ with hA₁
  set A₂ := discChart ha₂ with hA₂
  set rf : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) := coordinateReflection m with hrf
  set Dc : OpenPartialHomeomorph (Fin m → ℝ) S₂.space :=
    rf.toHomeomorph.toOpenPartialHomeomorph.trans Zc with hDc
  have hDcc : ∀ x, Dc x = Zc (rf x) := fun _ => rfl
  have hDcsrc : Dc.source = ballSet m ε₀ := by
    ext x
    have h1 : x ∈ Dc.source ↔ rf x ∈ ballSet m ε₀ := by
      rw [hDc, OpenPartialHomeomorph.trans_source, hZcsrc]
      exact and_iff_right (mem_univ _)
    rw [h1]
    change euclid m (rf x) < ε₀ ↔ euclid m x < ε₀
    rw [hrf, euclid_reflection]
  have hDcs : IsSmoothChart 𝓘(ℝ, Fin m → ℝ) (closedModel m) Dc :=
    (show IsSmoothChart 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ)
        rf.toHomeomorph.toOpenPartialHomeomorph from
      ⟨rf.contDiff.contMDiff.contMDiffOn, rf.symm.contDiff.contMDiff.contMDiffOn⟩).trans hZcs
  have h0ε₀ : (0 : Fin m → ℝ) ∈ ballSet m ε₀ := zero_mem_ballSet hε₀
  have h0D : (0 : Fin m → ℝ) ∈ Dc.source := hDcsrc.symm ▸ h0ε₀
  have hDpos : IsPositiveChart S₂ Dc.symm := by
    have hpre : IsPreconnected Dc.symm.source := by
      change IsPreconnected Dc.target
      rw [← Dc.image_source_eq_target, hDcsrc]
      exact (isPreconnected_ballSet ε₀).image _ (hDcsrc ▸ Dc.continuousOn)
    have hx : Dc 0 ∈ Dc.symm.source := Dc.map_source h0D
    rcases isPositiveChart_or_reflect S₂ Dc.symm hpre (Dc 0) hx with h | h
    · exact h
    exfalso
    have hZpos : IsPositiveChart S₂ Zc.symm := by
      refine isPositiveChart_congr (φ := Dc.symm.transHomeomorph
        (coordinateReflection m).toHomeomorph) ?_ ?_ h
      · intro y hy
        refine ⟨?_, mem_univ _⟩
        exact hy
      · intro y _
        exact (rf.apply_symm_apply (Zc.symm y)).symm
    set Zp : PositiveChart S₂ :=
      { chart := Zc
        smooth := hZcs.smooth
        smooth_symm := hZcs.smooth_symm
        positive := hZpos
        zero_mem := hZcsrc.symm ▸ h0ε₀ }
    have h1 := E₂.jetDet_mul_jetDet_pos hf (by omega) Zp (positiveChart ha₂ pa₂) c 0
    have h2 := E₁.jetDet_mul_jetDet_pos hf (by omega) (positiveChart ha₁ pa₁)
      (positiveChart ha₁ pa₁) (-1) 0
    change 0 < E₂.jetDet f Zc c * E₂.jetDet f A₂ 0 at h1
    change 0 < E₁.jetDet f A₁ (-1) * E₁.jetDet f A₁ 0 at h2
    have h3 := mul_pos (mul_pos h1 h2) hsign
    have e : E₂.jetDet f Zc c * E₂.jetDet f A₂ 0 * (E₁.jetDet f A₁ (-1) * E₁.jetDet f A₁ 0) *
        (E₁.jetDet f A₁ 0 * E₂.jetDet f A₂ 0) =
        (E₂.jetDet f Zc c * E₁.jetDet f A₁ (-1)) *
        (E₂.jetDet f A₂ 0 * E₁.jetDet f A₁ 0) ^ 2 := by ring
    rw [e] at h3
    exact (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hsignθ.le (sq_nonneg _))) h3
  exact ⟨Dc, hDcs, hDcsrc, hDcc, hDpos⟩

theorem exists_endCollar [NeZero m] (hm : 1 ≤ m) (E₂ : End ι S₂)
    {a₂ : openUnitBall m → S₂.space} (ha₂ : IsSmoothOpenEmbedding (𝓡 m) (closedModel m) a₂)
    (pa₂ : IsPositiveDisc ha₂)
    {Ψc : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) (S₂.space × ℝ)}
    (hΨcs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (endModel m) Ψc)
    {ε₀ ρ δ c : ℝ} (hε₀ : 0 < ε₀) (hΨcsrc : Ψc.source = ballSet m ε₀ ×ˢ Iio (ρ + δ))
    {Y : (Fin m → ℝ) × ℝ → S₂.space} {gl : ℝ → ℝ} (hΨcc : ∀ q, Ψc q = (Y (q.1, gl q.2), q.2))
    {Dc : OpenPartialHomeomorph (Fin m → ℝ) S₂.space}
    (hDcs : IsSmoothChart 𝓘(ℝ, Fin m → ℝ) (closedModel m) Dc) (hDcsrc : Dc.source = ballSet m ε₀)
    (hDcc : ∀ x, Dc x = Y (coordinateReflection m x, c)) (hDpos : IsPositiveChart S₂ Dc.symm)
    (hρ0 : 0 < ρ) (hgllo : ∀ r, r ≤ ρ / 4 → gl r = c) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε₀ ∧ ε₁ < 1 ∧
    ∃ Θc : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P,
      IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) Θc ∧
      Θc.source = ballSet m ε₁ ×ˢ Iio (ρ + δ) ∧
      (∀ q, ∃ y, Θc q = E₂.map (y, q.2)) ∧
      (∀ x ∈ ballSet m ε₁, ∀ r ≤ ρ / 4,
        Θc (x, r) = E₂.map (discChart ha₂ (coordinateReflection m x), r)) ∧
      (∀ x ∈ ballSet m ε₁, ∀ r, ρ / 2 ≤ r → Θc (x, r) = E₂.map (Y (x, gl r), r)) := by
  have : Nonempty (S₂.space × ℝ) := ⟨(a₂ (ballCenter m), 0)⟩
  set A₂ := discChart ha₂ with hA₂
  set rf : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) := coordinateReflection m with hrf
  obtain ⟨ε₁, hε₁, hε₁0, hε₁1⟩ : ∃ ε₁ > 0, ε₁ < ε₀ ∧ ε₁ < 1 :=
    ⟨min ε₀ 1 / 2, by positivity, by
      have := min_le_left ε₀ 1
      have := lt_min hε₀ one_pos
      linarith, by
      have := min_le_right ε₀ 1
      linarith [lt_min hε₀ one_pos]⟩
  set Ks : Set (Fin m → ℝ) := (discCoords m).symm '' closedBall 0 ε₁ with hKs
  have hmemKs : ∀ x, x ∈ Ks ↔ euclid m x ≤ ε₁ := by
    intro x
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [euclid, (discCoords m).apply_symm_apply]
      exact mem_closedBall_zero_iff.1 hv
    · intro h
      exact ⟨discCoords m x, mem_closedBall_zero_iff.2 h, (discCoords m).symm_apply_apply x⟩
  have hKsc : IsCompact Ks := (isCompact_closedBall _ _).image (discCoords m).symm.continuous
  have hKsstar : StarConvex ℝ 0 Ks := by
    have h1 := ((convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) ε₁).linear_image
      (discCoords m).symm.toLinearEquiv.toLinearMap).starConvex (x := 0)
    exact h1 ⟨0, mem_closedBall_self hε₁.le, map_zero _⟩
  have h0Ks : (0 : Fin m → ℝ) ∈ Ks := (hmemKs 0).2 (euclid_zero.le.trans hε₁.le)
  obtain ⟨φm, hφm, Φm, Ψm, sΦ, sΨ, mleft, mright, mzero, mone⟩ :=
    exists_orientedDiffeomorph_eqOn hm S₂ Dc A₂ hDcs.smooth hDcs.smooth_symm
      (isSmoothChart_discChart ha₂).smooth (isSmoothChart_discChart ha₂).smooth_symm hDpos pa₂
      Ks hKsc hKsstar h0Ks
      (fun x hx => by
        rw [hDcsrc]
        exact lt_of_le_of_lt ((hmemKs x).1 hx) hε₁0)
      (fun x hx => by
        rw [hA₂, discChart_source_eq]
        exact lt_of_le_of_lt ((hmemKs x).1 hx) hε₁1)
  have hmoved : ∀ x ∈ ballSet m ε₁, Φm 1 (Y (x, c)) = A₂ (rf x) := by
    intro x hx
    have h1 : rf x ∈ Ks := by
      rw [hmemKs, hrf, euclid_reflection]
      exact le_of_lt hx
    have h2 := hφm _ h1
    rw [hDcc, hrf, reflection_reflection] at h2
    rw [mone]
    exact h2
  set μ : ℝ → ℝ := fun r => smoothTransition ((ρ / 2 - r) / (ρ / 4)) with hμ
  have hμs : ContDiff ℝ ∞ μ :=
    smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hμ1 : ∀ r ≤ ρ / 4, μ r = 1 := fun r hr =>
    smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by positivity)]
      linarith)
  have hμ0 : ∀ r, ρ / 2 ≤ r → μ r = 0 := fun r hr =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity))
  have hfam : ∀ Θ₀ : ℝ → S₂.space → S₂.space,
      ContMDiff (𝓘(ℝ, ℝ).prod (closedModel m)) (closedModel m) ∞ (uncurry Θ₀) →
      ContMDiff (endModel m) (endModel m) ∞ (fun z : S₂.space × ℝ => (Θ₀ (μ z.2) z.1, z.2)) :=
    fun Θ₀ hΘ => (hΘ.comp ((hμs.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk
      contMDiff_snd
  set Qd : (S₂.space × ℝ) ≃ₘ⟮endModel m, endModel m⟯ (S₂.space × ℝ) :=
    { toFun := fun z => (Φm (μ z.2) z.1, z.2)
      invFun := fun z => (Ψm (μ z.2) z.1, z.2)
      left_inv := fun z => Prod.ext (mleft _ _) rfl
      right_inv := fun z => Prod.ext (mright _ _) rfl
      contMDiff_toFun := hfam Φm sΦ
      contMDiff_invFun := hfam Ψm sΨ } with hQd
  have hQs : IsSmoothChart (endModel m) (endModel m) Qd.toHomeomorph.toOpenPartialHomeomorph :=
    ⟨Qd.contMDiff.contMDiffOn, Qd.symm.contMDiff.contMDiffOn⟩
  obtain ⟨J₂, hJ₂s, hJ₂src, hJ₂c⟩ := exists_endMapChart E₂
  set Θc := ((Ψc.trans Qd.toHomeomorph.toOpenPartialHomeomorph).trans J₂).restrOpen
    (ballSet m ε₁ ×ˢ univ) ((isOpen_ballSet ε₁).prod isOpen_univ) with hΘc
  have hΘcs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) Θc :=
    ((hΨcs.trans hQs).trans hJ₂s).restrOpen _ _
  have hΘcc : ∀ q, Θc q = E₂.map (Φm (μ q.2) (Y (q.1, gl q.2)), q.2) := by
    intro q
    change J₂ (Qd (Ψc q)) = _
    rw [hJ₂c, hΨcc]
    rfl
  have hΘsrc : Θc.source = ballSet m ε₁ ×ˢ Iio (ρ + δ) := by
    have h1 : Θc.source = Ψc.source ∩ ballSet m ε₁ ×ˢ univ := by
      rw [hΘc]
      change ((Ψc.trans Qd.toHomeomorph.toOpenPartialHomeomorph).trans J₂).source ∩ _ = _
      congr 1
      simp [hJ₂src]
    have h2 : ballSet m ε₁ ⊆ ballSet m ε₀ := fun x (hx : euclid m x < ε₁) =>
      (hx.trans hε₁0 : euclid m x < ε₀)
    rw [h1, hΨcsrc, prod_inter_prod, inter_univ]
    exact congrArg (· ×ˢ Iio (ρ + δ)) (inter_eq_right.2 h2)
  refine ⟨ε₁, hε₁, hε₁0, hε₁1, Θc, hΘcs, hΘsrc, fun q => ⟨_, hΘcc q⟩, fun x hx r hr => ?_,
    fun x _ r hr => ?_⟩
  · have h1 : gl r = c := hgllo r hr
    rw [hΘcc]
    change E₂.map (Φm (μ r) (Y (x, gl r)), r) = _
    rw [h1, hμ1 r hr]
    exact congrArg (fun y => E₂.map (y, r)) (hmoved x hx)
  · rw [hΘcc]
    change E₂.map (Φm (μ r) (Y (x, gl r)), r) = _
    rw [hμ0 r hr, mzero]

theorem exists_bend (E₁ : End ι S₁) (E₂ : End ι S₂) (hι : IsOpenEmbedding ι)
    (hdisj : Disjoint E₁.region E₂.region) {θ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P}
    (hθmem : ∀ x ∈ ballSet m 1, ∀ u : ℝ, ((x, u) : (Fin m → ℝ) × ℝ) ∈ θ.source)
    (h00 : ι (θ (0, 0)) ∈ E₁.region) {R : (Fin m → ℝ) × ℝ → ℝ}
    (hR : ∀ p y r, θ p = E₂.map (y, r) → R p = r) {Ω V : Set ((Fin m → ℝ) × ℝ)}
    (hΩo : IsOpen Ω) (hVo : IsOpen V)
    (hRd : ∀ p ∈ Ω, ∃ d < 0, HasDerivAt (fun w => R (p.1, w)) d p.2)
    {U : (Fin m → ℝ) × ℝ → ℝ} (hUs : ContDiffOn ℝ ∞ U V)
    (hU : ∀ q ∈ V, R (q.1, U q) = q.2 ∧ (q.1, U q) ∈ Ω) {ρ δ us ε₁ : ℝ}
    (hus0 : 0 < us) (hδ : 0 < δ) (hε₁ : 0 < ε₁) (hε₁1 : ε₁ < 1)
    (h0us : ((0 : Fin m → ℝ), us) ∈ Ω) (h0ρ : ((0 : Fin m → ℝ), ρ) ∈ V) (hUρ : U (0, ρ) = us)
    (husle : ∀ w, 0 < w → w < us → ι (θ (0, w)) ∉ E₂.hull ρ) :
    ∃ ε η : ℝ, ∃ χ : (Fin m → ℝ) × ℝ → ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ 0 < η ∧ 16 * η ≤ δ ∧ 8 * η ≤ us ∧
      (∀ x u, u ≤ us / 2 - η → χ (x, u) = u) ∧
      ContDiffOn ℝ ∞ χ (ballSet m ε ×ˢ Iio (us / 2 + 4 * η)) ∧
      (∀ x ∈ ballSet m ε, ∀ u < us / 2 + 4 * η, ∃ d > 0, HasDerivAt (fun w => χ (x, w)) d u) ∧
      (∀ x ∈ ballSet m ε, ∀ u, us / 2 + η < u → u < us / 2 + 4 * η →
        (x, ρ + us / 2 - u) ∈ V ∧ χ (x, u) = U (x, ρ + us / 2 - u)) ∧
      (∀ x ∈ ballSet m ε, StrictMonoOn (fun u => χ (x, u)) (Iio (us / 2 + 4 * η))) ∧
      (∀ x ∈ ballSet m ε, ∀ u ≤ us / 2 + 2 * η, 0 < u → ∀ y r, r < ρ - 2 * η →
        θ (x, χ (x, u)) ≠ E₂.map (y, r)) := by
  have h0b : (0 : Fin m → ℝ) ∈ ballSet m 1 := zero_mem_ballSet one_pos
  set um := us / 2 with hum
  set K := ρ + um with hK
  set B : (Fin m → ℝ) × ℝ → ℝ := fun p => U (p.1, K - p.2) with hB
  have hKum : K - um = ρ := by
    rw [hK]
    ring
  obtain ⟨ε₄, hε₄, δ₄, hδ₄, hδ₄u, hwin⟩ : ∃ ε > 0, ∃ d > 0, d < us / 4 ∧
      ballSet m ε ×ˢ Icc (us - d) (us + d) ⊆ Ω := by
    obtain ⟨u, v, hu, hv, h0u, husv, huv⟩ := isOpen_prod_iff.1 hΩo _ _ h0us
    obtain ⟨ε, hε, h1⟩ := exists_ballSet_subset hu h0u
    obtain ⟨d, hd, h2⟩ := Metric.isOpen_iff.1 hv us husv
    have hmin : 0 < min (d / 2) (us / 8) := lt_min (by positivity) (by positivity)
    refine ⟨ε, hε, min (d / 2) (us / 8), hmin, (min_le_right _ _).trans_lt (by linarith),
      (Set.prod_mono h1 fun w hw => h2 ?_).trans huv⟩
    rw [Real.ball_eq_Ioo]
    have := min_le_left (d / 2) (us / 8)
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨ε₅, hε₅, hout⟩ : ∃ ε > 0, ∀ x ∈ ballSet m ε, ∀ w ∈ Icc 0 (us - δ₄),
      (x, w) ∈ θ.source → ι (θ (x, w)) ∉ E₂.hull ρ := by
    have hcl : IsClosed (E₂.hull ρ) := (E₂.isCompact_hull' ρ).isClosed
    have hopen : IsOpen (θ.source ∩ (fun p => ι (θ p)) ⁻¹' (E₂.hull ρ)ᶜ) :=
      (hι.continuous.comp_continuousOn θ.continuousOn).isOpen_inter_preimage θ.open_source
        hcl.isOpen_compl
    have h : ∀ᶠ x in 𝓝 (0 : Fin m → ℝ), ∀ w ∈ Icc 0 (us - δ₄),
        (x, w) ∈ θ.source → ι (θ (x, w)) ∉ E₂.hull ρ := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun w hw => ?_
      have h0w : ((0 : Fin m → ℝ), w) ∈ θ.source ∩ (fun p => ι (θ p)) ⁻¹' (E₂.hull ρ)ᶜ := by
        refine ⟨hθmem 0 h0b w, fun hc => ?_⟩
        rcases hw.1.eq_or_lt with h0 | h0
        · have h1 : ι (θ (0, w)) ∈ E₁.region := by
            rw [← h0]
            exact h00
          exact disjoint_left.1 hdisj h1 (E₂.hull_subset_region ρ hc)
        · exact husle w h0 (by linarith [hw.2]) hc
      have h1 := hopen.mem_nhds h0w
      rw [nhds_prod_eq] at h1
      have h2 : ∀ᶠ z in 𝓝 ((0 : Fin m → ℝ), w), ι (θ z) ∉ E₂.hull ρ := by
        rw [nhds_prod_eq]
        exact mem_of_superset h1 fun z hz => hz.2
      exact h2.mono fun z hz _ => hz
    obtain ⟨ε, hε, hsub⟩ := exists_ballSet_subset (U := interior {x : Fin m → ℝ |
      ∀ w ∈ Icc 0 (us - δ₄), (x, w) ∈ θ.source → ι (θ (x, w)) ∉ E₂.hull ρ})
      isOpen_interior (mem_interior_iff_mem_nhds.2 h)
    refine ⟨ε, hε, fun x hx => ?_⟩
    have := interior_subset (hsub hx)
    exact this
  obtain ⟨ε₃, hε₃, η₀, hη₀, hη₀V⟩ : ∃ ε > 0, ∃ η > 0, ∀ x ∈ ballSet m ε, ∀ u ∈ Ioo (um - η)
      (um + η), x ∈ ballSet m ε₁ ∧ (x, K - u) ∈ V ∧ 0 < B (x, u) - u := by
    have h0um : ((0 : Fin m → ℝ), K - um) ∈ V := by
      rw [hKum]
      exact h0ρ
    have hVc : ContinuousAt B (0, um) := by
      have h1 : ContinuousAt U (0, K - um) :=
        (hUs.continuousOn.continuousAt (hVo.mem_nhds h0um))
      exact h1.comp (f := fun p : (Fin m → ℝ) × ℝ => (p.1, K - p.2)) (x := (0, um))
        (continuousAt_fst.prodMk (continuousAt_const.sub continuousAt_snd))
    have h1 : ∀ᶠ p in 𝓝 ((0 : Fin m → ℝ), um), p.1 ∈ ballSet m ε₁ :=
      continuousAt_fst.preimage_mem_nhds ((isOpen_ballSet ε₁).mem_nhds (zero_mem_ballSet hε₁))
    have h2 : ∀ᶠ p in 𝓝 ((0 : Fin m → ℝ), um), (p.1, K - p.2) ∈ V :=
      (continuousAt_fst.prodMk (continuousAt_const.sub continuousAt_snd)).preimage_mem_nhds
        (hVo.mem_nhds h0um)
    have h3 : ∀ᶠ p in 𝓝 ((0 : Fin m → ℝ), um), 0 < B p - p.2 := by
      refine (hVc.sub continuousAt_snd).eventually (lt_mem_nhds ?_)
      change 0 < U (0, K - um) - um
      rw [hKum, hUρ, hum]
      linarith
    obtain ⟨u, hu, v, humv, huv⟩ := mem_nhds_prod_iff.1 (h1.and (h2.and h3))
    obtain ⟨ε, hε, h4⟩ := exists_ballSet_subset (isOpen_interior (s := u))
      (mem_interior_iff_mem_nhds.2 hu)
    obtain ⟨η, hη, h5⟩ := Metric.mem_nhds_iff.1 humv
    rw [Real.ball_eq_Ioo] at h5
    refine ⟨ε, hε, η, hη, fun x hx w hw => ?_⟩
    exact @huv (x, w) (mk_mem_prod (interior_subset (h4 hx)) (h5 hw))
  obtain ⟨ε₆, hε₆, η₁, hη₁, hη₁U⟩ : ∃ ε > 0, ∃ η > 0, ∀ x ∈ ballSet m ε, ∀ r ∈ Ioo (ρ - η)
      (ρ + η), U (x, r) < us + δ₄ := by
    have h1 : ∀ᶠ p in 𝓝 ((0 : Fin m → ℝ), ρ), U p < us + δ₄ := by
      refine (hUs.continuousOn.continuousAt (hVo.mem_nhds h0ρ)).eventually
        (gt_mem_nhds ?_)
      rw [hUρ]
      linarith
    obtain ⟨u, hu, v, hρv, huv⟩ := mem_nhds_prod_iff.1 h1
    obtain ⟨ε, hε, h4⟩ := exists_ballSet_subset (isOpen_interior (s := u))
      (mem_interior_iff_mem_nhds.2 hu)
    obtain ⟨η, hη, h5⟩ := Metric.mem_nhds_iff.1 hρv
    rw [Real.ball_eq_Ioo] at h5
    refine ⟨ε, hε, η, hη, fun x hx r hr => ?_⟩
    exact @huv (x, r) (mk_mem_prod (interior_subset (h4 hx)) (h5 hr))
  obtain ⟨η, hη, hηa, hηb, hηc, hηd⟩ : ∃ η > 0, 4 * η ≤ η₀ ∧ 4 * η ≤ η₁ ∧ 16 * η ≤ δ ∧
      8 * η ≤ us := by
    refine ⟨min (min (η₀ / 4) (η₁ / 4)) (min (δ / 16) (us / 8)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by positivity) (by positivity))
        (lt_min (by positivity) (by positivity))
    · have := (min_le_left (min (η₀ / 4) (η₁ / 4)) (min (δ / 16) (us / 8))).trans
        (min_le_left _ _)
      linarith
    · have := (min_le_left (min (η₀ / 4) (η₁ / 4)) (min (δ / 16) (us / 8))).trans
        (min_le_right _ _)
      linarith
    · have := (min_le_right (min (η₀ / 4) (η₁ / 4)) (min (δ / 16) (us / 8))).trans
        (min_le_left _ _)
      linarith
    · have := (min_le_right (min (η₀ / 4) (η₁ / 4)) (min (δ / 16) (us / 8))).trans
        (min_le_right _ _)
      linarith
  obtain ⟨ε, hε, hεa, hεb, hεc, hεd, hεe⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ ∧ ε ≤ ε₅ ∧
      ε ≤ ε₆ := by
    refine ⟨min ε₁ (min ε₃ (min ε₄ (min ε₅ ε₆))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min hε₁ (lt_min hε₃ (lt_min hε₄ (lt_min hε₅ hε₆)))
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))
  have hsub : ∀ {a b : ℝ}, a ≤ b → ballSet m a ⊆ ballSet m b := fun h x hx =>
    lt_of_lt_of_le hx h
  have hε1 : ε < 1 := hεa.trans_lt hε₁1
  set χ : ℝ → ℝ := fun u => smoothTransition ((u - (um - η)) / (2 * η)) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ0 : ∀ u ≤ um - η, χ u = 0 := fun u hu =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity))
  have hχ1 : ∀ u, um + η ≤ u → χ u = 1 := fun u hu =>
    smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by positivity)]
      linarith)
  have hχm : Monotone χ := fun a b hab =>
    smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by positivity))
  set χ₂ : (Fin m → ℝ) × ℝ → ℝ := fun p => (1 - χ p.2) * p.2 + χ p.2 * B p with hχ₂
  have hχ₂low : ∀ x u, u ≤ um - η → χ₂ (x, u) = u := fun x u hu => by
    simp only [hχ₂, hχ0 u hu]
    ring
  have hχ₂high : ∀ x u, um + η ≤ u → χ₂ (x, u) = B (x, u) := fun x u hu => by
    simp only [hχ₂, hχ1 u hu]
    ring
  have hwindow : ∀ x ∈ ballSet m ε, ∀ u ∈ Ioo (um - 4 * η) (um + 4 * η),
      (x, K - u) ∈ V ∧ 0 < B (x, u) - u := by
    intro x hx u hu
    have h := hη₀V x (hsub hεb hx) u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact h.2
  have hVd : ∀ x ∈ ballSet m ε, ∀ u ∈ Ioo (um - 4 * η) (um + 4 * η),
      ∃ v > 0, HasDerivAt (fun w => B (x, w)) v u := by
    intro x hx u hu
    have hT := (hwindow x hx u hu).1
    set r := K - u with hr
    have hUd : HasDerivAt (fun s => U (x, s)) (deriv (fun s => U (x, s)) r) r := by
      have h1 : DifferentiableAt ℝ U (x, r) :=
        (hUs.contDiffAt (hVo.mem_nhds hT)).differentiableAt (by simp)
      exact (h1.comp r ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
    set a := deriv (fun s => U (x, s)) r with ha
    obtain ⟨d, hd0, hd⟩ := hRd _ (hU _ hT).2
    have h2 : HasDerivAt (fun w => R (x, w)) d (U (x, r)) := hd
    have h3 := h2.comp r hUd
    have h4 : (fun s => R (x, U (x, s))) =ᶠ[𝓝 r] id := by
      have hct : ContinuousAt (fun s : ℝ => (x, s)) r := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hct.preimage_mem_nhds (hVo.mem_nhds hT)] with s hs
      exact (hU _ hs).1
    have h5 : d * a = 1 := (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id r)
    have ha0 : a < 0 := neg_of_mul_pos_right (h5 ▸ one_pos) hd0.le
    refine ⟨a * -1, by linarith, ?_⟩
    exact hUd.comp u ((hasDerivAt_id u).const_sub K)
  have hχ₂d : ∀ x ∈ ballSet m ε, ∀ u < um + 4 * η,
      ∃ d > 0, HasDerivAt (fun w => χ₂ (x, w)) d u := by
    intro x hx u hu
    rcases lt_or_ge u (um - 2 * η) with h | h
    · refine ⟨1, one_pos, (hasDerivAt_id u).congr_of_eventuallyEq ?_⟩
      filter_upwards [Iio_mem_nhds (show u < um - η by linarith)] with w hw
      exact hχ₂low x w (le_of_lt hw)
    have hu' : u ∈ Ioo (um - 4 * η) (um + 4 * η) := ⟨by linarith, hu⟩
    obtain ⟨v, hv, hvd⟩ := hVd x hx u hu'
    have hgap := (hwindow x hx u hu').2
    have hχd : HasDerivAt χ (deriv χ u) u := (hχs.differentiable (by simp) u).hasDerivAt
    have hχn : 0 ≤ deriv χ u := hχm.deriv_nonneg
    have h0 : 0 ≤ χ u := smoothTransition.nonneg _
    have h1 : χ u ≤ 1 := smoothTransition.le_one _
    have h2 := ((hχd.const_sub 1).mul (hasDerivAt_id u)).add (hχd.mul hvd)
    refine ⟨(1 - χ u) + χ u * v + deriv χ u * (B (x, u) - u), ?_, ?_⟩
    · have h3 : 0 ≤ deriv χ u * (B (x, u) - u) := mul_nonneg hχn hgap.le
      rcases h1.eq_or_lt with e | e
      · rw [e] at *
        linarith
      · have h4 : 0 ≤ χ u * v := mul_nonneg h0 hv.le
        linarith
    · have e : (1 - χ u) + χ u * v + deriv χ u * (B (x, u) - u) =
          -deriv χ u * u + (1 - χ u) * 1 + (deriv χ u * B (x, u) + χ u * v) := by ring
      rw [e]
      exact h2
  have hχ₂mono : ∀ x ∈ ballSet m ε, StrictMonoOn (fun u => χ₂ (x, u)) (Iio (um + 4 * η)) := by
    intro x hx
    refine strictMonoOn_of_deriv_pos (convex_Iio _) (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨d, -, hd⟩ := hχ₂d x hx u hu
      exact hd.continuousAt.continuousWithinAt
    · rw [interior_Iio] at hu
      obtain ⟨d, hd0, hd⟩ := hχ₂d x hx u hu
      rwa [hd.deriv]
  have hE₂hull : ∀ (y : S₂.space) (r c' : ℝ), ι (E₂.map (y, r)) ∈ E₂.hull c' ↔ r ≤ c' :=
    fun y r c' => E₂.point_mem_hull_iff hι (p := (y, r))
  have hsep : ∀ x ∈ ballSet m ε, ∀ u ≤ um + 2 * η, 0 < u → ∀ y r, r < ρ - 2 * η →
      θ (x, χ₂ (x, u)) ≠ E₂.map (y, r) := by
    intro x hx u hu h0 y r hr e
    have hx1 : x ∈ ballSet m 1 := hsub hε1.le hx
    have hw0 : 0 < χ₂ (x, u) := by
      have h := hχ₂mono x hx (show (0 : ℝ) < um + 4 * η by linarith)
        (show u < um + 4 * η by linarith) h0
      have h0' : χ₂ (x, 0) = 0 := hχ₂low x 0 (by linarith)
      change χ₂ (x, 0) < χ₂ (x, u) at h
      rwa [h0'] at h
    have h2 : χ₂ (x, u) ≤ χ₂ (x, um + 2 * η) :=
      (hχ₂mono x hx).monotoneOn (show u < um + 4 * η by linarith)
        (show um + 2 * η < um + 4 * η by linarith) hu
    have hKub : K - (um + 2 * η) = ρ - 2 * η := by
      rw [hK]
      ring
    rw [hχ₂high x (um + 2 * η) (by linarith)] at h2
    change χ₂ (x, u) ≤ U (x, K - (um + 2 * η)) at h2
    rw [hKub] at h2
    obtain ⟨w, hw⟩ : ∃ w, χ₂ (x, u) = w := ⟨_, rfl⟩
    rw [hw] at e h2 hw0
    have hr' : r ≤ ρ := by linarith
    rcases le_or_gt w (us - δ₄) with h1 | h1
    · refine hout x (hsub hεd hx) w ⟨hw0.le, h1⟩ (hθmem x hx1 w) ?_
      rw [e, hE₂hull]
      exact hr'
    have hUlt : U (x, ρ - 2 * η) < us + δ₄ :=
      hη₁U x (hsub hεe hx) _ ⟨by linarith, by linarith⟩
    have hmemT : (x, ρ - 2 * η) ∈ V := by
      have h3 := (hwindow x hx (um + 2 * η) ⟨by linarith, by linarith⟩).1
      rwa [hKub] at h3
    have hR2 : R (x, U (x, ρ - 2 * η)) = ρ - 2 * η := (hU _ hmemT).1
    have hmemw : ∀ v ∈ Icc (us - δ₄) (us + δ₄), (x, v) ∈ Ω := fun v hv =>
      hwin ⟨hsub hεc hx, hv⟩
    have hRx : ∀ v ∈ Icc (us - δ₄) (us + δ₄), ∃ d < 0, HasDerivAt (fun w => R (x, w)) d v :=
      fun v hv => hRd _ (hmemw v hv)
    have hanti : AntitoneOn (fun v => R (x, v)) (Icc (us - δ₄) (us + δ₄)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun v hv => ?_) (fun v hv => ?_)
        (fun v hv => ?_)
      · obtain ⟨d, -, hd⟩ := hRx v hv
        exact hd.continuousAt.continuousWithinAt
      · obtain ⟨d, -, hd⟩ := hRx v (interior_subset hv)
        exact hd.differentiableAt.differentiableWithinAt
      · obtain ⟨d, hd0, hd⟩ := hRx v (interior_subset hv)
        rw [hd.deriv]
        exact hd0.le
    have h4 : ρ - 2 * η ≤ R (x, w) := by
      rw [← hR2]
      exact hanti ⟨h1.le, h2.trans hUlt.le⟩ ⟨h1.le.trans h2, hUlt.le⟩ h2
    have h5 : R (x, w) = r := hR _ _ _ e
    linarith
  have hχ₂s : ContDiffOn ℝ ∞ χ₂ (ballSet m ε ×ˢ Iio (um + 4 * η)) := by
    rintro p ⟨hp, hp2⟩
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge p.2 (um - 2 * η) with h' | h'
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      have h : ∀ᶠ q in 𝓝 p, q.2 < um - η :=
        continuousAt_snd.preimage_mem_nhds (Iio_mem_nhds (by linarith))
      filter_upwards [h] with q hq
      exact hχ₂low q.1 q.2 (le_of_lt hq)
    · set O₂ : Set ((Fin m → ℝ) × ℝ) :=
        {q | q.1 ∈ ballSet m ε ∧ q.2 ∈ Ioo (um - 4 * η) (um + 4 * η)} with hO₂
      have hO₂o : IsOpen O₂ := ((isOpen_ballSet ε).preimage continuous_fst).inter
        (isOpen_Ioo.preimage continuous_snd)
      have hVs : ContDiffOn ℝ ∞ B O₂ := by
        refine hUs.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn
          fun q hq => ?_
        exact (hwindow q.1 hq.1 q.2 hq.2).1
      have hχq : ContDiff ℝ ∞ fun q : (Fin m → ℝ) × ℝ => χ q.2 := hχs.comp contDiff_snd
      have h : ContDiffOn ℝ ∞ χ₂ O₂ :=
        (((contDiff_const.sub hχq).mul contDiff_snd).contDiffOn).add (hχq.contDiffOn.mul hVs)
      exact h.contDiffAt (hO₂o.mem_nhds ⟨hp, by linarith, hp2⟩)
  refine ⟨ε, η, χ₂, hε, hεa, hη, hηc, hηd, hχ₂low, hχ₂s, hχ₂d, fun x hx u hu1 hu2 => ?_,
    hχ₂mono, hsep⟩
  exact ⟨(hwindow x hx u ⟨by linarith, hu2⟩).1, hχ₂high x u hu1.le⟩

theorem exists_collar (E₁ : End ι S₁) (E₂ : End ι S₂) (hι : IsOpenEmbedding ι)
    (hdisj : Disjoint E₁.region E₂.region) {F : Set (UnitAddTorus (Fin (m + 1)))}
    (hF₁ : Disjoint F E₁.region) (hF₂ : Disjoint F E₂.region)
    {θ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P}
    (hθs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) θ)
    (hθmem : ∀ x ∈ ballSet m 1, ∀ u : ℝ, ((x, u) : (Fin m → ℝ) × ℝ) ∈ θ.source)
    {A₁ : (Fin m → ℝ) → S₁.space} (hθlow : ∀ x u, u ≤ 0 → θ (x, u) = E₁.map (A₁ x, u))
    (hθW : ∀ x u, 0 < u → ι (θ (x, u)) ∉ E₁.hull 0 ∪ E₂.hull 0 ∪ F) {ε η ρ δ us : ℝ}
    (hε1 : ε < 1) (hη : 0 < η) (hηδ : 16 * η ≤ δ) (hηu : 8 * η ≤ us) (hηρ : 16 * η ≤ ρ)
    {χ : (Fin m → ℝ) × ℝ → ℝ} (hχlow : ∀ x u, u ≤ us / 2 - η → χ (x, u) = u)
    (hχs : ContDiffOn ℝ ∞ χ (ballSet m ε ×ˢ Iio (us / 2 + 4 * η)))
    (hχd : ∀ x ∈ ballSet m ε, ∀ u < us / 2 + 4 * η, ∃ d > 0, HasDerivAt (fun w => χ (x, w)) d u)
    (hχm : ∀ x ∈ ballSet m ε, StrictMonoOn (fun u => χ (x, u)) (Iio (us / 2 + 4 * η)))
    (hsep : ∀ x ∈ ballSet m ε, ∀ u ≤ us / 2 + 2 * η, 0 < u → ∀ y r, r < ρ - 2 * η →
      θ (x, χ (x, u)) ≠ E₂.map (y, r))
    {Θc : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P}
    (hΘcs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) Θc)
    (hΘsrc : ∀ x ∈ ballSet m ε, ∀ r < ρ + δ, (x, r) ∈ Θc.source)
    (hΘr : ∀ q, ∃ y, Θc q = E₂.map (y, q.2)) {B : (Fin m → ℝ) → S₂.space}
    (hΘlow : ∀ x ∈ ballSet m ε, ∀ r ≤ ρ / 4, Θc (x, r) = E₂.map (B x, r))
    (hoverlap : ∀ x ∈ ballSet m ε, ∀ u, us / 2 + η < u → u < us / 2 + 4 * η →
      θ (x, χ (x, u)) = Θc (x, ρ + us / 2 - u)) :
    ∃ T : (Fin m → ℝ) × ℝ → P,
      (∀ x ∈ ballSet m ε, ∀ u,
        (u ≤ 0 → T (x, u) = E₁.map (A₁ x, u)) ∧
        (ρ + us / 2 ≤ u → T (x, u) = E₂.map (B x, ρ + us / 2 - u)) ∧
        (0 < u → ι (T (x, u)) ∉ E₁.hull 0) ∧ (u < ρ + us / 2 → ι (T (x, u)) ∉ E₂.hull 0) ∧
        ι (T (x, u)) ∉ F) ∧
      InjOn T (ballSet m ε ×ˢ univ) ∧
      ∀ p : (Fin m → ℝ) × ℝ, p.1 ∈ ballSet m ε →
        ∃ e : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P,
          IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) e ∧ p ∈ e.source ∧
            T =ᶠ[𝓝 p] e := by
  classical
  set um := us / 2 with hum
  set K := ρ + um with hK
  set ub := um + 2 * η with hub
  have hKub : K - ub = ρ - 2 * η := by
    rw [hub, hK]
    ring
  have hsub : ∀ {a b : ℝ}, a ≤ b → ballSet m a ⊆ ballSet m b := fun h x hx =>
    lt_of_lt_of_le hx h
  set T : (Fin m → ℝ) × ℝ → P :=
    fun p => if p.2 ≤ ub then θ (p.1, χ p) else Θc (p.1, K - p.2) with hT
  have hTlow : ∀ p : (Fin m → ℝ) × ℝ, p.2 ≤ ub → T p = θ (p.1, χ p) := fun p hp => ite_eq_left hp
  have hThigh : ∀ p : (Fin m → ℝ) × ℝ, ub < p.2 → T p = Θc (p.1, K - p.2) := fun p hp =>
    ite_eq_right (not_le.2 hp)
  have hT1 : ∀ p : (Fin m → ℝ) × ℝ, p.1 ∈ ballSet m ε → p.2 < um + 4 * η →
      T p = θ (p.1, χ p) := by
    intro p hx hu
    rcases le_or_gt p.2 ub with h | h
    · exact hTlow p h
    · rw [hThigh p h]
      exact (hoverlap p.1 hx p.2 (by linarith) hu).symm
  have hT2 : ∀ p : (Fin m → ℝ) × ℝ, p.1 ∈ ballSet m ε → um + η < p.2 →
      T p = Θc (p.1, K - p.2) := by
    intro p hx hu
    rcases le_or_gt p.2 ub with h | h
    · rw [hTlow p h]
      exact hoverlap p.1 hx p.2 hu (by linarith)
    · exact hThigh p h
  have hχpos : ∀ x ∈ ballSet m ε, ∀ u ≤ ub, (0 < u → 0 < χ (x, u)) ∧
      (u ≤ 0 → χ (x, u) = u) := by
    intro x hx u hu
    have h0 : χ (x, 0) = 0 := hχlow x 0 (by linarith)
    refine ⟨fun hu0 => ?_, fun hu0 => hχlow x u (by linarith)⟩
    have h := hχm x hx (show (0 : ℝ) < um + 4 * η by linarith)
      (show u < um + 4 * η by linarith) hu0
    change χ (x, 0) < χ (x, u) at h
    rwa [h0] at h
  have hE₁region : ∀ (y : S₁.space) (r : ℝ), ι (E₁.map (y, r)) ∈ E₁.region := fun y r =>
    Or.inr (mem_range_self (f := E₁.point) (y, r))
  have hE₂region : ∀ (y : S₂.space) (r : ℝ), ι (E₂.map (y, r)) ∈ E₂.region := fun y r =>
    Or.inr (mem_range_self (f := E₂.point) (y, r))
  have hE₂hull : ∀ (y : S₂.space) (r c' : ℝ), ι (E₂.map (y, r)) ∈ E₂.hull c' ↔ r ≤ c' :=
    fun y r c' => E₂.point_mem_hull_iff hι (p := (y, r))
  have hTfacts : ∀ x ∈ ballSet m ε, ∀ u,
      (u ≤ 0 → T (x, u) = E₁.map (A₁ x, u)) ∧ (K ≤ u → T (x, u) = E₂.map (B x, K - u)) ∧
      (0 < u → ι (T (x, u)) ∉ E₁.hull 0) ∧ (u < K → ι (T (x, u)) ∉ E₂.hull 0) ∧
      ι (T (x, u)) ∉ F := by
    intro x hx u
    have hubK : ub < K := by
      rw [hub, hK]
      linarith
    have hub0 : 0 < ub := by
      rw [hub]
      linarith
    rcases le_or_gt u ub with h | h
    · have hTu : T (x, u) = θ (x, χ (x, u)) := hTlow (x, u) h
      obtain ⟨hp, hn⟩ := hχpos x hx u h
      have hlow : u ≤ 0 → T (x, u) = E₁.map (A₁ x, u) := fun h0 => by
        rw [hTu, hn h0, hθlow x u h0]
      refine ⟨hlow, fun hc => absurd (hubK.trans_le hc) (not_lt.2 h), ?_, ?_, ?_⟩
      · intro h0 hc
        have h1 := hθW x _ (hp h0)
        rw [hTu] at hc
        exact h1 (Or.inl (Or.inl hc))
      · intro _ hc
        rcases le_or_gt u 0 with h0 | h0
        · rw [hlow h0] at hc
          exact disjoint_left.1 hdisj (hE₁region (A₁ x) u) (E₂.hull_subset_region 0 hc)
        · have h1 := hθW x _ (hp h0)
          rw [hTu] at hc
          exact h1 (Or.inl (Or.inr hc))
      · intro hc
        rcases le_or_gt u 0 with h0 | h0
        · rw [hlow h0] at hc
          exact disjoint_left.1 hF₁ hc (hE₁region (A₁ x) u)
        · have h1 := hθW x _ (hp h0)
          rw [hTu] at hc
          exact h1 (Or.inr hc)
    · have hTu : T (x, u) = Θc (x, K - u) := hThigh (x, u) h
      have hKu : K - u < ρ + δ := by linarith
      obtain ⟨y, hy⟩ := hΘr (x, K - u)
      refine ⟨fun h0 => absurd (hub0.trans h) (not_lt.2 h0), fun hc => ?_, fun _ hc => ?_,
        fun hlt hc => ?_, fun hc => ?_⟩
      · rw [hTu]
        exact hΘlow x hx _ (by linarith)
      · rw [hTu, hy] at hc
        exact disjoint_left.1 hdisj (E₁.hull_subset_region 0 hc) (hE₂region _ _)
      · rw [hTu, hy, hE₂hull] at hc
        linarith
      · rw [hTu, hy] at hc
        exact disjoint_left.1 hF₂ hc (hE₂region _ _)
  have hTinj : InjOn T (ballSet m ε ×ˢ univ) := by
    have mixed : ∀ x ∈ ballSet m ε, ∀ u ≤ ub, ∀ x' ∈ ballSet m ε, ∀ u' > ub,
        T (x, u) ≠ T (x', u') := by
      intro x hx u hu x' hx' u' hu' e
      have hKu : K - u' < ρ - 2 * η := by
        rw [← hKub]
        linarith
      obtain ⟨y, hy⟩ := hΘr (x', K - u')
      rw [hTlow (x, u) hu, hThigh (x', u') hu', hy] at e
      change θ (x, χ (x, u)) = E₂.map (y, K - u') at e
      obtain ⟨hp, hn⟩ := hχpos x hx u hu
      rcases le_or_gt u 0 with h0 | h0
      · rw [hn h0, hθlow x u h0] at e
        have h1 := hE₁region (A₁ x) u
        rw [e] at h1
        exact disjoint_left.1 hdisj h1 (hE₂region _ _)
      · exact hsep x hx u hu h0 y _ hKu e
    rintro ⟨x, u⟩ ⟨hx, -⟩ ⟨x', u'⟩ ⟨hx', -⟩ e
    rcases le_or_gt u ub with h | h <;> rcases le_or_gt u' ub with h' | h'
    · rw [hTlow (x, u) h, hTlow (x', u') h'] at e
      have h1 := θ.injOn (hθmem x (hsub hε1.le hx) _) (hθmem x' (hsub hε1.le hx') _) e
      obtain ⟨e1, e2⟩ := Prod.mk.inj h1
      subst e1
      have h2 := (hχm x hx).injOn (show u < um + 4 * η by linarith)
        (show u' < um + 4 * η by linarith) e2
      rw [h2]
    · exact absurd e (mixed x hx u h x' hx' u' h')
    · exact absurd e.symm (mixed x' hx' u' h' x hx u h)
    · rw [hThigh (x, u) h, hThigh (x', u') h'] at e
      have hm : ∀ z ∈ ballSet m ε, ∀ v > ub, (z, K - v) ∈ Θc.source := by
        intro z hz v hv
        exact hΘsrc z hz _ (by linarith)
      have h1 := Θc.injOn (hm x hx u h) (hm x' hx' u' h') e
      obtain ⟨e1, e2⟩ := Prod.mk.inj h1
      exact Prod.ext e1 (by change u = u'; linarith)
  refine ⟨T, hTfacts, hTinj, fun p hp => ?_⟩
  have hpx : ∀ᶠ q in 𝓝 p, q.1 ∈ ballSet m ε :=
    continuousAt_fst.preimage_mem_nhds ((isOpen_ballSet ε).mem_nhds hp)
  rcases lt_or_ge p.2 (um + 3 * η) with h | h
  · set X : (Fin m → ℝ) × ℝ → (Fin m → ℝ) × ℝ := fun q => (q.1, χ q) with hX
    set O : Set ((Fin m → ℝ) × ℝ) := ballSet m ε ×ˢ Iio (um + 4 * η) with hO
    have hOo' : IsOpen O := (isOpen_ballSet ε).prod isOpen_Iio
    have hpO : p ∈ O := ⟨hp, mem_Iio.2 (by linarith)⟩
    have hXs : ContDiffOn ℝ ∞ X O := contDiff_fst.contDiffOn.prodMk hχs
    obtain ⟨d, hd0, hd⟩ := hχd p.1 hp p.2 (by linarith)
    set DX := fderiv ℝ X p with hDX
    have hXd : HasFDerivAt X DX p :=
      ((hXs.contDiffAt (hOo'.mem_nhds hpO)).differentiableAt (by simp)).hasFDerivAt
    have hDXinj : Injective DX := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨y, s⟩ := v
      have h1 : DX (y, s) = (y, (DX (y, s)).2) := by
        have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := X p)).comp p hXd
        have h3 : HasFDerivAt (Prod.fst ∘ X) (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ) p :=
          hasFDerivAt_fst
        have h4 := DFunLike.congr_fun (h2.unique h3) (y, s)
        exact Prod.ext h4 rfl
      rw [hv] at h1
      have hy : y = 0 := (congrArg Prod.fst h1).symm
      have h5 : DX (0, 1) = (0, d) := by
        have h6 : HasDerivAt (fun w => X (p.1, w)) (DX (0, 1)) p.2 :=
          HasFDerivAt.comp_hasDerivAt (f := fun w : ℝ => (p.1, w)) p.2 hXd
            ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
        exact h6.unique ((hasDerivAt_const p.2 p.1).prodMk hd)
      have h7 : ((y, s) : (Fin m → ℝ) × ℝ) = s • (0, 1) := by
        rw [hy]
        simp
      rw [h7, map_smul, h5] at hv
      have h8 : s * d = 0 := congrArg Prod.snd hv
      rw [h7, (mul_eq_zero.1 h8).resolve_right hd0.ne', zero_smul]
    set LX := (LinearEquiv.ofInjectiveEndo (DX : (Fin m → ℝ) × ℝ →ₗ[ℝ] (Fin m → ℝ) × ℝ)
      hDXinj).toContinuousLinearEquiv with hLX
    have hLXd : HasFDerivAt X (LX : (Fin m → ℝ) × ℝ →L[ℝ] (Fin m → ℝ) × ℝ) p := by
      have e : (LX : (Fin m → ℝ) × ℝ →L[ℝ] (Fin m → ℝ) × ℝ) = DX := by ext <;> rfl
      rw [e]
      exact hXd
    obtain ⟨Xc, hXcs, hpXc, -, hXcc⟩ :=
      exists_smoothChart_of_contDiffAt hOo' hpO hXs LX hLXd
    refine ⟨Xc.trans θ, hXcs.trans hθs, ⟨hpXc, ?_⟩, ?_⟩
    · change Xc p ∈ θ.source
      rw [hXcc]
      exact hθmem p.1 (hsub hε1.le hp) _
    · have hlt : ∀ᶠ q in 𝓝 p, q.2 < um + 4 * η :=
        continuousAt_snd.preimage_mem_nhds (Iio_mem_nhds (by linarith))
      filter_upwards [hpx, hlt] with q hq1 hq2
      rw [hT1 q hq1 hq2]
      change θ (X q) = θ (Xc q)
      rw [hXcc]
  · set fl : (Fin m → ℝ) × ℝ → (Fin m → ℝ) × ℝ := fun q => (q.1, K - q.2) with hfl
    set flh : ((Fin m → ℝ) × ℝ) ≃ₜ ((Fin m → ℝ) × ℝ) :=
      { toFun := fl
        invFun := fl
        left_inv := fun q => Prod.ext rfl (sub_sub_cancel _ _)
        right_inv := fun q => Prod.ext rfl (sub_sub_cancel _ _)
        continuous_toFun := by
          simp only [hfl]
          fun_prop
        continuous_invFun := by
          simp only [hfl]
          fun_prop } with hflh
    have hfls : ContDiff ℝ ∞ fl := contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
    have hflc : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, (Fin m → ℝ) × ℝ)
        flh.toOpenPartialHomeomorph :=
      ⟨hfls.contMDiff.contMDiffOn, hfls.contMDiff.contMDiffOn⟩
    refine ⟨flh.toOpenPartialHomeomorph.trans Θc, hflc.trans hΘcs, ⟨mem_univ _, ?_⟩, ?_⟩
    · change (p.1, K - p.2) ∈ Θc.source
      exact hΘsrc _ hp _ (by linarith)
    · have hgt : ∀ᶠ q in 𝓝 p, um + η < q.2 :=
        continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
      filter_upwards [hpx, hgt] with q hq1 hq2
      rw [hT2 q hq1 hq2]
      rfl

theorem exists_flipChart [NeZero m] (E : End ι S) {a : openUnitBall m → S.space}
    (ha : IsSmoothOpenEmbedding (𝓡 m) (closedModel m) a) (K : ℝ) :
    ∃ Ac : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P,
      IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) Ac ∧
      (∀ p : (Fin m → ℝ) × ℝ, p.1 ∈ ballSet m 1 → p ∈ Ac.source) ∧
      ∀ p : (Fin m → ℝ) × ℝ, Ac p = E.map (discChart ha (coordinateReflection m p.1), K - p.2) := by
  obtain ⟨B₂, hB₂s, hB₂src, hB₂c⟩ := exists_endChart E (isSmoothChart_discChart ha)
  set rf : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) := coordinateReflection m with hrf
  set fl : ((Fin m → ℝ) × ℝ) ≃ₜ ((Fin m → ℝ) × ℝ) :=
    { toFun := fun q => (rf q.1, K - q.2)
      invFun := fun q => (rf.symm q.1, K - q.2)
      left_inv := fun q => Prod.ext (rf.symm_apply_apply _) (sub_sub_cancel _ _)
      right_inv := fun q => Prod.ext (rf.apply_symm_apply _) (sub_sub_cancel _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } with hfl
  have hflc : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, (Fin m → ℝ) × ℝ)
      fl.toOpenPartialHomeomorph :=
    ⟨((rf.contDiff.comp contDiff_fst).prodMk
        (contDiff_const.sub contDiff_snd)).contMDiff.contMDiffOn,
      ((rf.symm.contDiff.comp contDiff_fst).prodMk
        (contDiff_const.sub contDiff_snd)).contMDiff.contMDiffOn⟩
  refine ⟨fl.toOpenPartialHomeomorph.trans B₂, hflc.trans hB₂s, fun p hp => ⟨mem_univ _, ?_⟩,
    fun p => ?_⟩
  · change fl p ∈ B₂.source
    rw [hB₂src, discChart_source_eq]
    refine ⟨?_, mem_univ _⟩
    change euclid m (rf p.1) < 1
    rw [hrf, euclid_reflection]
    exact hp
  · change B₂ (fl p) = _
    rw [hB₂c]
    rfl

theorem exists_tube_of_collar (E₁ : End ι S₁) (E₂ : End ι S₂) (hι : IsOpenEmbedding ι)
    (hdisj : Disjoint E₁.region E₂.region) {F : Set (UnitAddTorus (Fin (m + 1)))}
    (hF₁ : Disjoint F E₁.region) (hF₂ : Disjoint F E₂.region)
    {θ₁ : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P}
    (hθ₁s : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) θ₁)
    (hθ₁src : θ₁.source = ballSet m 1 ×ˢ univ) {A₁ : (Fin m → ℝ) → S₁.space}
    (hθ₁c : ∀ p, θ₁ p = E₁.map (A₁ p.1, p.2)) {K ε : ℝ} (hK0 : 0 < K) (hε : 0 < ε) (hε1 : ε < 1)
    {B : (Fin m → ℝ) → S₂.space} (hB : InjOn B (ballSet m 1))
    {Ac : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P}
    (hAcs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) Ac)
    (hAcsrc : ∀ p : (Fin m → ℝ) × ℝ, p.1 ∈ ballSet m 1 → p ∈ Ac.source)
    (hAcc : ∀ p : (Fin m → ℝ) × ℝ, Ac p = E₂.map (B p.1, K - p.2))
    {T : (Fin m → ℝ) × ℝ → P}
    (hTfacts : ∀ x ∈ ballSet m ε, ∀ u,
      (u ≤ 0 → T (x, u) = E₁.map (A₁ x, u)) ∧ (K ≤ u → T (x, u) = E₂.map (B x, K - u)) ∧
      (0 < u → ι (T (x, u)) ∉ E₁.hull 0) ∧ (u < K → ι (T (x, u)) ∉ E₂.hull 0) ∧
      ι (T (x, u)) ∉ F)
    (hTinj : InjOn T (ballSet m ε ×ˢ univ))
    (hTloc : ∀ p : (Fin m → ℝ) × ℝ, p.1 ∈ ballSet m ε →
      ∃ e : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P,
        IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) e ∧ p ∈ e.source ∧
          T =ᶠ[𝓝 p] e) :
    ∃ e : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P,
      IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) e ∧
      e.source = ballSet m 1 ×ˢ univ ∧
      (∀ x ∈ ballSet m 1, ∀ u ≤ -1, e (x, u) = E₁.map (A₁ x, u)) ∧
      (∀ x ∈ ballSet m 1, ∀ u, K + 1 ≤ u → e (x, u) = E₂.map (B x, K - u)) ∧
      (∀ x ∈ ballSet m 1, ∀ u, -1 < u → ι (e (x, u)) ∉ E₁.hull (-1)) ∧
      (∀ x ∈ ballSet m 1, ∀ u < K + 1, ι (e (x, u)) ∉ E₂.hull (-1)) ∧
      ∀ x ∈ ballSet m 1, ∀ u, ι (e (x, u)) ∉ F := by
  classical
  have hsub : ∀ {a b : ℝ}, a ≤ b → ballSet m a ⊆ ballSet m b := fun h x hx =>
    lt_of_lt_of_le hx h
  have hpoint₁ : ∀ x u, ι (θ₁ (x, u)) = E₁.point (A₁ x, u) := fun x u => by
    rw [hθ₁c]
    rfl
  have hθ₁region : ∀ x u, ι (θ₁ (x, u)) ∈ E₁.region := fun x u => by
    rw [hpoint₁]
    exact Or.inr (mem_range_self _)
  have hE₂region : ∀ (y : S₂.space) (r : ℝ), ι (E₂.map (y, r)) ∈ E₂.region := fun y r =>
    Or.inr (mem_range_self (f := E₂.point) (y, r))
  have hE₂hull : ∀ (y : S₂.space) (r c' : ℝ), ι (E₂.map (y, r)) ∈ E₂.hull c' ↔ r ≤ c' :=
    fun y r c' => E₂.point_mem_hull_iff hι (p := (y, r))
  set Th : (Fin m → ℝ) × ℝ → P := fun p => if p.2 ≤ -(1 / 4) then θ₁ p
    else if K + 1 / 4 ≤ p.2 then E₂.map (B p.1, K - p.2) else T p with hTh
  have hThT : ∀ p : (Fin m → ℝ) × ℝ, p.1 ∈ ballSet m ε → Th p = T p := by
    intro p hp
    simp only [hTh]
    split_ifs with h1 h2
    · rw [hθ₁c]
      exact ((hTfacts p.1 hp p.2).1 (by linarith)).symm
    · exact ((hTfacts p.1 hp p.2).2.1 (by linarith)).symm
    · rfl
  set D : Set ((Fin m → ℝ) × ℝ) :=
    {p | p.1 ∈ ballSet m ε} ∪ {p | p.1 ∈ ballSet m 1 ∧ (p.2 < -(1 / 4) ∨ K + 1 / 4 < p.2)}
    with hD
  have hDo : IsOpen D :=
    ((isOpen_ballSet ε).preimage continuous_fst).union
      (((isOpen_ballSet 1).preimage continuous_fst).inter
        ((isOpen_Iio.preimage continuous_snd).union (isOpen_Ioi.preimage continuous_snd)))
  have hD1 : ∀ p ∈ D, p.1 ∈ ballSet m 1 := by
    rintro p (h | h)
    · exact hsub hε1.le h
    · exact h.1
  have hDmid : ∀ p ∈ D, -(1 / 4) < p.2 → p.2 < K + 1 / 4 → p.1 ∈ ballSet m ε := by
    rintro p (h | h) h1 h2
    · exact h
    · rcases h.2 with h3 | h3 <;> linarith
  have hThlow : ∀ p : (Fin m → ℝ) × ℝ, p.2 ≤ -(1 / 4) → Th p = θ₁ p := fun p hp => ite_eq_left hp
  have hThhigh : ∀ p : (Fin m → ℝ) × ℝ, K + 1 / 4 ≤ p.2 →
      Th p = E₂.map (B p.1, K - p.2) := by
    intro p hp
    simp only [hTh]
    rw [ite_eq_right (by linarith), ite_eq_left hp]
  have hθ₁mem : ∀ p : (Fin m → ℝ) × ℝ, p.1 ∈ ballSet m 1 → p ∈ θ₁.source := fun p hp => by
    rw [hθ₁src]
    exact ⟨hp, mem_univ _⟩
  have hThinj : InjOn Th D := by
    have low_mid : ∀ p ∈ D, p.2 ≤ -(1 / 4) → ∀ q ∈ D, -(1 / 4) < q.2 → q.2 < K + 1 / 4 →
        Th p ≠ Th q := by
      intro p hp h1 q hq h2 h3 e
      have hqx := hDmid q hq h2 h3
      rw [hThlow p h1, hThT q hqx] at e
      rcases le_or_gt q.2 0 with h | h
      · have h4 : T q = θ₁ q := ((hTfacts q.1 hqx q.2).1 h).trans (hθ₁c q).symm
        rw [h4] at e
        have h5 := θ₁.injOn (hθ₁mem p (hD1 p hp)) (hθ₁mem q (hD1 q hq)) e
        rw [h5] at h1
        linarith
      · refine (hTfacts q.1 hqx q.2).2.2.1 h ?_
        change ι (T q) ∈ E₁.hull 0
        rw [← e]
        change ι (θ₁ (p.1, p.2)) ∈ E₁.hull 0
        rw [hpoint₁, E₁.point_mem_hull_iff hι]
        change p.2 ≤ 0
        linarith
    have low_high : ∀ p ∈ D, p.2 ≤ -(1 / 4) → ∀ q ∈ D, K + 1 / 4 ≤ q.2 → Th p ≠ Th q := by
      intro p _ h1 q _ h2 e
      rw [hThlow p h1, hThhigh q h2] at e
      have h3 := hθ₁region p.1 p.2
      rw [show ((p.1, p.2) : (Fin m → ℝ) × ℝ) = p from rfl, e] at h3
      exact disjoint_left.1 hdisj h3 (hE₂region _ _)
    have high_mid : ∀ p ∈ D, K + 1 / 4 ≤ p.2 → ∀ q ∈ D, -(1 / 4) < q.2 → q.2 < K + 1 / 4 →
        Th p ≠ Th q := by
      intro p _ h1 q hq h2 h3 e
      have hqx := hDmid q hq h2 h3
      rw [hThhigh p h1, hThT q hqx] at e
      rcases lt_or_ge q.2 K with h | h
      · refine (hTfacts q.1 hqx q.2).2.2.2.1 h ?_
        change ι (T q) ∈ E₂.hull 0
        rw [← e, hE₂hull]
        linarith
      · have h4 : T q = E₂.map (B q.1, K - q.2) := (hTfacts q.1 hqx q.2).2.1 h
        rw [h4] at e
        have h5 := E₂.embedding.isOpenEmbedding.injective e
        have h6 := congrArg Prod.snd h5
        change K - p.2 = K - q.2 at h6
        linarith
    intro p hp q hq e
    have cls : ∀ r : (Fin m → ℝ) × ℝ, r.2 ≤ -(1 / 4) ∨ K + 1 / 4 ≤ r.2 ∨
        (-(1 / 4) < r.2 ∧ r.2 < K + 1 / 4) := by
      intro r
      rcases le_or_gt r.2 (-(1 / 4)) with h | h
      · exact Or.inl h
      rcases le_or_gt (K + 1 / 4) r.2 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
    rcases cls p with hp1 | hp1 | hp1 <;> rcases cls q with hq1 | hq1 | hq1
    · rw [hThlow p hp1, hThlow q hq1] at e
      exact θ₁.injOn (hθ₁mem p (hD1 p hp)) (hθ₁mem q (hD1 q hq)) e
    · exact absurd e (low_high p hp hp1 q hq hq1)
    · exact absurd e (low_mid p hp hp1 q hq hq1.1 hq1.2)
    · exact absurd e.symm (low_high q hq hq1 p hp hp1)
    · rw [hThhigh p hp1, hThhigh q hq1] at e
      have h1 := E₂.embedding.isOpenEmbedding.injective e
      obtain ⟨e1, e2⟩ := Prod.mk.inj h1
      exact Prod.ext (hB (hD1 p hp) (hD1 q hq) e1) (by linarith)
    · exact absurd e (high_mid p hp hp1 q hq hq1.1 hq1.2)
    · exact absurd e.symm (low_mid q hq hq1 p hp hp1.1 hp1.2)
    · exact absurd e.symm (high_mid q hq hq1 p hp hp1.1 hp1.2)
    · have hpx := hDmid p hp hp1.1 hp1.2
      have hqx := hDmid q hq hq1.1 hq1.2
      rw [hThT p hpx, hThT q hqx] at e
      exact hTinj ⟨hpx, mem_univ _⟩ ⟨hqx, mem_univ _⟩ e
  have hThloc : ∀ p ∈ D, ∃ e : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P,
      IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) e ∧ p ∈ e.source ∧
        Th =ᶠ[𝓝 p] e := by
    intro p hp
    rcases lt_or_ge p.2 (-(1 / 4)) with h | h
    · refine ⟨θ₁, hθ₁s, hθ₁mem p (hD1 p hp), ?_⟩
      filter_upwards [continuousAt_snd.preimage_mem_nhds (Iio_mem_nhds h)] with q hq
      exact hThlow q (le_of_lt hq)
    rcases lt_or_ge (K + 1 / 4) p.2 with h' | h'
    · refine ⟨Ac, hAcs, hAcsrc p (hD1 p hp), ?_⟩
      filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds h')] with q hq
      rw [hThhigh q (le_of_lt hq), hAcc]
    have hpx : p.1 ∈ ballSet m ε := by
      rcases hp with h1 | h1
      · exact h1
      · rcases h1.2 with h2 | h2 <;> linarith
    obtain ⟨e, he, hpe, hTe⟩ := hTloc p hpx
    refine ⟨e, he, hpe, ?_⟩
    filter_upwards [hTe, continuousAt_fst.preimage_mem_nhds
      ((isOpen_ballSet ε).mem_nhds hpx)] with q hq1 hq2
    rw [hThT q hq2, hq1]
  obtain ⟨Tc, hTcs, hTcsrc, hTcc⟩ := exists_smoothChart_of_locally
    (I := 𝓘(ℝ, (Fin m → ℝ) × ℝ)) (J := closedModel (m + 1)) hDo hThinj hThloc
  set κ : ℝ → ℝ := fun u => ε / 2 + (1 - ε / 2) *
    (smoothTransition (2 * (-u - 1 / 2)) + smoothTransition (2 * (u - K - 1 / 2))) with hκ
  have hκs : ContDiff ℝ ∞ κ :=
    contDiff_const.add (contDiff_const.mul
      ((smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_id.neg.sub contDiff_const))).add
      (smoothTransition.contDiff.comp
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).sub contDiff_const)))))
  have hε2 : 0 < 1 - ε / 2 := by linarith
  have hκ0 : ∀ u, 0 < κ u := fun u => by
    have h1 := smoothTransition.nonneg (2 * (-u - 1 / 2))
    have h2 := smoothTransition.nonneg (2 * (u - K - 1 / 2))
    have h3 := mul_nonneg hε2.le (add_nonneg h1 h2)
    simp only [hκ]
    linarith
  have hκ1 : ∀ u, κ u ≤ 1 := fun u => by
    have h : smoothTransition (2 * (-u - 1 / 2)) + smoothTransition (2 * (u - K - 1 / 2)) ≤ 1 := by
      rcases le_or_gt (-(1 / 2)) u with h | h
      · rw [smoothTransition.zero_of_nonpos (x := 2 * (-u - 1 / 2)) (by linarith), zero_add]
        exact smoothTransition.le_one _
      · rw [smoothTransition.zero_of_nonpos (x := 2 * (u - K - 1 / 2)) (by linarith), add_zero]
        exact smoothTransition.le_one _
    have h3 := mul_le_mul_of_nonneg_left h hε2.le
    simp only [hκ]
    linarith
  have hκfar : ∀ u, u ≤ -1 ∨ K + 1 ≤ u → κ u = 1 := by
    rintro u (h | h)
    · simp only [hκ]
      rw [smoothTransition.one_of_one_le (x := 2 * (-u - 1 / 2)) (by linarith),
        smoothTransition.zero_of_nonpos (x := 2 * (u - K - 1 / 2)) (by linarith)]
      ring
    · simp only [hκ]
      rw [smoothTransition.zero_of_nonpos (x := 2 * (-u - 1 / 2)) (by linarith),
        smoothTransition.one_of_one_le (x := 2 * (u - K - 1 / 2)) (by linarith)]
      ring
  have hκmid : ∀ u, -(1 / 2) ≤ u → u ≤ K + 1 / 2 → κ u = ε / 2 := by
    intro u h1 h2
    simp only [hκ]
    rw [smoothTransition.zero_of_nonpos (x := 2 * (-u - 1 / 2)) (by linarith),
      smoothTransition.zero_of_nonpos (x := 2 * (u - K - 1 / 2)) (by linarith)]
    ring
  set sc : ((Fin m → ℝ) × ℝ) ≃ₜ ((Fin m → ℝ) × ℝ) :=
    { toFun := fun q => (κ q.2 • q.1, q.2)
      invFun := fun q => ((κ q.2)⁻¹ • q.1, q.2)
      left_inv := fun q => Prod.ext (inv_smul_smul₀ (hκ0 _).ne' _) rfl
      right_inv := fun q => Prod.ext (smul_inv_smul₀ (hκ0 _).ne' _) rfl
      continuous_toFun := ((hκs.continuous.comp continuous_snd).smul continuous_fst).prodMk
        continuous_snd
      continuous_invFun := (((hκs.continuous.comp continuous_snd).inv₀
        fun q => (hκ0 _).ne').smul continuous_fst).prodMk continuous_snd } with hsc
  have hscs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, (Fin m → ℝ) × ℝ)
      sc.toOpenPartialHomeomorph :=
    ⟨(((hκs.comp contDiff_snd).smul contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn,
      ((((hκs.comp contDiff_snd).inv fun q => (hκ0 _).ne').smul contDiff_fst).prodMk
        contDiff_snd).contMDiff.contMDiffOn⟩
  set e := (sc.toOpenPartialHomeomorph.trans Tc).restrOpen (ballSet m 1 ×ˢ univ)
    ((isOpen_ballSet 1).prod isOpen_univ) with he
  have hec : ∀ x u, e (x, u) = Th (κ u • x, u) := fun x u => by
    change Tc (sc (x, u)) = _
    rw [hTcc]
    rfl
  have hscD : ∀ x ∈ ballSet m 1, ∀ u, (κ u • x, u) ∈ D := by
    intro x hx u
    have hn : euclid m (κ u • x) = κ u * euclid m x := by
      rw [euclid_smul, abs_of_pos (hκ0 u)]
    have h1 : κ u • x ∈ ballSet m 1 := by
      change euclid m (κ u • x) < 1
      rw [hn]
      exact (mul_le_of_le_one_left (euclid_nonneg x) (hκ1 u)).trans_lt hx
    rcases lt_or_ge u (-(1 / 4)) with h | h
    · exact Or.inr ⟨h1, Or.inl h⟩
    rcases lt_or_ge (K + 1 / 4) u with h' | h'
    · exact Or.inr ⟨h1, Or.inr h'⟩
    left
    change euclid m (κ u • x) < ε
    rw [hn, hκmid u (by linarith) (by linarith)]
    have h2 : ε / 2 * euclid m x ≤ ε / 2 := mul_le_of_le_one_right (by positivity) (le_of_lt hx)
    linarith
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hscs.trans hTcs).restrOpen _ _
  · refine Subset.antisymm (fun p hp => hp.2) fun p hp => ⟨⟨mem_univ _, ?_⟩, hp⟩
    change sc p ∈ Tc.source
    rw [hTcsrc]
    exact hscD p.1 hp.1 p.2
  · intro x hx u hu
    rw [hec, hκfar u (Or.inl hu), one_smul, hThlow (x, u) (by linarith), hθ₁c]
  · intro x hx u hu
    rw [hec, hκfar u (Or.inr hu), one_smul, hThhigh (x, u) (by linarith)]
  · intro x hx u hu hc
    have hD' := hscD x hx u
    rw [hec] at hc
    rcases le_or_gt u (-(1 / 4)) with h | h
    · rw [hThlow (_, u) h, hpoint₁, E₁.point_mem_hull_iff hι] at hc
      change u ≤ -1 at hc
      linarith
    have hsubh : E₁.hull (-1) ⊆ E₁.hull 0 := union_subset_union_right _
      (image_mono (Set.prod_mono Subset.rfl (Iic_subset_Iic.2 (by norm_num))))
    rcases le_or_gt (K + 1 / 4) u with h' | h'
    · rw [hThhigh (_, u) h'] at hc
      exact disjoint_left.1 hdisj (E₁.hull_subset_region _ hc) (hE₂region _ _)
    have hmid := hDmid _ hD' h h'
    rw [hThT _ hmid] at hc
    rcases le_or_gt u 0 with h0 | h0
    · rw [(hTfacts _ hmid u).1 h0] at hc
      change E₁.point (A₁ (κ u • x), u) ∈ E₁.hull (-1) at hc
      rw [E₁.point_mem_hull_iff hι] at hc
      change u ≤ -1 at hc
      linarith
    · exact (hTfacts _ hmid u).2.2.1 h0 (hsubh hc)
  · intro x hx u hu hc
    have hD' := hscD x hx u
    rw [hec] at hc
    have hsubh : E₂.hull (-1) ⊆ E₂.hull 0 := union_subset_union_right _
      (image_mono (Set.prod_mono Subset.rfl (Iic_subset_Iic.2 (by norm_num))))
    rcases le_or_gt u (-(1 / 4)) with h | h
    · rw [hThlow (_, u) h] at hc
      exact disjoint_left.1 hdisj (hθ₁region _ _) (E₂.hull_subset_region _ hc)
    rcases le_or_gt (K + 1 / 4) u with h' | h'
    · rw [hThhigh (_, u) h', hE₂hull] at hc
      linarith
    have hmid := hDmid _ hD' h h'
    rw [hThT _ hmid] at hc
    rcases lt_or_ge u K with h0 | h0
    · exact (hTfacts _ hmid u).2.2.2.1 h0 (hsubh hc)
    · rw [(hTfacts _ hmid u).2.1 h0, hE₂hull] at hc
      linarith
  · intro x hx u hc
    have hD' := hscD x hx u
    rw [hec] at hc
    rcases le_or_gt u (-(1 / 4)) with h | h
    · rw [hThlow (_, u) h] at hc
      exact disjoint_left.1 hF₁ hc (hθ₁region _ _)
    rcases le_or_gt (K + 1 / 4) u with h' | h'
    · rw [hThhigh (_, u) h'] at hc
      exact disjoint_left.1 hF₂ hc (hE₂region _ _)
    have hmid := hDmid _ hD' h h'
    rw [hThT _ hmid] at hc
    exact (hTfacts _ hmid u).2.2.2.2 hc

end Pieces

theorem exists_tube [NeZero m] (hm : 2 ≤ m) {P : Type} [TopologicalSpace P]
    [ChartedSpace (Fin (m + 1) → ℝ) P] [IsManifold (closedModel (m + 1)) ∞ P] [T2Space P]
    {ι : P → UnitAddTorus (Fin (m + 1))} (hι : IsOpenEmbedding ι)
    {f : P → Fin (m + 1) → ℝ}
    (hf : IsLocalDiffeomorph (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ f)
    {S₁ S₂ : OrientedHomotopySphere.{0} m} (E₁ : End ι S₁) (E₂ : End ι S₂)
    (hdisj : Disjoint E₁.region E₂.region)
    {F : Set (UnitAddTorus (Fin (m + 1)))} (hF : IsClosed F)
    (hF₁ : Disjoint F E₁.region) (hF₂ : Disjoint F E₂.region)
    (hW : IsPreconnected (ι ⁻¹' (E₁.hull 0 ∪ E₂.hull 0 ∪ F)ᶜ))
    {a₁ : openUnitBall m → S₁.space} {a₂ : openUnitBall m → S₂.space}
    (ha₁ : IsSmoothOpenEmbedding (𝓡 m) (closedModel m) a₁)
    (ha₂ : IsSmoothOpenEmbedding (𝓡 m) (closedModel m) a₂)
    (pa₁ : IsPositiveDisc ha₁) (pa₂ : IsPositiveDisc ha₂)
    (hsign : 0 < E₁.jetDet f (discChart ha₁) 0 * E₂.jetDet f (discChart ha₂) 0) :
    ∃ K : ℝ, 0 < K ∧ ∃ e : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) P,
      IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) e ∧
      e.source = ballSet m 1 ×ˢ univ ∧
      (∀ x ∈ ballSet m 1, ∀ u ≤ -1, e (x, u) = E₁.map (discChart ha₁ x, u)) ∧
      (∀ x ∈ ballSet m 1, ∀ u, K + 1 ≤ u →
        e (x, u) = E₂.map (discChart ha₂ (coordinateReflection m x), K - u)) ∧
      (∀ x ∈ ballSet m 1, ∀ u, -1 < u → ι (e (x, u)) ∉ E₁.hull (-1)) ∧
      (∀ x ∈ ballSet m 1, ∀ u < K + 1, ι (e (x, u)) ∉ E₂.hull (-1)) ∧
      ∀ x ∈ ballSet m 1, ∀ u, ι (e (x, u)) ∉ F := by
  obtain ⟨θ₁, hθ₁s, hθ₁src, hθ₁c⟩ := exists_endChart E₁ (isSmoothChart_discChart ha₁)
  rw [discChart_source_eq] at hθ₁src
  obtain ⟨θ, hθs, hθsrc, hθlow, hθW, hθhalf⟩ := exists_pushedChart hι E₁ E₂ hdisj hF hF₁ hF₂
    hW hθ₁s hθ₁src (A₁ := discChart ha₁) hθ₁c (discChart ha₂ 0)
  have : Nonempty (S₂.space × ℝ) := ⟨(a₂ (ballCenter m), 0)⟩
  obtain ⟨g₂, hg₂, hg₂s⟩ := exists_smooth_inverse E₂.embedding
  have h0b : (0 : Fin m → ℝ) ∈ ballSet m 1 := zero_mem_ballSet one_pos
  have hθmem : ∀ x ∈ ballSet m 1, ∀ u : ℝ, ((x, u) : (Fin m → ℝ) × ℝ) ∈ θ.source :=
    fun x hx u => by
      rw [hθsrc]
      exact ⟨hx, mem_univ _⟩
  have h00 : ι (θ (0, 0)) ∈ E₁.region := by
    rw [hθlow 0 0 le_rfl]
    exact Or.inr (mem_range_self (f := E₁.point) _)
  obtain ⟨ρ, us, y, hρI, hus0, hus2, hγus, husle, hderiv⟩ := exists_firstHit hι E₁ E₂ hdisj hθs
    hg₂ hg₂s (hθmem 0 h0b) h00 (fun u hu hc => hθW 0 u hu (Or.inl (Or.inr (Or.inl hc)))) hθhalf
  obtain ⟨Λ, hΛs, hΛ0, hΛsrc, hΛN, hΛc, hΛd, hΛdet⟩ :=
    exists_levelChart E₂ hθs hg₂s (hθmem 0 h0b us) hγus hderiv
  have hΛ00 : Λ (0, us) = (0, ρ) := by rw [hΛc, hγus, hg₂]
  have h0ρ : ((0 : Fin m → ℝ), ρ) ∈ Λ.target := hΛ00 ▸ Λ.map_source hΛ0
  have hs0 : Λ.symm (0, ρ) = (0, us) := by
    rw [← hΛ00]
    exact Λ.left_inv hΛ0
  obtain ⟨ε₀, hε₀, δ₀, hδ₀, hbox⟩ : ∃ ε > 0, ∃ δ > 0,
      ballSet m ε ×ˢ Ioo (ρ - δ) (ρ + δ) ⊆ Λ.target := by
    obtain ⟨u, v, hu, hv, h0u, hρv, huv⟩ := isOpen_prod_iff.1 Λ.open_target _ _ h0ρ
    obtain ⟨ε, hε, h1⟩ := exists_ballSet_subset hu h0u
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 hv ρ hρv
    rw [Real.ball_eq_Ioo] at h2
    exact ⟨ε, hε, δ, hδ, (Set.prod_mono h1 h2).trans huv⟩
  obtain ⟨δ, hδ, hδ₀', hδρ⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ (ρ - 1 / 2) / 4 :=
    ⟨min δ₀ ((ρ - 1 / 2) / 4), lt_min hδ₀ (by linarith [hρI.1]), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨gl, hgls, hglhi, hgllo, hglc, hglmem⟩ := exists_flatten (ρ := ρ) hδ
  have hboxgl : ∀ x ∈ ballSet m ε₀, ∀ r < ρ + δ, (x, gl r) ∈ Λ.target := fun x hx r hr =>
    hbox ⟨hx, Ioo_subset_Ioo (by linarith) (by linarith) (hglmem r hr)⟩
  have hcρ : ρ - δ / 2 < ρ + δ := by linarith
  obtain ⟨Ψc, Zc, hΨcs, hΨcsrc, hΨcc, hZcs, hZcsrc, hZcc⟩ :=
    exists_sliceCharts E₂ hθs hg₂ hg₂s hΛs hΛsrc hΛN hΛc hgls hboxgl hglc hcρ
  have h0cT : ((0 : Fin m → ℝ), ρ - δ / 2) ∈ Λ.target := by
    have h := hboxgl 0 (zero_mem_ballSet hε₀) _ hcρ
    rwa [hglc] at h
  have hθpre : IsPreconnected θ.source := by
    rw [hθsrc]
    exact (isPreconnected_ballSet 1).prod isPreconnected_univ
  have hsignθ : E₂.jetDet f Zc (ρ - δ / 2) * E₁.jetDet f (discChart ha₁) (-1) < 0 :=
    jetDet_mul_jetDet_neg hf E₁ E₂ hθs hθpre hθlow (hθmem 0 h0b _) hg₂ hg₂s hΛs hΛsrc hΛN hΛc
      h0cT (hΛdet _ h0cT) hZcc
  obtain ⟨Dc, hDcs, hDcsrc, hDcc, hDpos⟩ :=
    exists_positiveReflection hm hf E₁ E₂ hZcs hε₀ hZcsrc ha₁ ha₂ pa₁ pa₂ hsign hsignθ
  have hρ0 : 0 < ρ := by linarith [hρI.1]
  obtain ⟨ε₁, hε₁, hε₁0, hε₁1, Θc, hΘcs, hΘsrc, hΘr, hΘlow, hΘhigh⟩ :=
    exists_endCollar (by omega : 1 ≤ m) E₂ ha₂ pa₂ hΨcs hε₀ hΨcsrc
      (Y := fun q => (g₂ (θ (Λ.symm q))).1) (gl := gl) (c := ρ - δ / 2) hΨcc hDcs hDcsrc
      (fun x => (hDcc x).trans (hZcc _)) hDpos hρ0 (fun r hr => hgllo r (by linarith [hρI.1]))
  obtain ⟨ε, η, χ, hε, hεε₁, hη, hηδ, hηu, hχlow, hχs, hχd, hχU, hχm, hsep⟩ :=
    exists_bend E₁ E₂ hι hdisj hθmem h00 (R := fun p => (g₂ (θ p)).2)
      (fun p y r e => by rw [e, hg₂]) Λ.open_source Λ.open_target hΛd
      (U := fun q => (Λ.symm q).2)
      (contDiff_snd.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 hΛs.smooth_symm))
      (fun q hq => by
        obtain ⟨h1, h2⟩ := levelChart_symm (R := fun p => (g₂ (θ p)).2) hΛc hq
        refine ⟨h2, ?_⟩
        rw [← h1]
        exact Λ.map_target hq)
      hus0 hδ hε₁ hε₁1 hΛ0 h0ρ (congrArg Prod.snd hs0) husle
  have hsub : ∀ {a b : ℝ}, a ≤ b → ballSet m a ⊆ ballSet m b := fun h x hx =>
    lt_of_lt_of_le hx h
  have hε1 : ε < 1 := hεε₁.trans_lt hε₁1
  have hoverlap : ∀ x ∈ ballSet m ε, ∀ u, us / 2 + η < u → u < us / 2 + 4 * η →
      θ (x, χ (x, u)) = Θc (x, ρ + us / 2 - u) := by
    intro x hx u hu1 hu2
    obtain ⟨hV, hχ⟩ := hχU x hx u hu1 hu2
    have h1 : ρ - δ / 4 ≤ ρ + us / 2 - u := by linarith
    have h2 := hΘhigh x (hsub hεε₁ hx) (ρ + us / 2 - u) (by linarith [hρI.1])
    rw [hglhi _ h1] at h2
    have h3 : E₂.map ((g₂ (θ (Λ.symm (x, ρ + us / 2 - u)))).1, ρ + us / 2 - u) =
        θ (Λ.symm (x, ρ + us / 2 - u)) :=
      map_levelChart E₂ hg₂ hΛc hΛN hV
    have h4 := (levelChart_symm (R := fun p => (g₂ (θ p)).2) hΛc hV).1
    rw [hχ]
    exact ((h2.trans h3).trans (congrArg θ h4)).symm
  obtain ⟨T, hTfacts, hTinj, hTloc⟩ := exists_collar E₁ E₂ hι hdisj hF₁ hF₂ hθs hθmem
    (A₁ := discChart ha₁) hθlow hθW (ρ := ρ) (δ := δ) (us := us) hε1 hη hηδ hηu
    (by linarith [hρI.1]) hχlow hχs hχd hχm hsep hΘcs
    (fun x hx r hr => by
      rw [hΘsrc]
      exact ⟨hsub hεε₁ hx, hr⟩)
    hΘr (B := fun x => discChart ha₂ (coordinateReflection m x))
    (fun x hx r hr => hΘlow x (hsub hεε₁ hx) r hr) hoverlap
  obtain ⟨Ac, hAcs, hAcsrc, hAcc⟩ := exists_flipChart E₂ ha₂ (ρ + us / 2)
  have hrf1 : ∀ x ∈ ballSet m 1, coordinateReflection m x ∈ ballSet m 1 := fun x hx => by
    change euclid m (coordinateReflection m x) < 1
    rw [euclid_reflection]
    exact hx
  have hBinj : InjOn (fun x => discChart ha₂ (coordinateReflection m x)) (ballSet m 1) := by
    intro x hx x' hx' e
    have h := (discChart ha₂).injOn (x₁ := coordinateReflection m x)
      (x₂ := coordinateReflection m x')
      (by rw [discChart_source_eq]; exact hrf1 x hx)
      (by rw [discChart_source_eq]; exact hrf1 x' hx') e
    exact (coordinateReflection m).injective h
  have hK0 : 0 < ρ + us / 2 := by linarith
  exact ⟨ρ + us / 2, hK0, exists_tube_of_collar E₁ E₂ hι hdisj hF₁ hF₂ hθ₁s hθ₁src
    (A₁ := discChart ha₁) hθ₁c hK0 hε hε1 hBinj hAcs hAcsrc hAcc hTfacts hTinj hTloc⟩

end Novikov.Cap
