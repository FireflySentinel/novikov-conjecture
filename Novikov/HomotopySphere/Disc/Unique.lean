module

public import Novikov.HomotopySphere.Disc.Sum

@[expose] public section

noncomputable section

open CategoryTheory Function Set Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel IsSmoothOpenEmbedding openUnitBall)
open Framed.SumLemma (SmoothPair)

variable {n : ℕ}

def OrientedDiffeomorph.symm {M M' : OrientedHomotopySphere.{u} n}
    (φ : OrientedDiffeomorph M M') : OrientedDiffeomorph M' M where
  toDiffeomorph := φ.toDiffeomorph.symm
  map_fundamentalClass := by
    have h : (TopCat.ofHom ⟨φ.toDiffeomorph, φ.toDiffeomorph.continuous⟩ : M.space ⟶ M'.space) ≫
        TopCat.ofHom ⟨φ.toDiffeomorph.symm, φ.toDiffeomorph.symm.continuous⟩ = 𝟙 M.space :=
      TopCat.hom_ext (ContinuousMap.ext fun x => φ.toDiffeomorph.symm_apply_apply x)
    rw [← φ.map_fundamentalClass, ← integralHomologyMap_comp_apply, h]
    unfold integralHomologyMap
    rw [CategoryTheory.Functor.map_id]
    rfl

def OrientedDiffeomorph.trans {M M' M'' : OrientedHomotopySphere.{u} n}
    (φ : OrientedDiffeomorph M M') (ψ : OrientedDiffeomorph M' M'') :
    OrientedDiffeomorph M M'' where
  toDiffeomorph := φ.toDiffeomorph.trans ψ.toDiffeomorph
  map_fundamentalClass := by
    have e : (TopCat.ofHom ⟨φ.toDiffeomorph.trans ψ.toDiffeomorph,
        (φ.toDiffeomorph.trans ψ.toDiffeomorph).continuous⟩ : M.space ⟶ M''.space) =
        (TopCat.ofHom ⟨φ.toDiffeomorph, φ.toDiffeomorph.continuous⟩ : M.space ⟶ M'.space) ≫
          TopCat.ofHom ⟨ψ.toDiffeomorph, ψ.toDiffeomorph.continuous⟩ := rfl
    rw [e, integralHomologyMap_comp_apply, φ.map_fundamentalClass, ψ.map_fundamentalClass]

theorem map_fundamentalClass_of_positive [NeZero n] (M M' : OrientedHomotopySphere.{u} n)
    (Φ : M.space ≃ₜ M'.space)
    (h : ∀ x, ∃ χ : OpenPartialHomeomorph M.space (Fin n → ℝ), x ∈ χ.source ∧
      IsPositiveChart M χ ∧ IsPositiveChart M' (Φ.toOpenPartialHomeomorph.symm.trans χ)) :
    integralHomologyMap (TopCat.ofHom ⟨Φ, Φ.continuous⟩ : M.space ⟶ M'.space) n
      M.fundamentalClass = M'.fundamentalClass := by
  refine eq_fundamentalClass_of_forall_local M' _ fun x' => ?_
  obtain ⟨x, rfl⟩ := Φ.surjective x'
  obtain ⟨χ, hx, hp, hp'⟩ := h x
  set U : Opens M.space := ⊤ with hU
  set f : U → M'.space := fun z => Φ z.1 with hf
  have hfe : IsOpenEmbedding f := Φ.isOpenEmbedding.comp U.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨c, hc1, hc2⟩ := preservesOrientationAt_of_isPositiveChart M M'
    Φ.toOpenPartialHomeomorph U f (fun _ => rfl) hfe ⟨x, trivial⟩ χ hx (fun _ _ => trivial)
    (by simp) hp hp'
  set F : M.space ⟶ M'.space := TopCat.ofHom ⟨Φ, Φ.continuous⟩ with hF
  have hFi : Injective F := Φ.injective
  set j : TopCat.of U ⟶ M.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hj
  have hji : Injective j := Subtype.val_injective
  have h₁ := injectiveLocalHomologyMap_toLocal F hFi x n M.fundamentalClass
  have h₂ := injectiveLocalHomologyMap_comp j F hji hFi
    (show Injective (j ≫ F) from hFi.comp hji) ⟨x, trivial⟩ n c
  refine h₁.symm.trans ?_
  have hc1' : injectiveLocalHomologyMap j hji ⟨x, trivial⟩ n c =
      localIntegralHomologyMap M.space x n M.fundamentalClass := hc1
  rw [← hc1']
  exact h₂.trans hc2

theorem positive_transport {N M : OrientedHomotopySphere.{u} n} {p : N.space}
    [Nonempty (puncture N p)] {old : puncture N p → M.space} (hold : IsOpenEmbedding old)
    (hor : ∀ x, PreservesOrientationAt N M (puncture N p) old hold x)
    (φ : OpenPartialHomeomorph N.space (Fin n → ℝ)) (hφ : φ.source ⊆ {p}ᶜ)
    (hp : IsPositiveChart N φ) : IsPositiveChart M ((oldChart N p old hold).symm.trans φ) :=
  isPositiveChart_of_preservesOrientation N M (oldChart N p old hold) (puncture N p)
    oldChart_source.symm old (fun a => (oldChart_coe a).symm) hold hor φ
    (by rwa [oldChart_source]) hp

theorem preserves_of_charts {N M : OrientedHomotopySphere.{u} n} {p : N.space}
    [Nonempty (puncture N p)] {old : puncture N p → M.space} (hold : IsOpenEmbedding old)
    (H : ∀ a : puncture N p, ∃ χ : OpenPartialHomeomorph N.space (Fin n → ℝ), a.1 ∈ χ.source ∧
      χ.source ⊆ {p}ᶜ ∧ IsPositiveChart N χ ∧
      IsPositiveChart M ((oldChart N p old hold).symm.trans χ)) :
    ∀ x, PreservesOrientationAt N M (puncture N p) old hold x := fun x => by
  obtain ⟨χ, hx, hs, hp, hp'⟩ := H x
  exact preservesOrientationAt_of_isPositiveChart N M (oldChart N p old hold) (puncture N p) old
    (fun a => (oldChart_coe a).symm) hold x χ hx hs (by rwa [oldChart_source]) hp hp'

theorem smoothPair_oldChart {M : OrientedHomotopySphere.{u} n} {p : M.space} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X] [IsManifold (closedModel n) ∞ X]
    [Nonempty (puncture M p)] {old : puncture M p → X}
    (hs : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old) :
    SmoothPair (closedModel n) (closedModel n) (oldChart M p old hs.isOpenEmbedding) :=
  ⟨contMDiffOn_oldChart hs, contMDiffOn_oldChart_symm hs⟩

theorem ConnectedSum.old_eq_old_flip {M₁ M₂ M : OrientedHomotopySphere.{u} n}
    (h : ConnectedSum M₁ M₂ M) (a : puncture M₁ (h.disc₁ (ballCenter n)))
    (b : puncture M₂ (h.disc₂ (ballCenter n))) :
    h.old₁ a = h.old₂ b ↔ ∃ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 ∧
      h.disc₁ z = a ∧ h.disc₂ (ballFlip z) = b :=
  (h.old_eq_old a b).trans (exists_flip_iff_exists_sphere h.disc₁ h.disc₂ a.1 b.1).symm

theorem ConnectedSum.disc₁_ne {M₁ M₂ M : OrientedHomotopySphere.{u} n}
    (h : ConnectedSum M₁ M₂ M) {z : openUnitBall n}
    (hz : (z : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    h.disc₁ z ∈ puncture M₁ (h.disc₁ (ballCenter n)) := fun e =>
  hz (congrArg Subtype.val (h.disc₁_isSmoothOpenEmbedding.isOpenEmbedding.injective e))

theorem ConnectedSum.disc₂_ne {M₁ M₂ M : OrientedHomotopySphere.{u} n}
    (h : ConnectedSum M₁ M₂ M) {z : openUnitBall n}
    (hz : (z : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    h.disc₂ z ∈ puncture M₂ (h.disc₂ (ballCenter n)) := fun e =>
  hz (congrArg Subtype.val (h.disc₂_isSmoothOpenEmbedding.isOpenEmbedding.injective e))

theorem exists_recenter {N M : OrientedHomotopySphere.{u} n} {p q : N.space} (h : p = q)
    (old : puncture N p → M.space)
    (hs : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old)
    (hor : ∀ x, PreservesOrientationAt N M (puncture N p) old hs.isOpenEmbedding x) :
    ∃ (old' : puncture N q → M.space)
      (hs' : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old'),
      (∀ x, PreservesOrientationAt N M (puncture N q) old' hs'.isOpenEmbedding x) ∧
        range old' = range old ∧
        ∀ a (hp : a ∈ puncture N p) (hq : a ∈ puncture N q), old' ⟨a, hq⟩ = old ⟨a, hp⟩ := by
  subst h
  exact ⟨old, hs, hor, rfl, fun _ _ _ => rfl⟩

theorem ConnectedSum.exists_reflect [NeZero n] {M₁ M₂ M : OrientedHomotopySphere.{u} n}
    (h : ConnectedSum M₁ M₂ M) : ∃ h' : ConnectedSum M₁ M₂ M,
      h'.disc₁ = h.disc₁ ∘ ballReflect ∧ h'.disc₂ = h.disc₂ ∘ ballReflect := by
  have c₁ : h.disc₁ (ballCenter n) = (h.disc₁ ∘ ballReflect) (ballCenter n) :=
    congrArg h.disc₁ ballReflect_center.symm
  have c₂ : h.disc₂ (ballCenter n) = (h.disc₂ ∘ ballReflect) (ballCenter n) :=
    congrArg h.disc₂ ballReflect_center.symm
  obtain ⟨o₁, s₁, p₁, r₁, e₁⟩ := exists_recenter c₁ h.old₁ h.old₁_isSmoothOpenEmbedding
    h.old₁_preservesOrientation
  obtain ⟨o₂, s₂, p₂, r₂, e₂⟩ := exists_recenter c₂ h.old₂ h.old₂_isSmoothOpenEmbedding
    h.old₂_preservesOrientation
  refine ⟨{
    disc₁ := h.disc₁ ∘ ballReflect
    disc₂ := h.disc₂ ∘ ballReflect
    disc₁_isSmoothOpenEmbedding :=
      isSmoothOpenEmbedding_comp_ballReflect h.disc₁_isSmoothOpenEmbedding
    disc₂_isSmoothOpenEmbedding :=
      isSmoothOpenEmbedding_comp_ballReflect h.disc₂_isSmoothOpenEmbedding
    old₁ := o₁
    old₂ := o₂
    old₁_isSmoothOpenEmbedding := s₁
    old₂_isSmoothOpenEmbedding := s₂
    covers := by rw [r₁, r₂]; exact h.covers
    old_eq_old := fun a b => ?_
    old₁_preservesOrientation := p₁
    old₂_preservesOrientation := p₂ }, rfl, rfl⟩
  have ha : a.1 ∈ puncture M₁ (h.disc₁ (ballCenter n)) := fun e => a.2 (e.trans c₁)
  have hb : b.1 ∈ puncture M₂ (h.disc₂ (ballCenter n)) := fun e => b.2 (e.trans c₂)
  rw [e₁ a.1 ha a.2, e₂ b.1 hb b.2, h.old_eq_old_flip,
    ← exists_flip_iff_exists_sphere]
  have hne : ∀ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 →
      (ballReflect z : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun z hz => by
    rw [← norm_pos_iff, norm_ballReflect, norm_pos_iff]
    exact hz
  constructor
  · rintro ⟨z, hz, h₁, h₂⟩
    refine ⟨ballReflect z, hne z hz, ?_, ?_⟩
    · exact (congrArg h.disc₁ (ballReflect_ballReflect z)).trans h₁
    · change h.disc₂ (ballReflect (ballFlip (ballReflect z))) = _
      rw [ballFlip_ballReflect hz, ballReflect_ballReflect]
      exact h₂
  · rintro ⟨z, hz, h₁, h₂⟩
    refine ⟨ballReflect z, hne z hz, h₁, ?_⟩
    rw [ballFlip_ballReflect hz]
    exact h₂

theorem ConnectedSum.isPositiveDisc₂ [NeZero n] {M₁ M₂ M : OrientedHomotopySphere.{u} n}
    (h : ConnectedSum M₁ M₂ M) (hp : IsPositiveDisc h.disc₁_isSmoothOpenEmbedding) :
    IsPositiveDisc
      (isSmoothOpenEmbedding_comp_ballReflect h.disc₂_isSmoothOpenEmbedding) := by
  have h₁ := h.disc₁_isSmoothOpenEmbedding
  have h₂ := h.disc₂_isSmoothOpenEmbedding
  have : Nonempty (puncture M₁ (h.disc₁ (ballCenter n))) := nonempty_puncture h₁.isOpenEmbedding
  have : Nonempty (puncture M₂ (h.disc₂ (ballCenter n))) := nonempty_puncture h₂.isOpenEmbedding
  rcases isPositiveDisc_or_reflect h₂ with hq | hq
  swap
  · exact hq
  exfalso
  set O₁ := oldChart M₁ (h.disc₁ (ballCenter n)) h.old₁
    h.old₁_isSmoothOpenEmbedding.isOpenEmbedding with hO₁
  set O₂ := oldChart M₂ (h.disc₂ (ballCenter n)) h.old₂
    h.old₂_isSmoothOpenEmbedding.isOpenEmbedding with hO₂
  have hs₁ : ∀ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 → h.disc₁ z ∈ O₁.source :=
    fun z hz => mem_oldChart_source ⟨_, h.disc₁_ne hz⟩
  have hs₂ : ∀ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 → h.disc₂ z ∈ O₂.source :=
    fun z hz => mem_oldChart_source ⟨_, h.disc₂_ne hz⟩
  have hglue : ∀ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 →
      O₁ (h.disc₁ z) = O₂ (h.disc₂ (ballFlip z)) := fun z hz => by
    rw [hO₁, hO₂, oldChart_apply (h.disc₁_ne hz),
      oldChart_apply (h.disc₂_ne (ballFlip_ne_zero hz))]
    exact (h.old_eq_old_flip _ _).2 ⟨z, hz, rfl, rfl⟩
  have hz₀ : ∃ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    refine ⟨⟨EuclideanSpace.single 0 (1 / 2), mem_ball_zero_iff.2 ?_⟩, fun e => ?_⟩
    · rw [PiLp.norm_single]
      norm_num
    · have e' := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v 0) e
      simp at e'
  obtain ⟨z, hz⟩ := hz₀
  obtain ⟨φ₁, hφ₁, m₁, hsub₁, hp₁⟩ := exists_positiveChart M₁ (h.disc₁ z) O₁.open_source
    (hs₁ z hz)
  obtain ⟨φ₂, hφ₂, m₂, hsub₂, hp₂⟩ := exists_positiveChart M₂ (h.disc₂ (ballFlip z))
    O₂.open_source (hs₂ _ (ballFlip_ne_zero hz))
  have q₁ : IsPositiveChart M (O₁.symm.trans φ₁) :=
    positive_transport _ h.old₁_preservesOrientation φ₁ (by rwa [hO₁, oldChart_source] at hsub₁)
      hp₁
  have q₂ : IsPositiveChart M (O₂.symm.trans φ₂) :=
    positive_transport _ h.old₂_preservesOrientation φ₂ (by rwa [hO₂, oldChart_source] at hsub₂)
      hp₂
  have x₁ : O₁ (h.disc₁ z) ∈ (O₁.symm.trans φ₁).source :=
    ⟨O₁.map_source (hs₁ z hz), by
      change O₁.symm (O₁ (h.disc₁ z)) ∈ φ₁.source
      rwa [O₁.left_inv (hs₁ z hz)]⟩
  have x₂ : O₁ (h.disc₁ z) ∈ (O₂.symm.trans φ₂).source := by
    rw [hglue z hz]
    refine ⟨O₂.map_source (hs₂ _ (ballFlip_ne_zero hz)), ?_⟩
    change O₂.symm (O₂ (h.disc₂ (ballFlip z))) ∈ φ₂.source
    rwa [O₂.left_inv (hs₂ _ (ballFlip_ne_zero hz))]
  have max₁ := oldChart_trans_mem_maximalAtlas (p := h.disc₁ (ballCenter n))
    (hold := h.old₁_isSmoothOpenEmbedding.isOpenEmbedding) h.old₁_isSmoothOpenEmbedding hφ₁
  have max₂ := oldChart_trans_mem_maximalAtlas (p := h.disc₂ (ballCenter n))
    (hold := h.old₂_isSmoothOpenEmbedding.isOpenEmbedding) h.old₂_isSmoothOpenEmbedding hφ₂
  have big := det_pos_of_isPositiveChart q₁ q₂ _ x₁ x₂
    (det_transition_ne_zero max₁ max₂ x₁ x₂)
  have at₁ : (O₁.symm.trans φ₁) (O₁ (h.disc₁ z)) = φ₁ (h.disc₁ z) :=
    congrArg φ₁ (O₁.left_inv (hs₁ z hz))
  rw [at₁] at big
  obtain ⟨hdet, hneg⟩ := det_neck_transition h₁ h₂ O₁ O₂ hs₂ hglue hφ₁ hφ₂ z hz m₁ m₂
  rw [hdet] at big
  have md₁ : h.disc₁ z ∈ (discChart h₁).symm.source := by
    change h.disc₁ z ∈ (discChart h₁).target
    rw [discChart_target]
    exact mem_range_self z
  have p₁ : 0 < (fderiv ℝ (φ₁.symm.trans (discChart h₁).symm) (φ₁ (h.disc₁ z))).det :=
    det_pos_of_isPositiveChart hp₁ hp _ m₁ md₁
      (det_transition_ne_zero hφ₁ (discChart_symm_mem_maximalAtlas h₁) m₁ md₁)
  have md₂ : h.disc₂ (ballFlip z) ∈ (discChart h₂).symm.source := by
    change h.disc₂ (ballFlip z) ∈ (discChart h₂).target
    rw [discChart_target]
    exact mem_range_self _
  have hu : coordinateInversion ((discCoords n).symm z.1) =
      (discChart h₂).symm (h.disc₂ (ballFlip z)) := by
    rw [coordinateInversion, (discCoords n).apply_symm_apply, ← coe_ballFlip hz,
      ← discChart_coords h₂ (ballFlip z)]
    exact ((discChart h₂).left_inv (mem_discChart_source h₂ (ballFlip z))).symm
  have p₂ : 0 < (fderiv ℝ ((discChart h₂).trans φ₂)
      (coordinateInversion ((discCoords n).symm z.1))).det := by
    rw [hu]
    exact det_pos_of_isPositiveChart hq hp₂ _ md₂ m₂
      (det_transition_ne_zero (discChart_symm_mem_maximalAtlas h₂) hφ₂ md₂ m₂)
  exact absurd big (not_lt.2 (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p₂ hneg) p₁).le)

theorem ConnectedSum.exists_positive [NeZero n] {M₁ M₂ M : OrientedHomotopySphere.{u} n}
    (h : ConnectedSum M₁ M₂ M) : ∃ h' : ConnectedSum M₁ M₂ M,
      IsPositiveDisc h'.disc₁_isSmoothOpenEmbedding := by
  rcases isPositiveDisc_or_reflect h.disc₁_isSmoothOpenEmbedding with hp | hp
  · exact ⟨h, hp⟩
  obtain ⟨h', e₁, -⟩ := h.exists_reflect
  refine ⟨h', ?_⟩
  revert hp
  have key : ∀ (d : openUnitBall n → M₁.space)
      (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d), h'.disc₁ = d → IsPositiveDisc hd →
      IsPositiveDisc h'.disc₁_isSmoothOpenEmbedding := by
    rintro d hd rfl hp
    exact hp
  exact key _ _ e₁

theorem exists_contMDiff_between [NeZero n] {M₁ M₂ M M' : OrientedHomotopySphere.{u} n}
    (h : ConnectedSum M₁ M₂ M) (h' : ConnectedSum M₁ M₂ M')
    (F₁ : M₁.space ≃ₘ⟮closedModel n, closedModel n⟯ M₁.space)
    (F₂ : M₂.space ≃ₘ⟮closedModel n, closedModel n⟯ M₂.space)
    (e₁ : ∀ z : openUnitBall n, ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 3 / 4 →
      F₁ (h.disc₁ z) = h'.disc₁ z)
    (e₂ : ∀ z : openUnitBall n, ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 3 / 4 →
      F₂ (h.disc₂ z) = h'.disc₂ z) :
    ∃ Φ : M.space → M'.space, ContMDiff (closedModel n) (closedModel n) ∞ Φ ∧
      (∀ a : puncture M₁ (h.disc₁ (ballCenter n)),
        a.1 ∉ h.disc₁ '' {z | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4} →
        ∃ ha : F₁ a.1 ∈ puncture M₁ (h'.disc₁ (ballCenter n)),
          F₁ a.1 ∉ h'.disc₁ '' {z | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4} ∧
            Φ (h.old₁ a) = h'.old₁ ⟨F₁ a.1, ha⟩) ∧
      (∀ b : puncture M₂ (h.disc₂ (ballCenter n)),
        b.1 ∉ h.disc₂ '' {z | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4} →
        ∃ hb : F₂ b.1 ∈ puncture M₂ (h'.disc₂ (ballCenter n)),
          F₂ b.1 ∉ h'.disc₂ '' {z | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4} ∧
            Φ (h.old₂ b) = h'.old₂ ⟨F₂ b.1, hb⟩) ∧
      (∀ x, (∃ a : puncture M₁ (h.disc₁ (ballCenter n)),
          a.1 ∉ h.disc₁ '' {z | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4} ∧ h.old₁ a = x) ∨
        ∃ b : puncture M₂ (h.disc₂ (ballCenter n)),
          b.1 ∉ h.disc₂ '' {z | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4} ∧ h.old₂ b = x) := by
  set K : Set (openUnitBall n) := {z | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4} with hK
  have hKc : IsCompact K := by
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    have e : Subtype.val '' K = closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := by
      refine Subset.antisymm ?_ fun v hv => ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact mem_closedBall_zero_iff.2 hz
      · have hv' := mem_closedBall_zero_iff.1 hv
        exact ⟨⟨v, mem_ball_zero_iff.2 (hv'.trans_lt (by norm_num))⟩, hv', rfl⟩
    rw [e]
    exact isCompact_closedBall _ _
  have h₁ := h.disc₁_isSmoothOpenEmbedding
  have h₂ := h.disc₂_isSmoothOpenEmbedding
  have : Nonempty (puncture M₁ (h.disc₁ (ballCenter n))) := nonempty_puncture h₁.isOpenEmbedding
  have : Nonempty (puncture M₂ (h.disc₂ (ballCenter n))) := nonempty_puncture h₂.isOpenEmbedding
  have : Nonempty (puncture M₁ (h'.disc₁ (ballCenter n))) :=
    nonempty_puncture h'.disc₁_isSmoothOpenEmbedding.isOpenEmbedding
  have : Nonempty (puncture M₂ (h'.disc₂ (ballCenter n))) :=
    nonempty_puncture h'.disc₂_isSmoothOpenEmbedding.isOpenEmbedding
  set O₁ := oldChart M₁ (h.disc₁ (ballCenter n)) h.old₁
    h.old₁_isSmoothOpenEmbedding.isOpenEmbedding with hO₁
  set O₂ := oldChart M₂ (h.disc₂ (ballCenter n)) h.old₂
    h.old₂_isSmoothOpenEmbedding.isOpenEmbedding with hO₂
  set P₁ := oldChart M₁ (h'.disc₁ (ballCenter n)) h'.old₁
    h'.old₁_isSmoothOpenEmbedding.isOpenEmbedding with hP₁
  set P₂ := oldChart M₂ (h'.disc₂ (ballCenter n)) h'.old₂
    h'.old₂_isSmoothOpenEmbedding.isOpenEmbedding with hP₂
  have half : ∀ {N : OrientedHomotopySphere.{u} n} (d d' : openUnitBall n → N.space)
      (F : N.space ≃ₘ⟮closedModel n, closedModel n⟯ N.space),
      (∀ z : openUnitBall n, ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 3 / 4 → F (d z) = d' z) →
      ∀ a : N.space, a ∉ d '' K →
        F a ∈ puncture N (d' (ballCenter n)) ∧ F a ∉ d' '' K := by
    intro N d d' F hF a ha
    have hc : ‖(ballCenter n : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4 := by
      simp [ballCenter]
    have key : F a ∉ d' '' K := by
      rintro ⟨z, hz, e⟩
      have hz' : ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4 := hz
      rw [← hF z (hz'.trans (by norm_num))] at e
      exact ha ⟨z, hz, F.injective e⟩
    exact ⟨fun e => key ⟨ballCenter n, hc, (mem_singleton_iff.1 e).symm⟩, key⟩
  set W₁ : Set M.space := O₁.target ∩ O₁.symm ⁻¹' (h.disc₁ '' K)ᶜ with hW₁
  set W₂ : Set M.space := O₂.target ∩ O₂.symm ⁻¹' (h.disc₂ '' K)ᶜ with hW₂
  have hW₁o : IsOpen W₁ := O₁.isOpen_inter_preimage_symm
    (hKc.image h₁.isOpenEmbedding.continuous).isClosed.isOpen_compl
  have hW₂o : IsOpen W₂ := O₂.isOpen_inter_preimage_symm
    (hKc.image h₂.isOpenEmbedding.continuous).isClosed.isOpen_compl
  set G₁ : M.space → M'.space := fun x => P₁ (F₁ (O₁.symm x)) with hG₁
  set G₂ : M.space → M'.space := fun x => P₂ (F₂ (O₂.symm x)) with hG₂
  have m₁ : ∀ a : puncture M₁ (h.disc₁ (ballCenter n)), a.1 ∉ h.disc₁ '' K →
      h.old₁ a ∈ W₁ := fun a ha => by
    refine ⟨?_, ?_⟩
    · rw [hO₁, oldChart_target]
      exact mem_range_self a
    · change O₁.symm (h.old₁ a) ∉ h.disc₁ '' K
      rwa [hO₁, oldChart_symm_apply]
  have m₂ : ∀ b : puncture M₂ (h.disc₂ (ballCenter n)), b.1 ∉ h.disc₂ '' K →
      h.old₂ b ∈ W₂ := fun b hb => by
    refine ⟨?_, ?_⟩
    · rw [hO₂, oldChart_target]
      exact mem_range_self b
    · change O₂.symm (h.old₂ b) ∉ h.disc₂ '' K
      rwa [hO₂, oldChart_symm_apply]
  have u₁ : ∀ x ∈ W₁, ∃ a : puncture M₁ (h.disc₁ (ballCenter n)),
      a.1 ∉ h.disc₁ '' K ∧ h.old₁ a = x := fun x hx => by
    have hx' := hx.1
    rw [hO₁, oldChart_target] at hx'
    obtain ⟨a, rfl⟩ := hx'
    have h' : O₁.symm (h.old₁ a) ∉ h.disc₁ '' K := hx.2
    rw [hO₁, oldChart_symm_apply] at h'
    exact ⟨a, h', rfl⟩
  have u₂ : ∀ x ∈ W₂, ∃ b : puncture M₂ (h.disc₂ (ballCenter n)),
      b.1 ∉ h.disc₂ '' K ∧ h.old₂ b = x := fun x hx => by
    have hx' := hx.1
    rw [hO₂, oldChart_target] at hx'
    obtain ⟨b, rfl⟩ := hx'
    have h' : O₂.symm (h.old₂ b) ∉ h.disc₂ '' K := hx.2
    rw [hO₂, oldChart_symm_apply] at h'
    exact ⟨b, h', rfl⟩
  have hcover : W₁ ∪ W₂ = univ := by
    refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ range h.old₁ ∪ range h.old₂ := h.covers ▸ mem_univ x
    rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a.1 ∈ h.disc₁ '' K
      swap
      · exact Or.inl (m₁ a ha)
      obtain ⟨z, hz, ha⟩ := ha
      have hz' : ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4 := hz
      have hz0 : (z : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun e => a.2 (by
        have e' : z = ballCenter n := Subtype.ext e
        rw [e'] at ha
        exact ha.symm)
      have eq : h.old₁ a = h.old₂ ⟨h.disc₂ (ballFlip z), h.disc₂_ne (ballFlip_ne_zero hz0)⟩ :=
        (h.old_eq_old_flip _ _).2 ⟨z, hz0, ha, rfl⟩
      refine Or.inr (eq ▸ m₂ _ ?_)
      rintro ⟨w, hw, e⟩
      have e' := h₂.isOpenEmbedding.injective e
      have hw' : ‖(w : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4 := hw
      rw [e', norm_ballFlip hz0] at hw'
      linarith
    · by_cases hb : b.1 ∈ h.disc₂ '' K
      swap
      · exact Or.inr (m₂ b hb)
      obtain ⟨z, hz, hb⟩ := hb
      have hz' : ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4 := hz
      have hz0 : (z : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun e => b.2 (by
        have e' : z = ballCenter n := Subtype.ext e
        rw [e'] at hb
        exact hb.symm)
      have eq : h.old₁ ⟨h.disc₁ (ballFlip z), h.disc₁_ne (ballFlip_ne_zero hz0)⟩ = h.old₂ b :=
        (h.old_eq_old_flip _ _).2 ⟨ballFlip z, ballFlip_ne_zero hz0, rfl, by
          rw [ballFlip_ballFlip hz0]
          exact hb⟩
      refine Or.inl (eq ▸ m₁ _ ?_)
      rintro ⟨w, hw, e⟩
      have e' := h₁.isOpenEmbedding.injective e
      have hw' : ‖(w : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4 := hw
      rw [e', norm_ballFlip hz0] at hw'
      linarith
  have agree : ∀ x ∈ W₁, x ∈ W₂ → G₁ x = G₂ x := fun x hx hx' => by
    obtain ⟨a, ha, rfl⟩ := u₁ x hx
    obtain ⟨b, hb, e⟩ := u₂ _ hx'
    obtain ⟨z, hz, hza, hzb⟩ := (h.old_eq_old_flip a b).1 e.symm
    have z₁ : 1 / 4 < ‖(z : EuclideanSpace ℝ (Fin n))‖ :=
      lt_of_not_ge fun c => ha ⟨z, c, hza⟩
    have z₂ : 1 / 4 < ‖(ballFlip z : EuclideanSpace ℝ (Fin n))‖ :=
      lt_of_not_ge fun c => hb ⟨_, c, hzb⟩
    rw [norm_ballFlip hz] at z₂
    have f₁ : F₁ a.1 = h'.disc₁ z := by
      rw [← hza]
      exact e₁ z (by linarith)
    have f₂ : F₂ b.1 = h'.disc₂ (ballFlip z) := by
      rw [← hzb]
      exact e₂ _ (by rw [norm_ballFlip hz]; linarith)
    have g₁ : G₁ (h.old₁ a) = h'.old₁ ⟨h'.disc₁ z, h'.disc₁_ne hz⟩ := by
      change P₁ (F₁ (O₁.symm (h.old₁ a))) = _
      rw [hO₁, oldChart_symm_apply, f₁, hP₁, oldChart_apply (h'.disc₁_ne hz)]
    have g₂ : G₂ (h.old₁ a) =
        h'.old₂ ⟨h'.disc₂ (ballFlip z), h'.disc₂_ne (ballFlip_ne_zero hz)⟩ := by
      change P₂ (F₂ (O₂.symm (h.old₁ a))) = _
      rw [← e, hO₂, oldChart_symm_apply, f₂, hP₂,
        oldChart_apply (h'.disc₂_ne (ballFlip_ne_zero hz))]
    rw [g₁, g₂]
    exact (h'.old_eq_old_flip _ _).2 ⟨z, hz, rfl, rfl⟩
  classical
  set Φ : M.space → M'.space := fun x => if x ∈ W₁ then G₁ x else G₂ x with hΦ
  have Φ₁ : ∀ x ∈ W₁, Φ x = G₁ x := fun x hx => ite_eq_left hx
  have Φ₂ : ∀ x ∈ W₂, Φ x = G₂ x := fun x hx => by
    by_cases c : x ∈ W₁
    · exact (Φ₁ x c).trans (agree x c hx)
    · exact ite_eq_right c
  have s₁ : ContMDiffOn (closedModel n) (closedModel n) ∞ G₁ W₁ := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := u₁ x hx
    have c₁ : ContMDiffAt (closedModel n) (closedModel n) ∞ O₁.symm (h.old₁ a) :=
      (contMDiffOn_oldChart_symm h.old₁_isSmoothOpenEmbedding).contMDiffAt
        (O₁.open_target.mem_nhds hx.1)
    have e : O₁.symm (h.old₁ a) = a.1 := oldChart_symm_apply a
    have c₂ : ContMDiffAt (closedModel n) (closedModel n) ∞ P₁ (F₁ (O₁.symm (h.old₁ a))) := by
      refine (contMDiffOn_oldChart h'.old₁_isSmoothOpenEmbedding).contMDiffAt
        (P₁.open_source.mem_nhds ?_)
      rw [e, hP₁, oldChart_source]
      exact (half h.disc₁ h'.disc₁ F₁ e₁ a.1 ha).1
    have c₃ := (F₁.contMDiff (O₁.symm (h.old₁ a))).comp (h.old₁ a) c₁
    exact (c₂.comp (h.old₁ a) c₃).contMDiffWithinAt
  have s₂ : ContMDiffOn (closedModel n) (closedModel n) ∞ G₂ W₂ := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := u₂ x hx
    have c₁ : ContMDiffAt (closedModel n) (closedModel n) ∞ O₂.symm (h.old₂ b) :=
      (contMDiffOn_oldChart_symm h.old₂_isSmoothOpenEmbedding).contMDiffAt
        (O₂.open_target.mem_nhds hx.1)
    have e : O₂.symm (h.old₂ b) = b.1 := oldChart_symm_apply b
    have c₂ : ContMDiffAt (closedModel n) (closedModel n) ∞ P₂ (F₂ (O₂.symm (h.old₂ b))) := by
      refine (contMDiffOn_oldChart h'.old₂_isSmoothOpenEmbedding).contMDiffAt
        (P₂.open_source.mem_nhds ?_)
      rw [e, hP₂, oldChart_source]
      exact (half h.disc₂ h'.disc₂ F₂ e₂ b.1 hb).1
    have c₃ := (F₂.contMDiff (O₂.symm (h.old₂ b))).comp (h.old₂ b) c₁
    exact (c₂.comp (h.old₂ b) c₃).contMDiffWithinAt
  refine ⟨Φ, fun x => ?_, fun a ha => ?_, fun b hb => ?_, fun x => ?_⟩
  · have hx : x ∈ W₁ ∪ W₂ := hcover ▸ mem_univ x
    rcases hx with hx | hx
    · exact (s₁.contMDiffAt (hW₁o.mem_nhds hx)).congr_of_eventuallyEq
        (eventually_of_mem (hW₁o.mem_nhds hx) Φ₁)
    · exact (s₂.contMDiffAt (hW₂o.mem_nhds hx)).congr_of_eventuallyEq
        (eventually_of_mem (hW₂o.mem_nhds hx) Φ₂)
  · obtain ⟨q₁, q₂⟩ := half h.disc₁ h'.disc₁ F₁ e₁ a.1 ha
    refine ⟨q₁, q₂, ?_⟩
    rw [Φ₁ _ (m₁ a ha)]
    change P₁ (F₁ (O₁.symm (h.old₁ a))) = _
    rw [hO₁, oldChart_symm_apply, hP₁, oldChart_apply q₁]
  · obtain ⟨q₁, q₂⟩ := half h.disc₂ h'.disc₂ F₂ e₂ b.1 hb
    refine ⟨q₁, q₂, ?_⟩
    rw [Φ₂ _ (m₂ b hb)]
    change P₂ (F₂ (O₂.symm (h.old₂ b))) = _
    rw [hO₂, oldChart_symm_apply, hP₂, oldChart_apply q₁]
  · have hx : x ∈ W₁ ∪ W₂ := hcover ▸ mem_univ x
    rcases hx with hx | hx
    exacts [Or.inl (u₁ x hx), Or.inr (u₂ x hx)]

theorem nonempty_orientedDiffeomorph_of_discs [NeZero n] (hn : 1 ≤ n)
    {M₁ M₂ M M' : OrientedHomotopySphere.{u} n} (h : ConnectedSum M₁ M₂ M)
    (h' : ConnectedSum M₁ M₂ M') (p : IsPositiveDisc h.disc₁_isSmoothOpenEmbedding)
    (p' : IsPositiveDisc h'.disc₁_isSmoothOpenEmbedding) :
    Nonempty (OrientedDiffeomorph M M') := by
  have q := h.isPositiveDisc₂ p
  have q' := h'.isPositiveDisc₂ p'
  set K : Set (Fin n → ℝ) := (discCoords n).symm '' closedBall 0 (3 / 4) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image (discCoords n).symm.continuous
  have hKs : StarConvex ℝ 0 K := by
    have h₁ := ((convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4)).linear_image
      (discCoords n).symm.toLinearEquiv.toLinearMap).starConvex (x := 0)
    refine h₁ ⟨0, mem_closedBall_self (by norm_num), map_zero _⟩
  have h0 : (0 : Fin n → ℝ) ∈ K := ⟨0, mem_closedBall_self (by norm_num), map_zero _⟩
  have palais : ∀ {N : OrientedHomotopySphere.{u} n} (d d' : openUnitBall n → N.space)
      (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d)
      (hd' : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d'), IsPositiveDisc hd →
      IsPositiveDisc hd' → ∃ F : OrientedDiffeomorph N N, ∀ z : openUnitBall n,
        ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 3 / 4 → F.toDiffeomorph (d z) = d' z := by
    intro N d d' hd hd' pd pd'
    have sub : ∀ (e : openUnitBall n → N.space)
        (he : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) e), K ⊆ (discChart he).source := by
      rintro e he _ ⟨v, hv, rfl⟩
      rw [discChart_source, mem_preimage, (discCoords n).apply_symm_apply]
      exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).trans_lt (by norm_num))
    obtain ⟨F, hF, -⟩ := exists_orientedDiffeomorph_eqOn hn N (discChart hd) (discChart hd')
      (contMDiffOn_discChart hd) (contMDiffOn_discChart_symm hd) (contMDiffOn_discChart hd')
      (contMDiffOn_discChart_symm hd') pd pd' K hKc hKs h0 (sub d hd) (sub d' hd')
    refine ⟨F, fun z hz => ?_⟩
    have h := hF _ ⟨z.1, mem_closedBall_zero_iff.2 hz, rfl⟩
    rwa [discChart_coords, discChart_coords] at h
  obtain ⟨F₁, e₁⟩ := palais _ _ _ _ p p'
  obtain ⟨F₂, e₂'⟩ := palais _ _ _ _ q q'
  have e₂ : ∀ z : openUnitBall n, ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 3 / 4 →
      F₂.toDiffeomorph (h.disc₂ z) = h'.disc₂ z := fun z hz => by
    have h₁ := e₂' (ballReflect z) (by rwa [norm_ballReflect])
    change F₂.toDiffeomorph (h.disc₂ (ballReflect (ballReflect z))) =
      h'.disc₂ (ballReflect (ballReflect z)) at h₁
    rwa [ballReflect_ballReflect] at h₁
  have inv : ∀ {N : OrientedHomotopySphere.{u} n} (d d' : openUnitBall n → N.space)
      (F : OrientedDiffeomorph N N),
      (∀ z : openUnitBall n, ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 3 / 4 →
        F.toDiffeomorph (d z) = d' z) →
      ∀ z : openUnitBall n, ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 3 / 4 →
        F.toDiffeomorph.symm (d' z) = d z := fun d d' F hF z hz => by
    rw [← hF z hz, F.toDiffeomorph.symm_apply_apply]
  obtain ⟨Φ, sΦ, Φ₁, Φ₂, cov⟩ := exists_contMDiff_between h h' F₁.toDiffeomorph
    F₂.toDiffeomorph e₁ e₂
  obtain ⟨Ψ, sΨ, Ψ₁, Ψ₂, cov'⟩ := exists_contMDiff_between h' h F₁.toDiffeomorph.symm
    F₂.toDiffeomorph.symm (inv _ _ F₁ e₁) (inv _ _ F₂ e₂)
  have left : ∀ x, Ψ (Φ x) = x := fun x => by
    rcases cov x with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨m, nm, e⟩ := Φ₁ a ha
      rw [e]
      obtain ⟨m', -, e'⟩ := Ψ₁ ⟨_, m⟩ nm
      rw [e']
      exact congrArg h.old₁ (Subtype.ext (F₁.toDiffeomorph.symm_apply_apply a.1))
    · obtain ⟨m, nm, e⟩ := Φ₂ b hb
      rw [e]
      obtain ⟨m', -, e'⟩ := Ψ₂ ⟨_, m⟩ nm
      rw [e']
      exact congrArg h.old₂ (Subtype.ext (F₂.toDiffeomorph.symm_apply_apply b.1))
  have right : ∀ x, Φ (Ψ x) = x := fun x => by
    rcases cov' x with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨m, nm, e⟩ := Ψ₁ a ha
      rw [e]
      obtain ⟨m', -, e'⟩ := Φ₁ ⟨_, m⟩ nm
      rw [e']
      exact congrArg h'.old₁ (Subtype.ext (F₁.toDiffeomorph.apply_symm_apply a.1))
    · obtain ⟨m, nm, e⟩ := Ψ₂ b hb
      rw [e]
      obtain ⟨m', -, e'⟩ := Φ₂ ⟨_, m⟩ nm
      rw [e']
      exact congrArg h'.old₂ (Subtype.ext (F₂.toDiffeomorph.apply_symm_apply b.1))
  set D : M.space ≃ₘ⟮closedModel n, closedModel n⟯ M'.space :=
    { toFun := Φ
      invFun := Ψ
      left_inv := left
      right_inv := right
      contMDiff_toFun := sΦ
      contMDiff_invFun := sΨ } with hD
  refine ⟨⟨D, map_fundamentalClass_of_positive M M' D.toHomeomorph fun x => ?_⟩⟩
  have side : ∀ {N : OrientedHomotopySphere.{u} n} (d d' : openUnitBall n → N.space)
      (hd : IsOpenEmbedding d) (old : puncture N (d (ballCenter n)) → M.space)
      (old' : puncture N (d' (ballCenter n)) → M'.space)
      (s : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old)
      (s' : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old')
      (F : OrientedDiffeomorph N N),
      (∀ x, PreservesOrientationAt N M _ old s.isOpenEmbedding x) →
      (∀ x, PreservesOrientationAt N M' _ old' s'.isOpenEmbedding x) →
      (∀ a : puncture N (d (ballCenter n)),
        a.1 ∉ d '' {z | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4} →
        ∃ ha : F.toDiffeomorph a.1 ∈ puncture N (d' (ballCenter n)),
          Φ (old a) = old' ⟨F.toDiffeomorph a.1, ha⟩) →
      ∀ a : puncture N (d (ballCenter n)),
        a.1 ∉ d '' {z | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4} → old a = x →
        ∃ χ : OpenPartialHomeomorph M.space (Fin n → ℝ), x ∈ χ.source ∧ IsPositiveChart M χ ∧
          IsPositiveChart M' (D.toHomeomorph.toOpenPartialHomeomorph.symm.trans χ) := by
    intro N d d' hd old old' s s' F hor hor' hΦ' a ha hax
    have : Nonempty (puncture N (d (ballCenter n))) := ⟨a⟩
    have : Nonempty (puncture N (d' (ballCenter n))) := ⟨⟨_, (hΦ' a ha).choose⟩⟩
    set K' : Set (openUnitBall n) := {z | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4} with hK'
    have hK'c : IsClosed (d '' K') := by
      have hc : IsCompact K' := by
        refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
        have e : Subtype.val '' K' = closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := by
          refine Subset.antisymm ?_ fun v hv => ?_
          · rintro _ ⟨z, hz, rfl⟩
            exact mem_closedBall_zero_iff.2 hz
          · have hv' := mem_closedBall_zero_iff.1 hv
            exact ⟨⟨v, mem_ball_zero_iff.2 (hv'.trans_lt (by norm_num))⟩, hv', rfl⟩
        rw [e]
        exact isCompact_closedBall _ _
      exact (hc.image hd.continuous).isClosed
    obtain ⟨φ, hφ, haφ, hsub, pφ⟩ := exists_positiveChart N a.1
      ((isOpen_compl_singleton (x := d (ballCenter n))).inter hK'c.isOpen_compl) ⟨a.2, ha⟩
    set O := oldChart N (d (ballCenter n)) old s.isOpenEmbedding with hO
    set P := oldChart N (d' (ballCenter n)) old' s'.isOpenEmbedding with hP
    set φ' := F.toDiffeomorph.toHomeomorph.toOpenPartialHomeomorph.symm.trans φ with hφ'
    have pφ' : IsPositiveChart N φ' := isPositiveChart_of_orientedDiffeomorph F φ pφ
    have sub' : φ'.source ⊆ {d' (ballCenter n)}ᶜ := by
      intro w hw
      have hw' : F.toDiffeomorph.symm w ∈ φ.source := hw.2
      obtain ⟨m, -⟩ := hΦ' ⟨_, (hsub hw').1⟩ (hsub hw').2
      have e : F.toDiffeomorph (F.toDiffeomorph.symm w) = w := F.toDiffeomorph.apply_symm_apply w
      change F.toDiffeomorph (F.toDiffeomorph.symm w) ∈ puncture N (d' (ballCenter n)) at m
      rwa [e] at m
    have c₁ : IsPositiveChart M (O.symm.trans φ) :=
      positive_transport _ hor φ (fun w hw => (hsub hw).1) pφ
    have c₂ : IsPositiveChart M' (P.symm.trans φ') := positive_transport _ hor' φ' sub' pφ'
    have haO : a.1 ∈ O.source := mem_oldChart_source a
    have hOa : O a.1 = x := (oldChart_coe a).trans hax
    refine ⟨O.symm.trans φ, ⟨hOa ▸ O.map_source haO, ?_⟩, c₁,
      isPositiveChart_congr ?_ ?_ c₂⟩
    · change O.symm x ∈ φ.source
      rw [← hOa, O.left_inv haO]
      exact haφ
    all_goals
      have key : ∀ y, y ∈ (D.toHomeomorph.toOpenPartialHomeomorph.symm.trans
          (O.symm.trans φ)).source → y ∈ (P.symm.trans φ').source ∧
          (D.toHomeomorph.toOpenPartialHomeomorph.symm.trans (O.symm.trans φ)) y =
            (P.symm.trans φ') y := by
        intro y hy
        have h₁ : D.toHomeomorph.symm y ∈ O.target := hy.2.1
        have h₂ : O.symm (D.toHomeomorph.symm y) ∈ φ.source := hy.2.2
        set b := O.symm (D.toHomeomorph.symm y) with hb
        have hbp : b ∈ puncture N (d (ballCenter n)) := (hsub h₂).1
        obtain ⟨m, e⟩ := hΦ' ⟨b, hbp⟩ (hsub h₂).2
        have hy' : y = P (F.toDiffeomorph b) := by
          have e₁ : old ⟨b, hbp⟩ = D.toHomeomorph.symm y :=
            (oldChart_apply hbp).symm.trans (O.right_inv h₁)
          have e₂ : Φ (D.toHomeomorph.symm y) = y := D.toHomeomorph.apply_symm_apply y
          rw [e₁, e₂] at e
          rw [e, hP, oldChart_apply m]
        have mP : F.toDiffeomorph b ∈ P.source := by
          rw [hP, oldChart_source]
          exact m
        have hPy : P.symm y = F.toDiffeomorph b := by
          rw [hy', P.left_inv mP]
        have hF : F.toDiffeomorph.symm (F.toDiffeomorph b) = b :=
          F.toDiffeomorph.symm_apply_apply b
        refine ⟨⟨hy' ▸ P.map_source mP, ?_⟩, ?_⟩
        · change P.symm y ∈ φ'.source
          rw [hPy]
          refine ⟨trivial, ?_⟩
          change F.toDiffeomorph.symm (F.toDiffeomorph b) ∈ φ.source
          rwa [hF]
        · change φ b = φ (F.toDiffeomorph.symm (P.symm y))
          rw [hPy, hF]
    · exact fun y hy => (key y hy).1
    · exact fun y hy => (key y hy).2
  rcases cov x with ⟨a, ha, hax⟩ | ⟨b, hb, hbx⟩
  · exact side h.disc₁ h'.disc₁ h.disc₁_isSmoothOpenEmbedding.isOpenEmbedding h.old₁ h'.old₁
      h.old₁_isSmoothOpenEmbedding h'.old₁_isSmoothOpenEmbedding F₁
      h.old₁_preservesOrientation h'.old₁_preservesOrientation
      (fun a ha => let ⟨m, _, e⟩ := Φ₁ a ha; ⟨m, e⟩) a ha hax
  · exact side h.disc₂ h'.disc₂ h.disc₂_isSmoothOpenEmbedding.isOpenEmbedding h.old₂ h'.old₂
      h.old₂_isSmoothOpenEmbedding h'.old₂_isSmoothOpenEmbedding F₂
      h.old₂_preservesOrientation h'.old₂_preservesOrientation
      (fun b hb => let ⟨m, _, e⟩ := Φ₂ b hb; ⟨m, e⟩) b hb hbx

theorem ConnectedSum.exists_transportLeft [NeZero n]
    {M₁ N₁ M₂ M : OrientedHomotopySphere.{u} n} (h : ConnectedSum M₁ M₂ M)
    (F : OrientedDiffeomorph M₁ N₁) : Nonempty (ConnectedSum N₁ M₂ M) := by
  have h₁ := h.disc₁_isSmoothOpenEmbedding
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  set e := F.toDiffeomorph.toHomeomorph with he
  obtain ⟨g, hg, hgs⟩ := exists_smooth_inverse h₁
  set d : openUnitBall n → N₁.space := F.toDiffeomorph ∘ h.disc₁ with hd
  have sd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d := by
    refine isSmoothOpenEmbedding_of_inverse (e.isOpenEmbedding.comp h₁.isOpenEmbedding)
      (F.toDiffeomorph.contMDiff.comp h₁.isLocalDiffeomorph.contMDiff)
      (g ∘ F.toDiffeomorph.symm) (fun a => ?_) fun a => ?_
    · change g (F.toDiffeomorph.symm (F.toDiffeomorph (h.disc₁ a))) = a
      rw [F.toDiffeomorph.symm_apply_apply, hg]
    · refine ContMDiffAt.comp _ ?_ F.toDiffeomorph.symm.contMDiff.contMDiffAt
      change ContMDiffAt _ _ _ g (F.toDiffeomorph.symm (F.toDiffeomorph (h.disc₁ a)))
      rw [F.toDiffeomorph.symm_apply_apply]
      exact hgs a
  have back : ∀ a : puncture N₁ (d (ballCenter n)),
      F.toDiffeomorph.symm a.1 ∈ puncture M₁ (h.disc₁ (ballCenter n)) := fun a c => a.2 (by
    change a.1 = F.toDiffeomorph (h.disc₁ (ballCenter n))
    rw [← mem_singleton_iff.1 c, F.toDiffeomorph.apply_symm_apply])
  set old : puncture N₁ (d (ballCenter n)) → M.space :=
    fun a => h.old₁ ⟨F.toDiffeomorph.symm a.1, back a⟩ with hold
  have : Nonempty (puncture M₁ (h.disc₁ (ballCenter n))) := nonempty_puncture h₁.isOpenEmbedding
  have : Nonempty (puncture N₁ (d (ballCenter n))) := nonempty_puncture sd.isOpenEmbedding
  set O := oldChart M₁ (h.disc₁ (ballCenter n)) h.old₁
    h.old₁_isSmoothOpenEmbedding.isOpenEmbedding with hO
  have oinj : Injective old := fun a b c => by
    have c' := congrArg Subtype.val (h.old₁_isSmoothOpenEmbedding.isOpenEmbedding.injective c)
    exact Subtype.ext (F.toDiffeomorph.symm.injective c')
  have pair : SmoothPair (closedModel n) (closedModel n)
      (e.symm.toOpenPartialHomeomorph.trans O) :=
    Framed.SumLemma.SmoothPair.trans (IY := closedModel n)
      ⟨F.toDiffeomorph.symm.contMDiff.contMDiffOn, F.toDiffeomorph.contMDiff.contMDiffOn⟩
      (smoothPair_oldChart h.old₁_isSmoothOpenEmbedding)
  classical
  have ld : IsLocalDiffeomorph (closedModel n) (closedModel n) ∞ old := by
    intro a
    have l₁ : IsLocalDiffeomorphAt (closedModel n) (closedModel n) ∞
        (fun b : puncture N₁ (d (ballCenter n)) =>
          (⟨F.toDiffeomorph.symm b.1, back b⟩ : puncture M₁ (h.disc₁ (ballCenter n)))) a := by
      have : Nonempty (puncture N₁ (d (ballCenter n))) := ⟨a⟩
      have s : IsSmoothOpenEmbedding (closedModel n) (closedModel n)
          (fun b : puncture N₁ (d (ballCenter n)) =>
            (⟨F.toDiffeomorph.symm b.1, back b⟩ : puncture M₁ (h.disc₁ (ballCenter n)))) := by
        have o : IsOpenEmbedding (fun b : puncture N₁ (d (ballCenter n)) =>
            (⟨F.toDiffeomorph.symm b.1, back b⟩ : puncture M₁ (h.disc₁ (ballCenter n)))) := by
          refine IsOpenEmbedding.of_comp _
            (puncture M₁ (h.disc₁ (ballCenter n))).isOpen.isOpenEmbedding_subtypeVal ?_
          exact e.symm.isOpenEmbedding.comp
            (puncture N₁ (d (ballCenter n))).isOpen.isOpenEmbedding_subtypeVal
        refine isSmoothOpenEmbedding_of_inverse o
          (fun b => contMDiffAt_opens
            (F.toDiffeomorph.symm.contMDiff.contMDiffAt.comp b
              contMDiff_subtype_val.contMDiffAt))
          (fun c => if hc : F.toDiffeomorph c.1 ∈ puncture N₁ (d (ballCenter n)) then
            ⟨_, hc⟩ else a) (fun b => ?_) fun b => ?_
        · have c : F.toDiffeomorph (F.toDiffeomorph.symm b.1) = b.1 :=
            F.toDiffeomorph.apply_symm_apply _
          have m : F.toDiffeomorph (F.toDiffeomorph.symm b.1) ∈ puncture N₁ (d (ballCenter n)) := by
            rw [c]
            exact b.2
          exact (dite_eq_left m).trans (Subtype.ext c)
        · refine contMDiffAt_opens ?_
          have c : F.toDiffeomorph (F.toDiffeomorph.symm b.1) = b.1 :=
            F.toDiffeomorph.apply_symm_apply _
          have m : F.toDiffeomorph (F.toDiffeomorph.symm b.1) ∈ puncture N₁ (d (ballCenter n)) := by
            rw [c]
            exact b.2
          refine (F.toDiffeomorph.contMDiff.contMDiffAt.comp _
            contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
          have ev : ∀ᶠ c' : puncture M₁ (h.disc₁ (ballCenter n)) in
              𝓝 ⟨F.toDiffeomorph.symm b.1, back b⟩,
              F.toDiffeomorph c'.1 ∈ puncture N₁ (d (ballCenter n)) :=
            (F.toDiffeomorph.continuous.comp continuous_subtype_val).continuousAt.eventually_mem
              ((puncture N₁ (d (ballCenter n))).isOpen.mem_nhds m)
          filter_upwards [ev] with c' hc'
          exact congrArg Subtype.val (dite_eq_left hc')
      exact s.isLocalDiffeomorph a
    have l₂ := h.old₁_isSmoothOpenEmbedding.isLocalDiffeomorph
      ⟨F.toDiffeomorph.symm a.1, back a⟩
    exact IsLocalDiffeomorphAt.comp (hf := l₁) (hg := l₂)
  have so : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old :=
    ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap ld.contMDiff.continuous oinj ld.isOpenMap,
      ld⟩
  have range_old : range old = range h.old₁ := by
    refine Subset.antisymm (range_comp_subset_range
      (fun a : puncture N₁ (d (ballCenter n)) =>
        (⟨F.toDiffeomorph.symm a.1, back a⟩ : puncture M₁ (h.disc₁ (ballCenter n)))) h.old₁) ?_
    rintro _ ⟨b, rfl⟩
    have m : F.toDiffeomorph b.1 ∈ puncture N₁ (d (ballCenter n)) := fun c =>
      b.2 (F.toDiffeomorph.injective (mem_singleton_iff.1 c))
    exact ⟨⟨_, m⟩, congrArg h.old₁ (Subtype.ext (F.toDiffeomorph.symm_apply_apply b.1))⟩
  have pres : ∀ x, PreservesOrientationAt N₁ M (puncture N₁ (d (ballCenter n))) old
      so.isOpenEmbedding x := by
    refine preserves_of_charts so.isOpenEmbedding fun a => ?_
    set a' : puncture M₁ (h.disc₁ (ballCenter n)) := ⟨F.toDiffeomorph.symm a.1, back a⟩ with ha'
    obtain ⟨φ, hφ, haφ, hsub, pφ⟩ := exists_positiveChart M₁ a'.1
      (puncture M₁ (h.disc₁ (ballCenter n))).isOpen a'.2
    set χ := e.toOpenPartialHomeomorph.symm.trans φ with hχ
    have pχ : IsPositiveChart N₁ χ := isPositiveChart_of_orientedDiffeomorph F φ pφ
    have subχ : χ.source ⊆ {d (ballCenter n)}ᶜ := by
      intro w hw c
      have hw' : F.toDiffeomorph.symm w ∈ φ.source := hw.2
      refine hsub hw' ?_
      rw [mem_singleton_iff.1 c]
      exact F.toDiffeomorph.symm_apply_apply _
    have haχ : a.1 ∈ χ.source := ⟨trivial, haφ⟩
    refine ⟨χ, haχ, subχ, pχ, ?_⟩
    have c₁ : IsPositiveChart M (O.symm.trans φ) :=
      positive_transport _ h.old₁_preservesOrientation φ hsub pφ
    set Q := oldChart N₁ (d (ballCenter n)) old so.isOpenEmbedding with hQ
    have key : ∀ y, y ∈ (Q.symm.trans χ).source → y ∈ (O.symm.trans φ).source ∧
        (Q.symm.trans χ) y = (O.symm.trans φ) y := by
      intro y hy
      have h₁ : y ∈ Q.target := hy.1
      have h₂ : Q.symm y ∈ χ.source := hy.2
      set w := Q.symm y with hw
      have hwp : w ∈ puncture N₁ (d (ballCenter n)) := subχ h₂
      have hyw : y = h.old₁ ⟨F.toDiffeomorph.symm w, back ⟨w, hwp⟩⟩ := by
        have c : Q w = y := Q.right_inv h₁
        rw [hQ, oldChart_apply hwp] at c
        exact c.symm
      have mO : F.toDiffeomorph.symm w ∈ O.source := by
        rw [hO, oldChart_source]
        exact back ⟨w, hwp⟩
      have hOy : O.symm y = F.toDiffeomorph.symm w := by
        rw [hyw, hO, oldChart_symm_apply]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change y ∈ O.target
        rw [hO, oldChart_target, hyw]
        exact mem_range_self _
      · change O.symm y ∈ φ.source
        rw [hOy]
        exact h₂.2
      · change φ (F.toDiffeomorph.symm w) = φ (O.symm y)
        rw [hOy]
    exact isPositiveChart_congr (fun y hy => (key y hy).1) (fun y hy => (key y hy).2) c₁
  refine ⟨{
    disc₁ := d
    disc₂ := h.disc₂
    disc₁_isSmoothOpenEmbedding := sd
    disc₂_isSmoothOpenEmbedding := h.disc₂_isSmoothOpenEmbedding
    old₁ := old
    old₂ := h.old₂
    old₁_isSmoothOpenEmbedding := so
    old₂_isSmoothOpenEmbedding := h.old₂_isSmoothOpenEmbedding
    covers := by rw [range_old]; exact h.covers
    old_eq_old := fun a b => ?_
    old₁_preservesOrientation := pres
    old₂_preservesOrientation := h.old₂_preservesOrientation }⟩
  change h.old₁ ⟨F.toDiffeomorph.symm a.1, back a⟩ = h.old₂ b ↔ _
  rw [h.old_eq_old_flip, ← exists_flip_iff_exists_sphere]
  refine exists_congr fun z => and_congr_right fun _ => and_congr_left fun _ => ?_
  change h.disc₁ z = F.toDiffeomorph.symm a.1 ↔ F.toDiffeomorph (h.disc₁ z) = a.1
  constructor
  · intro c
    rw [c, F.toDiffeomorph.apply_symm_apply]
  · intro c
    rw [← c, F.toDiffeomorph.symm_apply_apply]

end Novikov.HomotopySphere
