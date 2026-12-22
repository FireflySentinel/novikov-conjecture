module

public import Novikov.HomotopySphere.ArcSumGlue
public import Novikov.HomotopySphere.ArcSumThin
public import Novikov.HomotopySphere.ArcHomology
public import Novikov.HomotopySphere.Disc.Unique
public import Novikov.HomotopySphere.BoundarySum.Cover

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace CategoryTheory
open scoped Manifold ContDiff unitInterval
open OAI.Topology.SingularHomology

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)

variable {n : ℕ}

theorem exists_puncturedProductEquiv (M₂ : OrientedHomotopySphere.{u} n)
    (d₂ : openUnitBall n → M₂.space)
    (δ : openUnitBall n × I → (productCompactManifold (n := n) M₂.space).carrier)
    (hδ : ∀ z, δ z = productPoint (n := n) M₂.space (d₂ z.1, z.2))
    (A₂ : Opens (productCompactManifold (n := n) M₂.space).carrier)
    (hA₂ : (A₂ : Set _) = (δ '' arcCore n)ᶜ) (s : I) :
    ∃ (i : C(({d₂ (ballCenter n)}ᶜ : Set M₂.space), A₂))
      (p : C(A₂, ({d₂ (ballCenter n)}ᶜ : Set M₂.space))),
      p.comp i = ContinuousMap.id _ ∧ (i.comp p).Homotopic (ContinuousMap.id _) ∧
      ∀ b, (i b).1 = productPoint (n := n) M₂.space (b.1, s) := by
  have hm : ∀ (b : M₂.space) (t : I), b ≠ d₂ (ballCenter n) →
      productPoint (n := n) M₂.space (b, t) ∈ A₂ := by
    intro b t hb
    change productPoint (n := n) M₂.space (b, t) ∈ (A₂ : Set _)
    rw [hA₂]
    rintro ⟨⟨v, r⟩, ⟨hv, -⟩, e⟩
    obtain rfl : v = ballCenter n := hv
    rw [hδ] at e
    exact hb (congrArg Prod.fst e).symm
  have hp : ∀ y : A₂, (y.1 : M₂.space × I).1 ≠ d₂ (ballCenter n) := by
    intro y e
    have k : y.1 ∈ (A₂ : Set _) := y.2
    rw [hA₂] at k
    refine k ⟨(ballCenter n, (y.1 : M₂.space × I).2), ⟨rfl, mem_univ _⟩, ?_⟩
    rw [hδ, ← e]
    rfl
  have hc : Continuous fun y : A₂ => (y.1 : M₂.space × I) := continuous_subtype_val
  set i : C(({d₂ (ballCenter n)}ᶜ : Set M₂.space), A₂) :=
    ⟨fun b => ⟨productPoint (n := n) M₂.space (b.1, s), hm b.1 s b.2⟩,
      (show Continuous fun b : ({d₂ (ballCenter n)}ᶜ : Set M₂.space) => (b.1, s) from
        continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩ with hi
  set p : C(A₂, ({d₂ (ballCenter n)}ᶜ : Set M₂.space)) :=
    ⟨fun y => ⟨(y.1 : M₂.space × I).1, hp y⟩, (continuous_fst.comp hc).subtype_mk _⟩ with hpd
  have hcv : ∀ (u t : I), (1 - (u : ℝ)) * s + u * t ∈ Icc (0 : ℝ) 1 := fun u t =>
    convex_Icc (0 : ℝ) 1 s.2 t.2 (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel 1 _)
  refine ⟨i, p, ContinuousMap.ext fun b => Subtype.ext rfl, ⟨?_⟩, fun _ => rfl⟩
  refine
    { toFun := fun z => ⟨productPoint (n := n) M₂.space
        ((z.2.1 : M₂.space × I).1, ⟨_, hcv z.1 (z.2.1 : M₂.space × I).2⟩), hm _ _ (hp z.2)⟩
      continuous_toFun := ?_
      map_zero_left := fun y => Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
      map_one_left := fun y => Subtype.ext (Prod.ext rfl (Subtype.ext ?_)) }
  · have c : Continuous fun z : I × A₂ => (z.2.1 : M₂.space × I) := hc.comp continuous_snd
    have c' : Continuous fun z : I × A₂ =>
        ((z.2.1 : M₂.space × I).1,
          (⟨_, hcv z.1 (z.2.1 : M₂.space × I).2⟩ : I)) :=
      (continuous_fst.comp c).prodMk (Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (continuous_snd.comp c)))) _)
    exact c'.subtype_mk _
  · change (1 - ((0 : I) : ℝ)) * s + ((0 : I) : ℝ) * _ = s
    rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
  · change (1 - ((1 : I) : ℝ)) * s + ((1 : I) : ℝ) * ((y.1 : M₂.space × I).2 : ℝ) = _
    rw [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rfl

theorem quasiIso_sumBoundary {N M₂ P : OrientedHomotopySphere.{u} n} (h : ConnectedSum N M₂ P)
    (W G : CompactManifold.{u} (manifoldModel (n + 1))) (τ : openUnitBall n × I → W)
    (hτ : IsOpenEmbedding τ) (d₂ : openUnitBall n → M₂.space) (hd₂ : h.disc₂ = d₂)
    (δ : openUnitBall n × I → (productCompactManifold (n := n) M₂.space).carrier)
    (hδ : ∀ z, δ z = productPoint (n := n) M₂.space (d₂ z.1, z.2)) (A₁ : Opens W)
    (A₂ : Opens (productCompactManifold (n := n) M₂.space).carrier)
    (hA₁ : (A₁ : Set W) = (τ '' arcCore n)ᶜ) (hA₂ : (A₂ : Set _) = (δ '' arcCore n)ᶜ)
    (o₁ : A₁ → G) (o₂ : A₂ → G) (ho₁ : IsOpenEmbedding o₁) (ho₂ : IsOpenEmbedding o₂)
    (hcov : range o₁ ∪ range o₂ = univ)
    (hrel : ∀ a b, o₁ a = o₂ b ↔ ∃ (v : openUnitBall n) (t : I),
      (v : EuclideanSpace ℝ (Fin n)) ≠ 0 ∧ τ (v, t) = a ∧ δ (ballFlip v, t) = b) (s : I)
    (j : C(N.space, W)) (hjq : (inducedMap ℤ j).QuasiIso)
    (hjτ : ∀ a v t, j a = τ (v, t) ↔ t = s ∧ a = h.disc₁ v) (β : C(P.space, G))
    (m₁ : ∀ a ∈ puncture N (h.disc₁ (ballCenter n)), j a ∈ A₁)
    (m₂ : ∀ b ∈ puncture M₂ (h.disc₂ (ballCenter n)),
      productPoint (n := n) M₂.space (b, s) ∈ A₂)
    (hβ₁ : ∀ a : puncture N (h.disc₁ (ballCenter n)),
      β (h.old₁ a) = o₁ ⟨j a.1, m₁ a.1 a.2⟩)
    (hβ₂ : ∀ b : puncture M₂ (h.disc₂ (ballCenter n)),
      β (h.old₂ b) = o₂ ⟨productPoint (n := n) M₂.space (b.1, s), m₂ b.1 b.2⟩) :
    (inducedMap ℤ β).QuasiIso := by
  subst hd₂
  set V : Set P.space := range h.old₂ with hV
  set V' : Set G := range o₂ with hV'
  have hVo : IsOpen V := h.old₂_isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  have hm : MapsTo β V V' := by
    rintro _ ⟨b, rfl⟩
    rw [hβ₂]
    exact mem_range_self _
  obtain ⟨i, p, hpi, hip, hiv⟩ := exists_puncturedProductEquiv M₂ h.disc₂ δ hδ A₂ hA₂ s
  have hiq : (inducedMap ℤ i).QuasiIso :=
    Homology.quasiIso_of_homotopy_inverse ℤ i p (hpi ▸ ContinuousMap.Homotopic.refl _) hip
  set e₂h : puncture M₂ (h.disc₂ (ballCenter n)) ≃ₜ V :=
    h.old₂_isSmoothOpenEmbedding.isOpenEmbedding.isEmbedding.toHomeomorph with he₂h
  set o₂h : A₂ ≃ₜ V' := ho₂.isEmbedding.toHomeomorph with ho₂h
  have hr : (inducedMap ℤ (Relative.restrictMap V V' β hm)).QuasiIso := by
    set i' : C(puncture M₂ (h.disc₂ (ballCenter n)), A₂) := i with hi'
    have e : Relative.restrictMap V V' β hm =
        (⟨o₂h, o₂h.continuous⟩ : C(A₂, V')).comp
          (i'.comp ⟨e₂h.symm, e₂h.symm.continuous⟩) := by
      refine ContinuousMap.ext fun x => ?_
      obtain ⟨b, rfl⟩ := e₂h.surjective x
      refine Subtype.ext ?_
      change β (h.old₂ b) = o₂ (i (e₂h.symm (e₂h b)))
      rw [e₂h.symm_apply_apply, hβ₂]
      exact congrArg o₂ (Subtype.ext (hiv b).symm)
    have q₁ : (inducedMap ℤ (⟨o₂h, o₂h.continuous⟩ : C(A₂, V'))).QuasiIso :=
      Homology.quasiIso_of_homotopy_inverse ℤ _ _ o₂h.toHomotopyEquiv.left_inv
        o₂h.toHomotopyEquiv.right_inv
    have q₂ : (inducedMap ℤ (⟨e₂h.symm, e₂h.symm.continuous⟩ :
        C(V, puncture M₂ (h.disc₂ (ballCenter n))))).QuasiIso :=
      Homology.quasiIso_of_homotopy_inverse ℤ _ _ e₂h.symm.toHomotopyEquiv.left_inv
        e₂h.symm.toHomotopyEquiv.right_inv
    intro k
    have q₃ : (inducedMap ℤ i').QuasiIso := hiq
    rw [e, inducedMap_comp, inducedMap_comp, ChainMap.homologyMap_comp,
      ChainMap.homologyMap_comp]
    exact (q₁ k).comp ((q₃ k).comp (q₂ k))
  set old₁C : C(puncture N (h.disc₁ (ballCenter n)), P.space) :=
    ⟨h.old₁, h.old₁_isSmoothOpenEmbedding.isOpenEmbedding.continuous⟩ with hold₁C
  set o₁C : C(A₁, G) := ⟨o₁, ho₁.continuous⟩ with ho₁C
  set vN : C(puncture N (h.disc₁ (ballCenter n)), N.space) :=
    ⟨Subtype.val, continuous_subtype_val⟩ with hvN
  set vW : C(A₁, W) := ⟨Subtype.val, continuous_subtype_val⟩ with hvW
  set e₁ : C(puncture N (h.disc₁ (ballCenter n)), A₁) :=
    ⟨fun a => ⟨j a.1, m₁ a.1 a.2⟩,
      (j.continuous.comp continuous_subtype_val).subtype_mk _⟩ with he₁
  set U₁ : Set (puncture N (h.disc₁ (ballCenter n))) := vN ⁻¹' range h.disc₁ with hU₁
  set U₂ : Set A₁ := vW ⁻¹' range τ with hU₂
  have h₁ : U₁ = old₁C ⁻¹' V := by
    ext a
    constructor
    · rintro ⟨z, hz⟩
      change h.disc₁ z = a.1 at hz
      have hz0 : (z : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun c => a.2
        (mem_singleton_iff.2 (hz.symm.trans (congrArg h.disc₁ (Subtype.ext c))))
      have hb : h.disc₂ (ballFlip z) ∈ puncture M₂ (h.disc₂ (ballCenter n)) := fun c =>
        ballFlip_ne_zero hz0
          (congrArg Subtype.val (h.disc₂_isSmoothOpenEmbedding.isOpenEmbedding.injective c))
      exact ⟨⟨_, hb⟩, ((h.old_eq_old_flip a ⟨_, hb⟩).2 ⟨z, hz0, hz, rfl⟩).symm⟩
    · rintro ⟨b, hb⟩
      obtain ⟨z, -, hz, -⟩ := (h.old_eq_old_flip a b).1 hb.symm
      exact ⟨z, hz⟩
  have h₂ : U₂ = o₁C ⁻¹' V' := by
    ext x
    constructor
    · rintro ⟨⟨v, t⟩, hx⟩
      change τ (v, t) = x.1 at hx
      have hv : (v : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun c => by
        have k : x.1 ∈ (A₁ : Set W) := x.2
        rw [hA₁] at k
        exact k ⟨(v, t), ⟨Subtype.ext c, mem_univ _⟩, hx⟩
      have hy : δ (ballFlip v, t) ∈ A₂ := by
        change δ (ballFlip v, t) ∈ (A₂ : Set _)
        rw [hA₂]
        rintro ⟨⟨w, r⟩, ⟨hw, -⟩, e⟩
        obtain rfl : w = ballCenter n := hw
        rw [hδ, hδ] at e
        have e' := h.disc₂_isSmoothOpenEmbedding.isOpenEmbedding.injective
          (congrArg Prod.fst e)
        exact ballFlip_ne_zero hv (congrArg Subtype.val e').symm
      exact ⟨⟨_, hy⟩, ((hrel x ⟨_, hy⟩).2 ⟨v, t, hv, hx, rfl⟩).symm⟩
    · rintro ⟨y, hy⟩
      obtain ⟨v, t, -, hx, -⟩ := (hrel x y).1 hy.symm
      exact ⟨(v, t), hx⟩
  have hm₁ : MapsTo old₁C U₁ V := fun a ha => by
    rw [h₁] at ha
    exact ha
  have hm₂ : MapsTo o₁C U₂ V' := fun a ha => by
    rw [h₂] at ha
    exact ha
  have hc₁ : range old₁C ∪ V = univ := h.covers
  have exc₁ : (Relative.inducedMap ℤ U₁ V old₁C hm₁).QuasiIso := by
    have k := Relative.excision ℤ old₁C (V := V) hVo
      h.old₁_isSmoothOpenEmbedding.isOpenEmbedding hc₁
    have key : ∀ (D : Set _), D = old₁C ⁻¹' V → ∀ hD : MapsTo old₁C D V,
        (Relative.inducedMap ℤ D V old₁C hD).QuasiIso := by
      rintro D rfl hD
      exact k
    exact key U₁ h₁ hm₁
  have exc₂ : (Relative.inducedMap ℤ U₂ V' o₁C hm₂).QuasiIso := by
    have k := Relative.excision ℤ o₁C (V := V') ho₂.isOpen_range ho₁ hcov
    have key : ∀ (D : Set _), D = o₁C ⁻¹' V' → ∀ hD : MapsTo o₁C D V',
        (Relative.inducedMap ℤ D V' o₁C hD).QuasiIso := by
      rintro D rfl hD
      exact k
    exact key U₂ h₂ hm₂
  have hm₃ : MapsTo vN U₁ (range h.disc₁) := fun a ha => ha
  have hm₄ : MapsTo vW U₂ (range τ) := fun a ha => ha
  have hme : MapsTo e₁ U₁ U₂ := by
    rintro a ⟨z, hz⟩
    exact ⟨(z, s), ((hjτ a.1 z s).2 ⟨rfl, hz.symm⟩).symm⟩
  have hmj : MapsTo j (range h.disc₁) (range τ) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨(z, s), ((hjτ _ z s).2 ⟨rfl, rfl⟩).symm⟩
  have exc₃ : (Relative.inducedMap ℤ U₁ (range h.disc₁) vN hm₃).QuasiIso := by
    refine Relative.excision ℤ vN h.disc₁_isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
      (puncture N (h.disc₁ (ballCenter n))).isOpen.isOpenEmbedding_subtypeVal ?_
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y = h.disc₁ (ballCenter n)
    · exact Or.inr ⟨_, hy.symm⟩
    · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
  have exc₄ : (Relative.inducedMap ℤ U₂ (range τ) vW hm₄).QuasiIso := by
    refine Relative.excision ℤ vW hτ.isOpen_range A₁.isOpen.isOpenEmbedding_subtypeVal ?_
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ τ '' arcCore n
    · exact Or.inr (image_subset_range _ _ hy)
    · refine Or.inl ⟨⟨y, ?_⟩, rfl⟩
      change y ∈ (A₁ : Set W)
      rw [hA₁]
      exact hy
  have : ContractibleSpace (openUnitBall n) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  have : ContractibleSpace (range h.disc₁) :=
    h.disc₁_isSmoothOpenEmbedding.isOpenEmbedding.isEmbedding.toHomeomorph.symm.contractibleSpace
  have : ContractibleSpace (range τ) := hτ.isEmbedding.toHomeomorph.symm.contractibleSpace
  have pj : (Relative.inducedMap ℤ (range h.disc₁) (range τ) j hmj).QuasiIso :=
    Relative.quasiIso_of_pair ℤ _ _ _ _ hjq (Homology.quasiIso_of_acyclic ℤ _)
  have pe : (Relative.inducedMap ℤ U₁ U₂ e₁ hme).QuasiIso := by
    intro k
    have q : ∀ a, (Relative.inducedMap ℤ U₂ (range τ) vW hm₄).homologyMap k
          ((Relative.inducedMap ℤ U₁ U₂ e₁ hme).homologyMap k a) =
        (Relative.inducedMap ℤ (range h.disc₁) (range τ) j hmj).homologyMap k
          ((Relative.inducedMap ℤ U₁ (range h.disc₁) vN hm₃).homologyMap k a) := fun a => by
      rw [relativeMap_comp, relativeMap_comp]
      rfl
    have b : Bijective ((Relative.inducedMap ℤ U₂ (range τ) vW hm₄).homologyMap k ∘
        (Relative.inducedMap ℤ U₁ U₂ e₁ hme).homologyMap k) := by
      rw [show (Relative.inducedMap ℤ U₂ (range τ) vW hm₄).homologyMap k ∘
          (Relative.inducedMap ℤ U₁ U₂ e₁ hme).homologyMap k =
          (Relative.inducedMap ℤ (range h.disc₁) (range τ) j hmj).homologyMap k ∘
            (Relative.inducedMap ℤ U₁ (range h.disc₁) vN hm₃).homologyMap k from funext q]
      exact (pj k).comp (exc₃ k)
    exact (Bijective.of_comp_iff' (exc₄ k) _).1 b
  have pβ : (Relative.inducedMap ℤ V V' β hm).QuasiIso := by
    intro k
    have q : ∀ a, (Relative.inducedMap ℤ V V' β hm).homologyMap k
          ((Relative.inducedMap ℤ U₁ V old₁C hm₁).homologyMap k a) =
        (Relative.inducedMap ℤ U₂ V' o₁C hm₂).homologyMap k
          ((Relative.inducedMap ℤ U₁ U₂ e₁ hme).homologyMap k a) := fun a => by
      rw [relativeMap_comp, relativeMap_comp]
      have c : β.comp old₁C = o₁C.comp e₁ := ContinuousMap.ext fun a => hβ₁ a
      have key : ∀ (f g : C(puncture N (h.disc₁ (ballCenter n)), G)) (hf : MapsTo f U₁ V')
          (hg : MapsTo g U₁ V'), f = g →
          (Relative.inducedMap ℤ U₁ V' f hf).homologyMap k a =
            (Relative.inducedMap ℤ U₁ V' g hg).homologyMap k a := by
        rintro f g hf hg rfl
        rfl
      exact key _ _ _ _ c
    have b : Bijective ((Relative.inducedMap ℤ V V' β hm).homologyMap k ∘
        (Relative.inducedMap ℤ U₁ V old₁C hm₁).homologyMap k) := by
      rw [show (Relative.inducedMap ℤ V V' β hm).homologyMap k ∘
          (Relative.inducedMap ℤ U₁ V old₁C hm₁).homologyMap k =
          (Relative.inducedMap ℤ U₂ V' o₁C hm₂).homologyMap k ∘
            (Relative.inducedMap ℤ U₁ U₂ e₁ hme).homologyMap k from funext q]
      exact (exc₂ k).comp (pe k)
    exact (Bijective.of_comp_iff _ (exc₁ k)).1 b
  exact quasiIso_of_relative β V V' hm hr pβ

theorem simplyConnectedSpace_arcSum (hn : 3 ≤ n) (M₂ : OrientedHomotopySphere.{u} n)
    (W G : CompactManifold.{u} (manifoldModel (n + 1))) [SimplyConnectedSpace W]
    (τ : openUnitBall n × I → W) (hτ : IsOpenEmbedding τ) (d₂ : openUnitBall n → M₂.space)
    (hd₂ : IsOpenEmbedding d₂)
    (δ : openUnitBall n × I → (productCompactManifold (n := n) M₂.space).carrier)
    (hδ : ∀ z, δ z = productPoint (n := n) M₂.space (d₂ z.1, z.2)) (A₁ : Opens W)
    (A₂ : Opens (productCompactManifold (n := n) M₂.space).carrier)
    (hA₁ : (A₁ : Set W) = (τ '' arcCore n)ᶜ) (hA₂ : (A₂ : Set _) = (δ '' arcCore n)ᶜ)
    (o₁ : A₁ → G) (o₂ : A₂ → G) (ho₁ : IsOpenEmbedding o₁) (ho₂ : IsOpenEmbedding o₂)
    (hcov : range o₁ ∪ range o₂ = univ)
    (hrel : ∀ a b, o₁ a = o₂ b ↔ ∃ (v : openUnitBall n) (t : I),
      (v : EuclideanSpace ℝ (Fin n)) ≠ 0 ∧ τ (v, t) = a ∧ δ (ballFlip v, t) = b) :
    SimplyConnectedSpace G := by
  have hz : ∃ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    have h : ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 / 2 : ℝ)‖ = 1 / 2 := by
      rw [PiLp.norm_single]
      norm_num
    refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ (1 / 2),
      mem_ball_zero_iff.2 (by rw [h]; norm_num)⟩, fun c => ?_⟩
    change EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 / 2 : ℝ) = 0 at c
    rw [c, norm_zero] at h
    norm_num at h
  obtain ⟨z₀, hz₀⟩ := hz
  have hmem : ∀ (v : openUnitBall n) (t : I), (v : EuclideanSpace ℝ (Fin n)) ≠ 0 →
      τ (v, t) ∈ A₁ := by
    intro v t hv
    change τ (v, t) ∈ (A₁ : Set W)
    rw [hA₁]
    intro k
    exact hv (congrArg Subtype.val (hτ.injective.mem_set_image.1 k).1)
  have h₁ : SimplyConnectedSpace A₁ := by
    have hcl : IsClosed (τ '' arcCore n) :=
      ((isCompact_singleton.prod isCompact_univ).image hτ.continuous).isClosed
    have hthin : ∀ x ∈ τ '' arcCore n,
        SmoothCobordism.LevelGroup.IsThinAt (τ '' arcCore n) x := by
      rintro _ ⟨⟨v, t⟩, ⟨hv, -⟩, rfl⟩
      obtain rfl : v = ballCenter n := hv
      refine SmoothCobordism.LevelGroup.IsThinAt.image hτ ?_
      rw [preimage_image_eq _ hτ.injective]
      exact isThinAt_prod_interval (isThinAt_ballCenter hn) t
    have k := simplyConnectedSpace_compl_of_isThinAt hcl hthin ⟨τ (z₀, 0), by
      rw [← hA₁]
      exact hmem z₀ 0 hz₀⟩
    exact (Homeomorph.setCongr hA₁).toHomotopyEquiv.simplyConnectedSpace
  have h₂ : SimplyConnectedSpace A₂ := by
    have hpc : SimplyConnectedSpace ({d₂ (ballCenter n)}ᶜ : Set M₂.space) := by
      have : SimplyConnectedSpace (Model M₂) := simplyConnectedSpace_model M₂ (by omega)
      have : SimplyConnectedSpace M₂.space :=
        (modelHomeomorph M₂).toHomotopyEquiv.simplyConnectedSpace
      refine simplyConnectedSpace_compl_of_isThinAt isClosed_singleton (fun x hx => ?_)
        ⟨d₂ z₀, fun c => hz₀ (congrArg Subtype.val (hd₂.injective c))⟩
      obtain rfl : x = d₂ (ballCenter n) := hx
      refine SmoothCobordism.LevelGroup.IsThinAt.image hd₂ ?_
      have e : d₂ ⁻¹' {d₂ (ballCenter n)} = {ballCenter n} := by
        ext y
        exact hd₂.injective.eq_iff
      rw [e]
      exact isThinAt_ballCenter hn
    obtain ⟨i, p, hpi, hip, -⟩ := exists_puncturedProductEquiv M₂ d₂ δ hδ A₂ hA₂ 0
    let E : ContinuousMap.HomotopyEquiv ({d₂ (ballCenter n)}ᶜ : Set M₂.space) A₂ :=
      ⟨i, p, hpi ▸ ContinuousMap.Homotopic.refl _, hip⟩
    exact E.symm.simplyConnectedSpace
  have : SimplyConnectedSpace (range o₁) :=
    ho₁.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace (range o₂) :=
    ho₂.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hinter : IsPathConnected (range o₁ ∩ range o₂) := by
    set Q : Set (openUnitBall n) := {v | (v : EuclideanSpace ℝ (Fin n)) ≠ 0} with hQ
    have hQc : PathConnectedSpace Q :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_puncturedBall (by omega))
    have : PathConnectedSpace I :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
    set c : Q × I → G := fun z => o₁ ⟨τ (z.1.1, z.2), hmem _ _ z.1.2⟩ with hc
    have hcc : Continuous c := ho₁.continuous.comp ((hτ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _)
    have e : range c = range o₁ ∩ range o₂ := by
      ext y
      constructor
      · rintro ⟨⟨⟨v, hv⟩, t⟩, rfl⟩
        refine ⟨mem_range_self _, ?_⟩
        have hy : δ (ballFlip v, t) ∈ A₂ := by
          change δ (ballFlip v, t) ∈ (A₂ : Set _)
          rw [hA₂]
          rintro ⟨⟨w, r⟩, ⟨hw, -⟩, e⟩
          obtain rfl : w = ballCenter n := hw
          rw [hδ, hδ] at e
          have e' := hd₂.injective (congrArg Prod.fst e)
          exact ballFlip_ne_zero hv (congrArg Subtype.val e').symm
        exact ⟨⟨_, hy⟩, ((hrel _ ⟨_, hy⟩).2 ⟨v, t, hv, rfl, rfl⟩).symm⟩
      · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
        obtain ⟨v, t, hv, ha, -⟩ := (hrel a b).1 hb.symm
        exact ⟨(⟨v, hv⟩, t), congrArg o₁ (Subtype.ext ha)⟩
    rw [← e]
    exact isPathConnected_range hcc
  exact simplyConnectedSpace_of_isOpen_cover ho₁.isOpen_range ho₂.isOpen_range hcov hinter

end Novikov.HomotopySphere
