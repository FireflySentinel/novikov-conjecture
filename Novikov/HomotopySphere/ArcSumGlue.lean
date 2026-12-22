module

public import Novikov.HomotopySphere.ArcTubeBasic
public import Novikov.HomotopySphere.BoundaryGluing

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace CategoryTheory
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)

variable {n : ℕ}

def arcCore (n : ℕ) : Set (openUnitBall n × I) :=
  ({ballCenter n} : Set (openUnitBall n)) ×ˢ (univ : Set I)

theorem exists_arcGluing (hn : 1 ≤ n) (W N : CompactManifold.{u} (manifoldModel (n + 1)))
    (τ : openUnitBall n × I → W) (δ : openUnitBall n × I → N)
    (hτ : IsSmoothOpenEmbedding ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) τ)
    (hδ : IsSmoothOpenEmbedding ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) δ)
    (A₁ : Opens W) (A₂ : Opens N) (hA₁ : (A₁ : Set W) = (τ '' arcCore n)ᶜ)
    (hA₂ : (A₂ : Set N) = (δ '' arcCore n)ᶜ) :
    ∃ (G : CompactManifold.{u} (manifoldModel (n + 1))) (o₁ : A₁ → G) (o₂ : A₂ → G),
      IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) o₁ ∧
      IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) o₂ ∧
      range o₁ ∪ range o₂ = univ ∧
      ∀ a b, o₁ a = o₂ b ↔ ∃ (v : openUnitBall n) (t : I),
        (v : EuclideanSpace ℝ (Fin n)) ≠ 0 ∧ τ (v, t) = a ∧ δ (ballFlip v, t) = b := by
  have : LocallyCompactSpace (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).locallyCompactSpace
  have : SecondCountableTopology (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).secondCountableTopology
  have hK : ∀ z : openUnitBall n × I, z ∈ arcCore n ↔ (z.1 : EuclideanSpace ℝ (Fin n)) = 0 := by
    intro z
    refine ⟨fun h => congrArg Subtype.val h.1, fun h => ⟨Subtype.ext h, mem_univ _⟩⟩
  have hρ : Continuous fun z : openUnitBall n × I => ‖(z.1 : EuclideanSpace ℝ (Fin n))‖ :=
    (continuous_subtype_val.comp continuous_fst).norm
  have hz : ∃ z : openUnitBall n × I, z ∉ arcCore n := by
    have : NeZero n := ⟨by omega⟩
    have h : ‖EuclideanSpace.single (0 : Fin n) (1 / 2 : ℝ)‖ = 1 / 2 := by
      rw [PiLp.norm_single]
      norm_num
    refine ⟨(⟨EuclideanSpace.single 0 (1 / 2), mem_ball_zero_iff.2 (by rw [h]; norm_num)⟩, 0),
      fun k => ?_⟩
    have k' := (hK _).1 k
    change EuclideanSpace.single (0 : Fin n) (1 / 2 : ℝ) = 0 at k'
    rw [k', norm_zero] at h
    norm_num at h
  obtain ⟨G, o₁, o₂, ho₁, ho₂, hcov, hrel⟩ := exists_gluingAlong W N τ δ hτ hδ (arcCore n)
    (isClosed_singleton.prod isClosed_univ) A₁ A₂ hA₁ hA₂ (Prod.map ballFlip id)
    (fun z => ‖(z.1 : EuclideanSpace ℝ (Fin n))‖) hρ (fun _ => norm_nonneg _)
    (fun z => (norm_eq_zero.trans (hK z).symm))
    (fun b hb => by
      have e : {z : openUnitBall n × I | ‖(z.1 : EuclideanSpace ℝ (Fin n))‖ ≤ b} =
          {w : openUnitBall n | ‖(w : EuclideanSpace ℝ (Fin n))‖ ≤ b} ×ˢ univ := by
        ext z
        exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
      rw [e]
      refine IsCompact.prod ?_ isCompact_univ
      refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
      have e' : Subtype.val '' {w : openUnitBall n | ‖(w : EuclideanSpace ℝ (Fin n))‖ ≤ b} =
          closedBall (0 : EuclideanSpace ℝ (Fin n)) b := by
        ext x
        rw [mem_closedBall_zero_iff]
        exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw,
          fun hx => ⟨⟨x, mem_ball_zero_iff.2 (lt_of_le_of_lt hx hb)⟩, hx, rfl⟩⟩
      rw [e']
      exact isCompact_closedBall _ _)
    (fun {z} h k => ballFlip_ne_zero (fun e => h ((hK z).2 e)) ((hK _).1 k))
    (fun {z} h => Prod.ext (ballFlip_ballFlip fun e => h ((hK z).2 e)) rfl)
    (fun z h => norm_ballFlip fun e => h ((hK z).2 e))
    (fun z h => (contMDiffAt_ballFlip fun e => h ((hK z).2 e)).prodMap contMDiffAt_id) hz
  refine ⟨G, o₁, o₂, ho₁, ho₂, hcov, fun a b => (hrel a b).trans ?_⟩
  constructor
  · rintro ⟨⟨v, t⟩, h, h₁, h₂⟩
    exact ⟨v, t, fun e => h ((hK _).2 e), h₁, h₂⟩
  · rintro ⟨v, t, h, h₁, h₂⟩
    exact ⟨(v, t), fun k => h ((hK _).1 k), h₁, h₂⟩

theorem isImmersionAt_of_gluedPiece {N P V G : Type u} [TopologicalSpace N]
    [ChartedSpace (Fin n → ℝ) N] [IsManifold (closedModel n) ∞ N] [TopologicalSpace P]
    [ChartedSpace (Fin n → ℝ) P] [IsManifold (closedModel n) ∞ P] [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) V] [IsManifold (manifoldModel (n + 1)) ∞ V]
    [TopologicalSpace G] [ChartedSpace (ManifoldHalfSpace (n + 1)) G]
    [IsManifold (manifoldModel (n + 1)) ∞ G] (f : N → V)
    (hf : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ f)
    (Q : Opens N) (A : Opens V) (hfA : ∀ x ∈ Q, f x ∈ A) (o : A → G)
    (ho : IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) o)
    (old : Q → P) (hold : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old)
    (β : P → G) (hβ : ∀ a : Q, β (old a) = o ⟨f a.1, hfA _ a.2⟩) (hβc : Continuous β) (a : Q) :
    Manifold.IsImmersionAtOfComplement ℝ (closedModel n) (manifoldModel (n + 1)) ∞ β (old a) := by
  have : Nonempty Q := ⟨a⟩
  have : Nonempty N := ⟨a.1⟩
  have : Nonempty V := ⟨f a.1⟩
  have : Nonempty A := ⟨⟨f a.1, hfA _ a.2⟩⟩
  obtain ⟨oi, hoi, hois⟩ := exists_smooth_inverse hold
  obtain ⟨op, hop, hops⟩ := exists_smooth_inverse ho
  classical
  set go : N → P := fun x => if h : x ∈ Q then old ⟨x, h⟩ else old a with hgo
  set fo : V → G := fun v => if h : v ∈ A then o ⟨v, h⟩ else o ⟨f a.1, hfA _ a.2⟩ with hfo
  have hgov : ∀ x (h : x ∈ Q), go x = old ⟨x, h⟩ := fun x h => dite_eq_left h
  have hfov : ∀ v (h : v ∈ A), fo v = o ⟨v, h⟩ := fun v h => dite_eq_left h
  have hgoimg : go '' (Q : Set N) = range old := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hgov x hx).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, hgov x.1 x.2⟩
  have hfoimg : fo '' (A : Set V) = range o := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hfov x hx).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, hfov x.1 x.2⟩
  obtain ⟨F₁, hF₁s, hF₁e⟩ := exists_partialDiffeomorph_of_inverse («I» := closedModel n)
    (f := go) (S := (Q : Set N)) Q.isOpen
    (fun x hx y hy h => by
      rw [hgov x hx, hgov y hy] at h
      exact congrArg Subtype.val (hold.isOpenEmbedding.injective h))
    (hgoimg ▸ hold.isOpenEmbedding.isOpen_range)
    (fun x hx => by
      refine ContMDiffAt.contMDiffWithinAt ?_
      refine (contMDiffAt_subtype_iff (U := Q) (x := ⟨x, hx⟩)).1 ?_
      exact (hold.isLocalDiffeomorph.contMDiff _).congr_of_eventuallyEq
        (Eventually.of_forall fun y => hgov y.1 y.2))
    fun x hx => by
      refine ⟨fun y => (oi y).1, ?_, ?_⟩
      · rw [hgov x hx]
        exact contMDiff_subtype_val.contMDiffAt.comp _ (hois ⟨x, hx⟩)
      · rw [hgov x hx]
        filter_upwards [hold.isOpenEmbedding.isOpen_range.mem_nhds
          (mem_range_self (f := old) ⟨x, hx⟩)] with y hy
        obtain ⟨b, rfl⟩ := hy
        rw [hoi]
        exact ⟨b.2, hgov _ _⟩
  obtain ⟨F₂, hF₂s, hF₂e⟩ := exists_partialDiffeomorph_of_inverse («I» := manifoldModel (n + 1))
    (f := fo) (S := (A : Set V)) A.isOpen
    (fun x hx y hy h => by
      rw [hfov x hx, hfov y hy] at h
      exact congrArg Subtype.val (ho.isOpenEmbedding.injective h))
    (hfoimg ▸ ho.isOpenEmbedding.isOpen_range)
    (fun x hx => by
      refine ContMDiffAt.contMDiffWithinAt ?_
      refine (contMDiffAt_subtype_iff (U := A) (x := ⟨x, hx⟩)).1 ?_
      exact (ho.isLocalDiffeomorph.contMDiff _).congr_of_eventuallyEq
        (Eventually.of_forall fun y => hfov y.1 y.2))
    fun x hx => by
      refine ⟨fun y => (op y).1, ?_, ?_⟩
      · rw [hfov x hx]
        exact contMDiff_subtype_val.contMDiffAt.comp _ (hops ⟨x, hx⟩)
      · rw [hfov x hx]
        filter_upwards [ho.isOpenEmbedding.isOpen_range.mem_nhds
          (mem_range_self (f := o) ⟨x, hx⟩)] with y hy
        obtain ⟨b, rfl⟩ := hy
        rw [hop]
        exact ⟨b.2, hfov _ _⟩
  have hGv : ∀ x (h : x ∈ Q), F₁ x = old ⟨x, h⟩ := fun x h => (hF₁e h).symm.trans (hgov x h)
  have hFv : ∀ v (h : v ∈ A), F₂ v = o ⟨v, h⟩ := fun v h => (hF₂e h).symm.trans (hfov v h)
  have hGa : F₁ a.1 = old a := hGv a.1 a.2
  have h₁ : a.1 ∈ F₁.source := by rw [hF₁s]; exact a.2
  have h₂ : f a.1 ∈ F₂.source := by rw [hF₂s]; exact hfA _ a.2
  have h₃ : ∀ᶠ x in 𝓝 a.1, β (F₁ x) = F₂ (f x) := by
    filter_upwards [Q.isOpen.mem_nhds a.2] with x hx
    rw [hGv x hx, hFv _ (hfA x hx)]
    exact hβ ⟨x, hx⟩
  have h₄ := isImmersionAt_of_conjugation hf F₁ F₂ h₁ h₂ h₃ hβc.continuousAt hf.isImmersion
  exact hGa ▸ h₄

end Novikov.HomotopySphere
