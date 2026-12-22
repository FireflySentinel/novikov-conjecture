module

public import Novikov.HomotopySphere.ArcSumGlue
public import Novikov.HomotopySphere.Disc.Unique

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace CategoryTheory
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)

variable {n : ℕ}

theorem exists_sumBoundary {N M₂ P : OrientedHomotopySphere.{u} n} (h : ConnectedSum N M₂ P)
    (W G : CompactManifold.{u} (manifoldModel (n + 1))) (τ : openUnitBall n × I → W)
    (d₂ : openUnitBall n → M₂.space) (hd₂ : h.disc₂ = d₂)
    (δ : openUnitBall n × I → (productCompactManifold (n := n) M₂.space).carrier)
    (hδ : ∀ z, δ z = productPoint (n := n) M₂.space (d₂ z.1, z.2)) (A₁ : Opens W)
    (A₂ : Opens (productCompactManifold (n := n) M₂.space).carrier)
    (hA₁ : (A₁ : Set W) = (τ '' arcCore n)ᶜ) (hA₂ : (A₂ : Set _) = (δ '' arcCore n)ᶜ)
    (o₁ : A₁ → G) (o₂ : A₂ → G)
    (ho₁ : IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) o₁)
    (ho₂ : IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) o₂)    (hrel : ∀ a b, o₁ a = o₂ b ↔ ∃ (v : openUnitBall n) (t : I),
      (v : EuclideanSpace ℝ (Fin n)) ≠ 0 ∧ τ (v, t) = a ∧ δ (ballFlip v, t) = b) (s : I)
    (hs : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞
      fun b : M₂.space => productPoint (n := n) M₂.space (b, s))
    (j : N.space → W)
    (hj : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ j)    (hjτ : ∀ a v t, j a = τ (v, t) ↔ t = s ∧ a = h.disc₁ v) :
    ∃ (β : C(P.space, G)) (m₁ : ∀ a ∈ puncture N (h.disc₁ (ballCenter n)), j a ∈ A₁)
      (m₂ : ∀ b ∈ puncture M₂ (h.disc₂ (ballCenter n)), productPoint (n := n) M₂.space (b, s) ∈ A₂),
      Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ β ∧
      (∀ a : puncture N (h.disc₁ (ballCenter n)), β (h.old₁ a) = o₁ ⟨j a.1, m₁ a.1 a.2⟩) ∧
      (∀ b : puncture M₂ (h.disc₂ (ballCenter n)),
        β (h.old₂ b) = o₂ ⟨productPoint (n := n) M₂.space (b.1, s), m₂ b.1 b.2⟩) ∧
      range β = {w | (∃ x : A₁, o₁ x = w ∧ x.1 ∈ range j) ∨
        ∃ y : A₂, o₂ y = w ∧ (y.1 : M₂.space × I).2 = s} := by
  have hA₁m : ∀ x : W, x ∈ A₁ ↔ x ∉ τ '' arcCore n := fun x => by
    change x ∈ (A₁ : Set W) ↔ _
    rw [hA₁]
    rfl
  have hA₂m : ∀ y, y ∈ A₂ ↔ y ∉ δ '' arcCore n := fun y => by
    change y ∈ (A₂ : Set _) ↔ _
    rw [hA₂]
    rfl
  have m₁ : ∀ a ∈ puncture N (h.disc₁ (ballCenter n)), j a ∈ A₁ := by
    intro a ha
    refine (hA₁m _).2 ?_
    rintro ⟨⟨v, t⟩, ⟨hv, -⟩, e⟩
    obtain rfl : v = ballCenter n := hv
    exact ha (((hjτ a _ t).1 e.symm).2)
  have m₂ : ∀ b ∈ puncture M₂ (h.disc₂ (ballCenter n)), productPoint (n := n) M₂.space (b, s) ∈ A₂ := by
    intro b hb
    refine (hA₂m _).2 ?_
    rintro ⟨⟨v, t⟩, ⟨hv, -⟩, e⟩
    obtain rfl : v = ballCenter n := hv
    rw [hδ] at e
    have e' : d₂ (ballCenter n) = b := congrArg Prod.fst e
    exact hb (by rw [hd₂]; exact e'.symm)
  set e₁ : puncture N (h.disc₁ (ballCenter n)) → A₁ := fun a => ⟨j a.1, m₁ a.1 a.2⟩ with he₁
  set e₂ : puncture M₂ (h.disc₂ (ballCenter n)) → A₂ := fun b =>
    ⟨productPoint (n := n) M₂.space (b.1, s), m₂ b.1 b.2⟩ with he₂
  have hj_inj : Injective j := hj.isEmbedding.injective
  have hiff : ∀ a b, h.old₁ a = h.old₂ b ↔ o₁ (e₁ a) = o₂ (e₂ b) := fun a b => by
    rw [h.old_eq_old_flip, hrel]
    constructor
    · rintro ⟨z, hz, ha, hb⟩
      refine ⟨z, s, hz, ((hjτ a.1 z s).2 ⟨rfl, ha.symm⟩).symm, ?_⟩
      change δ (ballFlip z, s) = productPoint (n := n) M₂.space (b.1, s)
      rw [hδ, ← hd₂]
      exact congrArg (fun x => productPoint (n := n) M₂.space (x, s)) hb
    · rintro ⟨v, t, hv, hva, hvb⟩
      obtain ⟨rfl, hda⟩ := (hjτ a.1 v t).1 hva.symm
      refine ⟨v, hv, hda.symm, ?_⟩
      change δ (ballFlip v, t) = productPoint (n := n) M₂.space (b.1, t) at hvb
      rw [hδ, ← hd₂] at hvb
      exact congrArg Prod.fst hvb
  have hb : ∀ x : P.space, ∃ w : G, (∀ a, h.old₁ a = x → w = o₁ (e₁ a)) ∧
      ∀ b, h.old₂ b = x → w = o₂ (e₂ b) := by
    intro x
    have hcx : x ∈ range h.old₁ ∪ range h.old₂ := by
      rw [h.covers]
      exact mem_univ x
    rcases hcx with ⟨a, ha⟩ | ⟨b, hb⟩
    · refine ⟨o₁ (e₁ a), fun a' ha' => ?_, fun b hb => ?_⟩
      · rw [h.old₁_isSmoothOpenEmbedding.isOpenEmbedding.injective (ha'.trans ha.symm)]
      · exact (hiff a b).1 (ha.trans hb.symm)
    · refine ⟨o₂ (e₂ b), fun a ha => ?_, fun b' hb' => ?_⟩
      · exact ((hiff a b).1 (ha.trans hb.symm)).symm
      · rw [h.old₂_isSmoothOpenEmbedding.isOpenEmbedding.injective (hb'.trans hb.symm)]
  choose β hβ₁ hβ₂ using hb
  have hβa : ∀ a, β (h.old₁ a) = o₁ (e₁ a) := fun a => hβ₁ _ a rfl
  have hβb : ∀ b, β (h.old₂ b) = o₂ (e₂ b) := fun b => hβ₂ _ b rfl
  have hPcov : ∀ x : P.space, x ∈ range h.old₁ ∨ x ∈ range h.old₂ := fun x => by
    have : x ∈ range h.old₁ ∪ range h.old₂ := by rw [h.covers]; exact mem_univ x
    exact this
  have he₂j : ∀ b b' : puncture M₂ (h.disc₂ (ballCenter n)), e₂ b = e₂ b' → b = b' :=
    fun b b' e => Subtype.ext (congrArg Prod.fst (congrArg Subtype.val e) :)
  have hβinj : Injective β := by
    intro x y hxy
    rcases hPcov x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hPcov y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [hβa, hβa] at hxy
      have k := congrArg Subtype.val (ho₁.isOpenEmbedding.injective hxy)
      exact congrArg h.old₁ (Subtype.ext (hj_inj k))
    · rw [hβa, hβb] at hxy
      exact (hiff a b).2 hxy
    · rw [hβb, hβa] at hxy
      exact ((hiff b a).2 hxy.symm).symm
    · rw [hβb, hβb] at hxy
      exact congrArg h.old₂ (he₂j _ _ (ho₂.isOpenEmbedding.injective hxy))
  have he₁c : Continuous e₁ :=
    (hj.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
  have he₂c : Continuous e₂ :=
    (hs.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun x => by
    rcases hPcov x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine (h.old₁_isSmoothOpenEmbedding.isOpenEmbedding.continuousAt_iff).1 ?_
      have e : β ∘ h.old₁ = o₁ ∘ e₁ := funext hβa
      rw [e]
      exact (ho₁.isOpenEmbedding.continuous.comp he₁c).continuousAt
    · refine (h.old₂_isSmoothOpenEmbedding.isOpenEmbedding.continuousAt_iff).1 ?_
      have e : β ∘ h.old₂ = o₂ ∘ e₂ := funext hβb
      rw [e]
      exact (ho₂.isOpenEmbedding.continuous.comp he₂c).continuousAt
  have himm : Manifold.IsImmersion (closedModel n) (manifoldModel (n + 1)) ∞ β := by
    refine Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_
    rcases hPcov x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact isImmersionAt_of_gluedPiece j hj _ A₁ m₁ o₁ ho₁ h.old₁
        h.old₁_isSmoothOpenEmbedding β hβa hβc a
    · exact isImmersionAt_of_gluedPiece (fun b : M₂.space => productPoint (n := n) M₂.space (b, s)) hs _
        A₂ m₂ o₂ ho₂ h.old₂ h.old₂_isSmoothOpenEmbedding β hβb hβc a
  refine ⟨⟨β, hβc⟩, m₁, m₂, ⟨himm, (hβc.isClosedEmbedding hβinj).isEmbedding⟩, hβa, hβb, ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    change β x ∈ _
    rcases hPcov x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [hβa]
      exact Or.inl ⟨_, rfl, mem_range_self _⟩
    · rw [hβb]
      exact Or.inr ⟨_, rfl, rfl⟩
  · rintro w (⟨x, rfl, y, hy⟩ | ⟨y, rfl, hy⟩)
    · have hy' : y ∈ puncture N (h.disc₁ (ballCenter n)) := by
        intro c
        refine (hA₁m x.1).1 x.2 ⟨(ballCenter n, s), ⟨rfl, mem_univ _⟩, ?_⟩
        rw [← hy]
        exact ((hjτ y _ s).2 ⟨rfl, c⟩).symm
      exact ⟨h.old₁ ⟨y, hy'⟩, (hβa _).trans (congrArg o₁ (Subtype.ext hy))⟩
    · set b : M₂.space := (y.1 : M₂.space × I).1 with hbdef
      have hyb : y.1 = productPoint (n := n) M₂.space (b, s) := by
        change y.1 = (b, s)
        exact Prod.ext rfl hy
      have hb' : b ∈ puncture M₂ (h.disc₂ (ballCenter n)) := by
        intro c
        refine (hA₂m y.1).1 y.2 ⟨(ballCenter n, s), ⟨rfl, mem_univ _⟩, ?_⟩
        rw [hδ, hyb, ← hd₂]
        exact congrArg (fun x => productPoint (n := n) M₂.space (x, s)) c.symm
      exact ⟨h.old₂ ⟨b, hb'⟩, (hβb _).trans (congrArg o₂ (Subtype.ext hyb.symm))⟩

end Novikov.HomotopySphere
