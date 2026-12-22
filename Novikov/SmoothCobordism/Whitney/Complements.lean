module

public import Novikov.SmoothCobordism.Whitney.ComplementGroup
public import Novikov.SmoothCobordism.Whitney.IsotopyOps
public import Novikov.SmoothCobordism.Whitney.Defs

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

def Reflect {X : Type*} [TopologicalSpace X] (A B : Set X) : Prop :=
  ∃ h : A ⊆ B, ∀ (x : A) (p : Path x x),
    (p.map (continuous_inclusion h)).Homotopic (Path.refl (inclusion h x)) →
      p.Homotopic (Path.refl x)

theorem Reflect.trans {X : Type*} [TopologicalSpace X] {A B C : Set X} (h1 : Reflect A B)
    (h2 : Reflect B C) : Reflect A C := by
  obtain ⟨hab, f⟩ := h1
  obtain ⟨hbc, g⟩ := h2
  refine ⟨hab.trans hbc, fun x p hp => f x p (g _ (p.map (continuous_inclusion hab)) ?_)⟩
  exact hp

theorem Reflect.refl {X : Type*} [TopologicalSpace X] (A : Set X) : Reflect A A :=
  ⟨Subset.rfl, fun _ _ hp => hp⟩

theorem Reflect.of_comp {X : Type*} [TopologicalSpace X] {A B C : Set X} (hab : A ⊆ B)
    (hbc : B ⊆ C) (h : Reflect A C) : Reflect A B := by
  obtain ⟨_, f⟩ := h
  refine ⟨hab, fun x p hp => f x p ?_⟩
  exact hp.map (⟨inclusion hbc, continuous_inclusion hbc⟩ : C(B, C))

theorem Reflect.null {X : Type*} [TopologicalSpace X] {A : Set X} (h : Reflect A univ) {x : A}
    (p : Path x x) (hp : (p.map continuous_subtype_val).Homotopic (Path.refl x.val)) :
    p.Homotopic (Path.refl x) := by
  obtain ⟨hs, f⟩ := h
  refine f x p ?_
  have := hp.map (⟨fun y => ⟨y, mem_univ y⟩, continuous_id.subtype_mk _⟩ : C(X, (univ : Set X)))
  exact this

theorem reflect_of_injective {X : Type*} [TopologicalSpace X] {A : Set X}
    (h : ∀ v : A, Injective (FundamentalGroup.map (complementInclusion Aᶜ)
      ⟨v.1, by rw [compl_compl]; exact v.2⟩)) : Reflect A univ := by
  refine ⟨subset_univ A, fun x p hp => ?_⟩
  have hx : x.val ∈ Aᶜᶜ := by
    rw [compl_compl]
    exact x.2
  set e : A ≃ₜ ↥(Aᶜᶜ) := Homeomorph.setCongr (compl_compl A).symm with he
  set p' : Path (e x) (e x) := p.map e.continuous with hp'
  have h1 : (p'.map (complementInclusion Aᶜ).continuous).Homotopic (Path.refl x.val) := by
    have := hp.map (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X))
    exact this
  have h2 : p'.Homotopic (Path.refl (e x)) := by
    refine Path.Homotopic.Quotient.exact ?_
    have h3 : FundamentalGroup.map (complementInclusion Aᶜ) ⟨x.1, hx⟩
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p')) = 1 :=
      congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h1)
    have h4 := h x (h3.trans (map_one _).symm)
    exact congrArg FundamentalGroup.toPath h4
  exact h2.map (e.symm : C(↥(Aᶜᶜ), A))

theorem reflect_diff_range {EV V EM M : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV]
    [FiniteDimensional ℝ EV] [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
    [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V] [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] {r : M → V}
    (hr : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ r) (hrc : IsClosed (range r)) (h4 : 4 < finrank ℝ EV)
    (hcodim : 2 + finrank ℝ EM < finrank ℝ EV) {B : Set V} (hB : IsOpen B) :
    Reflect (B \ range r) B := by
  refine ⟨sdiff_subset, fun x p hp => ?_⟩
  set W : Opens V := ⟨B, hB⟩ with hW
  set U : Opens M := ⟨r ⁻¹' B, hB.preimage hr.continuous⟩ with hU
  set r' : U → W := fun m => ⟨r m.1, m.2⟩ with hr'
  have hr's : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ r' := by
    intro m
    exact (ContMDiffAt.subtypeVal_comp_iff _ _ _).1
      (hr.contMDiffAt.comp m contMDiff_subtype_val.contMDiffAt)
  have hrange : range r' = (Subtype.val : W → V) ⁻¹' range r := by
    ext w
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m.1, rfl⟩
    · rintro ⟨m, hm⟩
      have hmU : m ∈ U := by
        change r m ∈ B
        rw [hm]
        exact w.2
      exact ⟨⟨m, hmU⟩, Subtype.ext hm⟩
  have hr'c : IsClosed (range r') := hrange ▸ hrc.preimage continuous_subtype_val
  have : Nonempty W := ⟨⟨x.1, x.2.1⟩⟩
  obtain ⟨A⟩ := nonempty_ambient EV W
  have hxr : (⟨x.1, x.2.1⟩ : W) ∈ (range r')ᶜ := by
    rw [hrange]
    exact x.2.2
  rcases isEmpty_or_nonempty U with hE | hE
  · have hmem : ∀ w : W, w.val ∈ B \ range r := by
      intro w
      refine ⟨w.2, fun ⟨m, hm⟩ => ?_⟩
      have hmU : m ∈ U := by
        change r m ∈ B
        rw [hm]
        exact w.2
      exact IsEmpty.false (⟨m, hmU⟩ : U)
    have := hp.map (⟨fun b => ⟨b.val, hmem ⟨b.val, b.2⟩⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(B, ↥(B \ range r)))
    exact this
  obtain ⟨AU⟩ := nonempty_ambient EM U
  set e : ↥(B \ range r) → ↥(range r')ᶜ := fun y =>
    ⟨⟨y.1, y.2.1⟩, by rw [hrange]; exact y.2.2⟩ with he
  have hec : Continuous e := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hback : ∀ y : ↥(range r')ᶜ, y.1.1 ∉ range r := fun y h =>
    y.2 ((Set.ext_iff.mp hrange y.1).mpr h)
  set e' : ↥(range r')ᶜ → ↥(B \ range r) := fun y => ⟨y.1.1, y.1.2, hback y⟩ with he'
  have he'c : Continuous e' :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  set p' : Path (e x) (e x) := p.map hec with hp'
  have h1 : (p'.map (continuous_subtype_val : Continuous
      (Subtype.val : ↥(range r')ᶜ → W))).Homotopic (Path.refl (⟨x.1, x.2.1⟩ : W)) := by
    exact hp.map (⟨fun b => (⟨b.1, b.2⟩ : W), continuous_subtype_val.subtype_mk _⟩ : C(B, W))
  have h2 : p'.Homotopic (Path.refl (e x)) := by
    refine Path.Homotopic.Quotient.exact ?_
    have h3 : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range r')ᶜ, W))
        (e x) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p')) = 1 :=
      congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h1)
    have h4' := injective_fundamentalGroup_compl A AU hr's hr'c h4 hcodim (e x)
      (h3.trans (map_one _).symm)
    exact congrArg FundamentalGroup.toPath h4'
  exact h2.map (⟨e', he'c⟩ : C(↥(range r')ᶜ, ↥(B \ range r)))

theorem reflect_diff_iUnion {EV V EM M ι : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV]
    [FiniteDimensional ℝ EV] [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
    [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V] [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] {r : ι → M → V}
    (hr : ∀ k, ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ (r k)) (hrc : ∀ k, IsClosed (range (r k)))
    (h4 : 4 < finrank ℝ EV) (hcodim : 2 + finrank ℝ EM < finrank ℝ EV) {B : Set V}
    (hB : IsOpen B) (s : Finset ι) : Reflect (B \ ⋃ k ∈ s, range (r k)) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Reflect.refl B
  | @insert a s ha ih =>
    have hset : B \ ⋃ k ∈ insert a s, range (r k) =
        (B \ ⋃ k ∈ s, range (r k)) \ range (r a) := by
      rw [Finset.set_biUnion_insert, sdiff_sdiff, union_comm]
    rw [hset]
    refine (reflect_diff_range (hr a) (hrc a) h4 hcodim ?_).trans ih
    exact hB.sdiff (s.finite_toSet.isClosed_biUnion fun k _ => hrc k)

end Novikov.SmoothCobordism.Whitney
