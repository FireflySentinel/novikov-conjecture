module

public import Novikov.LefschetzDuality.Equivalence
public import Novikov.HomotopySphere.Collar
public import Novikov.SmoothCobordism.Basic

@[expose] public section

noncomputable section

open Set Function Topology CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

lemma IsCollaredManifold.exists_collar {X : Type u} [TopologicalSpace X] {A : Set X} {n : ℕ}
    (hX : IsCollaredManifold n A) : Nonempty (Collar A) ∧ IsClosed A := by
  obtain ⟨c, hc, h0, ho⟩ := hX.collar
  refine ⟨⟨⟨c, hc, h0, ho⟩⟩, ?_⟩
  have e : A = c '' (univ ×ˢ {0}) := by
    refine Subset.antisymm (fun x hx => ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, rfl⟩, h0 ⟨x, hx⟩⟩) ?_
    rintro _ ⟨⟨a, s⟩, ⟨-, hs⟩, rfl⟩
    rw [show s = 0 from mem_singleton_iff.mp hs, h0]
    exact a.2
  rw [e]
  exact hc.isClosedMap _ (isClosed_univ.prod isClosed_singleton)

section Trivial

variable (X : Type u) [TopologicalSpace X]

abbrev trivialDeck : MulAction PUnit.{1} X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivialDeck

local instance : ContinuousConstSMul PUnit.{1} X := ⟨fun _ => continuous_id⟩

lemma trivialDeck_covering : IsQuotientCoveringMap (ContinuousMap.id X) PUnit.{1} where
  toIsQuotientMap := IsQuotientMap.id
  continuous_const_smul _ := continuous_id
  apply_eq_iff_mem_orbit {a b} := by
    refine ⟨fun h => ⟨PUnit.unit, h.symm⟩, ?_⟩
    rintro ⟨g, rfl⟩
    rfl
  disjoint _ := ⟨univ, Filter.univ_mem, fun _ _ => Subsingleton.elim _ _⟩

variable {X} (R : Type v) [CommRing R] {q : ℕ}

def trivialCochain (q : ℕ) : Cochain R X q →ₗ[R] (Chains R X q →ₗ[R] MonoidAlgebra R PUnit.{1}) :=
  LinearMap.compRight R (MonoidAlgebra.lsingle (1 : PUnit.{1}))

lemma trivialCochain_apply (φ : Cochain R X q) (c : Chains R X q) :
    trivialCochain R q φ c = MonoidAlgebra.single 1 (φ c) := rfl

lemma trivialCochain_injective : Injective (trivialCochain (X := X) R q) := fun a b h =>
  LinearMap.ext fun c => by
    have := congrArg (fun ψ => (ψ c).coeff 1) h
    simpa [trivialCochain_apply] using this

lemma trivialCochain_surjective (ψ : Chains R X q →ₗ[R] MonoidAlgebra R PUnit.{1}) :
    ∃ φ : Cochain R X q, trivialCochain R q φ = ψ := by
  refine ⟨(Finsupp.lapply (1 : PUnit.{1})).comp
    ((MonoidAlgebra.coeffLinearEquiv R).toLinearMap.comp ψ), LinearMap.ext fun c => ?_⟩
  apply (MonoidAlgebra.coeffLinearEquiv R).injective
  refine Finsupp.unique_ext ?_
  change (Finsupp.single (1 : PUnit.{1}) ((ψ c).coeff 1)) 1 = (ψ c).coeff 1
  rw [Finsupp.single_eq_same]

lemma trivialCochain_equivariant (φ : Cochain R X q) :
    IsEquivariantCochain (π := PUnit.{1}) (trivialCochain R q φ) := by
  intro g c
  have h : translate (E := X) PUnit.{1} g = ContinuousMap.id X := rfl
  rw [h, push_id, Subsingleton.elim g 1, ← MonoidAlgebra.one_def, one_mul]

lemma trivialCochain_comp_boundary (φ : Cochain R X q) :
    (trivialCochain R q φ).comp (boundary R q) = trivialCochain R (q + 1) (coboundary R q φ) := rfl

lemma groupCapAt_trivialCochain (p r : ℕ) (h : p + q = r) (φ : Cochain R X q)
    (c : Chains R X r) :
    groupCapAt R PUnit.{1} p q r h (trivialCochain R q φ) c = capAt R p q r h φ c := by
  refine DFunLike.congr_fun (show groupCapAt R PUnit.{1} p q r h (trivialCochain R q φ) =
    capAt R p q r h φ from hom_ext fun σ => ?_) c
  rw [groupCapAt_generator, trivialCochain_apply, deckSum_single]
  unfold capAt
  rw [linearExtend_generator]
  have e : translate (E := X) PUnit.{1} (1 : PUnit.{1})⁻¹ = ContinuousMap.id X := rfl
  rw [e, push_id]

lemma cap_trivialCochain (p r : ℕ) (h : p + q = r) (φ : Cochain R X q) (z : Chains ℤ X r) :
    cap R (trivialDeck_covering X) p q h (trivialCochain R q φ) z =
      capAt R p q r h φ (intCast R r z) := by
  unfold cap
  conv_lhs => rw [← push_id R r (intCast R r z)]
  rw [baseCap_push (trivialDeck_covering X) h (trivialCochain_equivariant R φ),
    groupCapAt_trivialCochain]

end Trivial

section Noncompact

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X] {A : Set X}
  {n : ℕ}

attribute [local instance] trivialDeck

local instance : ContinuousConstSMul PUnit.{1} X := ⟨fun _ => continuous_id⟩

theorem exists_relativeDuality (hX : IsCollaredManifold n A) (μ : FundamentalFamily A n)
    (p q : ℕ) (h : p + q = n + 1) :
    ∃ D : CompactCohomology R A q ≃ₗ[R] Homology R X p,
      ∀ (φ : compactCocycles R A q) (K : Set X) (hK : IsCompact K),
        (∀ c ∈ supportedIn R Kᶜ q, φ.1 c = 0) →
          ∃ hc : capAt R p q (n + 1) h φ.1 (intCast R (n + 1) (μ.chain K hK)) ∈
              (singularComplex R X).cycles p,
            D (compactClass R φ) = (singularComplex R X).cycleClass _ hc := by
  obtain ⟨⟨C⟩, hA⟩ := hX.exists_collar
  obtain ⟨_⟩ := hX.interiorCharts
  have hf := trivialDeck_covering X
  set ι := (trivialCochain (X := X) R q).comp (compactCocycles R A q).subtype with hι
  obtain ⟨D, hD⟩ := exists_relativeEquiv (π := PUnit.{1}) hf μ ι
    ((trivialCochain_injective R).comp Subtype.val_injective)
    ((compactCoboundaries R A q).comap (compactCocycles R A q).subtype)
    (fun z => ⟨trivialCochain_equivariant R z.1, by
        unfold IsCocycle
        change (trivialCochain R q z.1).comp (boundary R q) = 0
        rw [trivialCochain_comp_boundary, show coboundary R q z.1 = 0 from z.2.2, map_zero],
      fun x hx => by
        change MonoidAlgebra.single 1 (z.1 x) = 0
        rw [z.2.1.1 x hx, MonoidAlgebra.single_zero], by
        obtain ⟨K, hK, ho⟩ := z.2.1.2
        refine ⟨K, hK, fun c hc => ?_⟩
        change MonoidAlgebra.single 1 (z.1 c) = 0
        rw [ho c hc, MonoidAlgebra.single_zero]⟩)
    (fun ψ _ hc hv ⟨K, hK, ho⟩ => by
      obtain ⟨φ, rfl⟩ := trivialCochain_surjective R ψ
      have hzero : ∀ c, trivialCochain R q φ c = 0 → φ c = 0 := fun c h0 => by
        have := congrArg (fun a : MonoidAlgebra R PUnit.{1} => a.coeff 1) h0
        simpa [trivialCochain_apply] using this
      refine ⟨⟨φ, ⟨fun c hc' => hzero c (hv c hc'), K, hK, fun c hc' => hzero c (ho c hc')⟩,
        ?_⟩, rfl⟩
      refine trivialCochain_injective R ?_
      rw [← trivialCochain_comp_boundary, map_zero]
      exact hc)
    (fun z => by
      cases q with
      | zero =>
        change z.1 = 0 ↔ trivialCochain R 0 z.1 = 0
        exact ⟨fun h0 => by rw [h0, map_zero], fun h0 =>
          trivialCochain_injective R (by rw [h0, map_zero])⟩
      | succ k =>
        change z.1 ∈ (compactCochains R A k).map (coboundary R k) ↔
          ∃ χ, RelCochain PUnit.{1} (ContinuousMap.id X) A χ ∧
            trivialCochain R (k + 1) z.1 = χ.comp (boundary R k)
        constructor
        · rintro ⟨b, ⟨hb, K, hK, ho⟩, e⟩
          refine ⟨trivialCochain R k b, ⟨trivialCochain_equivariant R b, fun c hc => ?_,
            K, hK, fun c hc => ?_⟩, by rw [trivialCochain_comp_boundary, e]⟩
          · change MonoidAlgebra.single 1 (b c) = 0
            rw [hb c hc, MonoidAlgebra.single_zero]
          · change MonoidAlgebra.single 1 (b c) = 0
            rw [ho c hc, MonoidAlgebra.single_zero]
        · rintro ⟨χ, ⟨-, hv, K, hK, ho⟩, e⟩
          obtain ⟨b, rfl⟩ := trivialCochain_surjective R χ
          have hzero : ∀ c, trivialCochain R k b c = 0 → b c = 0 := fun c h0 => by
            have := congrArg (fun a : MonoidAlgebra R PUnit.{1} => a.coeff 1) h0
            simpa [trivialCochain_apply] using this
          refine ⟨b, ⟨fun c hc => hzero c (hv c hc), K, hK, fun c hc => hzero c (ho c hc)⟩, ?_⟩
          refine trivialCochain_injective R ?_
          rw [e, trivialCochain_comp_boundary])
    h (relSurj hf μ hA (C := C) p q h) (relInj hf μ hA (C := C) p q h)
  refine ⟨D, fun φ K hK ho => ?_⟩
  obtain ⟨hc, e⟩ := hD φ K hK (fun c hc => by
    change MonoidAlgebra.single 1 (φ.1 c) = 0
    rw [ho c hc, MonoidAlgebra.single_zero])
  have e1 : cap R hf p q h (ι φ) (μ.chain K hK) =
      capAt R p q (n + 1) h φ.1 (intCast R (n + 1) (μ.chain K hK)) :=
    cap_trivialCochain R p (n + 1) h φ.1 (μ.chain K hK)
  refine ⟨e1 ▸ hc, e.trans ?_⟩
  exact congrArg _ (Subtype.ext e1)

theorem exists_absoluteDuality (hX : IsCollaredManifold n A) (μ : FundamentalFamily A n)
    (p q : ℕ) (h : p + q = n + 1) :
    ∃ D : CompactCohomology R (∅ : Set X) q ≃ₗ[R] Relative.Homology R A p,
      ∀ (φ : compactCocycles R (∅ : Set X) q) (K : Set X) (hK : IsCompact K),
        (∀ c ∈ supportedIn R Kᶜ q, φ.1 c = 0) →
          ∃ hc : (supportedComplex R A).projection.f p
              (capAt R p q (n + 1) h φ.1 (intCast R (n + 1) (μ.chain K hK))) ∈
              (Relative.complex R A).cycles p,
            D (compactClass R φ) = (Relative.complex R A).cycleClass _ hc := by
  obtain ⟨⟨C⟩, hA⟩ := hX.exists_collar
  obtain ⟨_⟩ := hX.interiorCharts
  obtain ⟨_⟩ := hX.boundaryCharts
  have hf := trivialDeck_covering X
  have hempty : ∀ (m : ℕ), ∀ c ∈ supportedIn R (∅ : Set X) m, c = 0 := by
    intro m c hc
    have h0 : supportedIn R (∅ : Set X) m ≤ ⊥ :=
      supported_le fun σ hσ => (hσ (vertex 0)).elim
    exact (Submodule.mem_bot R).mp (h0 hc)
  set ι := (trivialCochain (X := X) R q).comp (compactCocycles R (∅ : Set X) q).subtype with hι
  obtain ⟨D, hD⟩ := exists_absoluteEquiv (π := PUnit.{1}) hf μ ι
    ((trivialCochain_injective R).comp Subtype.val_injective)
    ((compactCoboundaries R (∅ : Set X) q).comap (compactCocycles R (∅ : Set X) q).subtype)
    (fun z => ⟨trivialCochain_equivariant R z.1, by
        unfold IsCocycle
        change (trivialCochain R q z.1).comp (boundary R q) = 0
        rw [trivialCochain_comp_boundary, show coboundary R q z.1 = 0 from z.2.2, map_zero], by
        obtain ⟨K, hK, ho⟩ := z.2.1.2
        refine ⟨K, hK, fun c hc => ?_⟩
        change MonoidAlgebra.single 1 (z.1 c) = 0
        rw [ho c hc, MonoidAlgebra.single_zero]⟩)
    (fun ψ _ hc ⟨K, hK, ho⟩ => by
      obtain ⟨φ, rfl⟩ := trivialCochain_surjective R ψ
      have hzero : ∀ c, trivialCochain R q φ c = 0 → φ c = 0 := fun c h0 => by
        have := congrArg (fun a : MonoidAlgebra R PUnit.{1} => a.coeff 1) h0
        simpa [trivialCochain_apply] using this
      refine ⟨⟨φ, ⟨fun c hc' => by rw [hempty q c hc', map_zero], K, hK,
        fun c hc' => hzero c (ho c hc')⟩, ?_⟩, rfl⟩
      refine trivialCochain_injective R ?_
      rw [← trivialCochain_comp_boundary, map_zero]
      exact hc)
    (fun z => by
      cases q with
      | zero =>
        change z.1 = 0 ↔ trivialCochain R 0 z.1 = 0
        exact ⟨fun h0 => by rw [h0, map_zero], fun h0 =>
          trivialCochain_injective R (by rw [h0, map_zero])⟩
      | succ k =>
        change z.1 ∈ (compactCochains R (∅ : Set X) k).map (coboundary R k) ↔
          ∃ χ, CochainOn (π := PUnit.{1}) (ContinuousMap.id X) univ χ ∧
            trivialCochain R (k + 1) z.1 = χ.comp (boundary R k)
        constructor
        · rintro ⟨b, ⟨-, K, hK, ho⟩, e⟩
          refine ⟨trivialCochain R k b, ⟨trivialCochain_equivariant R b, K, hK, subset_univ _,
            fun c hc => ?_⟩, by rw [trivialCochain_comp_boundary, e]⟩
          change MonoidAlgebra.single 1 (b c) = 0
          rw [ho c hc, MonoidAlgebra.single_zero]
        · rintro ⟨χ, ⟨-, K, hK, -, ho⟩, e⟩
          obtain ⟨b, rfl⟩ := trivialCochain_surjective R χ
          have hzero : ∀ c, trivialCochain R k b c = 0 → b c = 0 := fun c h0 => by
            have := congrArg (fun a : MonoidAlgebra R PUnit.{1} => a.coeff 1) h0
            simpa [trivialCochain_apply] using this
          refine ⟨b, ⟨fun c hc => by rw [hempty k c hc, map_zero], K, hK,
            fun c hc => hzero c (ho c hc)⟩, ?_⟩
          refine trivialCochain_injective R ?_
          rw [e, trivialCochain_comp_boundary])
    h (absSurj hf μ (C := C) hA p q h) (absInj hf μ (C := C) hA p q h)
  refine ⟨D, fun φ K hK ho => ?_⟩
  obtain ⟨hc, e⟩ := hD φ K hK (fun c hc => by
    change MonoidAlgebra.single 1 (φ.1 c) = 0
    rw [ho c hc, MonoidAlgebra.single_zero])
  have e1 : cap R hf p q h (ι φ) (μ.chain K hK) =
      capAt R p q (n + 1) h φ.1 (intCast R (n + 1) (μ.chain K hK)) :=
    cap_trivialCochain R p (n + 1) h φ.1 (μ.chain K hK)
  refine ⟨e1 ▸ hc, e.trans ?_⟩
  exact congrArg _ (Subtype.ext (congrArg ((supportedComplex R A).projection.f p) e1))

end Noncompact

section Compact

variable (R : Type v) [CommRing R] {W : Type u} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  {A : Set W} {n : ℕ}

def IsFundamentalChain.family {z : Chains ℤ W (n + 1)} (hz : IsFundamentalChain A n z) :
    FundamentalFamily A n where
  chain _ _ := z
  boundary_mem _ _ := Submodule.mem_sup_left hz.boundary_mem
  sub_mem _ _ _ _ _ := by
    rw [sub_self]
    exact Submodule.zero_mem _
  isLocalGenerator _ _ x _ hx := hz.isLocalGenerator x hx

omit [T2Space W] [CompactSpace W] in
lemma vanishes_compl_univ {q : ℕ} (φ : Cochain R W q) :
    ∀ c ∈ supportedIn R (univᶜ : Set W) q, φ c = 0 := by
  intro c hc
  have h0 : supportedIn R (univᶜ : Set W) q ≤ ⊥ :=
    supported_le fun σ hσ => (hσ (vertex 0) (mem_univ _)).elim
  rw [(Submodule.mem_bot R).mp (h0 hc), map_zero]

theorem exists_lefschetzDuality_relative (hW : IsCollaredManifold n A)
    {z : Chains ℤ W (n + 1)} (hz : IsFundamentalChain A n z) (p q : ℕ) (h : p + q = n + 1) :
    ∃ D : CompactCohomology R A q ≃ₗ[R] Homology R W p,
      ∀ φ : compactCocycles R A q,
        ∃ hc : capAt R p q (n + 1) h φ.1 (intCast R (n + 1) z) ∈ (singularComplex R W).cycles p,
          D (compactClass R φ) = (singularComplex R W).cycleClass _ hc := by
  obtain ⟨D, hD⟩ := exists_relativeDuality R hW hz.family p q h
  exact ⟨D, fun φ => hD φ univ isCompact_univ (vanishes_compl_univ R φ.1)⟩

theorem exists_lefschetzDuality_absolute (hW : IsCollaredManifold n A)
    {z : Chains ℤ W (n + 1)} (hz : IsFundamentalChain A n z) (p q : ℕ) (h : p + q = n + 1) :
    ∃ D : CompactCohomology R (∅ : Set W) q ≃ₗ[R] Relative.Homology R A p,
      ∀ φ : compactCocycles R (∅ : Set W) q,
        ∃ hc : (supportedComplex R A).projection.f p
            (capAt R p q (n + 1) h φ.1 (intCast R (n + 1) z)) ∈ (Relative.complex R A).cycles p,
          D (compactClass R φ) = (Relative.complex R A).cycleClass _ hc := by
  obtain ⟨D, hD⟩ := exists_absoluteDuality R hW hz.family p q h
  exact ⟨D, fun φ => hD φ univ isCompact_univ (vanishes_compl_univ R φ.1)⟩

variable {π : Type w} [Group π] {E : Type u} [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E]

omit [T2Space W] [CompactSpace W] [ContinuousConstSMul π E] in
theorem exists_push_eq (f : C(E, W)) (hf : IsQuotientCoveringMap f π) (k : ℕ)
    (c : Chains ℤ W k) : ∃ c' : Chains ℤ E k, push ℤ f k c' = c := by
  have := hf.toContinuousConstSMul
  exact push_surjective hf k c

omit [T2Space W] [CompactSpace W] in
omit [MulAction π E] [ContinuousConstSMul π E] in
lemma off_univ {f : C(E, W)} {q : ℕ} (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) :
    Off f univ ψ := by
  intro c hc
  have h0 : supportedIn R (f ⁻¹' (univᶜ : Set W)) q ≤ ⊥ :=
    supported_le fun σ hσ => (hσ (vertex 0) (mem_univ _)).elim
  rw [(Submodule.mem_bot R).mp (h0 hc), map_zero]

omit [T2Space W] [CompactSpace W] in
lemma cap_eq_groupCapAt {f : C(E, W)} (hf : IsQuotientCoveringMap f π) {p q m : ℕ}
    (h : p + q = m) {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π} (hψ : IsEquivariantCochain ψ)
    {z : Chains ℤ W m} {z' : Chains ℤ E m} (hz' : push ℤ f m z' = z) :
    cap R hf p q h ψ z = groupCapAt R π p q m h ψ (intCast R m z') := by
  unfold cap
  rw [← hz', intCast_push, baseCap_push hf h hψ]

theorem exists_groupRingDuality_relative (hW : IsCollaredManifold n A)
    {z : Chains ℤ W (n + 1)} (hz : IsFundamentalChain A n z)
    (f : C(E, W)) (hf : IsQuotientCoveringMap f π)
    (z' : Chains ℤ E (n + 1)) (hz' : push ℤ f (n + 1) z' = z)
    (p q : ℕ) (h : p + q = n + 1) :
    ∃ D : EquivariantCohomology R π (f ⁻¹' A) q ≃ₗ[R] Homology R E p,
      ∀ ψ : equivariantCocycles R π (f ⁻¹' A) q,
        ∃ hc : groupCapAt R π p q (n + 1) h ψ.1 (intCast R (n + 1) z') ∈
            (singularComplex R E).cycles p,
          D (equivariantClass R π ψ) = (singularComplex R E).cycleClass _ hc := by
  obtain ⟨⟨C⟩, hA⟩ := hW.exists_collar
  obtain ⟨_⟩ := hW.interiorCharts
  set ι := (equivariantCocycles R π (f ⁻¹' A) q).subtype with hι
  obtain ⟨D, hD⟩ := exists_relativeEquiv hf hz.family ι Subtype.val_injective
    ((equivariantCoboundaries R π (f ⁻¹' A) q).comap (equivariantCocycles R π (f ⁻¹' A) q).subtype)
    (fun ψ => ⟨ψ.2.1.1, ψ.2.2, ψ.2.1.2, univ, isCompact_univ, off_univ R ψ.1⟩)
    (fun ψ h1 h2 h3 _ => ⟨⟨ψ, ⟨h1, h3⟩, h2⟩, rfl⟩)
    (fun ψ => by
      cases q with
      | zero => exact Iff.rfl
      | succ k =>
        change ψ.1 ∈ (equivariantCochains R π (f ⁻¹' A) k).map (equivariantCoboundary R π k) ↔
          ∃ χ, RelCochain π f A χ ∧ ψ.1 = χ.comp (boundary R k)
        constructor
        · rintro ⟨χ, hχ, e⟩
          exact ⟨χ, ⟨hχ.1, hχ.2, univ, isCompact_univ, off_univ R χ⟩, e.symm⟩
        · rintro ⟨χ, hχ, e⟩
          exact ⟨χ, ⟨hχ.equivariant, hχ.vanishes⟩, e.symm⟩)
    h (relSurj hf hz.family hA (C := C) p q h) (relInj hf hz.family hA (C := C) p q h)
  refine ⟨D, fun ψ => ?_⟩
  obtain ⟨hc, e⟩ := hD ψ univ isCompact_univ (off_univ R ψ.1)
  have e1 : cap R hf p q h (ι ψ) (hz.family.chain univ isCompact_univ) =
      groupCapAt R π p q (n + 1) h ψ.1 (intCast R (n + 1) z') :=
    cap_eq_groupCapAt R hf h ψ.2.1.1 hz'
  exact ⟨e1 ▸ hc, e.trans (congrArg _ (Subtype.ext e1))⟩

theorem exists_groupRingDuality_absolute (hW : IsCollaredManifold n A)
    {z : Chains ℤ W (n + 1)} (hz : IsFundamentalChain A n z)
    (f : C(E, W)) (hf : IsQuotientCoveringMap f π)
    (z' : Chains ℤ E (n + 1)) (hz' : push ℤ f (n + 1) z' = z)
    (p q : ℕ) (h : p + q = n + 1) :
    ∃ D : EquivariantCohomology R π (∅ : Set E) q ≃ₗ[R] Relative.Homology R (f ⁻¹' A) p,
      ∀ ψ : equivariantCocycles R π (∅ : Set E) q,
        ∃ hc : (supportedComplex R (f ⁻¹' A)).projection.f p
            (groupCapAt R π p q (n + 1) h ψ.1 (intCast R (n + 1) z')) ∈
            (Relative.complex R (f ⁻¹' A)).cycles p,
          D (equivariantClass R π ψ) = (Relative.complex R (f ⁻¹' A)).cycleClass _ hc := by
  obtain ⟨⟨C⟩, hA⟩ := hW.exists_collar
  obtain ⟨_⟩ := hW.interiorCharts
  obtain ⟨_⟩ := hW.boundaryCharts
  have hempty : ∀ (m : ℕ), ∀ c ∈ supportedIn R (∅ : Set E) m, c = 0 := by
    intro m c hc
    have h0 : supportedIn R (∅ : Set E) m ≤ ⊥ :=
      supported_le fun σ hσ => (hσ (vertex 0)).elim
    exact (Submodule.mem_bot R).mp (h0 hc)
  set ι := (equivariantCocycles R π (∅ : Set E) q).subtype with hι
  obtain ⟨D, hD⟩ := exists_absoluteEquiv hf hz.family ι Subtype.val_injective
    ((equivariantCoboundaries R π (∅ : Set E) q).comap
      (equivariantCocycles R π (∅ : Set E) q).subtype)
    (fun ψ => ⟨ψ.2.1.1, ψ.2.2, univ, isCompact_univ, off_univ R ψ.1⟩)
    (fun ψ h1 h2 _ => ⟨⟨ψ, ⟨h1, fun c hc => by rw [hempty q c hc, map_zero]⟩, h2⟩, rfl⟩)
    (fun ψ => by
      cases q with
      | zero => exact Iff.rfl
      | succ k =>
        change ψ.1 ∈ (equivariantCochains R π (∅ : Set E) k).map (equivariantCoboundary R π k) ↔
          ∃ χ, CochainOn f univ χ ∧ ψ.1 = χ.comp (boundary R k)
        constructor
        · rintro ⟨χ, hχ, e⟩
          exact ⟨χ, ⟨hχ.1, univ, isCompact_univ, Subset.rfl, off_univ R χ⟩, e.symm⟩
        · rintro ⟨χ, ⟨hχ, -⟩, e⟩
          exact ⟨χ, ⟨hχ, fun c hc => by rw [hempty k c hc, map_zero]⟩, e.symm⟩)
    h (absSurj hf hz.family (C := C) hA p q h) (absInj hf hz.family (C := C) hA p q h)
  refine ⟨D, fun ψ => ?_⟩
  obtain ⟨hc, e⟩ := hD ψ univ isCompact_univ (off_univ R ψ.1)
  have e1 : cap R hf p q h (ι ψ) (hz.family.chain univ isCompact_univ) =
      groupCapAt R π p q (n + 1) h ψ.1 (intCast R (n + 1) z') :=
    cap_eq_groupCapAt R hf h ψ.2.1.1 hz'
  exact ⟨e1 ▸ hc, e.trans (congrArg _ (Subtype.ext
    (congrArg ((supportedComplex R (f ⁻¹' A)).projection.f p) e1)))⟩

end Compact

section Smooth

open SmoothCobordism

theorem isCollaredManifold_range_boundaryParametrization {n : ℕ}
    {B : CompactManifold.{u} (closedModel n)} {V : CompactManifold.{u} (manifoldModel (n + 1))}
    (β : BoundaryParametrization B V) : IsCollaredManifold n (range β.toFun) := by
  have hβ := β.isSmoothEmbedding.isEmbedding
  have hA : IsClosed (range β.toFun) := (isCompact_range hβ.continuous).isClosed
  let eB : B ≃ₜ range β.toFun := hβ.toHomeomorph
  refine ⟨?_, ?_, ?_⟩
  · cases isEmpty_or_nonempty B with
    | inl h =>
      have : IsEmpty (range β.toFun) := ⟨fun a => h.elim (eB.symm a)⟩
      refine ⟨fun p => (p.1 : V), ?_, fun a => this.elim a, ?_⟩
      · refine IsClosedEmbedding.of_continuous_injective_isClosedMap
          (continuous_subtype_val.comp continuous_fst) (fun p => this.elim p.1) (fun s _ => ?_)
        rw [show s = ∅ from eq_empty_of_forall_notMem fun p _ => this.elim p.1, image_empty]
        exact isClosed_empty
      · rw [show {p : range β.toFun × unitInterval | (p.2 : ℝ) < 1} = ∅ from
          eq_empty_of_forall_notMem fun p _ => this.elim p.1, image_empty]
        exact isOpen_empty
    | inr h =>
      obtain ⟨c, hc, h0⟩ := HomotopySphere.exists_collar (n := n) (M := B) (W := V)
        (i := β.toFun) β.isSmoothEmbedding (by rw [β.range_eq])
      let t : unitInterval → EuclideanHalfSpace 1 := fun s => HomotopySphere.halfLine s s.2.1
      have htv : ∀ s : unitInterval, (t s).1 0 = (s : ℝ) := fun _ => rfl
      have htc : Continuous t := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun _ => continuous_subtype_val)) _
      have htinj : Injective t := fun a b hab =>
        Subtype.ext ((htv a).symm.trans ((congrArg (fun v : EuclideanHalfSpace 1 => v.1 0)
          hab).trans (htv b)))
      let c' : range β.toFun × unitInterval → V := fun p => c (eB.symm p.1, t p.2)
      have hcc : Continuous c' := hc.isOpenEmbedding.continuous.comp
        ((eB.symm.continuous.comp continuous_fst).prodMk (htc.comp continuous_snd))
      have hcinj : Injective c' := fun a b hab => by
        have := hc.isOpenEmbedding.injective hab
        exact Prod.ext (eB.symm.injective (congrArg Prod.fst this)) (htinj (congrArg Prod.snd this))
      have : CompactSpace (range β.toFun) := isCompact_iff_compactSpace.mp hA.isCompact
      refine ⟨c', hcc.isClosedEmbedding hcinj, fun a => ?_, ?_⟩
      · have e : t 0 = HomotopySphere.halfLine 0 le_rfl := by
          refine Subtype.ext ?_
          rfl
        change c (eB.symm a, t 0) = a.1
        rw [e, h0]
        exact congrArg Subtype.val (eB.apply_symm_apply a)
      · have e : c' '' {p | (p.2 : ℝ) < 1} =
            c '' (univ ×ˢ {v : EuclideanHalfSpace 1 | v.1 0 < 1}) := by
          refine Subset.antisymm ?_ ?_
          · rintro _ ⟨p, hp, rfl⟩
            exact ⟨(eB.symm p.1, t p.2), ⟨mem_univ _, hp⟩, rfl⟩
          · rintro _ ⟨⟨b, v⟩, ⟨-, hv⟩, rfl⟩
            have hv1 : v.1 0 < 1 := hv
            refine ⟨(eB b, ⟨v.1 0, v.2, hv1.le⟩), hv1, ?_⟩
            have e1 : t ⟨v.1 0, v.2, hv1.le⟩ = v := by
              refine Subtype.ext (PiLp.ext fun i => ?_)
              rw [Fin.fin_one_eq_zero i]
              rfl
            change c (eB.symm (eB b), t _) = c (b, v)
            rw [eB.symm_apply_apply, e1]
        rw [e]
        refine hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod ?_)
        exact isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
          continuous_subtype_val) continuous_const
  · have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    let I := manifoldModel (n + 1)
    let half : OpenPartialHomeomorph (ManifoldHalfSpace (n + 1)) (Fin (n + 1) → ℝ) :=
      { toFun := Subtype.val
        invFun := I.symm
        source := {v | 0 < v.1 0}
        target := {w | 0 < w 0}
        map_source' := fun _ h => h
        map_target' := fun w (hw : 0 < w 0) => by
          have e : (I.symm w).1 = w := I.right_inv (by
            rw [HomotopySphere.range_manifoldModel]
            exact le_of_lt hw)
          change 0 < (I.symm w).1 0
          rw [e]
          exact hw
        left_inv' := fun v _ => I.left_inv v
        right_inv' := fun w (hw : 0 < w 0) => I.right_inv (by
          rw [HomotopySphere.range_manifoldModel]
          exact le_of_lt hw)
        open_source := isOpen_lt continuous_const
          ((continuous_apply 0).comp continuous_subtype_val)
        open_target := isOpen_lt continuous_const (continuous_apply 0)
        continuousOn_toFun := continuous_subtype_val.continuousOn
        continuousOn_invFun := I.continuous_symm.continuousOn }
    let U : TopologicalSpace.Opens V := ⟨(range β.toFun)ᶜ, hA.isOpen_compl⟩
    have hpos : ∀ x : U, 0 < (chartAt (ManifoldHalfSpace (n + 1)) x.1 x.1).1 0 := by
      intro x
      have hx : I.IsInteriorPoint x.1 := by
        rw [I.isInteriorPoint_iff_not_isBoundaryPoint]
        intro hb
        refine x.2 ?_
        rw [β.range_eq]
        exact hb
      have h1 : extChartAt I x.1 x.1 ∈ interior (range I) := hx
      rw [HomotopySphere.range_manifoldModel, HomotopySphere.interior_closedHalfSpace] at h1
      exact h1
    have : Nonempty (ChartedSpace (Fin (n + 1) → ℝ) U) := by
      let ch : U → OpenPartialHomeomorph U (Fin (n + 1) → ℝ) := fun x =>
        ((chartAt (ManifoldHalfSpace (n + 1)) x.1).subtypeRestr ⟨x⟩).trans half
      have hmem : ∀ x, x ∈ (ch x).source := by
        intro x
        rw [OpenPartialHomeomorph.trans_source]
        refine ⟨?_, ?_⟩
        · rw [OpenPartialHomeomorph.subtypeRestr_source]
          exact mem_chart_source _ x.1
        · change 0 < (((chartAt (ManifoldHalfSpace (n + 1)) x.1).subtypeRestr ⟨x⟩) x).1 0
          exact hpos x
      exact ⟨{ atlas := range ch, chartAt := ch, mem_chart_source := hmem,
               chart_mem_atlas := fun x => mem_range_self x }⟩
    exact this
  · let chB : range β.toFun → OpenPartialHomeomorph (range β.toFun) (Fin n → ℝ) := fun a =>
      eB.symm.toOpenPartialHomeomorph.trans (chartAt (Fin n → ℝ) (eB.symm a))
    have hmem : ∀ a, a ∈ (chB a).source := fun a =>
      ⟨mem_univ _, mem_chart_source (Fin n → ℝ) (eB.symm a)⟩
    exact ⟨{ atlas := range chB, chartAt := chB, mem_chart_source := hmem,
             chart_mem_atlas := fun a => mem_range_self a }⟩

end Smooth

end Novikov.LefschetzDuality
