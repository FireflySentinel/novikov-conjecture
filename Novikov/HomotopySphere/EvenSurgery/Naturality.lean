module

public import Novikov.HomotopySphere.EvenSurgery.Orthogonality

@[expose] public section

noncomputable section

open Set Function Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

universe u

theorem exists_cocycle_of_quasiIso {R : Type} [CommRing R]
    {A B : OAI.Topology.SingularHomology.Complex.{u} R} [∀ m, Module.Projective R (A.M m)]
    [∀ m, Module.Projective R (B.M m)] (f : ChainMap A B) (hf : f.QuasiIso) (k : ℕ)
    (ψ : A.M (k + 1) →ₗ[R] R) (hψ : ψ ∘ₗ A.d (k + 1) = 0) :
    ∃ (Φ : B.M (k + 1) →ₗ[R] R) (χ : A.M k →ₗ[R] R),
      Φ ∘ₗ B.d (k + 1) = 0 ∧ Φ ∘ₗ f.f (k + 1) - ψ = χ ∘ₗ A.d k := by
  let dA (m : ℕ) : A.M (m + 1) →ₗ[R] A.M m := A.d m
  let M : ℕ → Type u
    | 0 => B.M 0
    | m + 1 => A.M m × B.M (m + 1)
  let : ∀ m, AddCommGroup (M m) := fun m => by
    cases m with
    | zero => exact inferInstanceAs (AddCommGroup (B.M 0))
    | succ m => exact inferInstanceAs (AddCommGroup (A.M m × B.M (m + 1)))
  let : ∀ m, Module R (M m) := fun m => by
    cases m with
    | zero => exact inferInstanceAs (Module R (B.M 0))
    | succ m => exact inferInstanceAs (Module R (A.M m × B.M (m + 1)))
  let d : ∀ m, M (m + 1) →ₗ[R] M m
    | 0 => (f.f 0).coprod (B.d 0)
    | m + 1 => ((-(A.d m)).comp (LinearMap.fst R _ _)).prod
        ((f.f (m + 1)).coprod (B.d (m + 1)))
  have d_sq : ∀ m x, d m (d (m + 1) x) = 0 := by
    intro m x
    cases m with
    | zero =>
      obtain ⟨a, b⟩ := x
      change f.f 0 (-(A.d 0 a)) + B.d 0 (f.f 1 a + B.d 1 b) = 0
      rw [map_neg, map_add, B.d_sq, add_zero, f.comm, neg_add_cancel]
    | succ m =>
      obtain ⟨a, b⟩ := x
      refine Prod.ext ?_ ?_
      · change -(A.d m (-(A.d (m + 1) a))) = 0
        rw [map_neg, neg_neg, A.d_sq]
      · change f.f (m + 1) (-(A.d (m + 1) a)) + B.d (m + 1) (f.f (m + 2) a + B.d (m + 2) b) = 0
        rw [map_neg, map_add, B.d_sq, add_zero, f.comm, neg_add_cancel]
  let C : OAI.Topology.SingularHomology.Complex.{u} R := { M := M, d := d, d_sq := d_sq }
  have : ∀ m, Module.Projective R (C.M m) := fun m => by
    cases m with
    | zero => exact inferInstanceAs (Module.Projective R (B.M 0))
    | succ m => exact inferInstanceAs (Module.Projective R (A.M m × B.M (m + 1)))
  have surj (m : ℕ) (b : B.M m) (hb : b ∈ B.cycles m) :
      ∃ (a : A.M m) (ha : a ∈ A.cycles m) (w : B.M (m + 1)), f.f m a + B.d m w = b := by
    obtain ⟨x, hx⟩ := (hf m).2 (B.cycleClass b hb)
    obtain ⟨a, ha, rfl⟩ := A.exists_representative m x
    rw [f.homologyMap_cycleClass ha] at hx
    obtain ⟨w, hw⟩ := (B.cycleClass_eq_iff hb (f.maps_cycles ha)).1 hx.symm
    refine ⟨a, ha, w, ?_⟩
    rw [hw]
    exact add_sub_cancel _ _
  have inj (m : ℕ) (a : A.M m) (ha : a ∈ A.cycles m) (h : f.f m a ∈ B.boundaries m) :
      a ∈ A.boundaries m := by
    have h0 : f.homologyMap m (A.cycleClass a ha) = f.homologyMap m 0 := by
      rw [f.homologyMap_cycleClass ha, map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 h
    exact (Submodule.Quotient.mk_eq_zero (A.boundariesInCycles m)).1 ((hf m).1 h0)
  have acyc (m : ℕ) : Subsingleton (C.Homology m) := by
    refine (C.subsingleton_homology_iff m).2 fun z hz => ?_
    cases m with
    | zero =>
      let z' : B.M 0 := z
      obtain ⟨a, -, w, hw⟩ := surj 0 z' (Complex.mem_cycles_zero _ _)
      exact ⟨(a, w), hw⟩
    | succ m =>
      obtain ⟨a, b⟩ := z
      have hz' : d m (a, b) = 0 := (C.mem_cycles_succ m _).1 hz
      have key : a ∈ A.cycles m ∧ f.f m a + B.d m b = 0 := by
        cases m with
        | zero => exact ⟨Complex.mem_cycles_zero _ _, hz'⟩
        | succ m =>
          have h1 := congrArg Prod.fst hz'
          have h2 := congrArg Prod.snd hz'
          change -(A.d m a) = 0 at h1
          exact ⟨(A.mem_cycles_succ m a).2 (neg_eq_zero.1 h1), h2⟩
      obtain ⟨ha, hab⟩ := key
      obtain ⟨a₁, ha₁⟩ := inj m a ha ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hab).symm⟩
      have hcyc : f.f (m + 1) a₁ + b ∈ B.cycles (m + 1) := by
        refine (B.mem_cycles_succ m _).2 ?_
        rw [map_add, ← f.comm, ha₁]
        exact hab
      obtain ⟨a₂, ha₂, w, hw⟩ := surj (m + 1) _ hcyc
      have ha₂' : A.d m a₂ = 0 := (A.mem_cycles_succ m a₂).1 ha₂
      refine ⟨(a₂ - a₁, w), Prod.ext ?_ ?_⟩
      · change -(A.d m (a₂ - a₁)) = a
        rw [map_sub, ha₂', zero_sub, neg_neg, ha₁]
      · change f.f (m + 1) (a₂ - a₁) + B.d (m + 1) w = b
        rw [map_sub, sub_add_eq_add_sub, hw, add_sub_cancel_left]
  have h0 : Module.Projective R (C.Homology 0) := by
    have := acyc 0
    infer_instance
  obtain ⟨r, hr⟩ := exists_retraction_boundaries C (k + 2) h0 (fun i _ _ => acyc i) (k + 1)
    (by omega)
  have : Module.Projective R (C.boundaries (k + 1)) :=
    Module.Projective.of_split (C.boundaries (k + 1)).subtype r (LinearMap.ext hr)
  let θ : C.M (k + 2) →ₗ[R] R := ψ.comp (LinearMap.fst R (A.M (k + 1)) (B.M (k + 2)))
  have hθ (x : C.M (k + 3)) : θ (C.d (k + 2) x) = 0 := by
    obtain ⟨a, b⟩ := x
    change ψ (-(A.d (k + 1) a)) = 0
    rw [map_neg, neg_eq_zero]
    exact LinearMap.congr_fun hψ a
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (C.d (k + 1)).rangeRestrict LinearMap.id
    (C.d (k + 1)).surjective_rangeRestrict
  have hs' (y : C.boundaries (k + 1)) : C.d (k + 1) (s y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  let η : C.M (k + 1) →ₗ[R] R := θ ∘ₗ s ∘ₗ r
  have hη (x : C.M (k + 2)) : η (C.d (k + 1) x) = θ x := by
    have hmem : C.d (k + 1) x ∈ C.boundaries (k + 1) := ⟨x, rfl⟩
    have hr' : r (C.d (k + 1) x) = ⟨_, hmem⟩ := hr ⟨_, hmem⟩
    change θ (s (r (C.d (k + 1) x))) = θ x
    rw [hr']
    have hdiff : s ⟨_, hmem⟩ - x ∈ C.cycles (k + 2) := by
      refine (C.mem_cycles_succ (k + 1) _).2 ?_
      rw [map_sub, hs', sub_self]
    obtain ⟨y, hy⟩ := (C.subsingleton_homology_iff (k + 2)).1 (acyc (k + 2)) hdiff
    rw [← sub_eq_zero, ← map_sub, ← hy]
    exact hθ y
  let Φ : B.M (k + 1) →ₗ[R] R := η ∘ₗ LinearMap.inr R (A.M k) (B.M (k + 1))
  let η₁ : A.M k →ₗ[R] R := η ∘ₗ LinearMap.inl R (A.M k) (B.M (k + 1))
  have split (a : A.M k) (b : B.M (k + 1)) : η (a, b) = η₁ a + Φ b := by
    change η (a, b) = η (a, 0) + η (0, b)
    exact (congrArg η (Prod.ext (add_zero a).symm (zero_add b).symm)).trans
      (map_add η (show M (k + 1) from (a, 0)) (show M (k + 1) from (0, b)))
  refine ⟨Φ, η₁, LinearMap.ext fun b => ?_, LinearMap.ext fun a => ?_⟩
  · have h := hη (0, b)
    have e : C.d (k + 1) (0, b) = (0, B.d (k + 1) b) := by
      refine Prod.ext ?_ ?_
      · change -(A.d k 0) = 0
        rw [map_zero, neg_zero]
      · change f.f (k + 1) 0 + B.d (k + 1) b = B.d (k + 1) b
        rw [map_zero, zero_add]
    rw [e] at h
    change η (0, B.d (k + 1) b) = 0
    rw [h]
    change ψ 0 = 0
    exact map_zero ψ
  · have h := hη (a, 0)
    have e : C.d (k + 1) (a, 0) = (-(A.d k a), f.f (k + 1) a) := by
      refine Prod.ext rfl ?_
      change f.f (k + 1) a + B.d (k + 1) 0 = f.f (k + 1) a
      rw [map_zero, add_zero]
    rw [e, split, map_neg] at h
    change -(η₁ (A.d k a)) + Φ (f.f (k + 1) a) = ψ a at h
    change Φ (f.f (k + 1) a) - ψ a = η₁ (A.d k a)
    rw [← h]
    ring

theorem projective_relative {R : Type} [CommRing R] {X : Type u} [TopologicalSpace X]
    (S : Set X) (m : ℕ) : Module.Projective R ((Relative.complex R S).M m) := by
  let T : Set (SingularSimplex X m) := {σ | ∀ t, σ t ∈ S}
  let p : Chains R X m →ₗ[R] ((Tᶜ : Set (SingularSimplex X m)) →₀ R) :=
    Finsupp.lcomapDomain Subtype.val Subtype.val_injective
  have hp : supportedIn R S m ≤ LinearMap.ker p := by
    intro c hc
    have hc' : (c.support : Set (SingularSimplex X m)) ⊆ T := (Finsupp.mem_supported R c).1 hc
    refine LinearMap.mem_ker.2 (Finsupp.ext fun σ => ?_)
    change c σ.1 = 0
    exact Finsupp.notMem_support_iff.1 fun hσ => σ.2 (hc' (Finset.mem_coe.2 hσ))
  let i : ((Tᶜ : Set (SingularSimplex X m)) →₀ R) →ₗ[R] Chains R X m ⧸ supportedIn R S m :=
    (supportedIn R S m).mkQ ∘ₗ Finsupp.lmapDomain R R Subtype.val
  let q : Chains R X m ⧸ supportedIn R S m →ₗ[R] ((Tᶜ : Set (SingularSimplex X m)) →₀ R) :=
    (supportedIn R S m).liftQ p hp
  have hiq : i ∘ₗ q = LinearMap.id := by
    classical
    refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
    refine (Submodule.Quotient.eq _).2 ((Finsupp.mem_supported R _).2 fun σ hσ => ?_)
    by_contra hT
    refine Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hσ) ?_
    change (Finsupp.mapDomain Subtype.val (p c) - c) σ = 0
    have e : Finsupp.mapDomain Subtype.val (p c) σ = c σ :=
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective (p c)
        (⟨σ, hT⟩ : (Tᶜ : Set (SingularSimplex X m)))
    rw [Finsupp.sub_apply, e, sub_self]
  change Module.Projective R (Chains R X m ⧸ supportedIn R S m)
  exact Module.Projective.of_split q i hiq

theorem exists_cocycle_of_relative_quasiIso {R : Type} [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}
    (f : ChainMap (Relative.complex R S) (Relative.complex R T)) (hf : f.QuasiIso) (k : ℕ)
    (ψ : (Relative.complex R S).M (k + 1) →ₗ[R] R)
    (hψ : ψ ∘ₗ (Relative.complex R S).d (k + 1) = 0) :
    ∃ (Φ : (Relative.complex R T).M (k + 1) →ₗ[R] R) (χ : (Relative.complex R S).M k →ₗ[R] R),
      Φ ∘ₗ (Relative.complex R T).d (k + 1) = 0 ∧
        Φ ∘ₗ f.f (k + 1) - ψ = χ ∘ₗ (Relative.complex R S).d k := by
  have : ∀ m, Module.Projective R ((Relative.complex R S).M m) := projective_relative S
  have : ∀ m, Module.Projective R ((Relative.complex R T).M m) := projective_relative T
  exact exists_cocycle_of_quasiIso f hf k ψ hψ

theorem exists_extension_compact {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {j : C(X, Y)} (hj : IsOpenEmbedding j) {K : Set X} (hK : IsCompact K) (k : ℕ)
    (ψ : LefschetzDuality.Cochain ℤ X (k + 1)) (hψ : coboundary ℤ (k + 1) ψ = 0)
    (hψK : ∀ c ∈ supportedIn ℤ Kᶜ (k + 1), ψ c = 0) :
    ∃ (Φ : LefschetzDuality.Cochain ℤ Y (k + 1)) (χ : LefschetzDuality.Cochain ℤ X k),
      coboundary ℤ (k + 1) Φ = 0 ∧ (∀ c ∈ supportedIn ℤ (j '' K)ᶜ (k + 1), Φ c = 0) ∧
      (∀ c ∈ supportedIn ℤ Kᶜ k, χ c = 0) ∧
      Φ ∘ₗ push ℤ j (k + 1) - ψ = coboundary ℤ k χ := by
  have hpre : j ⁻¹' (j '' K)ᶜ = Kᶜ := by
    rw [preimage_compl, preimage_image_eq K hj.injective]
  have hopen : IsOpen (j '' K)ᶜ := (hK.image j.continuous).isClosed.isOpen_compl
  have hcover : range j ∪ (j '' K)ᶜ = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ j '' K
    · exact Or.inl (image_subset_range _ _ hy)
    · exact Or.inr hy
  have hm : MapsTo j Kᶜ (j '' K)ᶜ := fun x hx h => hx (hj.injective.mem_set_image.1 h)
  have hq : (Relative.inducedMap ℤ Kᶜ (j '' K)ᶜ j hm).QuasiIso := by
    have h : ∀ (T : Set X), T = j ⁻¹' (j '' K)ᶜ → ∀ hm : MapsTo j T (j '' K)ᶜ,
        (Relative.inducedMap ℤ T (j '' K)ᶜ j hm).QuasiIso := by
      rintro T rfl hm
      exact Relative.excision ℤ j hopen hj hcover
    exact h _ hpre.symm hm
  let ψr : (Relative.complex ℤ (Kᶜ : Set X)).M (k + 1) →ₗ[ℤ] ℤ :=
    (supportedIn ℤ (Kᶜ : Set X) (k + 1)).liftQ ψ fun c hc => LinearMap.mem_ker.2 (hψK c hc)
  have hψr : ψr ∘ₗ (Relative.complex ℤ (Kᶜ : Set X)).d (k + 1) = 0 := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
    exact LinearMap.congr_fun hψ c
  obtain ⟨Φr, χr, hΦ, hχ⟩ := exists_cocycle_of_relative_quasiIso _ hq k ψr hψr
  let Φ : LefschetzDuality.Cochain ℤ Y (k + 1) :=
    Φr ∘ₗ (supportedIn ℤ (j '' K)ᶜ (k + 1)).mkQ
  let χ : LefschetzDuality.Cochain ℤ X k := χr ∘ₗ (supportedIn ℤ (Kᶜ : Set X) k).mkQ
  refine ⟨Φ, χ, LinearMap.ext fun c => ?_, fun c hc => ?_, fun c hc => ?_,
    LinearMap.ext fun c => ?_⟩
  · exact LinearMap.congr_fun hΦ ((supportedIn ℤ (j '' K)ᶜ (k + 2)).mkQ c)
  · change Φr (Submodule.Quotient.mk c) = 0
    have h0 : (Submodule.Quotient.mk c : Chains ℤ Y (k + 1) ⧸ supportedIn ℤ (j '' K)ᶜ (k + 1)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hc
    exact (congrArg Φr h0).trans (map_zero Φr)
  · change χr (Submodule.Quotient.mk c) = 0
    have h0 : (Submodule.Quotient.mk c : Chains ℤ X k ⧸ supportedIn ℤ (Kᶜ : Set X) k) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hc
    exact (congrArg χr h0).trans (map_zero χr)
  · exact LinearMap.congr_fun hχ ((supportedIn ℤ (Kᶜ : Set X) (k + 1)).mkQ c)

namespace Filling

variable {n k : ℕ} {M : OrientedHomotopySphere.{u} n}

theorem exists_related_of_family (F : Filling k M) (hk : 3 ≤ k) (h : k + k = n + 1)
    {X : Type u} [TopologicalSpace X] [T2Space X]
    (μ : FundamentalFamily (∅ : Set X) n) {j : C(X, F.total)} (hj : IsOpenEmbedding j)
    (hμ : ∀ (K : Set X) (hK : IsCompact K), ∃ w,
      push ℤ j (n + 1) (μ.chain K hK) - F.chain - Chains.boundary ℤ (n + 1) w ∈
        supportedIn ℤ (j '' K)ᶜ (n + 1))
    (φ : compactCocycles ℤ (∅ : Set X) k) (D : CompactCohomology ℤ (∅ : Set X) k ≃ₗ[ℤ] Homology ℤ X k)
    (hD : ∀ (ψ : compactCocycles ℤ (∅ : Set X) k) (K : Set X) (hK : IsCompact K),
      (∀ c ∈ supportedIn ℤ Kᶜ k, ψ.1 c = 0) →
        ∃ hc : capAt ℤ k k (n + 1) h ψ.1 (intCast ℤ (n + 1) (μ.chain K hK)) ∈
            (singularComplex ℤ X).cycles k,
          D (compactClass ℤ ψ) = (singularComplex ℤ X).cycleClass _ hc) :
    ∃ (K : Set X) (Φ : compactCocycles ℤ (∅ : Set F.total) k)
      (x : (singularComplex ℤ F.total).cycles k), IsCompact K ∧
      (∀ c ∈ supportedIn ℤ (j '' K)ᶜ k, Φ.1 c = 0) ∧ F.Related h x Φ ∧
      (singularComplex ℤ F.total).cycleClass x.1 x.2 =
        Homology.map ℤ j k (D (compactClass ℤ φ)) ∧
      ∀ w : (singularComplex ℤ X).cycles k, Φ.1 (push ℤ j k w.1) = φ.1 w.1 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have cast {Z : Type u} [TopologicalSpace Z] (m : ℕ) (a : Chains ℤ Z m) :
      intCast ℤ m a = a := Finsupp.ext fun _ => rfl
  obtain ⟨K, hK, hφK⟩ := φ.2.1.2
  have hφ : coboundary ℤ (i + 1) φ.1 = 0 := LinearMap.mem_ker.1 φ.2.2
  obtain ⟨Φ, χ, hΦ, hΦK, hχK, hdiff⟩ := exists_extension_compact hj hK i φ.1 hφ hφK
  let ψ : LefschetzDuality.Cochain ℤ X (i + 1) := Φ ∘ₗ push ℤ j (i + 1)
  have hψ : ψ = φ.1 + coboundary ℤ i χ := by
    rw [← hdiff]
    exact (add_sub_cancel _ _).symm
  have hmaps : MapsTo j Kᶜ (j '' K)ᶜ := fun x hx hm => hx (hj.injective.mem_set_image.1 hm)
  have hψK : ∀ c ∈ supportedIn ℤ Kᶜ (i + 1), ψ c = 0 := fun c hc =>
    hΦK _ (push_supportedIn ℤ j hmaps (i + 1) hc)
  have hψc : ψ ∈ compactCocycles ℤ (∅ : Set X) (i + 1) := by
    refine ⟨⟨fun c hc => ?_, K, hK, hψK⟩, LinearMap.mem_ker.2 (LinearMap.ext fun c => ?_)⟩
    · rw [supportedIn_empty_eq_bot, Submodule.mem_bot] at hc
      rw [hc, map_zero]
    · change Φ (push ℤ j (i + 1) (Chains.boundary ℤ (i + 1) c)) = 0
      rw [push_boundary]
      exact LinearMap.congr_fun hΦ _
  have hclass : compactClass ℤ (⟨ψ, hψc⟩ : compactCocycles ℤ (∅ : Set X) (i + 1)) =
      compactClass ℤ φ := by
    refine (Submodule.Quotient.eq _).2 ?_
    change ψ - φ.1 ∈ compactCoboundaries ℤ (∅ : Set X) (i + 1)
    refine ⟨χ, ⟨fun c hc => ?_, K, hK, hχK⟩, ?_⟩
    · rw [supportedIn_empty_eq_bot, Submodule.mem_bot] at hc
      rw [hc, map_zero]
    · rw [hψ, add_sub_cancel_left]
  obtain ⟨hzc, hzD⟩ := hD ⟨ψ, hψc⟩ K hK hψK
  simp only [cast] at hzc hzD
  set zX := capAt ℤ (i + 1) (i + 1) (n + 1) h ψ (μ.chain K hK) with hzX
  have hwc : push ℤ j (i + 1) zX ∈ (singularComplex ℤ F.total).cycles (i + 1) :=
    (inducedMap ℤ j).maps_cycles hzc
  have e1 : Homology.map ℤ j (i + 1) ((singularComplex ℤ X).cycleClass zX hzc) =
      (singularComplex ℤ F.total).cycleClass (push ℤ j (i + 1) zX) hwc :=
    (inducedMap ℤ j).homologyMap_cycleClass hzc
  have hΦc : Φ ∈ compactCocycles ℤ (∅ : Set F.total) (i + 1) := by
    refine ⟨by rw [compactCochains_empty]; exact Submodule.mem_top, LinearMap.mem_ker.2 hΦ⟩
  obtain ⟨a, ha⟩ := hμ K hK
  obtain ⟨r, hr, hra⟩ : ∃ r ∈ supportedIn ℤ (j '' K)ᶜ (n + 1),
      F.chain = push ℤ j (n + 1) (μ.chain K hK) - Chains.boundary ℤ (n + 1) a - r :=
    ⟨_, ha, by abel⟩
  obtain ⟨b, hb⟩ := exists_boundary_capAt_boundary (i + 1) (i + 1) (n + 1) h Φ hΦ a
  have hcap : capAt ℤ (i + 1) (i + 1) (n + 1) h Φ F.chain =
      push ℤ j (i + 1) zX - Chains.boundary ℤ (i + 1) b := by
    have h0 : capAt ℤ (i + 1) (i + 1) (n + 1) h Φ r = 0 :=
      cap_eq_zero (j '' K)ᶜ (i + 1) (i + 1) (n + 1) h Φ hΦK r hr
    rw [hra, map_sub, map_sub, h0, sub_zero, hb, cap_push]
  have hrel : F.Related h ⟨push ℤ j (i + 1) zX, hwc⟩ ⟨Φ, hΦc⟩ := by
    have hx' := (supportedComplex ℤ (range F.boundaryMap)).projection.maps_cycles hwc
    set π := (supportedComplex ℤ (range F.boundaryMap)).projection with hπ
    have he : π.f (i + 1) (capAt ℤ (i + 1) (i + 1) (n + 1) h Φ
          (intCast ℤ (n + 1) F.chain)) = π.f (i + 1) (push ℤ j (i + 1) zX) -
        (Relative.complex ℤ (range F.boundaryMap)).d (i + 1) (π.f (i + 2) b) := by
      rw [cast, hcap]
      exact (LinearMap.map_sub (π.f (i + 1)) _ _).trans (congrArg _ (π.comm (i + 1) b))
    have hbd : (Relative.complex ℤ (range F.boundaryMap)).d (i + 1) (π.f (i + 2) b) ∈
        (Relative.complex ℤ (range F.boundaryMap)).boundaries (i + 1) := ⟨_, rfl⟩
    have hc' : π.f (i + 1) (capAt ℤ (i + 1) (i + 1) (n + 1) h Φ (intCast ℤ (n + 1) F.chain)) ∈
        (Relative.complex ℤ (range F.boundaryMap)).cycles (i + 1) := by
      rw [he]
      exact sub_mem hx' ((Relative.complex ℤ (range F.boundaryMap)).boundaries_le_cycles _ hbd)
    refine ⟨hx', hc', ?_⟩
    refine ((Relative.complex ℤ (range F.boundaryMap)).cycleClass_eq_iff hx' hc').2 ?_
    rw [he, sub_sub_cancel]
    exact hbd
  refine ⟨K, ⟨Φ, hΦc⟩, ⟨_, hwc⟩, hK, hΦK, hrel, ?_, fun w => ?_⟩
  · rw [← hclass, hzD]
    exact e1.symm
  · let w₁ : Chains ℤ X (i + 1) := w.1
    change ψ w₁ = φ.1 w₁
    have hw0 : Chains.boundary ℤ i w₁ = 0 := ((singularComplex ℤ X).mem_cycles_succ i _).1 w.2
    rw [hψ, LinearMap.add_apply]
    change φ.1 w₁ + χ (Chains.boundary ℤ i w₁) = φ.1 w₁
    rw [hw0, map_zero, add_zero]

theorem form_map_of_family (F : Filling k M) (hk : 3 ≤ k) (h : k + k = n + 1) {X : Type u}
    [TopologicalSpace X] [T2Space X]
    (μ : FundamentalFamily (∅ : Set X) n) {j : C(X, F.total)} (hj : IsOpenEmbedding j)
    (hμ : ∀ (K : Set X) (hK : IsCompact K), ∃ w,
      push ℤ j (n + 1) (μ.chain K hK) - F.chain - Chains.boundary ℤ (n + 1) w ∈
        supportedIn ℤ (j '' K)ᶜ (n + 1))
    (φ : compactCocycles ℤ (∅ : Set X) k) (D : CompactCohomology ℤ (∅ : Set X) k ≃ₗ[ℤ] Homology ℤ X k)
    (hD : ∀ (ψ : compactCocycles ℤ (∅ : Set X) k) (K : Set X) (hK : IsCompact K),
      (∀ c ∈ supportedIn ℤ Kᶜ k, ψ.1 c = 0) →
        ∃ hc : capAt ℤ k k (n + 1) h ψ.1 (intCast ℤ (n + 1) (μ.chain K hK)) ∈
            (singularComplex ℤ X).cycles k,
          D (compactClass ℤ ψ) = (singularComplex ℤ X).cycleClass _ hc)
    (w : (singularComplex ℤ X).cycles k) :
    F.form (Homology.map ℤ j k (D (compactClass ℤ φ)))
      (Homology.map ℤ j k ((singularComplex ℤ X).cycleClass w.1 w.2)) = φ.1 w.1 := by
  obtain ⟨-, Φ, x, -, -, hrel, hx, hΦ⟩ := F.exists_related_of_family hk h μ hj hμ φ D hD
  have hyc : push ℤ j k w.1 ∈ (singularComplex ℤ F.total).cycles k :=
    (inducedMap ℤ j).maps_cycles w.2
  have e : Homology.map ℤ j k ((singularComplex ℤ X).cycleClass w.1 w.2) =
      (singularComplex ℤ F.total).cycleClass (push ℤ j k w.1) hyc :=
    (inducedMap ℤ j).homologyMap_cycleClass w.2
  rw [← hx, e]
  exact (F.form_of_related hk h hrel ⟨push ℤ j k w.1, hyc⟩).trans (hΦ w)

theorem form_map_eq_form_map (F : Filling k M) {M' : OrientedHomotopySphere.{u} n}
    (F' : Filling k M') (hk : 3 ≤ k) (h : k + k = n + 1) {X : Type u} [TopologicalSpace X]
    [T2Space X] (hcol : IsCollaredManifold n (∅ : Set X)) (μ : FundamentalFamily (∅ : Set X) n)
    {j : C(X, F.total)} (hj : IsOpenEmbedding j) {j' : C(X, F'.total)} (hj' : IsOpenEmbedding j')
    (hμ : ∀ (K : Set X) (hK : IsCompact K), ∃ w,
      push ℤ j (n + 1) (μ.chain K hK) - F.chain - Chains.boundary ℤ (n + 1) w ∈
        supportedIn ℤ (j '' K)ᶜ (n + 1))
    (hμ' : ∀ (K : Set X) (hK : IsCompact K), ∃ w,
      push ℤ j' (n + 1) (μ.chain K hK) - F'.chain - Chains.boundary ℤ (n + 1) w ∈
        supportedIn ℤ (j' '' K)ᶜ (n + 1))
    (z w : Homology ℤ X k) :
    F.form (Homology.map ℤ j k z) (Homology.map ℤ j k w) =
      F'.form (Homology.map ℤ j' k z) (Homology.map ℤ j' k w) := by
  obtain ⟨D, hD⟩ := exists_relativeDuality ℤ hcol μ k k h
  obtain ⟨φ, hφ⟩ : ∃ φ : compactCocycles ℤ (∅ : Set X) k, compactClass ℤ φ = D.symm z :=
    Submodule.Quotient.mk_surjective _ _
  have hz : D (compactClass ℤ φ) = z := by rw [hφ, D.apply_symm_apply]
  obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ X).exists_representative k w
  rw [← hz]
  exact (F.form_map_of_family hk h μ hj hμ φ D hD ⟨c, hc⟩).trans
    (F'.form_map_of_family hk h μ hj' hμ' φ D hD ⟨c, hc⟩).symm

end Filling

end Novikov.HomotopySphere.EvenSurgery
