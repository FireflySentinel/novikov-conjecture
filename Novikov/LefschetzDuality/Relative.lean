module

public import Novikov.LefschetzDuality.Collar

@[expose] public section

noncomputable section

open Set Function Topology unitInterval OAI.Topology.SingularHomology
open OAI.Topology.SingularHomology.Chains OAI.Topology.SingularHomology.BarycentricSubdivision

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

section General

variable (R : Type v) [CommRing R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

lemma supportedIn_union_of_preimage {j : C(X, Y)} (hj : IsEmbedding j) {S T : Set Y}
    {c : Chains R X n} (h : push R j n c ∈ supportedIn R S n ⊔ supportedIn R T n) :
    c ∈ supportedIn R (j ⁻¹' S) n ⊔ supportedIn R (j ⁻¹' T) n := by
  have e : ∀ S T : Set Y, supportedIn R S n ⊔ supportedIn R T n =
      Finsupp.supported R R (simplicesIn S n ∪ simplicesIn T n) :=
    fun _ _ => (Finsupp.supported_union _ _).symm
  have e' : ∀ S T : Set X, supportedIn R S n ⊔ supportedIn R T n =
      Finsupp.supported R R (simplicesIn S n ∪ simplicesIn T n) :=
    fun _ _ => (Finsupp.supported_union _ _).symm
  rw [e] at h
  rw [e']
  have hinj : Injective fun τ : SingularSimplex X n => j.comp τ := fun a b hab =>
    ContinuousMap.ext fun t => hj.injective (DFunLike.congr_fun hab t)
  have hp : push R j n c = Finsupp.mapDomain (fun τ => j.comp τ) c := by
    refine DFunLike.congr_fun (show push R j n =
      Finsupp.lmapDomain R R (fun τ => j.comp τ) from hom_ext fun τ => ?_) c
    rw [push_generator]
    exact (Finsupp.mapDomain_single).symm
  rw [hp, Finsupp.mem_supported] at h
  rw [Finsupp.mem_supported]
  intro τ hτ
  have : j.comp τ ∈ (Finsupp.mapDomain (fun τ => j.comp τ) c).support := by
    rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply_of_injective hinj]
    exact Finsupp.mem_support_iff.mp hτ
  exact h this

lemma localGenerator_congr {Y : Type*} [TopologicalSpace Y] {x : Y} {z z' : Chains ℤ Y n}
    (h : z - z' ∈ LinearMap.range (boundary ℤ n) ⊔ supportedIn ℤ ({x}ᶜ : Set Y) n)
    (hg : IsLocalGenerator n x z') : IsLocalGenerator n x z := by
  obtain ⟨hz', ε, hε⟩ := hg
  obtain ⟨b, ⟨y, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.mp h
  have h1 : (supportedComplex ℤ ({x}ᶜ : Set Y)).projection.f n (z - z') ∈
      (Relative.complex ℤ ({x}ᶜ : Set Y)).boundaries n := by
    refine (Subcomplex.projection_mem_boundaries _).mpr ⟨y, ?_⟩
    change z - z' - boundary ℤ n y ∈ supportedIn ℤ ({x}ᶜ : Set Y) n
    rw [← he, add_sub_cancel_left]
    exact hs
  have e : (supportedComplex ℤ ({x}ᶜ : Set Y)).projection.f n (z - z') =
      (supportedComplex ℤ ({x}ᶜ : Set Y)).projection.f n z -
        (supportedComplex ℤ ({x}ᶜ : Set Y)).projection.f n z' := map_sub _ _ _
  have hz : (supportedComplex ℤ ({x}ᶜ : Set Y)).projection.f n z ∈
      (Relative.complex ℤ ({x}ᶜ : Set Y)).cycles n := by
    have := add_mem ((Relative.complex ℤ ({x}ᶜ : Set Y)).boundaries_le_cycles n h1) hz'
    rwa [e, sub_add_cancel] at this
  refine ⟨hz, ε, ?_⟩
  have h2 : (Relative.complex ℤ ({x}ᶜ : Set Y)).cycleClass _ hz =
      (Relative.complex ℤ ({x}ᶜ : Set Y)).cycleClass _ hz' :=
    ((Relative.complex ℤ ({x}ᶜ : Set Y)).cycleClass_eq_iff hz hz').mpr (e ▸ h1)
  rw [h2]
  exact hε

lemma localGenerator_push {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {j : C(X, Y)} (hj : IsOpenEmbedding j) {x : X} {z : Chains ℤ X n}
    (hz : (supportedComplex ℤ ({x}ᶜ : Set X)).projection.f n z ∈
      (Relative.complex ℤ ({x}ᶜ : Set X)).cycles n) :
    IsLocalGenerator n x z ↔ IsLocalGenerator n (j x) (push ℤ j n z) := by
  have hq : ∀ (T : Set X), T = j ⁻¹' {j x}ᶜ → ∀ hm : MapsTo j T ({j x}ᶜ : Set Y),
      (Relative.inducedMap ℤ T ({j x}ᶜ : Set Y) j hm).QuasiIso := by
    rintro T rfl hm
    refine Relative.excision ℤ j isOpen_compl_singleton hj ?_
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y = j x
    · exact Or.inl ⟨x, hy.symm⟩
    · exact Or.inr hy
  have hT : ({x}ᶜ : Set X) = j ⁻¹' {j x}ᶜ := by
    ext y
    exact ⟨fun hy h => hy (hj.injective h), fun hy h => hy (congrArg j h)⟩
  have hm : MapsTo j ({x}ᶜ : Set X) ({j x}ᶜ : Set Y) := fun y hy h => hy (hj.injective h)
  set ρ := Relative.inducedMap ℤ ({x}ᶜ : Set X) ({j x}ᶜ : Set Y) j hm with hρ
  have hρq : ρ.QuasiIso := hq _ hT hm
  have hρz : ρ.f n ((supportedComplex ℤ ({x}ᶜ : Set X)).projection.f n z) =
      (supportedComplex ℤ ({j x}ᶜ : Set Y)).projection.f n (push ℤ j n z) := rfl
  have hz' : (supportedComplex ℤ ({j x}ᶜ : Set Y)).projection.f n (push ℤ j n z) ∈
      (Relative.complex ℤ ({j x}ᶜ : Set Y)).cycles n := by
    rw [← hρz]
    exact ρ.maps_cycles hz
  have e1 : ρ.homologyMap n ((Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass _ hz) =
      (Relative.complex ℤ ({j x}ᶜ : Set Y)).cycleClass _ hz' := by
    rw [ρ.homologyMap_cycleClass]
    change (Relative.complex ℤ ({j x}ᶜ : Set Y)).quotientMap n _ =
      (Relative.complex ℤ ({j x}ᶜ : Set Y)).quotientMap n _
    exact congrArg _ (Subtype.ext hρz)
  constructor
  · rintro ⟨_, ε, hε⟩
    refine ⟨hz', (ρ.homologyEquiv hρq n).symm.trans ε, ?_⟩
    have : (ρ.homologyEquiv hρq n).symm ((Relative.complex ℤ ({j x}ᶜ : Set Y)).cycleClass _ hz') =
        (Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass _ hz := by
      rw [LinearEquiv.symm_apply_eq]
      exact e1.symm
    change ε ((ρ.homologyEquiv hρq n).symm _) = 1
    rw [this]
    exact hε
  · rintro ⟨_, ε, hε⟩
    refine ⟨hz, (ρ.homologyEquiv hρq n).trans ε, ?_⟩
    change ε (ρ.homologyMap n _) = 1
    rw [e1]
    exact hε

end General

section Naturality

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E M E' M' : Type u}
  [TopologicalSpace E] [TopologicalSpace M] [TopologicalSpace E'] [TopologicalSpace M']
  [MulAction π E] [ContinuousConstSMul π E] [MulAction π E'] [ContinuousConstSMul π E']
  {f : C(E, M)} {f' : C(E', M')} (hf : IsQuotientCoveringMap f π)
  (hf' : IsQuotientCoveringMap f' π) (i : C(E', E)) (j : C(M', M))
  (hi : ∀ (g : π) x, i (g • x) = g • i x) (hij : f.comp i = j.comp f') {p q n : ℕ}

include hi in
lemma push_translate_equivariant (g : π) (c : Chains R E' q) :
    push R i q (push R (translate π g) q c) = push R (translate π g) q (push R i q c) := by
  rw [push_comp, push_comp]
  refine DFunLike.congr_fun (congrArg (fun k => push R k q) ?_) c
  exact ContinuousMap.ext fun x => hi g x

include hi in
lemma equivariant_comp_push {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) : IsEquivariantCochain (ψ.comp (push R i q)) := fun g c => by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, push_translate_equivariant i hi, hψ]

include hi in
lemma groupCapAt_natural (h : p + q = n) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π)
    (c : Chains R E' n) :
    push R i p (groupCapAt R π p q n h (ψ.comp (push R i q)) c) =
      groupCapAt R π p q n h ψ (push R i n c) := by
  refine DFunLike.congr_fun (show (push R i p).comp (groupCapAt R π p q n h (ψ.comp (push R i q))) =
    (groupCapAt R π p q n h ψ).comp (push R i n) from hom_ext fun τ => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator, groupCapAt_generator,
    groupCapAt_generator, LinearMap.comp_apply, push_generator, ← ContinuousMap.comp_assoc]
  have hd : ∀ (a : MonoidAlgebra R π) (x : Chains R E' p),
      push R i p (deckSum R π p a x) = deckSum R π p a (push R i p x) := by
    intro a x
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
    | single g r =>
      rw [deckSum_single, deckSum_single, map_smul, push_translate_equivariant i hi]
  rw [hd, push_generator]
  rfl

include hi hij in
lemma baseCap_natural (h : p + q = n) {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (c : Chains R M' n) :
    push R i p (baseCap hf' p q n h (ψ.comp (push R i q)) c) =
      baseCap hf p q n h ψ (push R j n c) := by
  obtain ⟨c', rfl⟩ := push_surjective (R := R) hf' n c
  rw [baseCap_push hf' h (equivariant_comp_push i hi hψ), groupCapAt_natural i hi,
    push_comp, ← hij, ← push_comp, baseCap_push hf h hψ]

end Naturality

section Relative

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E X : Type u} [TopologicalSpace E]
  [TopologicalSpace X] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, X)}
  (hf : IsQuotientCoveringMap f π) {A : Set X} {n p q : ℕ} (μ : FundamentalFamily A n)

variable (π f A) in
structure RelCochain {q : ℕ} (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) : Prop where
  equivariant : IsEquivariantCochain ψ
  vanishes : ∀ c ∈ supportedIn R (f ⁻¹' A) q, ψ c = 0
  compact : ∃ K, IsCompact K ∧ Off f K ψ

variable (π f A) in
def RelCobound : (q : ℕ) → (Chains R E q →ₗ[R] MonoidAlgebra R π) → Prop
  | 0, ψ => ψ = 0
  | k + 1, ψ => ∃ χ : Chains R E k →ₗ[R] MonoidAlgebra R π,
      RelCochain π f A χ ∧ ψ = χ.comp (boundary R k)

def RelSurj (p q : ℕ) (h : p + q = n + 1) : Prop :=
  ∀ c : Chains R E p, c ∈ (singularComplex R E).cycles p →
    ∃ ψ : Chains R E q →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain ψ ∧ IsCocycle ψ ∧
      (∀ x ∈ supportedIn R (f ⁻¹' A) q, ψ x = 0) ∧
      ∃ (K : Set X) (hK : IsCompact K), Off f K ψ ∧
        Bounds R f univ p (c - cap R hf p q h ψ (μ.chain K hK))

def RelInj (p q : ℕ) (h : p + q = n + 1) : Prop :=
  ∀ (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) (K : Set X) (hK : IsCompact K),
    IsEquivariantCochain ψ → IsCocycle ψ → (∀ x ∈ supportedIn R (f ⁻¹' A) q, ψ x = 0) →
    Off f K ψ → Bounds R f univ p (cap R hf p q h ψ (μ.chain K hK)) → RelCobound π f A q ψ

lemma cap_congr (h : p + q = n + 1) {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (hc : IsCocycle ψ)
    (hA : ∀ x ∈ supportedIn R (f ⁻¹' A) q, ψ x = 0) {K : Set X} (ho : Off f K ψ)
    {z z' : Chains ℤ X (n + 1)}
    (hz : z - z' ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ A (n + 1) ⊔
      supportedIn ℤ Kᶜ (n + 1)) :
    Bounds R f univ p (cap R hf p q h ψ z - cap R hf p q h ψ z') := by
  obtain ⟨b, hb, s, hs, he⟩ := Submodule.mem_sup.mp hz
  obtain ⟨d, ⟨y, rfl⟩, a, ha, hda⟩ := Submodule.mem_sup.mp hb
  have e : z = z' + boundary ℤ (n + 1) y + a + s := by
    rw [eq_add_of_sub_eq' he.symm, ← hda]
    abel
  have h0 : cap R hf p q h ψ a = 0 := baseCap_eq_zero hf h hA (intCast_supported R ha)
  have h1 : cap R hf p q h ψ s = 0 := cap_off hf h ho hs
  rw [e, cap_add_chain, cap_add_chain, cap_add_chain, h0, h1, add_zero, add_zero,
    add_sub_cancel_left]
  have h' : p + 1 + q = n + 1 + 1 := by omega
  have e' := baseCap_boundary_succ hf h hψ (intCast R (n + 1 + 1) y)
  rw [hc, baseCap_zero, smul_zero, add_zero, ← intCast_boundary] at e'
  refine ⟨baseCap hf (p + 1) q (n + 1 + 1) h' ψ (intCast R (n + 1 + 1) y), ?_, e'.symm⟩
  rw [preimage_univ]
  exact mem_supportedIn_univ _

lemma cap_rel_cycle (h : p + q = n + 1) {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (hc : IsCocycle ψ)
    (hA : ∀ x ∈ supportedIn R (f ⁻¹' A) q, ψ x = 0) {K : Set X} (hK : IsCompact K)
    (ho : Off f K ψ) : cap R hf p q h ψ (μ.chain K hK) ∈ (singularComplex R E).cycles p := by
  cases p with
  | zero => exact Complex.mem_cycles_zero _ _
  | succ p =>
    change boundary R p (cap R hf (p + 1) q h ψ (μ.chain K hK)) = 0
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (μ.boundary_mem K hK)
    have hn : n = p + q := by omega
    have h0 : baseCap hf p q n hn.symm ψ (intCast R n a) = 0 :=
      baseCap_eq_zero hf _ hA (intCast_supported R ha)
    have h1 : baseCap hf p q n hn.symm ψ (intCast R n b) = 0 :=
      baseCap_eq_zero hf _ ho (intCast_supported R hb)
    have e := baseCap_boundary_succ hf hn.symm hψ (intCast R (n + 1) (μ.chain K hK))
    rw [hc, baseCap_zero, smul_zero, add_zero, ← intCast_boundary, ← hab, map_add, map_add, h0,
      h1, add_zero] at e
    exact e

lemma cap_rel_coboundary (h : p + (q + 1) = n + 1)
    {χ : Chains R E q →ₗ[R] MonoidAlgebra R π} (hχ : IsEquivariantCochain χ)
    (hA : ∀ x ∈ supportedIn R (f ⁻¹' A) q, χ x = 0) {K : Set X} (hK : IsCompact K)
    (ho : Off f K χ) :
    Bounds R f univ p (cap R hf p (q + 1) h (χ.comp (boundary R q)) (μ.chain K hK)) := by
  have hn : n = p + q := by omega
  have h' : p + 1 + q = n + 1 := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (μ.boundary_mem K hK)
  have h0 : baseCap hf p q n hn.symm χ (intCast R n a) = 0 :=
    baseCap_eq_zero hf _ hA (intCast_supported R ha)
  have h1 : baseCap hf p q n hn.symm χ (intCast R n b) = 0 :=
    baseCap_eq_zero hf _ ho (intCast_supported R hb)
  have e := baseCap_boundary_succ hf hn.symm hχ (intCast R (n + 1) (μ.chain K hK))
  rw [← intCast_boundary, ← hab, map_add, map_add, h0, h1, add_zero, zero_add] at e
  refine ⟨(-1 : R) ^ (p + 1) • baseCap hf (p + 1) q (n + 1) h' χ
    (intCast R (n + 1) (μ.chain K hK)), ?_, ?_⟩
  · rw [preimage_univ]
    exact mem_supportedIn_univ _
  · rw [map_smul, e, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    rfl

end Relative

section Interior

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E X : Type u} [TopologicalSpace E]
  [TopologicalSpace X] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, X)}
  (hf : IsQuotientCoveringMap f π) {A : Set X} {n : ℕ} (μ : FundamentalFamily A n)

def invariantPart (S : Set X) : SubMulAction π E :=
  ⟨f ⁻¹' S, fun g x hx => preimage_invariant hf S g x hx⟩

instance (S : Set X) : ContinuousConstSMul π (invariantPart hf S) :=
  ⟨fun g => Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _⟩

def restrictCover (S : Set X) : C(invariantPart hf S, S) :=
  ⟨fun x => ⟨f x.1, x.2⟩, Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩

lemma restrictCover_covering (S : Set X) : IsQuotientCoveringMap (restrictCover hf S) π := by
  have hopen : IsOpenMap (restrictCover hf S) := by
    exact hf.isCoveringMap.isOpenMap.restrictPreimage S
  have hsurj : Surjective (restrictCover hf S) := fun x => by
    obtain ⟨e, he⟩ := hf.surjective x.1
    exact ⟨⟨e, show f e ∈ S from he ▸ x.2⟩, Subtype.ext he⟩
  refine
    { toIsQuotientMap := hopen.isQuotientMap (restrictCover hf S).continuous hsurj
      continuous_const_smul := fun g => continuous_const_smul g
      apply_eq_iff_mem_orbit := fun {a b} => ?_
      disjoint := fun e => ?_ }
  · constructor
    · intro h
      obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.mp (congrArg Subtype.val h)
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨g, rfl⟩
      exact Subtype.ext (map_smul_eq hf g b.1)
  · obtain ⟨U, hU, hd⟩ := hf.disjoint e.1
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
      fun g ⟨y, ⟨x, hx, hxy⟩, hy⟩ => hd g ⟨y.1, ⟨x.1, hx, congrArg Subtype.val hxy⟩, hy⟩⟩

def inclTop (S : Set X) : C(invariantPart hf S, E) := ⟨Subtype.val, continuous_subtype_val⟩

def inclBase (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩

omit [ContinuousConstSMul π E] in
lemma incl_square (S : Set X) : f.comp (inclTop hf S) = (inclBase S).comp (restrictCover hf S) :=
  rfl

variable [T2Space X]

lemma exists_interior_chain (hA : IsClosed A) (K : Set (Aᶜ : Set X)) (hK : IsCompact K) :
    ∃ z : Chains ℤ (Aᶜ : Set X) (n + 1),
      push ℤ (inclBase Aᶜ) (n + 1) z - μ.chain (inclBase Aᶜ '' K)
          (hK.image (inclBase Aᶜ).continuous) ∈
        LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ (inclBase Aᶜ '' K)ᶜ (n + 1) := by
  set K' := inclBase Aᶜ '' K with hK'
  have hK'c : IsCompact K' := hK.image (inclBase Aᶜ).continuous
  have hK'A : A ⊆ K'ᶜ := by
    rintro x hx ⟨y, -, rfl⟩
    exact y.2 hx
  have hcov : (Aᶜ : Set X) ∪ K'ᶜ = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    exacts [Or.inr (hK'A hx), Or.inl hx]
  have hr : (supportedComplex ℤ K'ᶜ).projection.f (n + 1) (μ.chain K' hK'c) ∈
      (Relative.complex ℤ K'ᶜ).cycles (n + 1) := by
    refine (Subcomplex.projection_mem_cycles _).mpr ?_
    have h := μ.boundary_mem K' hK'c
    exact (sup_le (fun c hc => supportedComplex_mono hK'A n hc) le_rfl :
      supportedIn ℤ A n ⊔ supportedIn ℤ K'ᶜ n ≤ supportedIn ℤ K'ᶜ n) h
  obtain ⟨k, hk⟩ := eventually_iterate_two ℤ (n := n + 1) (c := μ.chain K' hK'c)
    hA.isOpen_compl hK'c.isClosed.isOpen_compl (by rw [hcov]; exact mem_supportedIn_univ _)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hk
  have ha' : a ∈ (supportedIn ℤ (univ : Set (Aᶜ : Set X)) (n + 1)).map
      (push ℤ (inclBase Aᶜ) (n + 1)) := by
    rw [map_supportedIn ℤ (inclBase Aᶜ) IsInducing.subtypeVal, image_univ,
      show range (inclBase (Aᶜ : Set X)) = Aᶜ from Subtype.range_val]
    exact ha
  obtain ⟨z, -, hz⟩ := ha'
  refine ⟨z, ?_⟩
  have e : push ℤ (inclBase Aᶜ) (n + 1) z - μ.chain K' hK'c =
      -(μ.chain K' hK'c - iterate ℤ k (n + 1) (μ.chain K' hK'c)) - b := by
    rw [hz, ← hab]
    abel
  rw [e]
  exact sub_mem (neg_mem (iterate_homotopic ℤ k hr)) (Submodule.mem_sup_right hb)

def interiorChain (hA : IsClosed A) (K : Set (Aᶜ : Set X)) (hK : IsCompact K) :
    Chains ℤ (Aᶜ : Set X) (n + 1) :=
  (exists_interior_chain μ hA K hK).choose

lemma interiorChain_spec (hA : IsClosed A) (K : Set (Aᶜ : Set X)) (hK : IsCompact K) :
    push ℤ (inclBase Aᶜ) (n + 1) (interiorChain μ hA K hK) -
        μ.chain (inclBase Aᶜ '' K) (hK.image (inclBase Aᶜ).continuous) ∈
      LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ (inclBase Aᶜ '' K)ᶜ (n + 1) :=
  (exists_interior_chain μ hA K hK).choose_spec

lemma interiorChain_relative (hA : IsClosed A) (K : Set (Aᶜ : Set X)) (hK : IsCompact K) :
    (supportedComplex ℤ Kᶜ).projection.f (n + 1) (interiorChain μ hA K hK) ∈
      (Relative.complex ℤ Kᶜ).cycles (n + 1) := by
  set K' := inclBase Aᶜ '' K with hK'
  have hK'c : IsCompact K' := hK.image (inclBase Aᶜ).continuous
  have hpre : inclBase (Aᶜ : Set X) ⁻¹' K'ᶜ = Kᶜ := by
    rw [preimage_compl, preimage_image_eq _ (show Injective (inclBase (Aᶜ : Set X)) from
      Subtype.val_injective)]
  refine (Subcomplex.projection_mem_cycles _).mpr ?_
  change boundary ℤ n (interiorChain μ hA K hK) ∈ supportedIn ℤ Kᶜ n
  rw [← hpre]
  refine supportedIn_preimage ℤ (inclBase Aᶜ) IsEmbedding.subtypeVal _ ?_
  rw [push_boundary]
  obtain ⟨d, ⟨y, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.mp (interiorChain_spec μ hA K hK)
  have e : push ℤ (inclBase Aᶜ) (n + 1) (interiorChain μ hA K hK) =
      boundary ℤ (n + 1) y + s + μ.chain K' hK'c := eq_add_of_sub_eq he.symm
  rw [e, map_add, map_add,
    show boundary ℤ n (boundary ℤ (n + 1) y) = 0 from (singularComplex ℤ X).d_sq n y, zero_add]
  refine add_mem ((supportedComplex ℤ K'ᶜ).d_mem hs) ?_
  have hK'A : A ⊆ K'ᶜ := by
    rintro x hx ⟨z, -, rfl⟩
    exact z.2 hx
  exact (sup_le (fun c hc => supportedComplex_mono hK'A n hc) le_rfl :
    supportedIn ℤ A n ⊔ supportedIn ℤ K'ᶜ n ≤ supportedIn ℤ K'ᶜ n) (μ.boundary_mem K' hK'c)

def interiorFamily (hA : IsClosed A) : OrientationFamily (Aᶜ : Set X) (n + 1) where
  chain := interiorChain μ hA
  relative := interiorChain_relative μ hA
  sub_mem K L hK hL hKL := by
    have hsubset : inclBase (Aᶜ : Set X) '' K ⊆ inclBase Aᶜ '' L := image_mono hKL
    set K' := inclBase Aᶜ '' K with hK'
    set L' := inclBase Aᶜ '' L with hL'
    have hK'c : IsCompact K' := hK.image (inclBase Aᶜ).continuous
    have hL'c : IsCompact L' := hL.image (inclBase Aᶜ).continuous
    have hK'A : A ⊆ K'ᶜ := by
      rintro x hx ⟨z, -, rfl⟩
      exact z.2 hx
    set x := push ℤ (inclBase Aᶜ) (n + 1)
      (interiorChain μ hA L hL - interiorChain μ hA K hK) with hx
    have h1 : x ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ K'ᶜ (n + 1) := by
      have a1 := interiorChain_spec μ hA L hL
      have a2 := interiorChain_spec μ hA K hK
      have a3 := μ.sub_mem K' L' hK'c hL'c hsubset
      have a1' := (sup_le_sup_left (fun c hc =>
        supportedComplex_mono (compl_subset_compl.mpr hsubset) (n + 1) hc :
          supportedIn ℤ L'ᶜ (n + 1) ≤ supportedIn ℤ K'ᶜ (n + 1)) _ :
        _ ≤ LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ K'ᶜ (n + 1)) a1
      have a3' := (sup_le (sup_le le_sup_left (le_sup_of_le_right fun c hc =>
        supportedComplex_mono hK'A (n + 1) hc)) le_sup_right :
        LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ A (n + 1) ⊔
          supportedIn ℤ K'ᶜ (n + 1) ≤
            LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ K'ᶜ (n + 1)) a3
      have := add_mem (sub_mem a1' a2) a3'
      rw [hx, map_sub]
      convert this using 1
      abel
    obtain ⟨b, ⟨y, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.mp h1
    have hxm : x ∈ supportedIn ℤ (Aᶜ : Set X) (n + 1) :=
      push_supportedIn ℤ (inclBase Aᶜ) (A := univ) (fun z _ => z.2) _ (mem_supportedIn_univ _)
    have hcov : (Aᶜ : Set X) ∪ K'ᶜ = univ := by
      refine eq_univ_of_forall fun z => ?_
      by_cases hz : z ∈ A
      exacts [Or.inr (hK'A hz), Or.inl hz]
    have hsm : x - s ∈ supportedIn ℤ (Aᶜ : Set X) (n + 1) ⊔ supportedIn ℤ K'ᶜ (n + 1) :=
      sub_mem (Submodule.mem_sup_left hxm) (Submodule.mem_sup_right hs)
    obtain ⟨y', hy', e⟩ := homologous_in ℤ hA.isOpen_compl hK'c.isClosed.isOpen_compl hsm
      (y := y) (by rw [hcov]; exact mem_supportedIn_univ _) (by rw [← he, add_sub_cancel_right])
    obtain ⟨a, ha, b', hb', rfl⟩ := Submodule.mem_sup.mp hy'
    have ha' : a ∈ (supportedIn ℤ (univ : Set (Aᶜ : Set X)) (n + 1 + 1)).map
        (push ℤ (inclBase Aᶜ) (n + 1 + 1)) := by
      rw [map_supportedIn ℤ (inclBase Aᶜ) IsInducing.subtypeVal, image_univ,
        show range (inclBase (Aᶜ : Set X)) = Aᶜ from Subtype.range_val]
      exact ha
    obtain ⟨a₀, -, rfl⟩ := ha'
    set r := interiorChain μ hA L hL - interiorChain μ hA K hK - boundary ℤ (n + 1) a₀ with hr
    have hpre : inclBase (Aᶜ : Set X) ⁻¹' K'ᶜ = Kᶜ := by
      rw [preimage_compl, preimage_image_eq _ (show Injective (inclBase (Aᶜ : Set X)) from
        Subtype.val_injective)]
    have hrm : r ∈ supportedIn ℤ Kᶜ (n + 1) := by
      rw [← hpre]
      refine supportedIn_preimage ℤ (inclBase Aᶜ) IsEmbedding.subtypeVal _ ?_
      have er : push ℤ (inclBase Aᶜ) (n + 1) r = boundary ℤ (n + 1) b' + s := by
        rw [hr, map_sub, ← hx, push_boundary]
        rw [map_add] at e
        rw [eq_add_of_sub_eq e]
        abel
      rw [er]
      exact add_mem ((supportedComplex ℤ K'ᶜ).d_mem hb') hs
    have e2 : interiorChain μ hA L hL - interiorChain μ hA K hK = boundary ℤ (n + 1) a₀ + r := by
      rw [hr]
      abel
    rw [e2]
    exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
      (Submodule.mem_sup_right hrm)
  isLocalGenerator K hK x hx := by
    have hj : IsOpenEmbedding (inclBase (Aᶜ : Set X)) := hA.isOpen_compl.isOpenEmbedding_subtypeVal
    have hcyc : (supportedComplex ℤ ({x}ᶜ : Set (Aᶜ : Set X))).projection.f (n + 1)
        (interiorChain μ hA K hK) ∈ (Relative.complex ℤ ({x}ᶜ : Set (Aᶜ : Set X))).cycles (n + 1) := by
      refine (Subcomplex.projection_mem_cycles _).mpr ?_
      have h : boundary ℤ n (interiorChain μ hA K hK) ∈ supportedIn ℤ Kᶜ n :=
        (Subcomplex.projection_mem_cycles _).mp (interiorChain_relative μ hA K hK)
      exact supportedComplex_mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) n h
    refine (localGenerator_push hj hcyc).mpr ?_
    have hxK : inclBase (Aᶜ : Set X) x ∈ inclBase Aᶜ '' K := mem_image_of_mem _ hx
    refine localGenerator_congr ?_ (μ.isLocalGenerator _ (hK.image (inclBase Aᶜ).continuous)
      (inclBase Aᶜ x) hxK x.2)
    exact (sup_le_sup_left (fun c hc => supportedComplex_mono
      (compl_subset_compl.mpr (singleton_subset_iff.mpr hxK)) (n + 1) hc :
        supportedIn ℤ (inclBase Aᶜ '' K)ᶜ (n + 1) ≤
          supportedIn ℤ ({inclBase Aᶜ x}ᶜ : Set X) (n + 1)) _ :
      _ ≤ LinearMap.range (boundary ℤ (n + 1)) ⊔
        supportedIn ℤ ({inclBase Aᶜ x}ᶜ : Set X) (n + 1)) (interiorChain_spec μ hA K hK)

end Interior

end Novikov.LefschetzDuality
