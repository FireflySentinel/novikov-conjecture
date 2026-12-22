module

public import Novikov.LefschetzDuality.Relative

@[expose] public section

noncomputable section

open Set Function Topology unitInterval OAI.Topology.SingularHomology
open OAI.Topology.SingularHomology.Chains

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E X : Type u} [TopologicalSpace E]
  [TopologicalSpace X] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, X)}
  (hf : IsQuotientCoveringMap f π) {A : Set X} {n p q : ℕ} (μ : FundamentalFamily A n)

lemma excision_open (hf : IsQuotientCoveringMap f π) {P Q : Set X} (hP : IsOpen P)
    (hQ : IsOpen Q) {θ : Chains R E (q + 1) →ₗ[R] MonoidAlgebra R π}
    (hθ : IsEquivariantCochain θ) (hcy : IsCocycle θ)
    (h₁ : ∀ c ∈ supportedIn R (f ⁻¹' P) (q + 1), θ c = 0)
    (h₂ : ∀ c ∈ supportedIn R (f ⁻¹' Q) (q + 1), θ c = 0) :
    ∃ χ : Chains R E q →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain χ ∧
      (∀ c ∈ supportedIn R (f ⁻¹' P) q, χ c = 0) ∧
      (∀ c ∈ supportedIn R (f ⁻¹' Q) q, χ c = 0) ∧
      ∀ c ∈ supportedIn R (f ⁻¹' (P ∪ Q)) (q + 1), θ c = χ (boundary R q c) := by
  let D : SplitData R π E :=
    { total := f ⁻¹' (P ∪ Q)
      left := f ⁻¹' P
      right := f ⁻¹' Q
      total_invariant := preimage_invariant hf _
      left_invariant := preimage_invariant hf _
      right_invariant := preimage_invariant hf _
      free := free_of_covering hf
      degree := 0
      fundamental := 0
      fundamental_mem := Submodule.zero_mem _ }
  have hD : D.IsSplit := by
    refine ⟨trivial, fun a _ => map_zero _, fun m x hx hr => ?_⟩
    have hrel : (Excision.smallComplex R (f ⁻¹' P) (f ⁻¹' Q)).projection.f m x ∈
        (Excision.smallComplex R (f ⁻¹' P) (f ⁻¹' Q)).quotientComplex.cycles m := by
      cases m with
      | zero => exact Complex.mem_cycles_zero _ _
      | succ k => exact (Subcomplex.projection_mem_cycles _).mpr hr
    obtain ⟨y, hy, h⟩ := Excision.exists_small_representative (R := R)
      (hP.preimage f.continuous) (hQ.preimage f.continuous) x hx hrel
    exact ⟨y, hy, Submodule.mem_sup_left h⟩
  have hs : ∀ c ∈ D.small (q + 1), θ c = 0 := by
    have h : D.small (q + 1) ≤ LinearMap.ker θ :=
      sup_le (fun c hc => h₁ c hc) (fun c hc => h₂ c hc)
    exact fun c hc => h hc
  refine ⟨θ.comp (D.contraction q), fun g c => ?_, fun c hc => ?_, fun c hc => ?_,
    fun c hc => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, D.contraction_translate, hθ]
  · rw [LinearMap.comp_apply, D.contraction_small q (Submodule.mem_sup_left hc), map_zero]
  · rw [LinearMap.comp_apply, D.contraction_small q (Submodule.mem_sup_right hc), map_zero]
  · exact SplitData.vanishing_succ hD hθ hs (fun y _ => DFunLike.congr_fun hcy y)
      (fun h => absurd (show (0 : ℕ) = q + 1 from h) (by omega)) c hc

open Classical in
def extendCochain (S : Set X)
    (ψ : Chains R (invariantPart hf S) q →ₗ[R] MonoidAlgebra R π) :
    Chains R E q →ₗ[R] MonoidAlgebra R π :=
  linearExtend fun τ =>
    if h : ∀ t, f (τ t) ∈ S then
      ψ (generator ⟨fun t => ⟨τ t, h t⟩, Continuous.subtype_mk τ.continuous _⟩) else 0

omit [ContinuousConstSMul π E] in
lemma extendCochain_push (S : Set X)
    (ψ : Chains R (invariantPart hf S) q →ₗ[R] MonoidAlgebra R π)
    (c : Chains R (invariantPart hf S) q) :
    extendCochain hf S ψ (push R (inclTop hf S) q c) = ψ c := by
  refine DFunLike.congr_fun (show (extendCochain hf S ψ).comp (push R (inclTop hf S) q) = ψ from
    hom_ext fun τ => ?_) c
  classical
  rw [LinearMap.comp_apply, push_generator, extendCochain, linearExtend_generator]
  have h : ∀ t, f (((inclTop hf S).comp τ) t) ∈ S := fun t => (τ t).2
  rw [dite_eq_left h]
  rfl

omit [ContinuousConstSMul π E] in
lemma extendCochain_of_not (S : Set X)
    (ψ : Chains R (invariantPart hf S) q →ₗ[R] MonoidAlgebra R π)
    {τ : SingularSimplex E q} (h : ¬∀ t, f (τ t) ∈ S) :
    extendCochain hf S ψ (generator τ) = 0 := by
  classical
  rw [extendCochain, linearExtend_generator, dite_eq_right h]

omit [ContinuousConstSMul π E] in
lemma exists_push_incl (S : Set X) {c : Chains R E q} (hc : c ∈ supportedIn R (f ⁻¹' S) q) :
    ∃ c₀ : Chains R (invariantPart hf S) q, push R (inclTop hf S) q c₀ = c := by
  have h : c ∈ (supportedIn R (univ : Set (invariantPart hf S)) q).map
      (push R (inclTop hf S) q) := by
    rw [map_supportedIn R (inclTop hf S) IsInducing.subtypeVal, image_univ,
      show range (inclTop hf S) = f ⁻¹' S from Subtype.range_val]
    exact hc
  obtain ⟨c₀, -, h⟩ := h
  exact ⟨c₀, h⟩

lemma extendCochain_equivariant (S : Set X)
    {ψ : Chains R (invariantPart hf S) q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) : IsEquivariantCochain (extendCochain hf S ψ) := by
  intro g c
  refine DFunLike.congr_fun (show (extendCochain hf S ψ).comp (push R (translate π g) q) =
    (LinearMap.mulLeft R (MonoidAlgebra.single g (1 : R))).comp (extendCochain hf S ψ) from
      hom_ext fun τ => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator, LinearMap.mulLeft_apply]
  by_cases h : ∀ t, f (τ t) ∈ S
  · obtain ⟨c₀, hc₀⟩ := exists_push_incl (R := R) hf S (c := generator τ)
      (generator_mem_supported h)
    rw [← push_generator R (translate π g), ← hc₀,
      ← push_translate_equivariant (inclTop hf S) (fun _ _ => rfl), extendCochain_push,
      extendCochain_push, hψ]
  · rw [extendCochain_of_not hf S ψ h, extendCochain_of_not hf S ψ, mul_zero]
    intro h'
    refine h fun t => ?_
    have := h' t
    change f (g • τ t) ∈ S at this
    rwa [map_smul_eq hf] at this

omit [ContinuousConstSMul π E] in
lemma extendCochain_off (S : Set X)
    {ψ : Chains R (invariantPart hf S) q →ₗ[R] MonoidAlgebra R π} {K : Set S}
    (ho : Off (restrictCover hf S) K ψ) :
    Off f (inclBase S '' K) (extendCochain hf S ψ) := by
  intro c hc
  have h : supportedIn R (f ⁻¹' (inclBase S '' K)ᶜ) q ≤ LinearMap.ker (extendCochain hf S ψ) := by
    refine supported_le fun τ hτ => ?_
    rw [LinearMap.mem_ker]
    by_cases h : ∀ t, f (τ t) ∈ S
    · classical
      rw [extendCochain, linearExtend_generator, dite_eq_left h]
      refine ho _ (generator_mem_supported fun t ht => ?_)
      exact hτ t ⟨⟨f (τ t), h t⟩, ht, rfl⟩
    · exact extendCochain_of_not hf S ψ h
  exact h hc

variable (hA : IsClosed A) (C : Collar A)

structure CoverDeformation (φ : C(I × I, I)) where
  lift : C(I × E, E)
  lift_spec : ∀ t x, f (lift (t, x)) = C.deform φ (t, f x)
  zero : ∀ x, lift (0, x) = x
  equivariant : ∀ (g : π) t x, lift (t, g • x) = g • lift (t, x)

include hf in
lemma exists_coverDeformation (φ : C(I × I, I)) (h1 : ∀ t, φ (t, 1) = 1)
    (h0 : ∀ s, φ (0, s) = s) : Nonempty (CoverDeformation (π := π) (f := f) C φ) := by
  let H : C(I × X, X) := ⟨C.deform φ, C.continuous_deform φ h1⟩
  have hH0 : ∀ x, H (0, x) = x := by
    intro x
    change C.deform φ (0, x) = x
    by_cases h : x ∈ range C.map
    · obtain ⟨a, rfl⟩ := h
      rw [C.deform_map, h0]
    · exact C.deform_of_not φ 0 h
  let H' : C(I × E, X) := H.comp ((ContinuousMap.id I).prodMap f)
  have hH' : ∀ a, H' (0, a) = f ((ContinuousMap.id E) a) := fun a => hH0 (f a)
  let L := hf.isCoveringMap.liftHomotopy H' (ContinuousMap.id E) hH'
  have hL : ∀ t x, f (L (t, x)) = C.deform φ (t, f x) := fun t x =>
    congrFun (hf.isCoveringMap.liftHomotopy_lifts H' (ContinuousMap.id E) hH') (t, x)
  have hz : ∀ x, L (0, x) = x := fun x =>
    hf.isCoveringMap.liftHomotopy_zero H' (ContinuousMap.id E) hH' x
  refine ⟨⟨L, hL, hz, fun g t x => ?_⟩⟩
  have := hf.isCoveringMap.eq_of_comp_eq (g₁ := fun t : I => L (t, g • x))
    (g₂ := fun t : I => g • L (t, x))
    (L.continuous.comp (continuous_id.prodMk continuous_const))
    ((continuous_const_smul g).comp (L.continuous.comp (continuous_id.prodMk continuous_const)))
    (funext fun t => by
      change f (L (t, g • x)) = f (g • L (t, x))
      rw [map_smul_eq hf, hL, hL, map_smul_eq hf]) 0 (by rw [hz, hz])
  exact congrFun this t

variable {C} {φ : C(I × I, I)} (H : CoverDeformation (π := π) (f := f) C φ)

def CoverDeformation.final : C(E, E) :=
  H.lift.comp ((ContinuousMap.const E (1 : I)).prodMk (ContinuousMap.id E))

def CoverDeformation.homotopy : ContinuousMap.Homotopy (ContinuousMap.id E) H.final :=
  { toContinuousMap := H.lift
    map_zero_left := H.zero
    map_one_left := fun _ => rfl }

lemma deform_not_mem (hφ : ∀ t s : I, 0 < (s : ℝ) → 0 < (φ (t, s) : ℝ)) (t : I) {x : X}
    (hx : x ∉ A) : C.deform φ (t, x) ∉ A := by
  by_cases h : x ∈ range C.map
  · obtain ⟨a, rfl⟩ := h
    rw [C.deform_map, C.mem_iff]
    rw [C.mem_iff] at hx
    have h0 : 0 < (a.2 : ℝ) := lt_of_le_of_ne a.2.2.1 fun h => hx (Subtype.ext h.symm)
    intro h'
    have h1 := hφ t a.2 h0
    change φ (t, a.2) = 0 at h'
    rw [h', Set.Icc.coe_zero] at h1
    exact lt_irrefl _ h1
  · rwa [C.deform_of_not φ t h]

lemma away_one_not_mem (x : X) : C.deform awayParameter (1, x) ∉ A := by
  by_cases h : x ∈ range C.map
  · obtain ⟨a, rfl⟩ := h
    rw [C.deform_map, C.mem_iff]
    intro h'
    have h1 : (awayParameter (1, a.2) : ℝ) = 0 := by
      change awayParameter (1, a.2) = 0 at h'
      rw [h', Set.Icc.coe_zero]
    have h2 : ((1 : I) : ℝ) / 2 ≤ (awayParameter (1, a.2) : ℝ) := le_max_right _ _
    rw [Set.Icc.coe_one, h1] at h2
    norm_num at h2
  · rw [C.deform_of_not _ _ h]
    exact fun hx => h ⟨(⟨x, hx⟩, 0), C.zero _⟩

variable [T2Space X]

include hA C in
theorem relSurj [ChartedSpace (Fin (n + 1) → ℝ) (Aᶜ : Set X)] (p q : ℕ) (h : p + q = n + 1) :
    RelSurj (R := R) hf μ p q h := by
  intro c hc
  obtain ⟨H⟩ := exists_coverDeformation hf C awayParameter awayParameter_one awayParameter_zero
  have hg : ∀ x, H.final x ∈ f ⁻¹' Aᶜ := fun x => by
    change f (H.lift (1, x)) ∈ Aᶜ
    rw [H.lift_spec]
    exact away_one_not_mem (f x)
  set c' := push R H.final p c with hc'
  have hc'A : c' ∈ supportedIn R (f ⁻¹' Aᶜ) p :=
    push_supportedIn R H.final (A := univ) (fun x _ => hg x) p (mem_supportedIn_univ c)
  have hcc' : Bounds R f univ p (c - c') := by
    have hb : c - c' ∈ LinearMap.range (boundary R p) ⊔ supportedIn R (∅ : Set E) p := by
      have := push_sub_mem R H.homotopy p (S := (∅ : Set E)) (S₀ := (∅ : Set E))
        (fun _ x hx => hx.elim) c (fun k e => by
          subst e
          change boundary R k c ∈ _
          rw [show boundary R k c = 0 from hc]
          exact Submodule.zero_mem _)
      rwa [push_id] at this
    have h0 : supportedIn R (∅ : Set E) p = ⊥ := by
      refine eq_bot_iff.mpr (supported_le fun τ hτ => ?_)
      exact (hτ (vertex 0)).elim
    rw [h0, sup_bot_eq] at hb
    obtain ⟨w, hw⟩ := hb
    refine ⟨w, ?_, hw.symm⟩
    rw [preimage_univ]
    exact mem_supportedIn_univ _
  obtain ⟨c'', hc''⟩ := exists_push_incl hf Aᶜ hc'A
  have hinj : Injective (push R (inclTop hf (Aᶜ : Set X)) (p - 1)) :=
    injective_push R _ Subtype.val_injective _
  have hc''c : c'' ∈ (singularComplex R (invariantPart hf (Aᶜ : Set X))).cycles p := by
    cases p with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ k =>
      change boundary R k c'' = 0
      refine hinj ?_
      change push R (inclTop hf Aᶜ) k (boundary R k c'') = push R (inclTop hf Aᶜ) k 0
      rw [map_zero, push_boundary, hc'', hc', ← push_boundary,
        show boundary R k c = 0 from hc, map_zero]
  have hdual : Dual R (restrictCover_covering hf Aᶜ) (interiorFamily μ hA) univ := dual_univ
  obtain ⟨ψ₀, hψ₀, hψ₀c, K, hK, -, ho, z, hz, hb⟩ := hdual.surj p q h c''
    (by rw [preimage_univ]; exact mem_supportedIn_univ _) hc''c
  set θ := extendCochain hf Aᶜ ψ₀ with hθ
  have hθe : IsEquivariantCochain θ := extendCochain_equivariant hf Aᶜ hψ₀
  set K' := inclBase (Aᶜ : Set X) '' K with hK'
  have hK'c : IsCompact K' := hK.image (inclBase Aᶜ).continuous
  have hθo : Off f K' θ := extendCochain_off hf Aᶜ ho
  have hK'A : A ⊆ K'ᶜ := by
    rintro x hx ⟨y, -, rfl⟩
    exact y.2 hx
  have hcov : (Aᶜ : Set X) ∪ K'ᶜ = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    exacts [Or.inr (hK'A hx), Or.inl hx]
  have h1 : ∀ x ∈ supportedIn R (f ⁻¹' Aᶜ) (q + 1), (θ.comp (boundary R q)) x = 0 := by
    intro x hx
    obtain ⟨x₀, rfl⟩ := exists_push_incl hf Aᶜ hx
    rw [LinearMap.comp_apply, ← push_boundary, hθ, extendCochain_push]
    exact DFunLike.congr_fun hψ₀c x₀
  obtain ⟨χ, hχ, hχA, hχK, hθχ⟩ := cocycle_cover hf hA.isOpen_compl hK'c.isClosed.isOpen_compl
    hcov (eq_comp_boundary hθe) (cocycle_comp_boundary θ) h1 hθo.comp_boundary
  set ψ := θ - χ with hψ
  have hψe : IsEquivariantCochain ψ := eq_sub hθe hχ
  have hψc : IsCocycle ψ := by
    unfold IsCocycle
    rw [hψ, LinearMap.sub_comp, hθχ, sub_self]
  have hψo : Off f K' ψ := hθo.sub hχK
  have hψA : ∀ x ∈ supportedIn R (f ⁻¹' A) q, ψ x = 0 := fun x hx =>
    hψo x (supportedComplex_mono (preimage_mono hK'A) q hx)
  have hψ₀ψ : ψ.comp (push R (inclTop hf Aᶜ) q) = ψ₀ := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, hψ, LinearMap.sub_apply, hθ, extendCochain_push, hχA, sub_zero]
    exact push_supportedIn R (inclTop hf Aᶜ) (A := univ) (fun y _ => y.2) q
      (mem_supportedIn_univ x)
  have hnat : push R (inclTop hf Aᶜ) p (cap R (restrictCover_covering hf Aᶜ) p q h ψ₀ z) =
      cap R hf p q h ψ (push ℤ (inclBase Aᶜ) (n + 1) z) := by
    unfold cap
    rw [← hψ₀ψ, baseCap_natural hf (restrictCover_covering hf Aᶜ) (inclTop hf Aᶜ)
      (inclBase Aᶜ) (fun _ _ => rfl) (incl_square hf Aᶜ) h hψe, intCast_push]
  have hzμ : push ℤ (inclBase Aᶜ) (n + 1) z - μ.chain K' hK'c ∈
      LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ A (n + 1) ⊔
        supportedIn ℤ K'ᶜ (n + 1) := by
    have a1 := interiorChain_spec μ hA K hK
    have a2 : push ℤ (inclBase Aᶜ) (n + 1) (z - interiorChain μ hA K hK) ∈
        LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ K'ᶜ (n + 1) := by
      obtain ⟨d, ⟨y, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.mp hz.homologous
      change boundary ℤ (n + 1) y + s = z - interiorChain μ hA K hK at he
      rw [← he, map_add, push_boundary]
      refine add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
        (Submodule.mem_sup_right (push_supportedIn ℤ (inclBase Aᶜ) (fun x hx => ?_) _ hs))
      rintro ⟨x', hx', he'⟩
      exact hx (Subtype.val_injective he' ▸ hx')
    have a3 := add_mem a2 a1
    rw [map_sub, sub_add_sub_cancel] at a3
    exact (sup_le_sup_right le_sup_left _ : LinearMap.range (boundary ℤ (n + 1)) ⊔
      supportedIn ℤ K'ᶜ (n + 1) ≤ _) a3
  refine ⟨ψ, hψe, hψc, hψA, K', hK'c, hψo, ?_⟩
  have i1 := cap_congr hf h hψe hψc hψA hψo hzμ
  have i2 : Bounds R f univ p (push R (inclTop hf Aᶜ) p
      (c'' - cap R (restrictCover_covering hf Aᶜ) p q h ψ₀ z)) := by
    obtain ⟨w, -, hw⟩ := hb
    refine ⟨push R (inclTop hf Aᶜ) (p + 1) w, ?_, ?_⟩
    · rw [preimage_univ]
      exact mem_supportedIn_univ _
    · rw [hw, push_boundary]
  rw [map_sub, hc'', hnat] at i2
  have := (hcc'.add i2).add i1
  rwa [sub_add_sub_cancel, sub_add_sub_cancel] at this

include hA C in
theorem relInj [ChartedSpace (Fin (n + 1) → ℝ) (Aᶜ : Set X)] (p q : ℕ) (h : p + q = n + 1) :
    RelInj (R := R) hf μ p q h := by
  intro ψ K hK hψ hψc hψA hψo hb
  obtain ⟨H⟩ := exists_coverDeformation hf C intoParameter intoParameter_one intoParameter_zero
  obtain ⟨W⟩ := exists_coverDeformation hf C awayParameter awayParameter_one awayParameter_zero
  set B : Set A := Prod.fst '' (C.map ⁻¹' K) with hB
  have hBc : IsCompact B :=
    (C.closedEmbedding.isCompact_preimage hK).image continuous_fst
  set half : Set I := {s | (s : ℝ) ≤ 1 / 2} with hhalf
  have hhc : IsCompact half :=
    (isClosed_le continuous_subtype_val continuous_const).isCompact
  set L := K ∪ C.map '' (B ×ˢ half) with hL
  have hLc : IsCompact L := hK.union ((hBc.prod hhc).image C.closedEmbedding.continuous)
  have hKL : K ⊆ L := subset_union_left
  have hG : ∀ t, ∀ x ∉ L, C.deform intoParameter (t, x) ∉ K := by
    intro t x hx
    by_cases hr : x ∈ range C.map
    · obtain ⟨a, rfl⟩ := hr
      rw [C.deform_map]
      intro hm
      have haB : a.1 ∈ B := ⟨(a.1, intoParameter (t, a.2)), hm, rfl⟩
      have h2 : ¬(a.2 : ℝ) ≤ 1 / 2 := fun h2 => hx (Or.inr ⟨a, ⟨haB, h2⟩, rfl⟩)
      have e : intoParameter (t, a.2) = a.2 := by
        refine Subtype.ext ?_
        change (1 - (t : ℝ)) * a.2 + t * min (a.2 : ℝ) (max 0 (2 * a.2 - 1 / 2)) = a.2
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]
        ring
      rw [e] at hm
      exact hx (hKL hm)
    · rw [C.deform_of_not _ _ hr]
      exact fun h' => hx (hKL h')
  have hGA : ∀ t, ∀ x ∈ A, C.deform intoParameter (t, x) ∈ A := by
    intro t x hx
    have e : x = C.map (⟨x, hx⟩, 0) := (C.zero ⟨x, hx⟩).symm
    rw [e, C.deform_map, intoParameter_apply_zero, C.mem_iff]
  set N := C.below (1 / 4) with hN
  have hNo : IsOpen N := C.isOpen_below (by norm_num)
  have hAN : A ⊆ N := C.subset_below (by norm_num)
  have hGN : ∀ x ∈ N, C.deform intoParameter (1, x) ∈ A := by
    rintro x ⟨a, ha, rfl⟩
    rw [C.deform_map, intoParameter_one_of_lt ha, C.mem_iff]
  set ψ₁ := ψ.comp (push R H.final q) with hψ₁
  have hfe : ∀ (g : π) x, H.final (g • x) = g • H.final x := fun g x => H.equivariant g 1 x
  have hψ₁e : IsEquivariantCochain ψ₁ := equivariant_comp_push H.final hfe hψ
  have hψ₁c : IsCocycle ψ₁ := by
    refine LinearMap.ext fun x => ?_
    change ψ (push R H.final q (boundary R q x)) = 0
    rw [push_boundary]
    exact DFunLike.congr_fun hψc _
  have hψ₁N : ∀ x ∈ supportedIn R (f ⁻¹' N) q, ψ₁ x = 0 := fun x hx =>
    hψA _ (push_supportedIn R H.final (A := f ⁻¹' N) (fun y hy => by
      change f (H.lift (1, y)) ∈ A
      rw [H.lift_spec]
      exact hGN _ hy) q hx)
  have hψ₁L : Off f L ψ₁ := fun x hx =>
    hψo _ (push_supportedIn R H.final (A := f ⁻¹' Lᶜ) (fun y hy => by
      change f (H.lift (1, y)) ∈ Kᶜ
      rw [H.lift_spec]
      exact hG 1 _ hy) q hx)
  have step : ∃ ψ₂ : Chains R E q →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain ψ₂ ∧
      IsCocycle ψ₂ ∧ (∀ x ∈ supportedIn R (f ⁻¹' (N ∪ Lᶜ)) q, ψ₂ x = 0) ∧
      (q = 0 → ψ₂ = ψ) ∧ ∀ (k : ℕ) (e : q = k + 1), ∃ χ : Chains R E k →ₗ[R] MonoidAlgebra R π,
        IsEquivariantCochain χ ∧ (∀ x ∈ supportedIn R (f ⁻¹' A) k, χ x = 0) ∧ Off f L χ ∧
          e ▸ ψ₂ = e ▸ ψ - χ.comp (boundary R k) := by
    cases q with
    | zero =>
      have e : ψ₁ = ψ := by
        refine LinearMap.ext fun x => ?_
        have h0 := prismOp_zero R H.homotopy x
        rw [push_id] at h0
        have h1 := congrArg ψ h0
        rw [map_sub, show ψ (boundary R 0 (prismOp R H.homotopy 0 x)) = 0 from
          DFunLike.congr_fun hψc _] at h1
        exact (sub_eq_zero.mp h1).symm
      refine ⟨ψ, hψ, hψc, fun x hx => ?_, fun _ => rfl, fun k e => absurd e (by omega)⟩
      have h0 : supportedIn R (f ⁻¹' (N ∪ Lᶜ)) 0 ≤ LinearMap.ker ψ := by
        refine supported_le fun τ hτ => ?_
        rw [LinearMap.mem_ker, ← e]
        have hpt : ∀ t : Simplex 0, t = vertex 0 := fun t => by
          refine Subtype.ext (funext fun i => ?_)
          have h := t.2.2
          have h' := (vertex (n := 0) 0).2.2
          rw [Fin.sum_univ_one] at h h'
          rw [Fin.fin_one_eq_zero i, h, h']
        rcases hτ (vertex 0) with h | h
        · exact hψ₁N _ (generator_mem_supported fun t => (hpt t).symm ▸ h)
        · exact hψ₁L _ (generator_mem_supported fun t => (hpt t).symm ▸ h)
      exact h0 hx
    | succ k =>
      set χ₀ := ψ.comp (prismOp R H.homotopy k) with hχ₀
      have hχ₀e : IsEquivariantCochain χ₀ := fun g x => by
        rw [hχ₀, LinearMap.comp_apply, LinearMap.comp_apply,
          prismOp_translate R H.homotopy (fun a t y => H.equivariant a t y), hψ]
      have hχ₀A : ∀ x ∈ supportedIn R (f ⁻¹' A) k, χ₀ x = 0 := fun x hx =>
        hψA _ (prismOp_supported R H.homotopy k (fun t y hy => by
          change f (H.lift (t, y)) ∈ A
          rw [H.lift_spec]
          exact hGA t _ hy) hx)
      have hχ₀L : Off f L χ₀ := fun x hx =>
        hψo _ (prismOp_supported R H.homotopy k (fun t y hy => by
          change f (H.lift (t, y)) ∈ Kᶜ
          rw [H.lift_spec]
          exact hG t _ hy) hx)
      have e1 : ψ₁ = ψ - χ₀.comp (boundary R k) := by
        refine LinearMap.ext fun x => ?_
        have h0 := prismOp_succ R H.homotopy k x
        rw [push_id] at h0
        have h1 := congrArg ψ h0
        rw [map_sub, map_add, show ψ (boundary R (k + 1) (prismOp R H.homotopy (k + 1) x)) = 0
          from DFunLike.congr_fun hψc _, zero_add] at h1
        rw [LinearMap.sub_apply]
        exact (sub_eq_of_eq_add' (by rw [← sub_eq_iff_eq_add]; exact h1)).symm
      obtain ⟨χ₁, hχ₁, hχ₁N, hχ₁L, hχ₁u⟩ := excision_open hf hNo hLc.isClosed.isOpen_compl
        hψ₁e hψ₁c hψ₁N hψ₁L
      set ψ₂ := ψ₁ - χ₁.comp (boundary R k) with hψ₂
      have e2 : ψ₂ = ψ - (χ₀ + χ₁).comp (boundary R k) := by
        rw [hψ₂, e1, LinearMap.add_comp]
        abel
      refine ⟨ψ₂, eq_sub hψ₁e (eq_comp_boundary hχ₁),
        cocycle_sub hψ₁c (cocycle_comp_boundary χ₁), fun x hx => ?_,
        fun h => absurd h (by omega), fun k' e => ?_⟩
      · change ψ₁ x - χ₁ (boundary R k x) = 0
        rw [hχ₁u x hx, sub_self]
      · obtain rfl : k' = k := by omega
        refine ⟨χ₀ + χ₁, eq_add hχ₀e hχ₁, fun x hx => ?_, hχ₀L.add hχ₁L, e2⟩
        rw [LinearMap.add_apply, hχ₀A x hx,
          hχ₁N x (supportedComplex_mono (preimage_mono hAN) _ hx), add_zero]
  obtain ⟨ψ₂, hψ₂e, hψ₂c, hψ₂v, hψ₂0, hψ₂χ⟩ := step
  set K₂ := (N ∪ Lᶜ)ᶜ with hK₂
  have hK₂e : K₂ = L ∩ Nᶜ := by rw [hK₂, compl_union, compl_compl, inter_comm]
  have hK₂c : IsCompact K₂ := hK₂e ▸ hLc.inter_right hNo.isClosed_compl
  have hK₂L : K₂ ⊆ L := hK₂e ▸ inter_subset_left
  have hK₂A : K₂ ⊆ Aᶜ := fun x hx hxA => hx (Or.inl (hAN hxA))
  have hψ₂o : Off f K₂ ψ₂ := by
    unfold Off
    rw [hK₂, compl_compl]
    exact hψ₂v
  have hψ₂A : ∀ x ∈ supportedIn R (f ⁻¹' A) q, ψ₂ x = 0 := fun x hx =>
    hψ₂v x (supportedComplex_mono (preimage_mono (hAN.trans subset_union_left)) q hx)
  have hcapL : Bounds R f univ p (cap R hf p q h ψ₂ (μ.chain L hLc)) := by
    have a1 := cap_congr hf h hψ hψc hψA hψo (μ.sub_mem K L hK hLc hKL)
    have a2 := a1.add hb
    rw [sub_add_cancel] at a2
    cases q with
    | zero => rwa [hψ₂0 rfl]
    | succ k =>
      obtain ⟨χ, hχ, hχA, hχL, e⟩ := hψ₂χ k rfl
      change ψ₂ = ψ - χ.comp (boundary R k) at e
      rw [e, cap_sub]
      exact a2.sub (cap_rel_coboundary hf μ h hχ hχA hLc hχL)
  have hcap₂ : Bounds R f univ p (cap R hf p q h ψ₂ (μ.chain K₂ hK₂c)) := by
    have a1 := cap_congr hf h hψ₂e hψ₂c hψ₂A hψ₂o (μ.sub_mem K₂ L hK₂c hLc hK₂L)
    have := hcapL.sub a1
    rwa [sub_sub_cancel] at this
  set ψM := ψ₂.comp (push R (inclTop hf Aᶜ) q) with hψM
  set KM := inclBase (Aᶜ : Set X) ⁻¹' K₂ with hKM
  have hKMc : IsCompact KM := by
    refine IsInducing.subtypeVal.isCompact_preimage' hK₂c ?_
    rw [Subtype.range_val]
    exact hK₂A
  have hjKM : inclBase (Aᶜ : Set X) '' KM = K₂ := by
    refine image_preimage_eq_of_subset ?_
    change K₂ ⊆ range (Subtype.val : (Aᶜ : Set X) → X)
    rw [Subtype.range_val]
    exact hK₂A
  have hψMe : IsEquivariantCochain ψM :=
    equivariant_comp_push (inclTop hf Aᶜ) (fun _ _ => rfl) hψ₂e
  have hψMc : IsCocycle ψM := by
    refine LinearMap.ext fun x => ?_
    change ψ₂ (push R (inclTop hf Aᶜ) q (boundary R q x)) = 0
    rw [push_boundary]
    exact DFunLike.congr_fun hψ₂c _
  have hψMo : Off (restrictCover hf Aᶜ) KM ψM := fun x hx =>
    hψ₂o _ (push_supportedIn R (inclTop hf Aᶜ) (A := restrictCover hf Aᶜ ⁻¹' KMᶜ)
      (fun y hy => hy) q hx)
  set ν := interiorFamily μ hA with hν
  set z := ν.chain KM hKMc with hz
  have hzr : IsRep ν univ KM hKMc z := by
    refine ⟨mem_supportedIn_univ _, ν.relative KM hKMc, ?_⟩
    rw [← hz, sub_self]
    exact Submodule.zero_mem _
  have hnat : push R (inclTop hf Aᶜ) p (cap R (restrictCover_covering hf Aᶜ) p q h ψM z) =
      cap R hf p q h ψ₂ (push ℤ (inclBase Aᶜ) (n + 1) z) := by
    unfold cap
    rw [hψM, baseCap_natural hf (restrictCover_covering hf Aᶜ) (inclTop hf Aᶜ)
      (inclBase Aᶜ) (fun _ _ => rfl) (incl_square hf Aᶜ) h hψ₂e, intCast_push]
  have hpush : Bounds R f univ p (push R (inclTop hf Aᶜ) p
      (cap R (restrictCover_covering hf Aᶜ) p q h ψM z)) := by
    have a1 : push ℤ (inclBase Aᶜ) (n + 1) z - μ.chain K₂ hK₂c ∈
        LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ A (n + 1) ⊔
          supportedIn ℤ K₂ᶜ (n + 1) := by
      have a2 := interiorChain_spec μ hA KM hKMc
      have e : μ.chain (inclBase Aᶜ '' KM) (hKMc.image (inclBase Aᶜ).continuous) =
          μ.chain K₂ hK₂c := by
        congr 1
      rw [e, hjKM] at a2
      exact (sup_le_sup_right le_sup_left _ : LinearMap.range (boundary ℤ (n + 1)) ⊔
        supportedIn ℤ K₂ᶜ (n + 1) ≤ _) a2
    have a3 := cap_congr hf h hψ₂e hψ₂c hψ₂A hψ₂o a1
    rw [hnat]
    have := a3.add hcap₂
    rwa [sub_add_cancel] at this
  have hbM : Bounds R (restrictCover hf Aᶜ) univ p
      (cap R (restrictCover_covering hf Aᶜ) p q h ψM z) := by
    set x := cap R (restrictCover_covering hf Aᶜ) p q h ψM z with hx
    have hxc : x ∈ (singularComplex R (invariantPart hf (Aᶜ : Set X))).cycles p :=
      cap_cycle (restrictCover_covering hf Aᶜ) h hψMe hψMc hψMo hzr.relative
    obtain ⟨w, -, hw⟩ := hpush
    have hWm : ∀ y, W.final y ∈ f ⁻¹' Aᶜ := fun y => by
      change f (W.lift (1, y)) ∈ Aᶜ
      rw [W.lift_spec]
      exact away_one_not_mem (f y)
    let r : C(E, invariantPart hf (Aᶜ : Set X)) :=
      ⟨fun y => ⟨W.final y, hWm y⟩, Continuous.subtype_mk W.final.continuous _⟩
    have hstay : ∀ t (y : invariantPart hf (Aᶜ : Set X)), W.lift (t, y.1) ∈ f ⁻¹' Aᶜ := by
      intro t y
      change f (W.lift (t, y.1)) ∈ Aᶜ
      rw [W.lift_spec]
      exact deform_not_mem (fun t s hs => awayParameter_pos hs) t y.2
    let T : ContinuousMap.Homotopy (ContinuousMap.id (invariantPart hf (Aᶜ : Set X)))
        (r.comp (inclTop hf Aᶜ)) :=
      { toFun := fun y => ⟨W.lift (y.1, y.2.1), hstay y.1 y.2⟩
        continuous_toFun := Continuous.subtype_mk (W.lift.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
        map_zero_left := fun y => Subtype.ext (W.zero y.1)
        map_one_left := fun y => rfl }
    have hT : x - push R (r.comp (inclTop hf Aᶜ)) p x ∈
        LinearMap.range (boundary R p) ⊔
          supportedIn R (∅ : Set (invariantPart hf (Aᶜ : Set X))) p := by
      have := push_sub_mem R T p (S := (∅ : Set (invariantPart hf (Aᶜ : Set X))))
        (S₀ := (∅ : Set (invariantPart hf (Aᶜ : Set X)))) (fun _ y hy => hy.elim) x (fun k e => by
          subst e
          change boundary R k x ∈ _
          rw [show boundary R k x = 0 from hxc]
          exact Submodule.zero_mem _)
      rwa [push_id] at this
    have h0 : supportedIn R (∅ : Set (invariantPart hf (Aᶜ : Set X))) p = ⊥ := by
      refine eq_bot_iff.mpr (supported_le fun τ hτ => ?_)
      exact (hτ (vertex 0)).elim
    rw [h0, sup_bot_eq] at hT
    obtain ⟨w₁, hw₁⟩ := hT
    refine ⟨w₁ + push R r (p + 1) w, ?_, ?_⟩
    · rw [preimage_univ]
      exact mem_supportedIn_univ _
    · rw [map_add, hw₁, ← push_boundary, ← hw, push_comp, sub_add_cancel]
  have hdual : Dual R (restrictCover_covering hf Aᶜ) ν univ := dual_univ
  have hco := hdual.inj p q h ψM KM hKMc (subset_univ _) hψMe hψMc hψMo z hzr hbM
  cases q with
  | zero =>
    change ψM = 0 at hco
    change ψ = 0
    rw [← hψ₂0 rfl]
    have hcov : (Aᶜ : Set X) ∪ (N ∪ Lᶜ) = univ := by
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ A
      exacts [Or.inr (Or.inl (hAN hx)), Or.inl hx]
    refine cochain_zero_cover (f := f) hcov (fun x hx => ?_) hψ₂v
    obtain ⟨x₀, rfl⟩ := exists_push_incl hf Aᶜ hx
    exact DFunLike.congr_fun hco x₀
  | succ k =>
    obtain ⟨a, ⟨ha, K₃, hK₃, -, hao⟩, hψMa⟩ := hco
    obtain ⟨χ, hχ, hχA, hχL, e⟩ := hψ₂χ k rfl
    change ψ₂ = ψ - χ.comp (boundary R k) at e
    set θ := extendCochain hf Aᶜ a with hθ
    have hθe : IsEquivariantCochain θ := extendCochain_equivariant hf Aᶜ ha
    set K₄ := K₂ ∪ inclBase (Aᶜ : Set X) '' K₃ with hK₄
    have hK₄c : IsCompact K₄ := hK₂c.union (hK₃.image (inclBase Aᶜ).continuous)
    have hK₄A : A ⊆ K₄ᶜ := by
      rintro x hx (h | ⟨y, -, rfl⟩)
      exacts [hK₂A h hx, y.2 hx]
    have hcov : (Aᶜ : Set X) ∪ K₄ᶜ = univ := by
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ A
      exacts [Or.inr (hK₄A hx), Or.inl hx]
    have hθo : Off f (inclBase Aᶜ '' K₃) θ := extendCochain_off hf Aᶜ hao
    set ρ := ψ₂ - θ.comp (boundary R k) with hρ
    have hρA : ∀ x ∈ supportedIn R (f ⁻¹' Aᶜ) (k + 1), ρ x = 0 := by
      intro x hx
      obtain ⟨x₀, rfl⟩ := exists_push_incl hf Aᶜ hx
      rw [hρ, LinearMap.sub_apply, LinearMap.comp_apply, ← push_boundary, hθ, extendCochain_push]
      exact sub_eq_zero.mpr (DFunLike.congr_fun hψMa x₀)
    have hρK : Off f K₄ ρ :=
      (hψ₂o.mono subset_union_left).sub (hθo.comp_boundary.mono subset_union_right)
    obtain ⟨τ, hτ, -, hτK, hρτ⟩ := cocycle_cover hf hA.isOpen_compl hK₄c.isClosed.isOpen_compl
      hcov (eq_sub hψ₂e (eq_comp_boundary hθe))
      (cocycle_sub hψ₂c (cocycle_comp_boundary θ)) hρA hρK
    have hθK : Off f K₄ θ := hθo.mono subset_union_right
    refine ⟨θ + τ + χ, ⟨eq_add (eq_add hθe hτ) hχ, fun x hx => ?_, K₄ ∪ L, hK₄c.union hLc,
      ((hθK.add hτK).mono subset_union_left).add (hχL.mono subset_union_right)⟩, ?_⟩
    · have hx4 := supportedComplex_mono (preimage_mono (f := f) hK₄A) _ hx
      rw [LinearMap.add_apply, LinearMap.add_apply, hθK x hx4, hτK x hx4, hχA x hx, add_zero,
        add_zero]
    · rw [LinearMap.add_comp, LinearMap.add_comp, ← hρτ]
      change ψ = θ.comp (boundary R k) + (ψ₂ - θ.comp (boundary R k)) + χ.comp (boundary R k)
      rw [e]
      abel

end Novikov.LefschetzDuality
