module

public import Novikov.LefschetzDuality.Dual

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E M : Type u} [TopologicalSpace E]
  [TopologicalSpace M] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, M)}
  {hf : IsQuotientCoveringMap f π} {N : ℕ} {μ : OrientationFamily M N} {U V : Set M} {p q : ℕ}

lemma supported_inter {p : ℕ} {S T : Set M} {x : Chains R E p}
    (h₁ : x ∈ supportedIn R (f ⁻¹' S) p) (h₂ : x ∈ supportedIn R (f ⁻¹' T) p) :
    x ∈ supportedIn R (f ⁻¹' (S ∩ T)) p := by
  rw [preimage_inter]
  change x ∈ (supportedComplex R (f ⁻¹' S ∩ f ⁻¹' T)).chains p
  rw [supportedComplex_inter]
  exact ⟨h₁, h₂⟩

omit [Group π] [MulAction π E] [ContinuousConstSMul π E] in
lemma cocycle_add {ψ χ : Chains R E q →ₗ[R] MonoidAlgebra R π} (h : IsCocycle ψ)
    (h' : IsCocycle χ) : IsCocycle (ψ + χ) := by
  unfold IsCocycle at *
  rw [LinearMap.add_comp, h, h', add_zero]

omit [Group π] [MulAction π E] [ContinuousConstSMul π E] in
lemma cocycle_sub {ψ χ : Chains R E q →ₗ[R] MonoidAlgebra R π} (h : IsCocycle ψ)
    (h' : IsCocycle χ) : IsCocycle (ψ - χ) := by
  unfold IsCocycle at *
  rw [LinearMap.sub_comp, h, h', sub_zero]

omit [Group π] [MulAction π E] [ContinuousConstSMul π E] in
lemma cocycle_smul {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π} (h : IsCocycle ψ) (r : R) :
    IsCocycle (r • ψ) := by
  unfold IsCocycle at *
  rw [LinearMap.smul_comp, h, smul_zero]

omit [MulAction π E] [ContinuousConstSMul π E] in
lemma cocycle_comp_boundary (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) :
    IsCocycle (ψ.comp (boundary R q)) :=
  comp_boundary_boundary ψ

lemma cobound_of_cochain {q : ℕ} {V₁ V₂ : Set M} {ψ χ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (h₁ : Cobound f V₁ q ψ) (h₂ : Cobound f V₂ q χ) :
    Cobound f (V₁ ∪ V₂) q (ψ + χ) := by
  cases q with
  | zero =>
    change ψ + χ = 0
    rw [show ψ = 0 from h₁, show χ = 0 from h₂, add_zero]
  | succ k =>
    obtain ⟨a, ⟨ha, K, hK, hKV, hao⟩, rfl⟩ := h₁
    obtain ⟨b, ⟨hb, L, hL, hLV, hbo⟩, rfl⟩ := h₂
    exact ⟨a + b, ⟨eq_add ha hb, K ∪ L, hK.union hL, union_subset_union hKV hLV,
      (hao.mono subset_union_left).add (hbo.mono subset_union_right)⟩, by
        rw [LinearMap.add_comp]⟩

lemma eq_add_of_three {z₁ z₂ z₃ : Chains ℤ M N} (h : p + q = N)
    {α : Chains R E q →ₗ[R] MonoidAlgebra R π} {K : Set M} (ho : Off f K α)
    (hz : z₃ ∈ supportedIn ℤ Kᶜ N) :
    cap R hf p q h α (z₁ + z₂ + z₃) = cap R hf p q h α (z₁ + z₂) := by
  rw [cap_add_chain, cap_off hf h ho hz, add_zero]

lemma eq_add_of_three' {z₁ z₂ z₃ : Chains ℤ M N} (h : p + q = N)
    {β : Chains R E q →ₗ[R] MonoidAlgebra R π} {K : Set M} (ho : Off f K β)
    (hz : z₁ ∈ supportedIn ℤ Kᶜ N) :
    cap R hf p q h β (z₁ + z₂ + z₃) = cap R hf p q h β (z₂ + z₃) := by
  rw [add_assoc, cap_add_chain, cap_off hf h ho hz, zero_add]

section Three

variable {z₁ z₂ z₃ : Chains ℤ M N} {K₁ K₂ : Set M} {hK₁ : IsCompact K₁} {hK₂ : IsCompact K₂}
  {hK : IsCompact (K₁ ∪ K₂)}

lemma rep_left (h₁ : z₁ ∈ supportedIn ℤ U N) (h₂ : z₂ ∈ supportedIn ℤ U N)
    (h₃ : z₃ ∈ supportedIn ℤ K₁ᶜ N)
    (hz : IsRep μ (U ∪ V) (K₁ ∪ K₂) hK (z₁ + z₂ + z₃)) : IsRep μ U K₁ hK₁ (z₁ + z₂) := by
  have hm := hz.mono μ (hK := hK₁) subset_union_left
  refine ⟨add_mem h₁ h₂, ?_, ?_⟩
  · have hr := hm.relative
    cases N with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ n =>
      refine (Subcomplex.projection_mem_cycles _).mpr ?_
      have hr' : boundary ℤ n (z₁ + z₂ + z₃) ∈ supportedIn ℤ K₁ᶜ n :=
        (Subcomplex.projection_mem_cycles _).mp hr
      change boundary ℤ n (z₁ + z₂) ∈ supportedIn ℤ K₁ᶜ n
      rw [show z₁ + z₂ = z₁ + z₂ + z₃ - z₃ by abel, map_sub]
      exact sub_mem hr' ((supportedComplex ℤ K₁ᶜ).d_mem h₃)
  · have e : z₁ + z₂ - μ.chain K₁ hK₁ = (z₁ + z₂ + z₃ - μ.chain K₁ hK₁) - z₃ := by abel
    rw [e]
    exact sub_mem hm.homologous (Submodule.mem_sup_right h₃)

lemma rep_right (h₂ : z₂ ∈ supportedIn ℤ V N) (h₃ : z₃ ∈ supportedIn ℤ V N)
    (h₁ : z₁ ∈ supportedIn ℤ K₂ᶜ N)
    (hz : IsRep μ (U ∪ V) (K₁ ∪ K₂) hK (z₁ + z₂ + z₃)) : IsRep μ V K₂ hK₂ (z₂ + z₃) := by
  have hm := hz.mono μ (hK := hK₂) subset_union_right
  refine ⟨add_mem h₂ h₃, ?_, ?_⟩
  · have hr := hm.relative
    cases N with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ n =>
      refine (Subcomplex.projection_mem_cycles _).mpr ?_
      have hr' : boundary ℤ n (z₁ + z₂ + z₃) ∈ supportedIn ℤ K₂ᶜ n :=
        (Subcomplex.projection_mem_cycles _).mp hr
      change boundary ℤ n (z₂ + z₃) ∈ supportedIn ℤ K₂ᶜ n
      rw [show z₂ + z₃ = z₁ + z₂ + z₃ - z₁ by abel, map_sub]
      exact sub_mem hr' ((supportedComplex ℤ K₂ᶜ).d_mem h₁)
  · have e : z₂ + z₃ - μ.chain K₂ hK₂ = (z₁ + z₂ + z₃ - μ.chain K₂ hK₂) - z₁ := by abel
    rw [e]
    exact sub_mem hm.homologous (Submodule.mem_sup_right h₁)

lemma rep_middle {K : Set M} {hKc : IsCompact K} (h₁ : K ⊆ K₁) (h₂' : K ⊆ K₂)
    (h₂ : z₂ ∈ supportedIn ℤ (U ∩ V) N) (hz₁ : z₁ ∈ supportedIn ℤ K₂ᶜ N)
    (hz₃ : z₃ ∈ supportedIn ℤ K₁ᶜ N)
    (hz : IsRep μ (U ∪ V) (K₁ ∪ K₂) hK (z₁ + z₂ + z₃)) : IsRep μ (U ∩ V) K hKc z₂ := by
  have hm := hz.mono μ (hK := hKc) (h₁.trans subset_union_left)
  have hz₁' : z₁ ∈ supportedIn ℤ Kᶜ N :=
    supportedComplex_mono (compl_subset_compl.mpr h₂') N hz₁
  have hz₃' : z₃ ∈ supportedIn ℤ Kᶜ N :=
    supportedComplex_mono (compl_subset_compl.mpr h₁) N hz₃
  refine ⟨h₂, ?_, ?_⟩
  · have hr := hm.relative
    cases N with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ n =>
      refine (Subcomplex.projection_mem_cycles _).mpr ?_
      have hr' : boundary ℤ n (z₁ + z₂ + z₃) ∈ supportedIn ℤ Kᶜ n :=
        (Subcomplex.projection_mem_cycles _).mp hr
      change boundary ℤ n z₂ ∈ supportedIn ℤ Kᶜ n
      rw [show z₂ = z₁ + z₂ + z₃ - z₁ - z₃ by abel, map_sub, map_sub]
      exact sub_mem (sub_mem hr' ((supportedComplex ℤ Kᶜ).d_mem hz₁'))
        ((supportedComplex ℤ Kᶜ).d_mem hz₃')
  · have e : z₂ - μ.chain K hKc = (z₁ + z₂ + z₃ - μ.chain K hKc) - z₁ - z₃ := by abel
    rw [e]
    exact sub_mem (sub_mem hm.homologous (Submodule.mem_sup_right hz₁'))
      (Submodule.mem_sup_right hz₃')

end Three

variable [T2Space M]

lemma van_union [LocallyCompactSpace M] (hU : IsOpen U) (hV : IsOpen V)
    (hA : Dual R hf μ U) (hB : Dual R hf μ V) (hW : Dual R hf μ (U ∩ V)) (q : ℕ) (hq : N < q) :
    Van R π f (U ∪ V) q := by
  rintro ψ ⟨hψ, K, hK, hKV, ho⟩ hc
  obtain ⟨K₁, K₂, hK₁, hK₂, h₁, h₂, rfl⟩ := compact_split hU hV hK hKV
  obtain ⟨α, β, hα, hβ, hαo, hβo, rfl⟩ := split_cochain hf hψ ho
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hd : α.comp (boundary R (k + 1)) = -(β.comp (boundary R (k + 1))) := by
    rw [eq_neg_iff_add_eq_zero, ← LinearMap.add_comp]
    exact hc
  have hθ2 : Off f K₂ (α.comp (boundary R (k + 1))) := by
    rw [hd]
    intro c hc'
    rw [LinearMap.neg_apply, hβo.comp_boundary c hc', neg_zero]
  obtain ⟨χ, hχ, hχ₁, hχ₂, hθ'⟩ := excision_cochain hf hK₁ hK₂ (eq_comp_boundary hα)
    (cocycle_comp_boundary α) hαo.comp_boundary hθ2
  set θ' := α.comp (boundary R (k + 1)) - χ.comp (boundary R (k + 1)) with hθdef
  have hθ'c : IsCocycle θ' := cocycle_sub (cocycle_comp_boundary α) (cocycle_comp_boundary χ)
  have hW' := hW.van (k + 1 + 1) (by omega) θ'
    ⟨eq_sub (eq_comp_boundary hα) (eq_comp_boundary hχ), K₁ ∩ K₂, hK₁.inter hK₂,
      inter_subset_inter h₁ h₂, hθ'⟩ hθ'c
  obtain ⟨γ, ⟨hγ, K₃, hK₃, hK₃W, hγo⟩, hγθ⟩ := hW'
  have hα' : IsCocycle (α - χ - γ) := by
    unfold IsCocycle
    rw [LinearMap.sub_comp, LinearMap.sub_comp, ← hθdef, hγθ, sub_self]
  have hβ' : IsCocycle (β + χ + γ) := by
    have : β + χ + γ = α + β - (α - χ - γ) := by abel
    rw [this]
    exact cocycle_sub hc hα'
  have a := hA.van (k + 1) hq (α - χ - γ) ⟨eq_sub (eq_sub hα hχ) hγ, K₁ ∪ K₃, hK₁.union hK₃,
    union_subset h₁ (hK₃W.trans inter_subset_left),
    ((hαo.mono subset_union_left).sub (hχ₁.mono subset_union_left)).sub
      (hγo.mono subset_union_right)⟩ hα'
  have b := hB.van (k + 1) hq (β + χ + γ) ⟨eq_add (eq_add hβ hχ) hγ, K₂ ∪ K₃, hK₂.union hK₃,
    union_subset h₂ (hK₃W.trans inter_subset_right),
    ((hβo.mono subset_union_left).add (hχ₂.mono subset_union_left)).add
      (hγo.mono subset_union_right)⟩ hβ'
  have := cobound_of_cochain a b
  rwa [show α - χ - γ + (β + χ + γ) = α + β by abel] at this

lemma surj_union [LocallyCompactSpace M] (hU : IsOpen U) (hV : IsOpen V)
    (hA : Dual R hf μ U) (hB : Dual R hf μ V) (hW : Dual R hf μ (U ∩ V)) (p q : ℕ)
    (h : p + q = N) : Surj R hf μ (U ∪ V) p q h := by
  intro c hcU hcyc
  have hUo : IsOpen (f ⁻¹' U) := hU.preimage f.continuous
  have hVo : IsOpen (f ⁻¹' V) := hV.preimage f.continuous
  rw [preimage_union] at hcU
  have hrel : (Excision.smallComplex R (f ⁻¹' U) (f ⁻¹' V)).projection.f p c ∈
      (Excision.smallComplex R (f ⁻¹' U) (f ⁻¹' V)).quotientComplex.cycles p := by
    cases p with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ k =>
      refine (Subcomplex.projection_mem_cycles _).mpr ?_
      rw [show (singularComplex R E).d k c = 0 from hcyc]
      exact Submodule.zero_mem _
  obtain ⟨w₀, hw₀, hsm⟩ := Excision.exists_small_representative (R := R) hUo hVo c hcU hrel
  have hsm' : c - boundary R p w₀ ∈ supportedIn R (f ⁻¹' U) p ⊔ supportedIn R (f ⁻¹' V) p :=
    hsm
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsm'
  have hw₀' : w₀ ∈ supportedIn R (f ⁻¹' (U ∪ V)) (p + 1) := by rwa [preimage_union]
  have hsum : c = boundary R p w₀ + a + b := by rw [add_assoc, hab, add_sub_cancel]
  have finish : ∀ (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) (K : Set M) (hK : IsCompact K)
      (z : Chains ℤ M N), IsEquivariantCochain ψ → IsCocycle ψ → K ⊆ U ∪ V → Off f K ψ →
      IsRep μ (U ∪ V) K hK z → Bounds R f (U ∪ V) p (a + b - cap R hf p q h ψ z) →
      ∃ ψ : Chains R E q →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain ψ ∧ IsCocycle ψ ∧
        ∃ (K : Set M) (hK : IsCompact K), K ⊆ U ∪ V ∧ Off f K ψ ∧
          ∃ z, IsRep μ (U ∪ V) K hK z ∧ Bounds R f (U ∪ V) p (c - cap R hf p q h ψ z) := by
    intro ψ K hK z hψ hψc hKV ho hz hb'
    refine ⟨ψ, hψ, hψc, K, hK, hKV, ho, z, hz, ?_⟩
    have e : c - cap R hf p q h ψ z = boundary R p w₀ + (a + b - cap R hf p q h ψ z) := by
      rw [hsum]
      abel
    rw [e]
    exact Bounds.add ⟨w₀, hw₀', rfl⟩ hb'
  have combine : ∀ (x y : Chains R E p), x ∈ supportedIn R (f ⁻¹' U) p →
      x ∈ (singularComplex R E).cycles p → y ∈ supportedIn R (f ⁻¹' V) p →
      y ∈ (singularComplex R E).cycles p →
      ∀ (φ : Chains R E q →ₗ[R] MonoidAlgebra R π) (K : Set M) (hK : IsCompact K)
        (z : Chains ℤ M N), IsEquivariantCochain φ → IsCocycle φ → K ⊆ U ∪ V → Off f K φ →
        IsRep μ (U ∪ V) K hK z →
        ∀ e : Chains R E p, Bounds R f (U ∪ V) p e → a + b = e + cap R hf p q h φ z + x + y →
        ∃ ψ : Chains R E q →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain ψ ∧ IsCocycle ψ ∧
          ∃ (K : Set M) (hK : IsCompact K), K ⊆ U ∪ V ∧ Off f K ψ ∧
            ∃ z, IsRep μ (U ∪ V) K hK z ∧ Bounds R f (U ∪ V) p (c - cap R hf p q h ψ z) := by
    intro x y hx hxc hy hyc φ K hK z hφ hφc hKV ho hz e he hsplit
    obtain ⟨α, hα, hαc, Ka, hKa, hKaU, hαo, za, hza, hxb⟩ := hA.surj p q h x hx hxc
    obtain ⟨β, hβ, hβc, Kb, hKb, hKbV, hβo, zb, hzb, hyb⟩ := hB.surj p q h y hy hyc
    set L := K ∪ Ka ∪ Kb with hL
    have hLc : IsCompact L := (hK.union hKa).union hKb
    have hLV : L ⊆ U ∪ V := union_subset (union_subset hKV
      (hKaU.trans subset_union_left)) (hKbV.trans subset_union_right)
    obtain ⟨Z, hZ⟩ := exists_rep μ (hU.union hV) hLc hLV
    have hKL : K ⊆ L := subset_union_left.trans subset_union_left
    have hKaL : Ka ⊆ L := subset_union_right.trans subset_union_left
    have hKbL : Kb ⊆ L := subset_union_right
    have i1 := cap_indep (hf := hf) (μ := μ) (hU.union hV) h hφ hφc hKV ho hz
      (hZ.mono μ (hK := hK) hKL)
    have i2 := cap_indep (hf := hf) (μ := μ) (hU.union hV) h hα hαc
      (hKaU.trans subset_union_left) hαo (hza.mono_open μ subset_union_left)
      (hZ.mono μ (hK := hKa) hKaL)
    have i3 := cap_indep (hf := hf) (μ := μ) (hU.union hV) h hβ hβc
      (hKbV.trans subset_union_right) hβo (hzb.mono_open μ subset_union_right)
      (hZ.mono μ (hK := hKb) hKbL)
    refine finish (φ + α + β) L hLc Z (eq_add (eq_add hφ hα) hβ)
      (cocycle_add (cocycle_add hφc hαc) hβc) hLV
      (((ho.mono hKL).add (hαo.mono hKaL)).add (hβo.mono hKbL)) hZ ?_
    have e' : a + b - cap R hf p q h (φ + α + β) Z =
        e + (cap R hf p q h φ z - cap R hf p q h φ Z) +
          (x - cap R hf p q h α za) + (cap R hf p q h α za - cap R hf p q h α Z) +
          (y - cap R hf p q h β zb) + (cap R hf p q h β zb - cap R hf p q h β Z) := by
      rw [hsplit, cap_add, cap_add]
      abel
    rw [e']
    exact ((((he.add i1).add (hxb.mono subset_union_left)).add i2).add
      (hyb.mono subset_union_right)).add i3
  cases p with
  | zero =>
    refine combine a b ha (Complex.mem_cycles_zero _ _) hb (Complex.mem_cycles_zero _ _)
      0 ∅ isCompact_empty (by
        exact (exists_rep μ (hU.union hV) isCompact_empty (empty_subset _)).choose)
      (eq_zero' q) (by
        unfold IsCocycle
        rw [LinearMap.zero_comp]) (empty_subset _) (fun c _ => rfl)
      (exists_rep μ (hU.union hV) isCompact_empty (empty_subset _)).choose_spec 0 Bounds.zero ?_
    have h0 : ∀ z : Chains ℤ M N, cap R hf 0 q h (0 : Chains R E q →ₗ[R] MonoidAlgebra R π) z = 0 :=
      fun z => baseCap_zero hf h _
    rw [h0, zero_add, zero_add]
  | succ k =>
    have hcyc' : boundary R k c = 0 := hcyc
    have hab' : boundary R k a = -boundary R k b := by
      have h0 := congrArg (boundary R k) hsum
      rw [hcyc', map_add, map_add, show boundary R k (boundary R (k + 1) w₀) = 0 from
        (singularComplex R E).d_sq k w₀, zero_add] at h0
      exact eq_neg_of_add_eq_zero_left h0.symm
    have heU : boundary R k a ∈ supportedIn R (f ⁻¹' U) k :=
      (supportedComplex R (f ⁻¹' U)).d_mem ha
    have heV : boundary R k a ∈ supportedIn R (f ⁻¹' V) k := by
      rw [hab']
      exact neg_mem ((supportedComplex R (f ⁻¹' V)).d_mem hb)
    have hecyc : boundary R k a ∈ (singularComplex R E).cycles k :=
      (singularComplex R E).d_mem_cycles k a
    have hdeg : k + (q + 1) = N := by omega
    obtain ⟨θ, hθ, hθc, K₃, hK₃, hK₃W, hθo, zW, hzW, ⟨we, hwe, hwe'⟩⟩ :=
      hW.surj k (q + 1) hdeg _ (supported_inter heU heV) hecyc
    have hweU : we ∈ supportedIn R (f ⁻¹' U) (k + 1) :=
      supportedComplex_mono (preimage_mono inter_subset_left) _ hwe
    have hweV : we ∈ supportedIn R (f ⁻¹' V) (k + 1) :=
      supportedComplex_mono (preimage_mono inter_subset_right) _ hwe
    have hcapθ : cap R hf k (q + 1) hdeg θ zW = boundary R k a - boundary R k we := by
      rw [← hwe', sub_sub_cancel]
    obtain ⟨α, ⟨hα, K₁, hK₁, hK₁U, hαo⟩, hαθ⟩ := hA.inj k (q + 1) hdeg θ K₃ hK₃
      (hK₃W.trans inter_subset_left) hθ hθc hθo zW (hzW.mono_open μ inter_subset_left)
      ⟨a - we, sub_mem ha hweU, by rw [hcapθ, map_sub]⟩
    obtain ⟨β, ⟨hβ, K₂, hK₂, hK₂V, hβo⟩, hβθ⟩ := hB.inj k (q + 1) hdeg θ K₃ hK₃
      (hK₃W.trans inter_subset_right) hθ hθc hθo zW (hzW.mono_open μ inter_subset_right)
      ⟨-b - we, sub_mem (neg_mem hb) hweV, by rw [hcapθ, hab', map_sub, map_neg]⟩
    set L₁ := K₁ ∪ K₃ with hL₁
    set L₂ := K₂ ∪ K₃ with hL₂
    have hL₁c : IsCompact L₁ := hK₁.union hK₃
    have hL₂c : IsCompact L₂ := hK₂.union hK₃
    have hL₁U : L₁ ⊆ U := union_subset hK₁U (hK₃W.trans inter_subset_left)
    have hL₂V : L₂ ⊆ V := union_subset hK₂V (hK₃W.trans inter_subset_right)
    have hαL : Off f L₁ α := hαo.mono subset_union_left
    have hβL : Off f L₂ β := hβo.mono subset_union_left
    obtain ⟨z₁, z₂, z₃, z₁U, z₁K, z₂W, z₃V, z₃K, hz⟩ :=
      exists_three (μ := μ) hU hV hL₁c hL₂c hL₁U hL₂V
    have hz₂ : IsRep μ (U ∩ V) K₃ hK₃ z₂ :=
      rep_middle (hKc := hK₃) subset_union_right subset_union_right z₂W z₁K z₃K hz
    obtain ⟨g, hg, hge⟩ := cap_indep (hf := hf) (μ := μ) (hU.inter hV) hdeg hθ hθc hK₃W hθo
      hz₂ hzW
    have hdeg' : k + 1 + q = N := h
    set ε : R := (-1) ^ (k + 1) with hε
    have hε2 : ε * ε = 1 := by
      rw [hε, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hθK₁ : z₁ ∈ supportedIn ℤ K₃ᶜ N :=
      supportedComplex_mono (compl_subset_compl.mpr subset_union_right) N z₁K
    have hθK₃ : z₃ ∈ supportedIn ℤ K₃ᶜ N :=
      supportedComplex_mono (compl_subset_compl.mpr subset_union_right) N z₃K
    have hcapθ₁ : cap R hf k (q + 1) hdeg θ (z₁ + z₂) = cap R hf k (q + 1) hdeg θ z₂ := by
      rw [cap_add_chain, cap_off hf hdeg hθo hθK₁, zero_add]
    have hcapθ₃ : cap R hf k (q + 1) hdeg θ (z₂ + z₃) = cap R hf k (q + 1) hdeg θ z₂ := by
      rw [cap_add_chain, cap_off hf hdeg hθo hθK₃, add_zero]
    have hz₂eq : cap R hf k (q + 1) hdeg θ z₂ =
        boundary R k a - boundary R k we + boundary R k g := by
      rw [← hcapθ]
      exact eq_add_of_sub_eq' hge
    have hrep1 := rep_left (μ := μ) (hK₁ := hL₁c) (V := V) z₁U
      (supportedComplex_mono inter_subset_left N z₂W) z₃K hz
    have hrep2 := rep_right (μ := μ) (hK₂ := hL₂c) (U := U)
      (supportedComplex_mono inter_subset_right N z₂W) z₃V z₁K hz
    have hbα : boundary R k (cap R hf (k + 1) q hdeg' α (z₁ + z₂)) =
        ε • cap R hf k (q + 1) hdeg θ z₂ := by
      have hr := hrep1.relative
      rw [cap_boundary hf (n := k + q) rfl hdeg' hdeg (by omega) hα,
        baseCap_boundary_zero hf rfl (by omega) hαL hr, zero_add, ← hαθ, hcapθ₁]
    have hbβ : boundary R k (cap R hf (k + 1) q hdeg' β (z₂ + z₃)) =
        ε • cap R hf k (q + 1) hdeg θ z₂ := by
      have hr := hrep2.relative
      rw [cap_boundary hf (n := k + q) rfl hdeg' hdeg (by omega) hβ,
        baseCap_boundary_zero hf rfl (by omega) hβL hr, zero_add, ← hβθ, hcapθ₃]
    have hgU : g ∈ supportedIn R (f ⁻¹' U) (k + 1) :=
      supportedComplex_mono (preimage_mono inter_subset_left) _ hg
    have hgV : g ∈ supportedIn R (f ⁻¹' V) (k + 1) :=
      supportedComplex_mono (preimage_mono inter_subset_right) _ hg
    set x := a - ε • cap R hf (k + 1) q hdeg' α (z₁ + z₂) - we + g with hx
    set y := b + ε • cap R hf (k + 1) q hdeg' β (z₂ + z₃) + we - g with hy
    have hxU : x ∈ supportedIn R (f ⁻¹' U) (k + 1) :=
      add_mem (sub_mem (sub_mem ha (Submodule.smul_mem _ _
        (cap_supported hf hdeg' α hrep1.supported))) hweU) hgU
    have hyV : y ∈ supportedIn R (f ⁻¹' V) (k + 1) :=
      sub_mem (add_mem (add_mem hb (Submodule.smul_mem _ _
        (cap_supported hf hdeg' β hrep2.supported))) hweV) hgV
    have hxc : x ∈ (singularComplex R E).cycles (k + 1) := by
      change boundary R k x = 0
      rw [hx, map_add, map_sub, map_sub, map_smul, hbα, smul_smul, hε2, one_smul, hz₂eq]
      abel
    have hyc : y ∈ (singularComplex R E).cycles (k + 1) := by
      change boundary R k y = 0
      rw [hy, map_sub, map_add, map_add, map_smul, hbβ, smul_smul, hε2, one_smul, hz₂eq,
        show boundary R k b = -boundary R k a by rw [hab', neg_neg]]
      abel
    have hφc : IsCocycle (α - β) := by
      unfold IsCocycle
      rw [LinearMap.sub_comp, ← hαθ, ← hβθ, sub_self]
    have hφo : Off f (L₁ ∪ L₂) (α - β) :=
      (hαL.mono subset_union_left).sub (hβL.mono subset_union_right)
    have hcapφ : cap R hf (k + 1) q h (α - β) (z₁ + z₂ + z₃) =
        cap R hf (k + 1) q hdeg' α (z₁ + z₂) - cap R hf (k + 1) q hdeg' β (z₂ + z₃) := by
      rw [cap_sub, eq_add_of_three h hαL z₃K, eq_add_of_three' h hβL z₁K]
    refine combine x y hxU hxc hyV hyc (ε • (α - β)) (L₁ ∪ L₂) (hL₁c.union hL₂c)
      (z₁ + z₂ + z₃) (eq_smul (eq_sub hα hβ) ε) (cocycle_smul hφc ε)
      (union_subset_union hL₁U hL₂V) (hφo.smul ε) hz 0 Bounds.zero ?_
    rw [cap_smul, hcapφ, hx, hy, zero_add, smul_sub]
    abel

lemma inj_union [LocallyCompactSpace M] (hU : IsOpen U) (hV : IsOpen V)
    (hA : Dual R hf μ U) (hB : Dual R hf μ V) (hW : Dual R hf μ (U ∩ V)) (p q : ℕ)
    (h : p + q = N) : Inj R hf μ (U ∪ V) p q h := by
  intro ψ K hK hKV hψ hψc ho z hz hbd
  have hUo : IsOpen (f ⁻¹' U) := hU.preimage f.continuous
  have hVo : IsOpen (f ⁻¹' V) := hV.preimage f.continuous
  obtain ⟨K₁, K₂, hK₁, hK₂, h₁, h₂, rfl⟩ := compact_split hU hV hK hKV
  obtain ⟨α, β, hα, hβ, hαo, hβo, hsum⟩ := split_cochain hf hψ ho
  have key : ∀ (L₁ L₂ : Set M) (hL₁ : IsCompact L₁) (hL₂ : IsCompact L₂), L₁ ⊆ U → L₂ ⊆ V →
      K₁ ⊆ L₁ → K₂ ⊆ L₂ → ∀ (α β : Chains R E q →ₗ[R] MonoidAlgebra R π),
      IsEquivariantCochain α → IsEquivariantCochain β → Off f L₁ α → Off f L₂ β → ψ = α + β →
      ∃ z₁ z₂ z₃ : Chains ℤ M N, ∃ (z₁U : z₁ ∈ supportedIn ℤ U N)
        (z₂W : z₂ ∈ supportedIn ℤ (U ∩ V) N) (z₃V : z₃ ∈ supportedIn ℤ V N),
        z₁ ∈ supportedIn ℤ L₂ᶜ N ∧ z₃ ∈ supportedIn ℤ L₁ᶜ N ∧
        IsRep μ (U ∪ V) (L₁ ∪ L₂) (hL₁.union hL₂) (z₁ + z₂ + z₃) ∧
        ∃ wU ∈ supportedIn R (f ⁻¹' U) (p + 1), ∃ wV ∈ supportedIn R (f ⁻¹' V) (p + 1),
          cap R hf p q h α (z₁ + z₂) + cap R hf p q h β (z₂ + z₃) =
            boundary R p wU + boundary R p wV := by
    intro L₁ L₂ hL₁ hL₂ hL₁U hL₂V hKL₁ hKL₂ α β hα hβ hαo hβo hsum
    obtain ⟨z₁, z₂, z₃, z₁U, z₁K, z₂W, z₃V, z₃K, hz'⟩ :=
      exists_three (μ := μ) hU hV hL₁ hL₂ hL₁U hL₂V
    have i := cap_indep (hf := hf) (μ := μ) (hU.union hV) h hψ hψc hKV ho
      (hz'.mono μ (hK := hK) (union_subset_union hKL₁ hKL₂)) hz
    have hb' := i.add hbd
    rw [sub_add_cancel] at hb'
    have e : cap R hf p q h ψ (z₁ + z₂ + z₃) =
        cap R hf p q h α (z₁ + z₂) + cap R hf p q h β (z₂ + z₃) := by
      rw [hsum, cap_add, eq_add_of_three h hαo z₃K, eq_add_of_three' h hβo z₁K]
    rw [e] at hb'
    have hrep1 := rep_left (μ := μ) (hK₁ := hL₁) (V := V) z₁U
      (supportedComplex_mono inter_subset_left N z₂W) z₃K hz'
    have hrep2 := rep_right (μ := μ) (hK₂ := hL₂) (U := U)
      (supportedComplex_mono inter_subset_right N z₂W) z₃V z₁K hz'
    obtain ⟨y, hy, hye⟩ := hb'
    rw [preimage_union] at hy
    have hsm : cap R hf p q h α (z₁ + z₂) + cap R hf p q h β (z₂ + z₃) ∈
        supportedIn R (f ⁻¹' U) p ⊔ supportedIn R (f ⁻¹' V) p :=
      add_mem (Submodule.mem_sup_left (cap_supported hf h α hrep1.supported))
        (Submodule.mem_sup_right (cap_supported hf h β hrep2.supported))
    obtain ⟨y', hy', hye'⟩ := homologous_in R hUo hVo hsm hy hye
    obtain ⟨wU, hwU, wV, hwV, rfl⟩ := Submodule.mem_sup.mp hy'
    exact ⟨z₁, z₂, z₃, z₁U, z₂W, z₃V, z₁K, z₃K, hz', wU, hwU, wV, hwV,
      hye'.trans (map_add _ _ _)⟩
  cases q with
  | zero =>
    have hp : p = N := h
    have hc : α.comp (boundary R 0) = -(β.comp (boundary R 0)) := by
      rw [eq_neg_iff_add_eq_zero, ← LinearMap.add_comp, ← hsum]
      exact hψc
    have hθ2 : Off f K₂ (α.comp (boundary R 0)) := by
      rw [hc]
      intro c hc'
      rw [LinearMap.neg_apply, hβo.comp_boundary c hc', neg_zero]
    obtain ⟨χ, hχ, hχ₁, hχ₂, hθ'⟩ := excision_cochain hf hK₁ hK₂ (eq_comp_boundary hα)
      (cocycle_comp_boundary α) hαo.comp_boundary hθ2
    set α₀ := α - χ with hα₀
    set β₀ := β + χ with hβ₀
    have hsum₀ : ψ = α₀ + β₀ := by
      rw [hsum, hα₀, hβ₀]
      abel
    have hθdef : α.comp (boundary R 0) - χ.comp (boundary R 0) = α₀.comp (boundary R 0) := by
      rw [hα₀, LinearMap.sub_comp]
    rw [hθdef] at hθ'
    have hα₀e : IsEquivariantCochain α₀ := eq_sub hα hχ
    have hβ₀e : IsEquivariantCochain β₀ := eq_add hβ hχ
    have hα₀o : Off f K₁ α₀ := hαo.sub hχ₁
    have hβ₀o : Off f K₂ β₀ := hβo.add hχ₂
    set θ := α₀.comp (boundary R 0) with hθ
    have hθe : IsEquivariantCochain θ := eq_comp_boundary hα₀e
    have hθc : IsCocycle θ := cocycle_comp_boundary α₀
    have hθW : K₁ ∩ K₂ ⊆ U ∩ V := inter_subset_inter h₁ h₂
    have hγ : Cobound f (U ∩ V) 1 θ := by
      cases p with
      | zero =>
        exact hW.van 1 (by omega) θ ⟨hθe, K₁ ∩ K₂, hK₁.inter hK₂, hθW, hθ'⟩ hθc
      | succ k =>
        obtain ⟨z₁, z₂, z₃, z₁U, z₂W, z₃V, z₁K, z₃K, hz', wU, hwU, wV, hwV, hw⟩ :=
          key K₁ K₂ hK₁ hK₂ h₁ h₂ Subset.rfl Subset.rfl α₀ β₀ hα₀e hβ₀e hα₀o hβ₀o hsum₀
        have hrep1 := rep_left (μ := μ) (hK₁ := hK₁) (V := V) z₁U
          (supportedComplex_mono inter_subset_left N z₂W) z₃K hz'
        have hrep2 := rep_right (μ := μ) (hK₂ := hK₂) (U := U)
          (supportedComplex_mono inter_subset_right N z₂W) z₃V z₁K hz'
        have hz₂ : IsRep μ (U ∩ V) (K₁ ∩ K₂) (hK₁.inter hK₂) z₂ :=
          rep_middle (hKc := hK₁.inter hK₂) inter_subset_left inter_subset_right z₂W z₁K z₃K hz'
        have hdeg : k + 1 = N := by omega
        have hdeg' : k + 1 + 0 = N := h
        have hdeg'' : k + (0 + 1) = N := by omega
        set x := cap R hf (k + 1) 0 h α₀ (z₁ + z₂) - boundary R (k + 1) wU with hx
        have hxU : x ∈ supportedIn R (f ⁻¹' U) (k + 1) :=
          sub_mem (cap_supported hf h α₀ hrep1.supported)
            ((supportedComplex R (f ⁻¹' U)).d_mem hwU)
        have hxV : x ∈ supportedIn R (f ⁻¹' V) (k + 1) := by
          have e : x = -(cap R hf (k + 1) 0 h β₀ (z₂ + z₃) - boundary R (k + 1) wV) := by
            rw [hx, eq_sub_of_add_eq hw]
            abel
          rw [e]
          exact neg_mem (sub_mem (cap_supported hf h β₀ hrep2.supported)
            ((supportedComplex R (f ⁻¹' V)).d_mem hwV))
        have hbx : boundary R k x = (-1 : R) ^ (k + 1) • cap R hf k (0 + 1) hdeg'' θ z₂ := by
          have hθK₁ : z₁ ∈ supportedIn ℤ (K₁ ∩ K₂)ᶜ N :=
            supportedComplex_mono (compl_subset_compl.mpr inter_subset_right) N z₁K
          rw [hx, map_sub, show boundary R k (boundary R (k + 1) wU) = 0 from
            (singularComplex R E).d_sq k wU, sub_zero,
            cap_boundary hf (n := k + 0) rfl hdeg' hdeg'' (by omega) hα₀e,
            baseCap_boundary_zero hf rfl (by omega) hα₀o hrep1.relative, zero_add, ← hθ,
            cap_add_chain, cap_off hf hdeg'' hθ' hθK₁, zero_add]
        have hcapθ : Bounds R f (U ∩ V) k (cap R hf k (0 + 1) hdeg'' θ z₂) := by
          refine ⟨(-1 : R) ^ (k + 1) • x,
            Submodule.smul_mem _ _ (supported_inter hxU hxV), ?_⟩
          rw [map_smul, hbx, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
        exact hW.inj k (0 + 1) hdeg'' θ (K₁ ∩ K₂) (hK₁.inter hK₂) hθW hθe hθc hθ' z₂ hz₂ hcapθ
    obtain ⟨γ, ⟨hγe, K₄, hK₄, hK₄W, hγo⟩, hγθ⟩ := hγ
    set α₁ := α₀ - γ with hα₁
    set β₁ := β₀ + γ with hβ₁
    have hα₁c : IsCocycle α₁ := by
      unfold IsCocycle
      rw [hα₁, LinearMap.sub_comp, ← hθ, hγθ, sub_self]
    have hβ₁c : IsCocycle β₁ := by
      have e : β₁ = ψ - α₁ := by
        rw [hsum₀, hα₁, hβ₁]
        abel
      rw [e]
      exact cocycle_sub hψc hα₁c
    have hsum₁ : ψ = α₁ + β₁ := by
      rw [hsum₀, hα₁, hβ₁]
      abel
    set L₁ := K₁ ∪ K₄ with hL₁
    set L₂ := K₂ ∪ K₄ with hL₂
    have hL₁c : IsCompact L₁ := hK₁.union hK₄
    have hL₂c : IsCompact L₂ := hK₂.union hK₄
    have hL₁U : L₁ ⊆ U := union_subset h₁ (hK₄W.trans inter_subset_left)
    have hL₂V : L₂ ⊆ V := union_subset h₂ (hK₄W.trans inter_subset_right)
    have hα₁e : IsEquivariantCochain α₁ := eq_sub hα₀e hγe
    have hβ₁e : IsEquivariantCochain β₁ := eq_add hβ₀e hγe
    have hα₁o : Off f L₁ α₁ :=
      (hα₀o.mono subset_union_left).sub (hγo.mono subset_union_right)
    have hβ₁o : Off f L₂ β₁ :=
      (hβ₀o.mono subset_union_left).add (hγo.mono subset_union_right)
    obtain ⟨z₁, z₂, z₃, z₁U, z₂W, z₃V, z₁K, z₃K, hz', wU, hwU, wV, hwV, hw⟩ :=
      key L₁ L₂ hL₁c hL₂c hL₁U hL₂V subset_union_left subset_union_left α₁ β₁ hα₁e hβ₁e
        hα₁o hβ₁o hsum₁
    have hrep1 := rep_left (μ := μ) (hK₁ := hL₁c) (V := V) z₁U
      (supportedComplex_mono inter_subset_left N z₂W) z₃K hz'
    have hrep2 := rep_right (μ := μ) (hK₂ := hL₂c) (U := U)
      (supportedComplex_mono inter_subset_right N z₂W) z₃V z₁K hz'
    set x := cap R hf p 0 h α₁ (z₁ + z₂) - boundary R p wU with hx
    have hx' : x = -(cap R hf p 0 h β₁ (z₂ + z₃) - boundary R p wV) := by
      rw [hx, eq_sub_of_add_eq hw]
      abel
    have hxU : x ∈ supportedIn R (f ⁻¹' U) p :=
      sub_mem (cap_supported hf h α₁ hrep1.supported) ((supportedComplex R (f ⁻¹' U)).d_mem hwU)
    have hxV : x ∈ supportedIn R (f ⁻¹' V) p := by
      rw [hx']
      exact neg_mem (sub_mem (cap_supported hf h β₁ hrep2.supported)
        ((supportedComplex R (f ⁻¹' V)).d_mem hwV))
    have hxc : x ∈ (singularComplex R E).cycles p := by
      rw [hx]
      refine sub_mem (cap_cycle hf h hα₁e hα₁c hα₁o hrep1.relative) ?_
      exact (singularComplex R E).boundaries_le_cycles p (LinearMap.mem_range_self _ _)
    clear_value x
    obtain ⟨ε, hε, hεc, K₅, hK₅, hK₅W, hεo, zW, hzW, ⟨g, hg, hge⟩⟩ :=
      hW.surj p 0 h x (supported_inter hxU hxV) hxc
    have hgU : g ∈ supportedIn R (f ⁻¹' U) (p + 1) :=
      supportedComplex_mono (preimage_mono inter_subset_left) _ hg
    have hgV : g ∈ supportedIn R (f ⁻¹' V) (p + 1) :=
      supportedComplex_mono (preimage_mono inter_subset_right) _ hg
    have hK₅U : K₅ ⊆ U := hK₅W.trans inter_subset_left
    have hK₅V : K₅ ⊆ V := hK₅W.trans inter_subset_right
    have finish : ∀ (W : Set M), IsOpen W → Dual R hf μ W → ∀ (L : Set M) (hL : IsCompact L),
        L ⊆ W → K₅ ⊆ W → U ∩ V ⊆ W → ∀ (γ : Chains R E 0 →ₗ[R] MonoidAlgebra R π),
        IsEquivariantCochain γ → IsCocycle γ → Off f L γ → ∀ zL, IsRep μ W L hL zL →
        ∀ (s : R), Bounds R f W p (cap R hf p 0 h γ zL - s • x) →
        ∀ (δ : Chains R E 0 →ₗ[R] MonoidAlgebra R π), IsEquivariantCochain δ → IsCocycle δ →
        Off f K₅ δ → Bounds R f W p (x - cap R hf p 0 h δ zW) → γ - s • δ = 0 := by
      intro W hWo hWd L hL hLW hK₅' hUV γ hγ' hγc hγo' zL hzL s hbγ δ hδ hδc hδo hbδ
      have hLK : IsCompact (L ∪ K₅) := hL.union hK₅
      have hLKW : L ∪ K₅ ⊆ W := union_subset hLW hK₅'
      obtain ⟨Z, hZ⟩ := exists_rep μ hWo hLK hLKW
      have i1 := cap_indep (hf := hf) (μ := μ) hWo h hγ' hγc hLW hγo'
        (hZ.mono μ (hK := hL) subset_union_left) hzL
      have i2 := cap_indep (hf := hf) (μ := μ) hWo h hδ hδc hK₅' hδo
        (hzW.mono_open μ hUV) (hZ.mono μ (hK := hK₅) subset_union_right)
      have hco : IsCocycle (γ - s • δ) := cocycle_sub hγc (cocycle_smul hδc s)
      have hoff : Off f (L ∪ K₅) (γ - s • δ) :=
        (hγo'.mono subset_union_left).sub ((hδo.mono subset_union_right).smul s)
      refine hWd.inj p 0 h (γ - s • δ) (L ∪ K₅) hLK hLKW (eq_sub hγ' (eq_smul hδ s)) hco hoff
        Z hZ ?_
      have e : cap R hf p 0 h (γ - s • δ) Z =
          (cap R hf p 0 h γ Z - cap R hf p 0 h γ zL) + (cap R hf p 0 h γ zL - s • x) +
            s • (x - cap R hf p 0 h δ zW) +
              s • (cap R hf p 0 h δ zW - cap R hf p 0 h δ Z) := by
        rw [cap_sub, cap_smul, smul_sub, smul_sub]
        abel
      rw [e]
      exact ((i1.add hbγ).add (hbδ.smul s)).add (i2.smul s)
    have hA0 : α₁ - (1 : R) • ε = 0 := by
      refine finish U hU hA L₁ hL₁c hL₁U hK₅U inter_subset_left α₁ hα₁e hα₁c hα₁o (z₁ + z₂)
        hrep1 1 ?_ ε hε hεc hεo (Bounds.mono ⟨g, hg, hge⟩ inter_subset_left)
      rw [one_smul]
      refine ⟨wU, hwU, ?_⟩
      rw [hx, sub_sub_cancel]
    have hB0 : β₁ - (-1 : R) • ε = 0 := by
      refine finish V hV hB L₂ hL₂c hL₂V hK₅V inter_subset_right β₁ hβ₁e hβ₁c hβ₁o (z₂ + z₃)
        hrep2 (-1) ?_ ε hε hεc hεo (Bounds.mono ⟨g, hg, hge⟩ inter_subset_right)
      refine ⟨wV, hwV, ?_⟩
      rw [neg_one_smul, sub_neg_eq_add, hx']
      abel
    change ψ = 0
    rw [one_smul, sub_eq_zero] at hA0
    rw [neg_one_smul, sub_neg_eq_add] at hB0
    rw [hsum₁, hA0, add_comm, hB0]
  | succ q =>
    have hc : α.comp (boundary R (q + 1)) = -(β.comp (boundary R (q + 1))) := by
      rw [eq_neg_iff_add_eq_zero, ← LinearMap.add_comp, ← hsum]
      exact hψc
    have hθ2 : Off f K₂ (α.comp (boundary R (q + 1))) := by
      rw [hc]
      intro c hc'
      rw [LinearMap.neg_apply, hβo.comp_boundary c hc', neg_zero]
    obtain ⟨χ, hχ, hχ₁, hχ₂, hθ'⟩ := excision_cochain hf hK₁ hK₂ (eq_comp_boundary hα)
      (cocycle_comp_boundary α) hαo.comp_boundary hθ2
    set α₀ := α - χ with hα₀
    set β₀ := β + χ with hβ₀
    have hsum₀ : ψ = α₀ + β₀ := by
      rw [hsum, hα₀, hβ₀]
      abel
    have hθdef : α.comp (boundary R (q + 1)) - χ.comp (boundary R (q + 1)) =
        α₀.comp (boundary R (q + 1)) := by
      rw [hα₀, LinearMap.sub_comp]
    rw [hθdef] at hθ'
    have hα₀e : IsEquivariantCochain α₀ := eq_sub hα hχ
    have hβ₀e : IsEquivariantCochain β₀ := eq_add hβ hχ
    have hα₀o : Off f K₁ α₀ := hαo.sub hχ₁
    have hβ₀o : Off f K₂ β₀ := hβo.add hχ₂
    set θ := α₀.comp (boundary R (q + 1)) with hθ
    have hθe : IsEquivariantCochain θ := eq_comp_boundary hα₀e
    have hθc : IsCocycle θ := cocycle_comp_boundary α₀
    have hθW : K₁ ∩ K₂ ⊆ U ∩ V := inter_subset_inter h₁ h₂
    have hγ : Cobound f (U ∩ V) (q + 2) θ := by
      cases p with
      | zero =>
        exact hW.van (q + 2) (by omega) θ ⟨hθe, K₁ ∩ K₂, hK₁.inter hK₂, hθW, hθ'⟩ hθc
      | succ k =>
        obtain ⟨z₁, z₂, z₃, z₁U, z₂W, z₃V, z₁K, z₃K, hz', wU, hwU, wV, hwV, hw⟩ :=
          key K₁ K₂ hK₁ hK₂ h₁ h₂ Subset.rfl Subset.rfl α₀ β₀ hα₀e hβ₀e hα₀o hβ₀o hsum₀
        have hrep1 := rep_left (μ := μ) (hK₁ := hK₁) (V := V) z₁U
          (supportedComplex_mono inter_subset_left N z₂W) z₃K hz'
        have hrep2 := rep_right (μ := μ) (hK₂ := hK₂) (U := U)
          (supportedComplex_mono inter_subset_right N z₂W) z₃V z₁K hz'
        have hz₂ : IsRep μ (U ∩ V) (K₁ ∩ K₂) (hK₁.inter hK₂) z₂ :=
          rep_middle (hKc := hK₁.inter hK₂) inter_subset_left inter_subset_right z₂W z₁K z₃K hz'
        have hdeg : k + (q + 2) = N := by omega
        set x := cap R hf (k + 1) (q + 1) h α₀ (z₁ + z₂) - boundary R (k + 1) wU with hx
        have hxU : x ∈ supportedIn R (f ⁻¹' U) (k + 1) :=
          sub_mem (cap_supported hf h α₀ hrep1.supported)
            ((supportedComplex R (f ⁻¹' U)).d_mem hwU)
        have hxV : x ∈ supportedIn R (f ⁻¹' V) (k + 1) := by
          have e : x = -(cap R hf (k + 1) (q + 1) h β₀ (z₂ + z₃) - boundary R (k + 1) wV) := by
            rw [hx, eq_sub_of_add_eq hw]
            abel
          rw [e]
          exact neg_mem (sub_mem (cap_supported hf h β₀ hrep2.supported)
            ((supportedComplex R (f ⁻¹' V)).d_mem hwV))
        have hbx : boundary R k x = (-1 : R) ^ (k + 1) • cap R hf k (q + 2) hdeg θ z₂ := by
          have hθK₁ : z₁ ∈ supportedIn ℤ (K₁ ∩ K₂)ᶜ N :=
            supportedComplex_mono (compl_subset_compl.mpr inter_subset_right) N z₁K
          rw [hx, map_sub, show boundary R k (boundary R (k + 1) wU) = 0 from
            (singularComplex R E).d_sq k wU, sub_zero,
            cap_boundary hf (n := k + (q + 1)) rfl h hdeg (by omega) hα₀e,
            baseCap_boundary_zero hf rfl (by omega) hα₀o hrep1.relative, zero_add, ← hθ,
            cap_add_chain, cap_off hf hdeg hθ' hθK₁, zero_add]
        have hcapθ : Bounds R f (U ∩ V) k (cap R hf k (q + 2) hdeg θ z₂) := by
          refine ⟨(-1 : R) ^ (k + 1) • x,
            Submodule.smul_mem _ _ (supported_inter hxU hxV), ?_⟩
          rw [map_smul, hbx, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
        exact hW.inj k (q + 2) hdeg θ (K₁ ∩ K₂) (hK₁.inter hK₂) hθW hθe hθc hθ' z₂ hz₂ hcapθ
    obtain ⟨γ, ⟨hγe, K₄, hK₄, hK₄W, hγo⟩, hγθ⟩ := hγ
    set α₁ := α₀ - γ with hα₁
    set β₁ := β₀ + γ with hβ₁
    have hα₁c : IsCocycle α₁ := by
      unfold IsCocycle
      rw [hα₁, LinearMap.sub_comp, ← hθ, hγθ, sub_self]
    have hβ₁c : IsCocycle β₁ := by
      have e : β₁ = ψ - α₁ := by
        rw [hsum₀, hα₁, hβ₁]
        abel
      rw [e]
      exact cocycle_sub hψc hα₁c
    have hsum₁ : ψ = α₁ + β₁ := by
      rw [hsum₀, hα₁, hβ₁]
      abel
    set L₁ := K₁ ∪ K₄ with hL₁
    set L₂ := K₂ ∪ K₄ with hL₂
    have hL₁c : IsCompact L₁ := hK₁.union hK₄
    have hL₂c : IsCompact L₂ := hK₂.union hK₄
    have hL₁U : L₁ ⊆ U := union_subset h₁ (hK₄W.trans inter_subset_left)
    have hL₂V : L₂ ⊆ V := union_subset h₂ (hK₄W.trans inter_subset_right)
    have hα₁e : IsEquivariantCochain α₁ := eq_sub hα₀e hγe
    have hβ₁e : IsEquivariantCochain β₁ := eq_add hβ₀e hγe
    have hα₁o : Off f L₁ α₁ :=
      (hα₀o.mono subset_union_left).sub (hγo.mono subset_union_right)
    have hβ₁o : Off f L₂ β₁ :=
      (hβ₀o.mono subset_union_left).add (hγo.mono subset_union_right)
    obtain ⟨z₁, z₂, z₃, z₁U, z₂W, z₃V, z₁K, z₃K, hz', wU, hwU, wV, hwV, hw⟩ :=
      key L₁ L₂ hL₁c hL₂c hL₁U hL₂V subset_union_left subset_union_left α₁ β₁ hα₁e hβ₁e
        hα₁o hβ₁o hsum₁
    have hrep1 := rep_left (μ := μ) (hK₁ := hL₁c) (V := V) z₁U
      (supportedComplex_mono inter_subset_left N z₂W) z₃K hz'
    have hrep2 := rep_right (μ := μ) (hK₂ := hL₂c) (U := U)
      (supportedComplex_mono inter_subset_right N z₂W) z₃V z₁K hz'
    set x := cap R hf p (q + 1) h α₁ (z₁ + z₂) - boundary R p wU with hx
    have hx' : x = -(cap R hf p (q + 1) h β₁ (z₂ + z₃) - boundary R p wV) := by
      rw [hx, eq_sub_of_add_eq hw]
      abel
    have hxU : x ∈ supportedIn R (f ⁻¹' U) p :=
      sub_mem (cap_supported hf h α₁ hrep1.supported) ((supportedComplex R (f ⁻¹' U)).d_mem hwU)
    have hxV : x ∈ supportedIn R (f ⁻¹' V) p := by
      rw [hx']
      exact neg_mem (sub_mem (cap_supported hf h β₁ hrep2.supported)
        ((supportedComplex R (f ⁻¹' V)).d_mem hwV))
    have hxc : x ∈ (singularComplex R E).cycles p := by
      rw [hx]
      refine sub_mem (cap_cycle hf h hα₁e hα₁c hα₁o hrep1.relative) ?_
      exact (singularComplex R E).boundaries_le_cycles p (LinearMap.mem_range_self _ _)
    clear_value x
    obtain ⟨ε, hε, hεc, K₅, hK₅, hK₅W, hεo, zW, hzW, ⟨g, hg, hge⟩⟩ :=
      hW.surj p (q + 1) h x (supported_inter hxU hxV) hxc
    have hgU : g ∈ supportedIn R (f ⁻¹' U) (p + 1) :=
      supportedComplex_mono (preimage_mono inter_subset_left) _ hg
    have hgV : g ∈ supportedIn R (f ⁻¹' V) (p + 1) :=
      supportedComplex_mono (preimage_mono inter_subset_right) _ hg
    have hK₅U : K₅ ⊆ U := hK₅W.trans inter_subset_left
    have hK₅V : K₅ ⊆ V := hK₅W.trans inter_subset_right
    have finish : ∀ (W : Set M), IsOpen W → Dual R hf μ W → ∀ (L : Set M) (hL : IsCompact L),
        L ⊆ W → K₅ ⊆ W → U ∩ V ⊆ W → ∀ (γ : Chains R E (q + 1) →ₗ[R] MonoidAlgebra R π),
        IsEquivariantCochain γ → IsCocycle γ → Off f L γ → ∀ zL, IsRep μ W L hL zL →
        ∀ (s : R), Bounds R f W p (cap R hf p (q + 1) h γ zL - s • x) →
        ∀ (δ : Chains R E (q + 1) →ₗ[R] MonoidAlgebra R π), IsEquivariantCochain δ →
        IsCocycle δ → Off f K₅ δ → Bounds R f W p (x - cap R hf p (q + 1) h δ zW) →
        Cobound f W (q + 1) (γ - s • δ) := by
      intro W hWo hWd L hL hLW hK₅' hUV γ hγ' hγc hγo' zL hzL s hbγ δ hδ hδc hδo hbδ
      have hLK : IsCompact (L ∪ K₅) := hL.union hK₅
      have hLKW : L ∪ K₅ ⊆ W := union_subset hLW hK₅'
      obtain ⟨Z, hZ⟩ := exists_rep μ hWo hLK hLKW
      have i1 := cap_indep (hf := hf) (μ := μ) hWo h hγ' hγc hLW hγo'
        (hZ.mono μ (hK := hL) subset_union_left) hzL
      have i2 := cap_indep (hf := hf) (μ := μ) hWo h hδ hδc hK₅' hδo
        (hzW.mono_open μ hUV) (hZ.mono μ (hK := hK₅) subset_union_right)
      have hco : IsCocycle (γ - s • δ) := cocycle_sub hγc (cocycle_smul hδc s)
      have hoff : Off f (L ∪ K₅) (γ - s • δ) :=
        (hγo'.mono subset_union_left).sub ((hδo.mono subset_union_right).smul s)
      refine hWd.inj p (q + 1) h (γ - s • δ) (L ∪ K₅) hLK hLKW (eq_sub hγ' (eq_smul hδ s)) hco
        hoff Z hZ ?_
      have e : cap R hf p (q + 1) h (γ - s • δ) Z =
          (cap R hf p (q + 1) h γ Z - cap R hf p (q + 1) h γ zL) +
            (cap R hf p (q + 1) h γ zL - s • x) +
            s • (x - cap R hf p (q + 1) h δ zW) +
              s • (cap R hf p (q + 1) h δ zW - cap R hf p (q + 1) h δ Z) := by
        rw [cap_sub, cap_smul, smul_sub, smul_sub]
        abel
      rw [e]
      exact ((i1.add hbγ).add (hbδ.smul s)).add (i2.smul s)
    have hA0 : Cobound f U (q + 1) (α₁ - (1 : R) • ε) := by
      refine finish U hU hA L₁ hL₁c hL₁U hK₅U inter_subset_left α₁ hα₁e hα₁c hα₁o (z₁ + z₂)
        hrep1 1 ?_ ε hε hεc hεo (Bounds.mono ⟨g, hg, hge⟩ inter_subset_left)
      rw [one_smul]
      refine ⟨wU, hwU, ?_⟩
      rw [hx, sub_sub_cancel]
    have hB0 : Cobound f V (q + 1) (β₁ - (-1 : R) • ε) := by
      refine finish V hV hB L₂ hL₂c hL₂V hK₅V inter_subset_right β₁ hβ₁e hβ₁c hβ₁o (z₂ + z₃)
        hrep2 (-1) ?_ ε hε hεc hεo (Bounds.mono ⟨g, hg, hge⟩ inter_subset_right)
      refine ⟨wV, hwV, ?_⟩
      rw [neg_one_smul, sub_neg_eq_add, hx']
      abel
    have := cobound_of_cochain hA0 hB0
    rwa [one_smul, neg_one_smul, sub_neg_eq_add,
      show α₁ - ε + (β₁ + ε) = α₁ + β₁ by abel, ← hsum₁] at this

omit [T2Space M] in
lemma vanHo_union (hU : IsOpen U) (hV : IsOpen V) (hA : Dual R hf μ U) (hB : Dual R hf μ V)
    (hW : Dual R hf μ (U ∩ V)) (p : ℕ) (hp : N < p) : VanHo R f (U ∪ V) p := by
  intro c hcU hcyc
  have hUo : IsOpen (f ⁻¹' U) := hU.preimage f.continuous
  have hVo : IsOpen (f ⁻¹' V) := hV.preimage f.continuous
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hcU' : c ∈ supportedIn R (f ⁻¹' U ∪ f ⁻¹' V) (k + 1) := by rwa [← preimage_union]
  have hrel : (Excision.smallComplex R (f ⁻¹' U) (f ⁻¹' V)).projection.f (k + 1) c ∈
      (Excision.smallComplex R (f ⁻¹' U) (f ⁻¹' V)).quotientComplex.cycles (k + 1) := by
    refine (Subcomplex.projection_mem_cycles _).mpr ?_
    rw [show (singularComplex R E).d k c = 0 from hcyc]
    exact Submodule.zero_mem _
  obtain ⟨w₀, hw₀, hsm⟩ := Excision.exists_small_representative (R := R) hUo hVo c hcU' hrel
  have hsm' : c - boundary R (k + 1) w₀ ∈
      supportedIn R (f ⁻¹' U) (k + 1) ⊔ supportedIn R (f ⁻¹' V) (k + 1) := hsm
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsm'
  have hw₀' : w₀ ∈ supportedIn R (f ⁻¹' (U ∪ V)) (k + 1 + 1) := by
    rw [preimage_union]
    exact hw₀
  have hsum : c = boundary R (k + 1) w₀ + a + b := by rw [add_assoc, hab, add_sub_cancel]
  have hab' : boundary R k a = -boundary R k b := by
    have h0 := congrArg (boundary R k) hsum
    rw [show boundary R k c = 0 from hcyc, map_add, map_add,
      show boundary R k (boundary R (k + 1) w₀) = 0 from (singularComplex R E).d_sq k w₀,
      zero_add] at h0
    exact eq_neg_of_add_eq_zero_left h0.symm
  have heU : boundary R k a ∈ supportedIn R (f ⁻¹' U) k :=
    (supportedComplex R (f ⁻¹' U)).d_mem ha
  have heV : boundary R k a ∈ supportedIn R (f ⁻¹' V) k := by
    rw [hab']
    exact neg_mem ((supportedComplex R (f ⁻¹' V)).d_mem hb)
  have hecyc : boundary R k a ∈ (singularComplex R E).cycles k :=
    (singularComplex R E).d_mem_cycles k a
  have he : ∃ we ∈ supportedIn R (f ⁻¹' (U ∩ V)) (k + 1), boundary R k a = boundary R k we := by
    by_cases hk : N < k
    · exact hW.vanHo k hk _ (supported_inter heU heV) hecyc
    · have hdeg : k + 0 = N := by omega
      obtain ⟨θ, hθ, hθc, K₃, hK₃, hK₃W, hθo, zW, hzW, ⟨we, hwe, hwe'⟩⟩ :=
        hW.surj k 0 hdeg _ (supported_inter heU heV) hecyc
      have hweU : we ∈ supportedIn R (f ⁻¹' U) (k + 1) :=
        supportedComplex_mono (preimage_mono inter_subset_left) _ hwe
      have h0 : θ = 0 := hA.inj k 0 hdeg θ K₃ hK₃ (hK₃W.trans inter_subset_left) hθ hθc hθo zW
        (hzW.mono_open μ inter_subset_left)
        ⟨a - we, sub_mem ha hweU, by rw [map_sub, ← hwe', sub_sub_cancel]⟩
      refine ⟨we, hwe, ?_⟩
      have hz0 : cap R hf k 0 hdeg θ zW = 0 := by
        rw [h0]
        exact baseCap_zero hf hdeg _
      rw [hz0, sub_zero] at hwe'
      exact hwe'
  obtain ⟨we, hwe, hwe'⟩ := he
  have hweU : we ∈ supportedIn R (f ⁻¹' U) (k + 1) :=
    supportedComplex_mono (preimage_mono inter_subset_left) _ hwe
  have hweV : we ∈ supportedIn R (f ⁻¹' V) (k + 1) :=
    supportedComplex_mono (preimage_mono inter_subset_right) _ hwe
  obtain ⟨u, hu, eu⟩ := hA.vanHo (k + 1) hp (a - we) (sub_mem ha hweU) (by
    change boundary R k (a - we) = 0
    rw [map_sub, ← hwe', sub_self])
  obtain ⟨v, hv, ev⟩ := hB.vanHo (k + 1) hp (b + we) (add_mem hb hweV) (by
    change boundary R k (b + we) = 0
    rw [map_add, ← hwe', hab', add_neg_cancel])
  refine ⟨w₀ + u + v, add_mem (add_mem hw₀' (supportedComplex_mono
    (preimage_mono subset_union_left) _ hu)) (supportedComplex_mono
    (preimage_mono subset_union_right) _ hv), ?_⟩
  rw [map_add, map_add, ← eu, ← ev, hsum]
  abel

end Novikov.LefschetzDuality
