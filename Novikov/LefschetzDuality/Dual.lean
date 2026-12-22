module

public import Novikov.LefschetzDuality.Manifold

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.SingularHomology.BarycentricSubdivision

namespace Novikov.LefschetzDuality

universe u v w

section Cochains

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E M : Type u} [TopologicalSpace E]
  [TopologicalSpace M] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, M)}
  (hf : IsQuotientCoveringMap f π) {q : ℕ}

open Classical in
def cut (S : Set E) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) :
    Chains R E q →ₗ[R] MonoidAlgebra R π :=
  linearExtend fun σ => if (∀ t, σ t ∈ S) then 0 else ψ (generator σ)

omit [MulAction π E] [ContinuousConstSMul π E] in
lemma cut_off (S : Set E) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) :
    ∀ c ∈ supportedIn R S q, cut S ψ c = 0 := by
  have h : supportedIn R S q ≤ LinearMap.ker (cut S ψ) := by
    refine supported_le fun σ hσ => ?_
    rw [LinearMap.mem_ker, cut, linearExtend_generator]
    exact ite_eq_left hσ
  exact fun c hc => h hc

lemma cut_equivariant {S : Set E} (hS : ∀ (g : π) (x : E), x ∈ S → g • x ∈ S)
    {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π} (hψ : IsEquivariantCochain ψ) :
    IsEquivariantCochain (cut S ψ) := by
  intro g c
  refine DFunLike.congr_fun (show (cut S ψ).comp (push R (translate π g) q) =
    (LinearMap.mulLeft R (MonoidAlgebra.single g (1 : R))).comp (cut S ψ) from
      hom_ext fun σ => ?_) c
  classical
  simp only [LinearMap.comp_apply, push_generator, cut, linearExtend_generator,
    LinearMap.mulLeft_apply]
  simp only [SplitData.mem_translate hS]
  split_ifs
  · rw [mul_zero]
  · rw [← push_generator R (translate π g), hψ]

include hf in
lemma split_cochain {K₁ K₂ : Set M} {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (ho : Off f (K₁ ∪ K₂) ψ) :
    ∃ α β : Chains R E q →ₗ[R] MonoidAlgebra R π,
      IsEquivariantCochain α ∧ IsEquivariantCochain β ∧ Off f K₁ α ∧ Off f K₂ β ∧
        ψ = α + β := by
  have h1 := cut_equivariant (preimage_invariant hf K₁ᶜ) hψ
  refine ⟨cut (f ⁻¹' K₁ᶜ) ψ, ψ - cut (f ⁻¹' K₁ᶜ) ψ, h1, eq_sub hψ h1, cut_off _ _, ?_,
    (add_sub_cancel _ _).symm⟩
  have h : supportedIn R (f ⁻¹' K₂ᶜ) q ≤ LinearMap.ker (ψ - cut (f ⁻¹' K₁ᶜ) ψ) := by
    refine supported_le fun σ hσ => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, cut, linearExtend_generator]
    split_ifs with h
    · rw [sub_zero]
      refine ho _ (generator_mem_supported fun t => ?_)
      change f (σ t) ∈ (K₁ ∪ K₂)ᶜ
      rw [compl_union]
      exact ⟨h t, hσ t⟩
    · rw [sub_self]
  exact fun c hc => h hc

include hf in
lemma excision_cochain [T2Space M] {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {θ : Chains R E (q + 1) →ₗ[R] MonoidAlgebra R π} (hθ : IsEquivariantCochain θ)
    (hcy : IsCocycle θ) (h₁ : Off f K₁ θ) (h₂ : Off f K₂ θ) :
    ∃ χ : Chains R E q →ₗ[R] MonoidAlgebra R π,
      IsEquivariantCochain χ ∧ Off f K₁ χ ∧ Off f K₂ χ ∧
        Off f (K₁ ∩ K₂) (θ - χ.comp (boundary R q)) := by
  let D : SplitData R π E :=
    { total := f ⁻¹' (K₁ᶜ ∪ K₂ᶜ)
      left := f ⁻¹' K₁ᶜ
      right := f ⁻¹' K₂ᶜ
      total_invariant := preimage_invariant hf _
      left_invariant := preimage_invariant hf _
      right_invariant := preimage_invariant hf _
      free := free_of_covering hf
      degree := 0
      fundamental := 0
      fundamental_mem := Submodule.zero_mem _ }
  have hD : D.IsSplit := by
    refine ⟨trivial, fun a _ => map_zero _, fun n x hx hr => ?_⟩
    have hrel : (Excision.smallComplex R (f ⁻¹' K₁ᶜ) (f ⁻¹' K₂ᶜ)).projection.f n x ∈
        (Excision.smallComplex R (f ⁻¹' K₁ᶜ) (f ⁻¹' K₂ᶜ)).quotientComplex.cycles n := by
      cases n with
      | zero => exact Complex.mem_cycles_zero _ _
      | succ k => exact (Subcomplex.projection_mem_cycles _).mpr hr
    obtain ⟨y, hy, h⟩ := Excision.exists_small_representative (R := R)
      (hK₁.isClosed.isOpen_compl.preimage f.continuous)
      (hK₂.isClosed.isOpen_compl.preimage f.continuous) x hx hrel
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
  · have hc' : c ∈ supportedIn R D.total (q + 1) := by
      change c ∈ supportedIn R (f ⁻¹' (K₁ᶜ ∪ K₂ᶜ)) (q + 1)
      rwa [← compl_inter]
    have h := SplitData.vanishing_succ hD hθ hs (fun y _ => DFunLike.congr_fun hcy y)
      (fun h => absurd (show (0 : ℕ) = q + 1 from h) (by omega)) c hc'
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← h, sub_self]

end Cochains

section Duality

variable (R : Type v) [CommRing R] {π : Type w} [Group π] {E M : Type u} [TopologicalSpace E]
  [TopologicalSpace M] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, M)}
  (hf : IsQuotientCoveringMap f π) {N : ℕ} (μ : OrientationFamily M N)

def Surj (V : Set M) (p q : ℕ) (h : p + q = N) : Prop :=
  ∀ c ∈ supportedIn R (f ⁻¹' V) p, c ∈ (singularComplex R E).cycles p →
    ∃ ψ : Chains R E q →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain ψ ∧ IsCocycle ψ ∧
      ∃ (K : Set M) (hK : IsCompact K), K ⊆ V ∧ Off f K ψ ∧ ∃ z, IsRep μ V K hK z ∧
        Bounds R f V p (c - cap R hf p q h ψ z)

def Inj (V : Set M) (p q : ℕ) (h : p + q = N) : Prop :=
  ∀ (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) (K : Set M) (hK : IsCompact K), K ⊆ V →
    IsEquivariantCochain ψ → IsCocycle ψ → Off f K ψ → ∀ z, IsRep μ V K hK z →
      Bounds R f V p (cap R hf p q h ψ z) → Cobound f V q ψ

variable (π f) in
def Van (V : Set M) (q : ℕ) : Prop :=
  ∀ ψ : Chains R E q →ₗ[R] MonoidAlgebra R π, CochainOn f V ψ → IsCocycle ψ →
    Cobound f V q ψ

variable (f) in
def VanHo (V : Set M) (p : ℕ) : Prop :=
  ∀ c : Chains R E p, c ∈ supportedIn R (f ⁻¹' V) p → c ∈ (singularComplex R E).cycles p →
    ∃ w ∈ supportedIn R (f ⁻¹' V) (p + 1), c = boundary R p w

structure Dual (V : Set M) : Prop where
  surj : ∀ p q h, Surj R hf μ V p q h
  inj : ∀ p q h, Inj R hf μ V p q h
  van : ∀ q, N < q → Van R π f V q
  vanHo : ∀ p, N < p → VanHo R f V p

variable {R hf μ}
variable [T2Space M] {U V : Set M} {p q : ℕ}

lemma cap_indep (hV : IsOpen V) (h : p + q = N) {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (hc : IsCocycle ψ) {K : Set M} {hK : IsCompact K} (hKV : K ⊆ V)
    (ho : Off f K ψ) {z z' : Chains ℤ M N} (hz : IsRep μ V K hK z) (hz' : IsRep μ V K hK z') :
    Bounds R f V p (cap R hf p q h ψ z - cap R hf p q h ψ z') := by
  obtain ⟨w, hw, r, hr, he⟩ := hz.sub_bounds μ hV hKV hz'
  rw [eq_add_of_sub_eq he, cap_add_chain, add_sub_cancel_right, cap_add_chain,
    cap_off hf h ho hr, add_zero]
  have h' : p + 1 + q = N + 1 := by omega
  have e := baseCap_boundary_succ hf h hψ (intCast R (N + 1) w)
  rw [hc, baseCap_zero, smul_zero, add_zero, ← intCast_boundary] at e
  exact ⟨baseCap hf (p + 1) q (N + 1) h' ψ (intCast R (N + 1) w),
    baseCap_supported hf h' ψ (intCast_supported R hw), e.symm⟩

lemma compact_split (hU : IsOpen U) (hV : IsOpen V) [LocallyCompactSpace M] {K : Set M}
    (hK : IsCompact K) (h : K ⊆ U ∪ V) :
    ∃ K₁ K₂ : Set M, IsCompact K₁ ∧ IsCompact K₂ ∧ K₁ ⊆ U ∧ K₂ ⊆ V ∧ K = K₁ ∪ K₂ :=
  hK.binary_compact_cover hU hV h

lemma exists_three (hU : IsOpen U) (hV : IsOpen V) {K₁ K₂ : Set M} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (h₁ : K₁ ⊆ U) (h₂ : K₂ ⊆ V) :
    ∃ z₁ z₂ z₃ : Chains ℤ M N, z₁ ∈ supportedIn ℤ U N ∧ z₁ ∈ supportedIn ℤ K₂ᶜ N ∧
      z₂ ∈ supportedIn ℤ (U ∩ V) N ∧ z₃ ∈ supportedIn ℤ V N ∧ z₃ ∈ supportedIn ℤ K₁ᶜ N ∧
      IsRep μ (U ∪ V) (K₁ ∪ K₂) (hK₁.union hK₂) (z₁ + z₂ + z₃) := by
  have hK := hK₁.union hK₂
  obtain ⟨z, hz⟩ := exists_rep μ (hU.union hV) hK (union_subset_union h₁ h₂)
  have hA₁ : IsOpen (U ∩ K₂ᶜ) := hU.inter hK₂.isClosed.isOpen_compl
  have hB₁ : IsOpen (V ∩ K₁ᶜ) := hV.inter hK₁.isClosed.isOpen_compl
  have hcov : z ∈ supportedIn ℤ (((U ∩ K₂ᶜ) ∪ (U ∩ V)) ∪ ((V ∩ K₁ᶜ) ∪ (K₁ ∪ K₂)ᶜ)) N := by
    have : ((U ∩ K₂ᶜ) ∪ (U ∩ V)) ∪ ((V ∩ K₁ᶜ) ∪ (K₁ ∪ K₂)ᶜ) = univ := by
      refine eq_univ_of_forall fun x => ?_
      by_cases hx₁ : x ∈ K₁
      · by_cases hx₂ : x ∈ K₂
        · exact Or.inl (Or.inr ⟨h₁ hx₁, h₂ hx₂⟩)
        · exact Or.inl (Or.inl ⟨h₁ hx₁, hx₂⟩)
      · by_cases hx₂ : x ∈ K₂
        · exact Or.inr (Or.inl ⟨h₂ hx₂, hx₁⟩)
        · exact Or.inr (Or.inr fun h => h.elim hx₁ hx₂)
    rw [this]
    exact mem_supportedIn_univ _
  obtain ⟨k, a, ha, b, hb, c, hc, d, hd, he⟩ := eventually_iterate_four ℤ hA₁ (hU.inter hV) hB₁
    hK.isClosed.isOpen_compl hcov
  have hsub : a + b + c = iterate ℤ k N z - d := by rw [he, add_sub_cancel_right]
  have hmono : ∀ {S T : Set M}, S ⊆ T → ∀ {x : Chains ℤ M N}, x ∈ supportedIn ℤ S N →
      x ∈ supportedIn ℤ T N := fun h _ hx => supportedComplex_mono h N hx
  refine ⟨a, b, c, hmono inter_subset_left ha, hmono inter_subset_right ha, hb,
    hmono inter_subset_left hc, hmono inter_subset_right hc, ?_, ?_, ?_⟩
  · exact add_mem (add_mem (hmono (inter_subset_left.trans subset_union_left) ha)
      (hmono (inter_subset_left.trans subset_union_left) hb))
      (hmono (inter_subset_left.trans subset_union_right) hc)
  · have hr := hz.relative
    cases N with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ n =>
      replace hr : boundary ℤ n z ∈ supportedIn ℤ (K₁ ∪ K₂)ᶜ n :=
        (Subcomplex.projection_mem_cycles _).mp hr
      refine (Subcomplex.projection_mem_cycles _).mpr ?_
      change boundary ℤ n (a + b + c) ∈ supportedIn ℤ (K₁ ∪ K₂)ᶜ n
      rw [hsub, map_sub, ← iterate_boundary]
      exact sub_mem (iterate_supported ℤ k hr)
        ((supportedComplex ℤ (K₁ ∪ K₂)ᶜ).d_mem hd)
  · have e : a + b + c - μ.chain (K₁ ∪ K₂) hK =
        -(z - iterate ℤ k N z) - d + (z - μ.chain (K₁ ∪ K₂) hK) := by
      rw [hsub]
      abel
    rw [e]
    exact add_mem (sub_mem (neg_mem (iterate_homotopic ℤ k hz.relative))
      (Submodule.mem_sup_right hd)) hz.homologous

end Duality

end Novikov.LefschetzDuality
