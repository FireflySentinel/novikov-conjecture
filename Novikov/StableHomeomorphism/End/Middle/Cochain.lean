module

public import Novikov.StableHomeomorphism.End.Acyclic.Duality
public import Mathlib.Algebra.Module.CharacterModule

@[expose] public section

noncomputable section

open Set Function Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.SingularHomology.Endpoints
open Novikov.LefschetzDuality

namespace Novikov.EndCollar

universe u

variable {X : Type u} [TopologicalSpace X]

theorem exists_retraction_boundaries_zero [PathConnectedSpace X] :
    ∃ π : Chains ℤ X 0 →ₗ[ℤ] Chains ℤ X 0,
      (∀ c, π c ∈ LinearMap.range (boundary ℤ 0)) ∧ ∀ c, π (boundary ℤ 0 c) = boundary ℤ 0 c := by
  obtain ⟨x⟩ : Nonempty X := PathConnectedSpace.nonempty
  set π : Chains ℤ X 0 →ₗ[ℤ] Chains ℤ X 0 :=
    LinearMap.id - (Chains.augment ℤ).smulRight (pointChain ℤ x) with hπ
  refine ⟨π, fun c => ?_, fun c => ?_⟩
  · have h : (LinearMap.range (boundary ℤ (X := X) 0)).mkQ.comp π = 0 := by
      refine hom_ext fun σ => ?_
      have hσ : generator σ = pointChain ℤ (σ (vertex 0)) :=
        congrArg generator (simplex_zero_eq_const σ)
      have h1 : Chains.augment ℤ (pointChain ℤ (σ (vertex 0)) : Chains ℤ X 0) = 1 :=
        augment_generator ..
      obtain ⟨γ, -, hγ⟩ := exists_boundary_eq_pointChain_sub (X := X) (S := univ)
        (isPathConnected_univ) (mem_univ x) (mem_univ (σ (vertex 0)))
      rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, hσ]
      refine ⟨γ, hγ.trans ?_⟩
      rw [hπ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, h1, one_smul]
    have h2 := LinearMap.congr_fun h c
    rwa [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero] at h2
  · rw [hπ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      Chains.augment_boundary ℤ, zero_smul, sub_zero]

theorem exists_boundary_section (n : ℕ) (π : Chains ℤ X n →ₗ[ℤ] Chains ℤ X n)
    (h₁ : ∀ c, π c ∈ LinearMap.range (boundary ℤ n))
    (h₂ : ∀ c, π (boundary ℤ n c) = boundary ℤ n c) :
    ∃ σ : Chains ℤ X n →ₗ[ℤ] Chains ℤ X (n + 1),
      ∀ c, boundary ℤ n (σ (boundary ℤ n c)) = boundary ℤ n c := by
  set B := LinearMap.range (boundary ℤ (X := X) n) with hB
  let r : Chains ℤ X n →ₗ[ℤ] B := π.codRestrict B h₁
  have hr (b : B) : r b.1 = b := by
    obtain ⟨c, hc⟩ := b.2
    refine Subtype.ext ?_
    change π b.1 = b.1
    rw [← hc, h₂]
  have : Module.Free ℤ (Chains ℤ X n) := inferInstanceAs (Module.Free ℤ (_ →₀ ℤ))
  have : Module.Projective ℤ B := Module.Projective.of_split B.subtype r (LinearMap.ext hr)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (boundary ℤ (X := X) n).rangeRestrict (LinearMap.id : B →ₗ[ℤ] B)
    (LinearMap.surjective_rangeRestrict _)
  refine ⟨s.comp r, fun c => ?_⟩
  have h1 : r (boundary ℤ n c) = ⟨boundary ℤ n c, c, rfl⟩ := hr ⟨_, c, rfl⟩
  have h2 := LinearMap.congr_fun hs ⟨boundary ℤ n c, c, rfl⟩
  rw [LinearMap.comp_apply, h1]
  exact congrArg Subtype.val h2

theorem exists_retraction_cycles (n : ℕ) (π : Chains ℤ X n →ₗ[ℤ] Chains ℤ X n)
    (h₁ : ∀ c, π c ∈ LinearMap.range (boundary ℤ n))
    (h₂ : ∀ c, π (boundary ℤ n c) = boundary ℤ n c) :
    ∃ ρ : Chains ℤ X (n + 1) →ₗ[ℤ] (singularComplex ℤ X).cycles (n + 1),
      ∀ z : (singularComplex ℤ X).cycles (n + 1), ρ z.1 = z := by
  obtain ⟨σ, hσ⟩ := exists_boundary_section n π h₁ h₂
  let ρ₀ : Chains ℤ X (n + 1) →ₗ[ℤ] Chains ℤ X (n + 1) :=
    LinearMap.id - σ.comp (boundary ℤ n)
  refine ⟨ρ₀.codRestrict ((singularComplex ℤ X).cycles (n + 1)) fun c => ?_, fun z => ?_⟩
  · change boundary ℤ n (c - σ (boundary ℤ n c)) = 0
    rw [map_sub, hσ, sub_self]
  · refine Subtype.ext ?_
    change (show Chains ℤ X (n + 1) from z.1) - σ (boundary ℤ n z.1) = z.1
    rw [show boundary ℤ n z.1 = 0 from z.2, map_zero, sub_zero]

theorem exists_retraction_boundaries [PathConnectedSpace X] (n : ℕ)
    (hP : ∀ i, 1 ≤ i → i ≤ n → Module.Projective ℤ (Homology ℤ X i)) :
    ∃ π : Chains ℤ X n →ₗ[ℤ] Chains ℤ X n,
      (∀ c, π c ∈ LinearMap.range (boundary ℤ n)) ∧ ∀ c, π (boundary ℤ n c) = boundary ℤ n c := by
  induction n with
  | zero => exact exists_retraction_boundaries_zero
  | succ n ih =>
    obtain ⟨π, h₁, h₂⟩ := ih fun i hi hin => hP i hi (by omega)
    obtain ⟨ρ, hρ⟩ := exists_retraction_cycles n π h₁ h₂
    have : Module.Projective ℤ ((singularComplex ℤ X).Homology (n + 1)) :=
      hP (n + 1) (by omega) le_rfl
    obtain ⟨s, hs⟩ := Module.projective_lifting_property
      ((singularComplex ℤ X).quotientMap (n + 1))
      (LinearMap.id : (singularComplex ℤ X).Homology (n + 1) →ₗ[ℤ] _)
      (Submodule.mkQ_surjective _)
    let τ : (singularComplex ℤ X).cycles (n + 1) →ₗ[ℤ] (singularComplex ℤ X).cycles (n + 1) :=
      LinearMap.id - s.comp ((singularComplex ℤ X).quotientMap (n + 1))
    refine ⟨(((singularComplex ℤ X).cycles (n + 1)).subtype.comp τ).comp ρ, fun c => ?_,
      fun c => ?_⟩
    · have h : (singularComplex ℤ X).quotientMap (n + 1) (τ (ρ c)) = 0 := by
        have h1 := LinearMap.congr_fun hs ((singularComplex ℤ X).quotientMap (n + 1) (ρ c))
        change (singularComplex ℤ X).quotientMap (n + 1)
          (s ((singularComplex ℤ X).quotientMap (n + 1) (ρ c))) =
            (singularComplex ℤ X).quotientMap (n + 1) (ρ c) at h1
        change (singularComplex ℤ X).quotientMap (n + 1)
          (ρ c - s ((singularComplex ℤ X).quotientMap (n + 1) (ρ c))) = 0
        rw [map_sub, h1, sub_self]
      exact (Submodule.Quotient.mk_eq_zero ((singularComplex ℤ X).boundariesInCycles (n + 1))).1 h
    · have hz : boundary ℤ (n + 1) c ∈ (singularComplex ℤ X).cycles (n + 1) :=
        (singularComplex ℤ X).d_mem_cycles (n + 1) c
      have h1 : ρ (boundary ℤ (n + 1) c) = ⟨_, hz⟩ := hρ ⟨_, hz⟩
      have h2 : (singularComplex ℤ X).quotientMap (n + 1) ⟨_, hz⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ⟨c, rfl⟩
      change ((τ (ρ (boundary ℤ (n + 1) c))).1 : Chains ℤ X (n + 1)) = boundary ℤ (n + 1) c
      rw [h1]
      change boundary ℤ (n + 1) c - (show Chains ℤ X (n + 1) from
        (s ((singularComplex ℤ X).quotientMap (n + 1) ⟨_, hz⟩)).1) = _
      rw [h2, map_zero]
      exact sub_zero _

theorem exists_primitive_of_cycles (n : ℕ) (π : Chains ℤ X n →ₗ[ℤ] Chains ℤ X n)
    (h₁ : ∀ c, π c ∈ LinearMap.range (boundary ℤ n))
    (h₂ : ∀ c, π (boundary ℤ n c) = boundary ℤ n c) (φ : Cochain ℤ X (n + 1))
    (hφ : ∀ z, boundary ℤ n z = 0 → φ z = 0) :
    ∃ χ : Cochain ℤ X n, coboundary ℤ n χ = φ := by
  obtain ⟨σ, hσ⟩ := exists_boundary_section n π h₁ h₂
  refine ⟨φ ∘ₗ σ ∘ₗ π, LinearMap.ext fun c => ?_⟩
  change φ (σ (π (boundary ℤ n c))) = φ c
  have h := hφ (c - σ (boundary ℤ n c)) (by rw [map_sub, hσ, sub_self])
  rw [map_sub, sub_eq_zero] at h
  rw [h₂, h]

theorem eq_zero_of_dual_homology (n : ℕ) (π : Chains ℤ X n →ₗ[ℤ] Chains ℤ X n)
    (h₁ : ∀ c, π c ∈ LinearMap.range (boundary ℤ n))
    (h₂ : ∀ c, π (boundary ℤ n c) = boundary ℤ n c)
    (hco : ∀ φ : Cochain ℤ X (n + 1), coboundary ℤ (n + 1) φ = 0 →
      ∃ χ : Cochain ℤ X n, coboundary ℤ n χ = φ)
    (f : Homology ℤ X (n + 1) →ₗ[ℤ] ℤ) : f = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_retraction_cycles n π h₁ h₂
  set φ : Cochain ℤ X (n + 1) := f ∘ₗ (singularComplex ℤ X).quotientMap (n + 1) ∘ₗ ρ with hφ
  have hd : coboundary ℤ (n + 1) φ = 0 := by
    refine LinearMap.ext fun c => ?_
    have hz : boundary ℤ (n + 1) c ∈ (singularComplex ℤ X).cycles (n + 1) :=
      (singularComplex ℤ X).d_mem_cycles (n + 1) c
    have h1 : ρ (boundary ℤ (n + 1) c) = ⟨_, hz⟩ := hρ ⟨_, hz⟩
    have h2 : (singularComplex ℤ X).quotientMap (n + 1) ⟨_, hz⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨c, rfl⟩
    change f ((singularComplex ℤ X).quotientMap (n + 1) (ρ (boundary ℤ (n + 1) c))) = 0
    rw [h1, h2, map_zero]
  obtain ⟨χ, hχ⟩ := hco φ hd
  refine LinearMap.ext fun y => ?_
  obtain ⟨z, hz, rfl⟩ := (singularComplex ℤ X).exists_representative (n + 1) y
  have h1 : φ z = χ (boundary ℤ n z) := (LinearMap.congr_fun hχ z).symm
  rw [show boundary ℤ n z = 0 from hz, map_zero] at h1
  change f ((singularComplex ℤ X).quotientMap (n + 1) (ρ z)) = 0 at h1
  rwa [hρ ⟨z, hz⟩] at h1

theorem isTorsionFree_homology_of_cochain (n : ℕ) (π : Chains ℤ X n →ₗ[ℤ] Chains ℤ X n)
    (h₁ : ∀ c, π c ∈ LinearMap.range (boundary ℤ n))
    (h₂ : ∀ c, π (boundary ℤ n c) = boundary ℤ n c)
    (hco : ∀ φ : Cochain ℤ X (n + 2), coboundary ℤ (n + 2) φ = 0 →
      ∃ χ : Cochain ℤ X (n + 1), coboundary ℤ (n + 1) χ = φ) :
    Module.IsTorsionFree ℤ (Homology ℤ X (n + 1)) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun k y hy => ?_
  refine or_iff_not_imp_left.2 fun hk => ?_
  by_contra hy0
  obtain ⟨τ, hτ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hy0
  obtain ⟨ρ, hρ⟩ := exists_retraction_cycles n π h₁ h₂
  have : Module.Free ℤ (Chains ℤ X (n + 1)) := inferInstanceAs (Module.Free ℤ (_ →₀ ℤ))
  have : Module.Projective ℤ ((singularComplex ℤ X).cycles (n + 1)) := by
    let i : (singularComplex ℤ X).cycles (n + 1) →ₗ[ℤ] Chains ℤ X (n + 1) :=
      ((singularComplex ℤ X).cycles (n + 1)).subtype
    exact Module.Projective.of_split i ρ (LinearMap.ext hρ)
  let pr : ℚ →ₗ[ℤ] AddCircle (1 : ℚ) :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap
  let T : (singularComplex ℤ X).cycles (n + 1) →ₗ[ℤ] AddCircle (1 : ℚ) :=
    { toFun := fun z => τ ((singularComplex ℤ X).quotientMap (n + 1) z)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun a b => by
        rw [map_smul, RingHom.id_apply]
        exact map_zsmul τ _ _ }
  obtain ⟨g, hg⟩ := Module.projective_lifting_property pr T (QuotientAddGroup.mk'_surjective _)
  have hint (c : Chains ℤ X (n + 2)) : ∃ a : ℤ,
      (a : ℚ) = g ⟨boundary ℤ (n + 1) c, (singularComplex ℤ X).d_mem_cycles (n + 1) c⟩ := by
    have h1 := LinearMap.congr_fun hg
      ⟨boundary ℤ (n + 1) c, (singularComplex ℤ X).d_mem_cycles (n + 1) c⟩
    have h2 : (singularComplex ℤ X).quotientMap (n + 1)
        ⟨boundary ℤ (n + 1) c, (singularComplex ℤ X).d_mem_cycles (n + 1) c⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨c, rfl⟩
    change pr (g _) = τ ((singularComplex ℤ X).quotientMap (n + 1) _) at h1
    rw [h2, map_zero] at h1
    obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h1)
    exact ⟨a, by simpa using ha⟩
  choose f hf using hint
  have hfadd (c c' : Chains ℤ X (n + 2)) : f (c + c') = f c + f c' := by
    have h1 : (⟨boundary ℤ (n + 1) (c + c'), (singularComplex ℤ X).d_mem_cycles (n + 1) _⟩ :
        (singularComplex ℤ X).cycles (n + 1)) =
        ⟨boundary ℤ (n + 1) c, (singularComplex ℤ X).d_mem_cycles (n + 1) c⟩ +
          ⟨boundary ℤ (n + 1) c', (singularComplex ℤ X).d_mem_cycles (n + 1) c'⟩ :=
      Subtype.ext (map_add (boundary ℤ (n + 1)) c c')
    have h2 := hf (c + c')
    rw [h1, map_add, ← hf, ← hf] at h2
    exact_mod_cast h2
  let φ : Cochain ℤ X (n + 2) := (AddMonoidHom.mk' f hfadd).toIntLinearMap
  have hd : coboundary ℤ (n + 2) φ = 0 := by
    refine LinearMap.ext fun c => ?_
    change f (boundary ℤ (n + 2) c) = 0
    have h1 : (⟨boundary ℤ (n + 1) (boundary ℤ (n + 2) c),
        (singularComplex ℤ X).d_mem_cycles (n + 1) _⟩ :
        (singularComplex ℤ X).cycles (n + 1)) = 0 :=
      Subtype.ext ((singularComplex ℤ X).d_sq (n + 1) c)
    have h2 := hf (boundary ℤ (n + 2) c)
    rw [h1, map_zero] at h2
    exact_mod_cast h2
  obtain ⟨χ, hχ⟩ := hco φ hd
  let e : (singularComplex ℤ X).cycles (n + 1) →+ ℚ :=
    g.toAddMonoidHom - (Int.castAddHom ℚ).comp
      (χ.toAddMonoidHom.comp ((singularComplex ℤ X).cycles (n + 1)).subtype.toAddMonoidHom)
  have he : ((singularComplex ℤ X).boundariesInCycles (n + 1)).toAddSubgroup ≤ e.ker := by
    rintro ⟨z, hz⟩ ⟨c, hc⟩
    change boundary ℤ (n + 1) c = z at hc
    subst hc
    have h1 : χ (boundary ℤ (n + 1) c) = f c := LinearMap.congr_fun hχ c
    change g ⟨boundary ℤ (n + 1) c, hz⟩ - (χ (boundary ℤ (n + 1) c) : ℚ) = 0
    exact sub_eq_zero.2 ((hf c).symm.trans (congrArg (fun a : ℤ => (a : ℚ)) h1.symm))
  let e' : Homology ℤ X (n + 1) →+ ℚ := QuotientAddGroup.lift _ e he
  have h0 : e' y = 0 := by
    have h1 : k • e' y = 0 := by rw [← map_zsmul, hy, map_zero]
    exact (smul_eq_zero.1 h1).resolve_left hk
  obtain ⟨z, hz, rfl⟩ := (singularComplex ℤ X).exists_representative (n + 1) y
  refine hτ ?_
  have h1 : g ⟨z, hz⟩ = (χ z : ℚ) := sub_eq_zero.1 h0
  have h2 := LinearMap.congr_fun hg ⟨z, hz⟩
  change pr (g ⟨z, hz⟩) = τ ((singularComplex ℤ X).quotientMap (n + 1) ⟨z, hz⟩) at h2
  rw [h1] at h2
  refine h2.symm.trans ((QuotientAddGroup.eq_zero_iff _).2 ?_)
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨χ z, by simp⟩

theorem exists_chain_retraction (U : Set X) (n : ℕ) :
    ∃ r : Chains ℤ X n →ₗ[ℤ] Chains ℤ U n,
      ∀ c, r (push ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) n c) = c := by
  let ι : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : Injective fun σ : SingularSimplex U n => ι.comp σ := fun a b h =>
    ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun h t)
  refine ⟨Finsupp.lcomapDomain _ hι, fun c => ?_⟩
  have h : (Finsupp.lcomapDomain (M := ℤ) (R := ℤ) _ hι).comp (push ℤ ι n) = LinearMap.id := by
    refine hom_ext fun σ => ?_
    rw [LinearMap.comp_apply, push_generator, LinearMap.id_apply]
    exact Finsupp.comapDomain_single _ _ _ _
  exact LinearMap.congr_fun h c

theorem exists_push_eq_of_supported (U : Set X) (n : ℕ) (c : Chains ℤ X n)
    (hc : c ∈ supportedIn ℤ U n) :
    ∃ d : Chains ℤ U n, push ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) n d = c := by
  have h : c ∈ (supportedIn ℤ (univ : Set U) n).map
      (push ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) n) := by
    rw [map_supportedIn ℤ _ (n := n) (by exact IsInducing.subtypeVal), image_univ]
    change c ∈ supportedIn ℤ (range (Subtype.val : U → X)) n
    rwa [Subtype.range_coe]
  obtain ⟨d, -, hd⟩ := h
  exact ⟨d, hd⟩

theorem supportedIn_empty_eq_zero (n : ℕ) (c : Chains ℤ X n)
    (hc : c ∈ supportedIn ℤ (∅ : Set X) n) : c = 0 :=
  (Submodule.mem_bot ℤ).1
    ((supported_le fun _ hσ => (hσ (vertex 0)).elim : supportedIn ℤ (∅ : Set X) n ≤ ⊥) hc)

theorem exists_relative_cocycle (U : Set X) [PathConnectedSpace U] (n : ℕ)
    (hU : ∀ i, 1 ≤ i → i ≤ n + 1 → Subsingleton (Homology ℤ U i)) (ψ : Cochain ℤ X (n + 1))
    (hψ : ∀ c ∈ supportedIn ℤ U (n + 2), ψ (boundary ℤ (n + 1) c) = 0) :
    ∃ χ : Cochain ℤ X n, ∀ c ∈ supportedIn ℤ U (n + 1), (ψ - coboundary ℤ n χ) c = 0 := by
  let ι : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨π, h₁, h₂⟩ := exists_retraction_boundaries (X := U) n fun i hi hin => by
    have := hU i hi (by omega)
    infer_instance
  have hz (z : Chains ℤ U (n + 1)) (hz : boundary ℤ n z = 0) : (ψ ∘ₗ push ℤ ι (n + 1)) z = 0 := by
    have := hU (n + 1) (by omega) le_rfl
    have hc : z ∈ (singularComplex ℤ U).cycles (n + 1) := hz
    obtain ⟨c, hc'⟩ : ∃ c : Chains ℤ U (n + 2), boundary ℤ (n + 1) c = z :=
      (singularComplex ℤ U).subsingleton_homology_iff (n + 1) |>.1 this hc
    change ψ (push ℤ ι (n + 1) z) = 0
    rw [← hc', push_boundary]
    exact hψ _ (push_supportedIn ℤ ι (show MapsTo ι univ U from fun x _ => x.2) _
      (mem_supportedIn_univ c))
  obtain ⟨χ, hχ⟩ := exists_primitive_of_cycles n π h₁ h₂ _ hz
  obtain ⟨r, hr⟩ := exists_chain_retraction U n
  refine ⟨χ ∘ₗ r, fun c hc => ?_⟩
  obtain ⟨d, rfl⟩ := exists_push_eq_of_supported U (n + 1) c hc
  have h1 : χ (boundary ℤ n d) = ψ (push ℤ ι (n + 1) d) := LinearMap.congr_fun hχ d
  change ψ (push ℤ ι (n + 1) d) - χ (r (boundary ℤ n (push ℤ ι (n + 1) d))) = 0
  rw [← push_boundary, hr, h1, sub_self]

def HasAcyclicEnds (X : Type u) [TopologicalSpace X] (N : ℕ) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ U : Set X, Disjoint U K ∧ IsCompact Uᶜ ∧ PathConnectedSpace U ∧
    ∀ i, 1 ≤ i → i ≤ N → Subsingleton (Homology ℤ U i)

theorem coboundary_coboundary (n : ℕ) (χ : Cochain ℤ X n) :
    coboundary ℤ (n + 1) (coboundary ℤ n χ) = 0 := by
  refine LinearMap.ext fun c => ?_
  change χ (boundary ℤ n (boundary ℤ (n + 1) c)) = 0
  rw [show boundary ℤ n (boundary ℤ (n + 1) c) = 0 from (singularComplex ℤ X).d_sq n c, map_zero]

theorem mem_compactCoboundaries_of_coboundary {N : ℕ} (hX : HasAcyclicEnds X N) (n : ℕ)
    (hn : n + 1 ≤ N) (φ : Cochain ℤ X (n + 2)) (hφ : φ ∈ compactCochains ℤ (∅ : Set X) (n + 2))
    (ψ : Cochain ℤ X (n + 1)) (hψ : coboundary ℤ (n + 1) ψ = φ) :
    φ ∈ compactCoboundaries ℤ (∅ : Set X) (n + 2) := by
  obtain ⟨-, K, hK, ho⟩ := hφ
  obtain ⟨U, hUK, hUc, hUp, hU⟩ := hX K hK
  obtain ⟨χ, hχ⟩ := exists_relative_cocycle U n (fun i hi hin => hU i hi (by omega)) ψ
    fun c hc => by
      have h1 : ψ (boundary ℤ (n + 1) c) = φ c := LinearMap.congr_fun hψ c
      rw [h1]
      exact ho c (supportedComplex_mono (subset_compl_iff_disjoint_right.2 hUK) _ hc)
  refine ⟨ψ - coboundary ℤ n χ, ⟨fun c hc => ?_, Uᶜ, hUc, fun c hc => ?_⟩, ?_⟩
  · rw [supportedIn_empty_eq_zero _ c hc, map_zero]
  · rw [compl_compl] at hc
    exact hχ c hc
  · rw [map_sub, hψ, coboundary_coboundary, sub_zero]

theorem exists_coboundary_of_compact {N : ℕ} (hX : HasAcyclicEnds X N) (n : ℕ) (hn : n + 2 ≤ N)
    (hc : ∀ φ ∈ compactCocycles ℤ (∅ : Set X) (n + 2),
      φ ∈ compactCoboundaries ℤ (∅ : Set X) (n + 2))
    (φ : Cochain ℤ X (n + 2)) (hφ : coboundary ℤ (n + 2) φ = 0) :
    ∃ χ : Cochain ℤ X (n + 1), coboundary ℤ (n + 1) χ = φ := by
  obtain ⟨U, -, hUc, hUp, hU⟩ := hX ∅ isCompact_empty
  obtain ⟨χ, hχ⟩ := exists_relative_cocycle U (n + 1) (fun i hi hin => hU i hi (by omega)) φ
    fun c _ => LinearMap.congr_fun hφ c
  have h : φ - coboundary ℤ (n + 1) χ ∈ compactCocycles ℤ (∅ : Set X) (n + 2) := by
    refine ⟨⟨fun c hc' => ?_, Uᶜ, hUc, fun c hc' => ?_⟩, ?_⟩
    · rw [supportedIn_empty_eq_zero _ c hc', map_zero]
    · rw [compl_compl] at hc'
      exact hχ c hc'
    · change coboundary ℤ (n + 2) (φ - coboundary ℤ (n + 1) χ) = 0
      rw [map_sub, hφ, coboundary_coboundary, sub_zero]
  obtain ⟨κ, -, hκ⟩ := hc _ h
  refine ⟨χ + κ, ?_⟩
  rw [map_add, hκ, add_sub_cancel]

end Novikov.EndCollar
