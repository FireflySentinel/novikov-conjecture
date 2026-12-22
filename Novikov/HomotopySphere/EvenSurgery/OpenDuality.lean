module

public import Novikov.HomotopySphere.EvenSurgery.Naturality
public import Novikov.LefschetzDuality.Statements

@[expose] public section

noncomputable section

open Set Function Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

universe u

theorem isCollaredManifold_empty_of_charted {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin (n + 1) → ℝ) X] : IsCollaredManifold n (∅ : Set X) := by
  refine ⟨⟨fun p => p.1.1, ?_, fun a => absurd a.2 (notMem_empty _), ?_⟩, ?_,
    ⟨ChartedSpace.empty _ _⟩⟩
  · exact IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_subtype_val.comp continuous_fst) (fun a => absurd a.1.2 (notMem_empty _))
      fun s _ => by
        have : (fun p : (∅ : Set X) × unitInterval => p.1.1) '' s = ∅ :=
          eq_empty_of_forall_notMem fun x ⟨a, _, _⟩ => a.1.2
        rw [this]
        exact isClosed_empty
  · have : (fun p : (∅ : Set X) × unitInterval => p.1.1) '' {p | (p.2 : ℝ) < 1} = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨a, _, _⟩ => a.1.2
    rw [this]
    exact isOpen_empty
  · let e : ((∅ : Set X)ᶜ : Set X) ≃ₜ X :=
      (Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ X)
    let : ChartedSpace X ((∅ : Set X)ᶜ : Set X) :=
      e.toOpenPartialHomeomorph.singletonChartedSpace rfl
    exact ⟨ChartedSpace.comp (Fin (n + 1) → ℝ) X _⟩

theorem exists_fundamentalFamily_restrict {V : Type u} [TopologicalSpace V] [T2Space V] {n : ℕ}
    (μ : FundamentalFamily (∅ : Set V) n) (Ω : TopologicalSpace.Opens V) :
    ∃ μ' : FundamentalFamily (∅ : Set Ω) n, ∀ (K : Set Ω) (hK : IsCompact K),
      ∃ w, push ℤ (Chains.inclusion (Ω : Set V)) (n + 1) (μ'.chain K hK) -
        μ.chain (Subtype.val '' K) (hK.image continuous_subtype_val) -
        Chains.boundary ℤ (n + 1) w ∈ supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1) := by
  set j : C(Ω, V) := Chains.inclusion (Ω : Set V) with hj
  have hjo : IsOpenEmbedding j := Ω.isOpen.isOpenEmbedding_subtypeVal
  have hpre (K : Set Ω) : j ⁻¹' (Subtype.val '' K)ᶜ = Kᶜ := by
    rw [preimage_compl]
    exact congrArg compl (preimage_image_eq K Subtype.val_injective)
  have hi (K : Set Ω) (hK : IsCompact K) : IsCompact (Subtype.val '' K : Set V) :=
    hK.image continuous_subtype_val
  have hbdK (K : Set Ω) (hK : IsCompact K) : Chains.boundary ℤ n (μ.chain _ (hi K hK)) ∈
      supportedIn ℤ (Subtype.val '' K : Set V)ᶜ n := by
    have h := μ.boundary_mem _ (hi K hK)
    rwa [supportedIn_empty_eq_bot, bot_sup_eq] at h
  have hrel (K : Set Ω) (hK : IsCompact K) :
      (supportedComplex ℤ (Subtype.val '' K : Set V)ᶜ).projection.f (n + 1) (μ.chain _ (hi K hK)) ∈
        (Relative.complex ℤ (Subtype.val '' K : Set V)ᶜ).cycles (n + 1) :=
    (supportedComplex ℤ _).projection_mem_cycles.2 (hbdK K hK)
  have key : ∀ (K : Set Ω) (hK : IsCompact K), ∃ c : Chains ℤ Ω (n + 1),
      (supportedComplex ℤ (Kᶜ : Set Ω)).projection.f (n + 1) c ∈
        (Relative.complex ℤ (Kᶜ : Set Ω)).cycles (n + 1) ∧
      ∃ w, push ℤ j (n + 1) c - μ.chain _ (hi K hK) - Chains.boundary ℤ (n + 1) w ∈
        supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1) := by
    intro K hK
    have h := exists_relative_cycle_lift hjo (Subtype.val '' K : Set V)ᶜ
      (hi K hK).isClosed.isOpen_compl
      (eq_univ_of_forall fun y => by
        by_cases hy : y ∈ (Subtype.val '' K : Set V)
        · obtain ⟨x, -, rfl⟩ := hy
          exact Or.inl ⟨x, rfl⟩
        · exact Or.inr hy) n _ (hrel K hK)
    rwa [hpre K] at h
  choose c hc w hw using key
  have hbd (K : Set Ω) (hK : IsCompact K) :
      Chains.boundary ℤ n (c K hK) ∈ supportedIn ℤ (Kᶜ : Set Ω) n :=
    (supportedComplex ℤ (Kᶜ : Set Ω)).projection_mem_cycles.1 (hc K hK)
  refine ⟨⟨c, fun K hK => Submodule.mem_sup_right (hbd K hK), fun K L hK hL hKL => ?_,
    fun K hK x hx _ => ?_⟩, fun K hK => ⟨w K hK, hw K hK⟩⟩
  · have hcL : (supportedComplex ℤ (Kᶜ : Set Ω)).projection.f (n + 1) (c L hL) ∈
        (Relative.complex ℤ (Kᶜ : Set Ω)).cycles (n + 1) :=
      (supportedComplex ℤ (Kᶜ : Set Ω)).projection_mem_cycles.2
        (supportedComplex_mono (compl_subset_compl.2 hKL) n (hbd L hL))
    have hm : MapsTo j (Kᶜ : Set Ω) (Subtype.val '' K : Set V)ᶜ := fun y hy h => by
      exact hy ((Subtype.val_injective.mem_set_image).1 h)
    set ρ := Relative.inducedMap ℤ (Kᶜ : Set Ω) (Subtype.val '' K : Set V)ᶜ j hm with hρ
    have hq : ρ.QuasiIso := by
      have h : ∀ (T : Set Ω), T = j ⁻¹' (Subtype.val '' K)ᶜ →
          ∀ hm : MapsTo j T (Subtype.val '' K : Set V)ᶜ,
          (Relative.inducedMap ℤ T (Subtype.val '' K : Set V)ᶜ j hm).QuasiIso := by
        rintro T rfl hm
        refine Relative.excision ℤ j (hi K hK).isClosed.isOpen_compl hjo
          (eq_univ_of_forall fun y => ?_)
        by_cases hy : y ∈ (Subtype.val '' K : Set V)
        · obtain ⟨x, -, rfl⟩ := hy
          exact Or.inl ⟨x, rfl⟩
        · exact Or.inr hy
      exact h _ (hpre K).symm hm
    have hcls : ρ.homologyMap (n + 1)
        ((Relative.complex ℤ (Kᶜ : Set Ω)).cycleClass _ hcL) =
        ρ.homologyMap (n + 1)
        ((Relative.complex ℤ (Kᶜ : Set Ω)).cycleClass _ (hc K hK)) := by
      rw [ρ.homologyMap_cycleClass, ρ.homologyMap_cycleClass]
      refine ((Relative.complex ℤ (Subtype.val '' K : Set V)ᶜ).cycleClass_eq_iff _ _).2 ?_
      set π := (supportedComplex ℤ (Subtype.val '' K : Set V)ᶜ).projection with hπ
      have hwL : push ℤ j (n + 1) (c L hL) - μ.chain _ (hi L hL) -
          Chains.boundary ℤ (n + 1) (w L hL) ∈
          supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1) :=
        supportedComplex_mono (compl_subset_compl.2 (image_mono hKL)) (n + 1) (hw L hL)
      have hfam := μ.sub_mem _ _ (hi K hK) (hi L hL) (image_mono hKL)
      rw [supportedIn_empty_eq_bot, sup_bot_eq] at hfam
      obtain ⟨_, ⟨a, rfl⟩, r, hr, har⟩ := Submodule.mem_sup.1 hfam
      have hdiff : push ℤ j (n + 1) (c L hL) - push ℤ j (n + 1) (c K hK) -
          Chains.boundary ℤ (n + 1) (w L hL - w K hK + a) ∈
            supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1) := by
        have := add_mem (sub_mem hwL (hw K hK)) hr
        convert this using 1
        rw [map_add, map_sub, eq_sub_of_add_eq' har]
        abel
      refine ⟨π.f (n + 2) (w L hL - w K hK + a), ?_⟩
      have h0 := (Submodule.Quotient.mk_eq_zero _).2 hdiff
      change π.f (n + 1) _ = 0 at h0
      have h1 := (LinearMap.sub_mem_ker_iff (f := π.f (n + 1))).1 (LinearMap.mem_ker.2 h0)
      exact (π.comm (n + 1) _).symm.trans (h1.symm.trans (LinearMap.map_sub (π.f (n + 1)) _ _))
    have h := ((Relative.complex ℤ (Kᶜ : Set Ω)).cycleClass_eq_iff _ _).1 ((hq (n + 1)).1 hcls)
    obtain ⟨y, hy⟩ := h
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    set π := (supportedComplex ℤ (Kᶜ : Set Ω)).projection with hπ
    have h0 : π.f (n + 1) (c L hL - c K hK - Chains.boundary ℤ (n + 1) b) = 0 :=
      LinearMap.mem_ker.1 ((LinearMap.sub_mem_ker_iff (f := π.f (n + 1))).2
        ((LinearMap.map_sub (π.f (n + 1)) _ _).trans
          (hy.symm.trans (π.comm (n + 1) b).symm)))
    have hmem := (Submodule.Quotient.mk_eq_zero _).1 h0
    refine Submodule.mem_sup.2 ⟨Chains.boundary ℤ (n + 1) b, Submodule.mem_sup_left ⟨b, rfl⟩,
      _, hmem, ?_⟩
    abel
  · have hxc : (supportedComplex ℤ ({x}ᶜ : Set Ω)).projection.f (n + 1) (c K hK) ∈
        (Relative.complex ℤ ({x}ᶜ : Set Ω)).cycles (n + 1) :=
      (supportedComplex ℤ ({x}ᶜ : Set Ω)).projection_mem_cycles.2
        (supportedComplex_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) n (hbd K hK))
    refine (localGenerator_push hjo hxc).2 ?_
    refine isLocalGenerator_of_sub_mem (μ.isLocalGenerator _ (hi K hK) (j x)
      (mem_image_of_mem _ hx) (notMem_empty _)) ?_
    have hsub : (Subtype.val '' K : Set V)ᶜ ⊆ ({j x}ᶜ : Set V) :=
      compl_subset_compl.2 (singleton_subset_iff.2 (mem_image_of_mem _ hx))
    refine Submodule.mem_sup.2 ⟨Chains.boundary ℤ (n + 1) (w K hK), ⟨_, rfl⟩,
      _, supportedComplex_mono hsub (n + 1) (hw K hK), ?_⟩
    abel

theorem exists_boundary_capAt_coboundary {X : Type u} [TopologicalSpace X] (p k m : ℕ)
    (h : p + (k + 1) = m + 1) (χ : LefschetzDuality.Cochain ℤ X k) (c : Chains ℤ X (m + 1))
    (A : Set X) (hχ : ∀ a ∈ supportedIn ℤ A k, χ a = 0)
    (hc : Chains.boundary ℤ m c ∈ supportedIn ℤ A m) :
    ∃ e, capAt ℤ p (k + 1) (m + 1) h (coboundary ℤ k χ) c = Chains.boundary ℤ p e := by
  let := trivialDeck X
  have : ContinuousConstSMul PUnit.{1} X := ⟨fun _ => continuous_id⟩
  have hpk : p + k = m := by omega
  have e := groupCapAt_boundary_succ (R := ℤ) (π := PUnit.{1}) (E := X) hpk
    (trivialCochain ℤ k χ) c
  rw [trivialCochain_comp_boundary] at e
  simp only [groupCapAt_trivialCochain] at e
  rw [cap_eq_zero A p k m hpk χ hχ _ hc, zero_add] at e
  have s := congrArg ((-1 : ℤ) ^ (p + 1) • ·) e
  rw [← map_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at s
  exact ⟨_, s.symm⟩

theorem exists_extension_dual {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {n k p : ℕ} (h : p + (k + 1) = n + 1) {j : C(X, Y)}
    (hj : IsOpenEmbedding j) (μ : FundamentalFamily (∅ : Set X) n)
    (ν : FundamentalFamily (∅ : Set Y) n)
    (hμ : ∀ (K : Set X) (hK : IsCompact K), ∃ w,
      push ℤ j (n + 1) (μ.chain K hK) - ν.chain (j '' K) (hK.image j.continuous) -
        Chains.boundary ℤ (n + 1) w ∈ supportedIn ℤ (j '' K)ᶜ (n + 1))
    (φ : compactCocycles ℤ (∅ : Set X) (k + 1)) (K : Set X) (hK : IsCompact K)
    (hφK : ∀ c ∈ supportedIn ℤ Kᶜ (k + 1), φ.1 c = 0)
    (hc : capAt ℤ p (k + 1) (n + 1) h φ.1 (intCast ℤ (n + 1) (μ.chain K hK)) ∈
      (singularComplex ℤ X).cycles p) :
    ∃ (Φ : compactCocycles ℤ (∅ : Set Y) (k + 1)) (χ : LefschetzDuality.Cochain ℤ X k)
      (hC : capAt ℤ p (k + 1) (n + 1) h Φ.1 (intCast ℤ (n + 1)
        (ν.chain (j '' K) (hK.image j.continuous))) ∈ (singularComplex ℤ Y).cycles p),
      (∀ c ∈ supportedIn ℤ (j '' K)ᶜ (k + 1), Φ.1 c = 0) ∧
      (∀ c ∈ supportedIn ℤ Kᶜ k, χ c = 0) ∧ Φ.1 ∘ₗ push ℤ j (k + 1) - φ.1 = coboundary ℤ k χ ∧
      (singularComplex ℤ Y).cycleClass _ hC =
        Homology.map ℤ j p ((singularComplex ℤ X).cycleClass _ hc) := by
  have cast {Z : Type u} [TopologicalSpace Z] (m : ℕ) (a : Chains ℤ Z m) :
      intCast ℤ m a = a := Finsupp.ext fun _ => rfl
  have hφ : coboundary ℤ (k + 1) φ.1 = 0 := LinearMap.mem_ker.1 φ.2.2
  obtain ⟨Φ, χ, hΦ, hΦK, hχK, hdiff⟩ := exists_extension_compact hj hK k φ.1 hφ hφK
  have hΦc : Φ ∈ compactCocycles ℤ (∅ : Set Y) (k + 1) := by
    refine ⟨⟨fun c hc => ?_, j '' K, hK.image j.continuous, hΦK⟩, LinearMap.mem_ker.2 hΦ⟩
    rw [supportedIn_empty_eq_bot, Submodule.mem_bot] at hc
    rw [hc, map_zero]
  obtain ⟨a, ha⟩ := hμ K hK
  obtain ⟨r, hr, hra⟩ : ∃ r ∈ supportedIn ℤ (j '' K)ᶜ (n + 1),
      ν.chain (j '' K) (hK.image j.continuous) =
        push ℤ j (n + 1) (μ.chain K hK) - Chains.boundary ℤ (n + 1) a - r :=
    ⟨_, ha, by abel⟩
  obtain ⟨b, hb⟩ := exists_boundary_capAt_boundary p (k + 1) (n + 1) h Φ hΦ a
  set zX := capAt ℤ p (k + 1) (n + 1) h (Φ ∘ₗ push ℤ j (k + 1)) (μ.chain K hK) with hzX
  have hbdμ : Chains.boundary ℤ n (μ.chain K hK) ∈ supportedIn ℤ (Kᶜ : Set X) n := by
    have h' := μ.boundary_mem K hK
    rwa [supportedIn_empty_eq_bot, bot_sup_eq] at h'
  have hcap : capAt ℤ p (k + 1) (n + 1) h Φ (ν.chain (j '' K) (hK.image j.continuous)) =
      push ℤ j p zX - Chains.boundary ℤ p b := by
    have h0 : capAt ℤ p (k + 1) (n + 1) h Φ r = 0 :=
      cap_eq_zero (j '' K)ᶜ p (k + 1) (n + 1) h Φ hΦK r hr
    rw [hra, map_sub, map_sub, h0, sub_zero, hb, cap_push]
  have hzX' : zX = capAt ℤ p (k + 1) (n + 1) h φ.1 (μ.chain K hK) +
      capAt ℤ p (k + 1) (n + 1) h (coboundary ℤ k χ) (μ.chain K hK) := by
    have e : Φ ∘ₗ push ℤ j (k + 1) = φ.1 + coboundary ℤ k χ := by
      rw [← hdiff]
      exact (add_sub_cancel _ _).symm
    rw [hzX, e]
    refine DFunLike.congr_fun (show capAt ℤ p (k + 1) (n + 1) h (φ.1 + coboundary ℤ k χ) =
      capAt ℤ p (k + 1) (n + 1) h φ.1 + capAt ℤ p (k + 1) (n + 1) h (coboundary ℤ k χ) from
      Chains.hom_ext fun σ => ?_) (μ.chain K hK)
    simp only [capAt, LinearMap.add_apply, linearExtend_generator, add_smul]
  obtain ⟨e, he⟩ := exists_boundary_capAt_coboundary p k n h χ (μ.chain K hK)
    (Kᶜ : Set X) hχK hbdμ
  have hzXc : zX ∈ (singularComplex ℤ X).cycles p := by
    rw [hzX', he]
    have hc' := hc
    rw [cast] at hc'
    exact add_mem hc' ((singularComplex ℤ X).boundaries_le_cycles p ⟨e, rfl⟩)
  have hpc : push ℤ j p zX ∈ (singularComplex ℤ Y).cycles p := (inducedMap ℤ j).maps_cycles hzXc
  have hC : capAt ℤ p (k + 1) (n + 1) h Φ (ν.chain (j '' K) (hK.image j.continuous)) ∈
      (singularComplex ℤ Y).cycles p := by
    rw [hcap]
    exact sub_mem hpc ((singularComplex ℤ Y).boundaries_le_cycles p ⟨b, rfl⟩)
  refine ⟨⟨Φ, hΦc⟩, χ, by rw [cast]; exact hC, hΦK, hχK, hdiff, ?_⟩
  have e₁ : (singularComplex ℤ X).cycleClass zX hzXc =
      (singularComplex ℤ X).cycleClass _ hc := by
    refine ((singularComplex ℤ X).cycleClass_eq_iff _ _).2 ⟨e, ?_⟩
    change Chains.boundary ℤ p e = zX - capAt ℤ p (k + 1) (n + 1) h φ.1
      (intCast ℤ (n + 1) (μ.chain K hK))
    rw [hzX', he, cast, add_sub_cancel_left]
  have e₂ : (singularComplex ℤ Y).cycleClass (push ℤ j p zX) hpc =
      Homology.map ℤ j p ((singularComplex ℤ X).cycleClass zX hzXc) :=
    ((inducedMap ℤ j).homologyMap_cycleClass hzXc).symm
  rw [← e₁, ← e₂]
  refine ((singularComplex ℤ Y).cycleClass_eq_iff _ _).2 ⟨-b, ?_⟩
  change Chains.boundary ℤ p (-b) = capAt ℤ p (k + 1) (n + 1) h Φ
    (intCast ℤ (n + 1) (ν.chain (j '' K) (hK.image j.continuous))) - push ℤ j p zX
  rw [map_neg, cast, hcap]
  abel

end Novikov.HomotopySphere.EvenSurgery
