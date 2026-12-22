module

public import Novikov.LefschetzDuality.Basic
public import Novikov.HomotopySphere.EvenSurgery.Hurewicz

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.Topology.SingularHomology.Endpoints
open Novikov.LefschetzDuality

namespace Novikov.EndCollar

universe u

variable {X : Type u} [TopologicalSpace X]

theorem exists_boundary_of_cycle_one [T2Space X] [SecondCountableTopology X]
    [SimplyConnectedSpace X] (z : Chains ℤ X 1) (hz : boundary ℤ 0 z = 0) :
    ∃ c : Chains ℤ X 2, boundary ℤ 1 c = z := by
  have h : Subsingleton (Homology ℤ X 1) := by
    refine Novikov.HomotopySphere.EvenSurgery.subsingleton_homology_of_homotopyGroup 2
      (fun i h0 h2 x => ?_) 0 (by omega)
    obtain rfl : i = 1 := by omega
    exact (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).subsingleton
  have hc : z ∈ (singularComplex ℤ X).cycles 1 := hz
  exact ((singularComplex ℤ X).cycleClass_eq_zero_iff hc).1 (Subsingleton.elim _ _)

theorem exists_eq_pathLift_add_boundary [T2Space X] [SecondCountableTopology X]
    [SimplyConnectedSpace X] (x : X) (z : Chains ℤ X 1) :
    ∃ c : Chains ℤ X 2, z = pathLift ℤ x (boundary ℤ 0 z) + boundary ℤ 1 c := by
  obtain ⟨c, hc⟩ := exists_boundary_of_cycle_one (z - pathLift ℤ x (boundary ℤ 0 z)) (by
    rw [map_sub, boundary_pathLift, Chains.augment_boundary, zero_smul, sub_zero, sub_self])
  exact ⟨c, by rw [hc, add_sub_cancel]⟩

theorem exists_boundary_eq_pointChain_sub {S : Set X} (hS : IsPathConnected S) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) :
    ∃ γ ∈ supportedIn ℤ S 1, boundary ℤ 0 γ = pointChain ℤ y - pointChain ℤ x := by
  have h := hS.joinedIn x hx y hy
  exact ⟨pathChain ℤ h.somePath, generator_mem_supported fun _ => h.somePath_mem _,
    boundary_pathChain ℤ _⟩

theorem cochain_zero_eq_of_supported (S : Set X) (φ ψ : Cochain ℤ X 0)
    (h : ∀ y ∈ S, φ (pointChain ℤ y) = ψ (pointChain ℤ y)) {c : Chains ℤ X 0}
    (hc : c ∈ supportedIn ℤ S 0) : φ c = ψ c := by
  have hle : supportedIn ℤ S 0 ≤ LinearMap.eqLocus φ ψ := by
    refine supported_le fun σ hσ => ?_
    change φ (generator σ) = ψ (generator σ)
    rw [simplex_zero_eq_const σ]
    exact h _ (hσ _)
  exact hle hc

theorem eq_zero_of_compactCocycle_zero [PathConnectedSpace X] [NoncompactSpace X]
    (φ : Cochain ℤ X 0) (hφ : φ ∈ compactCocycles ℤ (∅ : Set X) 0) : φ = 0 := by
  obtain ⟨⟨-, K, hK, ho⟩, hc⟩ := hφ
  obtain ⟨x, hx⟩ := nonempty_compl.2 hK.ne_univ
  refine LinearMap.ext fun c => cochain_zero_eq_of_supported univ φ 0 (fun y _ => ?_)
    (mem_supportedIn_univ c)
  have h1 : φ (pointChain ℤ x) = 0 := ho _ (generator_mem_supported fun _ => hx)
  have h2 : φ (boundary ℤ 0 (pathChain ℤ (chosenPath x y))) = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.1 hc) _
  rw [boundary_pathChain, map_sub, h1, sub_zero] at h2
  exact h2

theorem mem_compactCoboundaries_one [T2Space X] [SecondCountableTopology X]
    [SimplyConnectedSpace X]
    (hends : ∀ K : Set X, IsCompact K → ∃ L, IsCompact L ∧ K ⊆ L ∧ IsPathConnected Lᶜ)
    (φ : Cochain ℤ X 1) (hφ : φ ∈ compactCocycles ℤ (∅ : Set X) 1) :
    φ ∈ compactCoboundaries ℤ (∅ : Set X) 1 := by
  obtain ⟨⟨-, K, hK, ho⟩, hc⟩ := hφ
  obtain ⟨L, hL, hKL, hpc⟩ := hends K hK
  obtain ⟨x, hx⟩ := hpc.nonempty
  set ψ₀ : Cochain ℤ X 0 := φ.comp (pathLift ℤ x) with hψ₀
  have hd : coboundary ℤ 0 ψ₀ = φ := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨c, hz⟩ := exists_eq_pathLift_add_boundary x z
    have h0 : φ (boundary ℤ 1 c) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.1 hc) c
    change φ (pathLift ℤ x (boundary ℤ 0 z)) = φ z
    conv_rhs => rw [hz, map_add, h0, add_zero]
  set ψ : Cochain ℤ X 0 := ψ₀ - ψ₀ (pointChain ℤ x) • Chains.augment ℤ with hψ
  have hdψ : coboundary ℤ 0 ψ = φ := by
    rw [hψ, map_sub, map_smul, hd]
    have h0 : coboundary ℤ 0 (Chains.augment ℤ : Cochain ℤ X 0) = 0 :=
      LinearMap.ext fun z => Chains.augment_boundary ℤ z
    rw [h0, smul_zero, sub_zero]
  refine ⟨ψ, ⟨fun c hc' => ?_, L, hL, fun c hc' => ?_⟩, hdψ⟩
  · have h0 : c = 0 := (Submodule.mem_bot ℤ).1
      ((supported_le fun σ hσ => (hσ (vertex 0)).elim : supportedIn ℤ (∅ : Set X) 0 ≤ ⊥) hc')
    rw [h0, map_zero]
  · refine cochain_zero_eq_of_supported Lᶜ ψ 0 (fun y hy => ?_) hc'
    obtain ⟨γ, hγ, hb⟩ := exists_boundary_eq_pointChain_sub hpc hx hy
    have h0 : φ γ = 0 := ho γ (supportedComplex_mono (compl_subset_compl.2 hKL) 1 hγ)
    have h1 : ψ (boundary ℤ 0 γ) = 0 := (LinearMap.congr_fun hdψ γ).trans h0
    have h2 : ψ (pointChain ℤ x) = 0 := by
      rw [hψ, LinearMap.sub_apply, LinearMap.smul_apply,
        show Chains.augment ℤ (pointChain ℤ x) = 1 from augment_generator .., smul_eq_mul,
        mul_one, sub_self]
    rw [hb, map_sub, h2, sub_zero] at h1
    exact h1

theorem mem_compactCoboundaries_two_of_smul [T2Space X] [SecondCountableTopology X]
    [SimplyConnectedSpace X]
    (hends : ∀ K : Set X, IsCompact K → ∃ L, IsCompact L ∧ K ⊆ L ∧ IsPathConnected Lᶜ)
    (φ : Cochain ℤ X 2) {n : ℤ} (hn : n ≠ 0)
    (hφ : n • φ ∈ compactCoboundaries ℤ (∅ : Set X) 2) :
    φ ∈ compactCoboundaries ℤ (∅ : Set X) 2 := by
  classical
  obtain ⟨ψ, ⟨-, K, hK, ho⟩, hψ⟩ := hφ
  obtain ⟨L, hL, hKL, hpc⟩ := hends K hK
  obtain ⟨x, hx⟩ := hpc.nonempty
  set χ : Cochain ℤ X 0 := ψ.comp (pathLift ℤ x) with hχ
  have hdvd (σ : SingularSimplex X 1) :
      n ∣ ψ (generator σ) - χ (boundary ℤ 0 (generator σ)) := by
    obtain ⟨c, hz⟩ := exists_eq_pathLift_add_boundary x (generator σ)
    refine ⟨φ c, ?_⟩
    have h1 : ψ (boundary ℤ 1 c) = n * φ c :=
      (LinearMap.congr_fun hψ c).trans (by rw [LinearMap.smul_apply, smul_eq_mul])
    change ψ (generator σ) - ψ (pathLift ℤ x (boundary ℤ 0 (generator σ))) = n * φ c
    rw [sub_eq_iff_eq_add', ← h1, ← map_add, ← hz]
  set θ : Cochain ℤ X 1 :=
    linearExtend fun σ => (ψ (generator σ) - χ (boundary ℤ 0 (generator σ))) / n with hθ
  have hnθ (z : Chains ℤ X 1) : n * θ z = ψ z - χ (boundary ℤ 0 z) := by
    have h : n • θ = ψ - χ.comp (boundary ℤ 0) := by
      refine hom_ext fun σ => ?_
      rw [LinearMap.smul_apply, hθ, linearExtend_generator, smul_eq_mul,
        Int.mul_ediv_cancel' (hdvd σ)]
      rfl
    have h' := LinearMap.congr_fun h z
    rwa [LinearMap.smul_apply, smul_eq_mul] at h'
  have hdθ : coboundary ℤ 1 θ = φ := by
    refine LinearMap.ext fun c => mul_left_cancel₀ hn ?_
    change n * θ (boundary ℤ 1 c) = n * φ c
    have h1 : ψ (boundary ℤ 1 c) = n * φ c :=
      (LinearMap.congr_fun hψ c).trans (by rw [LinearMap.smul_apply, smul_eq_mul])
    have h2 : boundary ℤ 0 (boundary ℤ 1 c) = 0 := (singularComplex ℤ X).d_sq 0 c
    rw [hnθ, h1, h2, map_zero, sub_zero]
  have hpath (y : X) (hy : y ∈ Lᶜ) :=
    exists_boundary_eq_pointChain_sub (X := X) hpc hx hy
  choose γ hγ hb using hpath
  set κ : Cochain ℤ X 0 := linearExtend fun σ =>
    if h : σ (vertex 0) ∈ Lᶜ then -θ (γ _ h) else 0 with hκ
  have hκy (y : X) (hy : y ∈ Lᶜ) : κ (pointChain ℤ y) = -θ (γ y hy) := by
    rw [hκ, pointChain, linearExtend_generator, dite_eq_left (show
      (ContinuousMap.const (Simplex 0) y) (vertex 0) ∈ Lᶜ from hy)]
    rfl
  have haug (y : X) : Chains.augment ℤ (pointChain ℤ y) = 1 := augment_generator ..
  have hχS (c : Chains ℤ X 0) (hc : c ∈ supportedIn ℤ Lᶜ 0) :
      χ c = (χ (pointChain ℤ x) • (Chains.augment ℤ : Cochain ℤ X 0) + n • κ : Cochain ℤ X 0) c := by
    refine cochain_zero_eq_of_supported Lᶜ χ _ (fun y hy => ?_) hc
    have h0 : ψ (γ y hy) = 0 :=
      ho _ (supportedComplex_mono (compl_subset_compl.2 hKL) 1 (hγ y hy))
    have h1 := hnθ (γ y hy)
    rw [h0, hb y hy, map_sub χ, zero_sub, neg_sub] at h1
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, haug, hκy y hy,
      smul_eq_mul, mul_one, smul_eq_mul, mul_neg, h1]
    ring
  refine ⟨θ + coboundary ℤ 0 κ, ⟨fun c hc => ?_, L, hL, fun c hc => ?_⟩, ?_⟩
  · have h0 : c = 0 := (Submodule.mem_bot ℤ).1
      ((supported_le fun σ hσ => (hσ (vertex 0)).elim : supportedIn ℤ (∅ : Set X) 1 ≤ ⊥) hc)
    rw [h0, map_zero]
  · refine (mul_eq_zero.1 (?_ : n * (θ c + κ (boundary ℤ 0 c)) = 0)).resolve_left hn
    have h0 : ψ c = 0 := ho c (supportedComplex_mono (compl_subset_compl.2 hKL) 1 hc)
    have h1 : boundary ℤ 0 c ∈ supportedIn ℤ Lᶜ 0 := (supportedComplex ℤ Lᶜ).d_mem hc
    rw [mul_add, hnθ, h0, hχS _ h1, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, Chains.augment_boundary, smul_zero, zero_add,
      smul_eq_mul, zero_sub, neg_add_cancel]
  · have h0 : coboundary ℤ 1 (coboundary ℤ 0 κ) = 0 := by
      refine LinearMap.ext fun c => ?_
      change κ (boundary ℤ 0 (boundary ℤ 1 c)) = 0
      rw [show boundary ℤ 0 (boundary ℤ 1 c) = 0 from (singularComplex ℤ X).d_sq 0 c, map_zero]
    rw [map_add, hdθ, h0, add_zero]

end Novikov.EndCollar
