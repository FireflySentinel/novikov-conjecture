module

public import Novikov.WallSurgery.Odd.StablyBasedTraceDeck

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

section Basis

variable {W E Γ : Type u} [TopologicalSpace W] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] {C : Type v} [TopologicalSpace C] [SimplyConnectedSpace C]
  [LocallyPathConnectedSpace C] (p : C(E, W))

theorem exists_sheetEquiv (hp : IsQuotientCoveringMap p Γ) (j : C(C, W)) (hj : IsOpenEmbedding j)
    (U N : Set W) (hU : IsOpen U) (hN : IsOpen N) (hNU : N ∪ U = univ) (hjN : range j ⊆ N)
    (D : C(I × N, N)) (D0 : ∀ y, D (0, y) = y) (D1 : ∀ y, (D (1, y)).1 ∈ range j)
    (Dj : ∀ l y, y.1 ∈ range j → (D (l, y)).1 ∈ range j)
    (DU : ∀ l y, y.1 ∈ U → (D (l, y)).1 ∈ U)
    (A : Set W) (hAU : A ⊆ U) (R : C(I × U, U)) (R0 : ∀ y, R (0, y) = y)
    (R1 : ∀ y, (R (1, y)).1 ∈ A) (RA : ∀ l y, y.1 ∈ A → R (l, y) = y)
    (hm : ∀ g : Γ, MapsTo (deckMap (E := E) g) (p ⁻¹' A) (p ⁻¹' A)) (n : ℕ) :
    ∃ Θ : (Γ →₀ Relative.Homology ℤ (j ⁻¹' U) n) ≃ₗ[ℤ] Relative.Homology ℤ (p ⁻¹' A) n,
      ∀ (g : Γ) z, Θ (Finsupp.single g z) =
        (Relative.inducedMap ℤ (p ⁻¹' A) (p ⁻¹' A) (deckMap g) (hm g)).homologyMap n
          (Θ (Finsupp.single 1 z)) := by
  classical
  have cov := hp.isCoveringMap
  have pg (g : Γ) (e : E) : p (g • e) = p e := hp.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit e g)
  let : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  obtain ⟨Ψ, Ψsmul, pΨ, mΨ, total⟩ :=
    exists_deck_quasiIso p hp j hj U N hU hN hNU hjN D D0 D1 Dj DU
  have q4 : (Relative.inducedMap ℤ (p ⁻¹' A) (p ⁻¹' U) (ContinuousMap.id E)
      (fun _ h => hAU h)).QuasiIso :=
    Relative.quasiIso_of_pair ℤ _ _ _ _
      (Homology.quasiIso_of_homotopy_inverse ℤ (ContinuousMap.id E) (ContinuousMap.id E)
        ⟨ContinuousMap.Homotopy.refl _⟩ ⟨ContinuousMap.Homotopy.refl _⟩)
      (quasiIso_of_deformation p cov A U U hAU R R0 R1
        (fun l y hy => by rw [RA l y hy]; exact hy) (fun l y _ => (R (l, y)).2)).1
  let Φ : (Γ →₀ Relative.Homology ℤ (j ⁻¹' U) n) ≃ₗ[ℤ]
      Relative.Homology ℤ (Prod.snd ⁻¹' (j ⁻¹' U) : Set (Γ × C)) n :=
    LinearEquiv.ofBijective (Finsupp.lsum ℤ fun g : Γ => sheetMap (j ⁻¹' U) n g)
      (bijective_sheetSum (j ⁻¹' U) n)
  let Λ := LinearEquiv.ofBijective _ (total n)
  let Μ := LinearEquiv.ofBijective _ (q4 n)
  refine ⟨Φ.trans (Λ.trans Μ.symm), fun g z => ?_⟩
  have mU (g : Γ) : MapsTo (deckMap (E := E) g) (p ⁻¹' U) (p ⁻¹' U) := fun e he => by
    change p (g • e) ∈ U
    rw [pg]
    exact he
  have value (g : Γ) : Λ (Φ (Finsupp.single g z)) =
      (Relative.inducedMap ℤ (j ⁻¹' U) (p ⁻¹' U) (Ψ.comp (sheetInclusion g))
        (mΨ.comp (mapsTo_sheetInclusion (j ⁻¹' U) g))).homologyMap n z := by
    have h1 : Φ (Finsupp.single g z) = sheetMap (j ⁻¹' U) n g z :=
      Finsupp.lsum_single ℤ (fun g : Γ => sheetMap (j ⁻¹' U) n g) g z
    rw [h1]
    exact relative_homologyMap_comp (sheetInclusion g) Ψ (j ⁻¹' U) _ (p ⁻¹' U)
      (mapsTo_sheetInclusion (j ⁻¹' U) g) mΨ n _ rfl _ z
  have comm (g : Γ) (x : Relative.Homology ℤ (p ⁻¹' A) n) :
      Μ ((Relative.inducedMap ℤ (p ⁻¹' A) (p ⁻¹' A) (deckMap g) (hm g)).homologyMap n x) =
        (Relative.inducedMap ℤ (p ⁻¹' U) (p ⁻¹' U) (deckMap g) (mU g)).homologyMap n (Μ x) := by
    have i : MapsTo (ContinuousMap.id E) (p ⁻¹' A) (p ⁻¹' U) := fun _ h => hAU h
    have g' : MapsTo (deckMap (E := E) g) (p ⁻¹' A) (p ⁻¹' U) := fun _ h => hAU (hm g h)
    exact (relative_homologyMap_comp (deckMap g) (ContinuousMap.id E) (p ⁻¹' A) (p ⁻¹' A)
      (p ⁻¹' U) (hm g) i n (deckMap g) rfl g' x).trans
      (relative_homologyMap_comp (ContinuousMap.id E) (deckMap g) (p ⁻¹' A) (p ⁻¹' U)
        (p ⁻¹' U) i (mU g) n (deckMap g) rfl g' x).symm
  have mt (x) : Μ ((Φ.trans (Λ.trans Μ.symm)) x) = Λ (Φ x) := Μ.apply_symm_apply _
  refine Μ.injective ((mt _).trans ((value g).trans (Eq.trans ?_
    ((comm g _).trans (congrArg _ ((mt _).trans (value 1)))).symm)))
  refine (relative_homologyMap_comp (Ψ.comp (sheetInclusion 1)) (deckMap g) (j ⁻¹' U) (p ⁻¹' U)
    (p ⁻¹' U) (mΨ.comp (mapsTo_sheetInclusion (j ⁻¹' U) 1)) (mU g) n (Ψ.comp (sheetInclusion g))
    (ContinuousMap.ext fun c => (Ψsmul g c).symm) _ z).symm

end Basis

theorem exists_basis_of_local {Γ : Type*} [Group Γ] {M : Type*} [AddCommGroup M]
    {H : Type*} [AddCommGroup H] (e : ℤ ≃ₗ[ℤ] M) (Θ : (Γ →₀ M) ≃ₗ[ℤ] H)
    (act : Γ → H →ₗ[ℤ] H) (hΘ : ∀ g z, Θ (Finsupp.single g z) = act g (Θ (Finsupp.single 1 z))) :
    ∃ y : H, Bijective (Finsupp.linearCombination ℤ fun g : Γ => act g y) := by
  refine ⟨Θ (Finsupp.single 1 (e 1)), ?_⟩
  have key : (Finsupp.linearCombination ℤ fun g : Γ => act g (Θ (Finsupp.single 1 (e 1)))) =
      ((Finsupp.mapRange.linearEquiv e).trans Θ).toLinearMap := by
    refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
    change Finsupp.linearCombination ℤ _ (Finsupp.single g 1) =
      Θ (Finsupp.mapRange.linearMap e.toLinearMap (Finsupp.single g 1))
    rw [Finsupp.linearCombination_single, one_smul, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single]
    exact (hΘ g (e 1)).symm
  rw [key]
  exact ((Finsupp.mapRange.linearEquiv e).trans Θ).bijective

theorem subsingleton_of_local {Γ M H : Type*} [AddCommGroup M] [Subsingleton M] [AddCommGroup H]
    (Θ : (Γ →₀ M) ≃ₗ[ℤ] H) : Subsingleton H :=
  Θ.symm.injective.subsingleton

end Novikov.WallSurgery.Odd
