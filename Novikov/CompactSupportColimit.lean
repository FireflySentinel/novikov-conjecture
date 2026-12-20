module

public import Novikov.CompactSupportDirected
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Topology.Sets.Compacts

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

def compactSupportCohomologySystem (X : TopCat.{u}) (n : ℕ) (K L : Compacts X) (h : K ≤ L) :
    relativeCohomology ((K : Set X)ᶜ) n →ₗ[ℚ] relativeCohomology ((L : Set X)ᶜ) n :=
  (HomologicalComplex.homologyMap (relativeSupportCochainMap (K : Set X) (L : Set X) h) n).hom

abbrev compactSupportColimit (X : TopCat.{u}) (n : ℕ) :=
  Module.DirectLimit (fun K : Compacts X => relativeCohomology ((K : Set X)ᶜ) n) (compactSupportCohomologySystem X n)

set_option backward.isDefEq.respectTransparency false in
def compactSupportColimitMap (X : TopCat.{u}) (n : ℕ) : compactSupportColimit X n →ₗ[ℚ] compactlySupportedCohomology X n :=
  Module.DirectLimit.lift ℚ (Compacts X) _ (compactSupportCohomologySystem X n)
    (fun K => (compactRelativeCohomologyMap (K : Set X) K.isCompact n).hom) (by
      intro K L h a
      have he := congrArg (fun f => HomologicalComplex.homologyMap f n) (relativeSupportCochainMap_compatible (K : Set X) (L : Set X) K.isCompact L.isCompact h)
      rw [HomologicalComplex.homologyMap_comp] at he
      exact ConcreteCategory.congr_hom he a)

theorem compactSupportColimitMap_surjective (X : TopCat.{u}) (n : ℕ) : Function.Surjective (compactSupportColimitMap X n) := by
  intro a
  obtain ⟨K,hK,b,hb⟩ := compactlySupportedCohomology_relative_surjective X n a
  refine ⟨Module.DirectLimit.of ℚ (Compacts X) _ (compactSupportCohomologySystem X n) ⟨K,hK⟩ b,?_⟩
  simp only [compactSupportColimitMap,Module.DirectLimit.lift_of]
  exact hb

theorem compactSupportColimitMap_injective (X : TopCat.{u}) (n : ℕ) : Function.Injective (compactSupportColimitMap X n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨K,b,rfl⟩ := Module.DirectLimit.exists_of a
  have hb : compactRelativeCohomologyMap (K : Set X) K.isCompact n b = 0 := by
    simpa only [compactSupportColimitMap,Module.DirectLimit.lift_of] using ha
  obtain ⟨L,hL,hKL,he⟩ := compactRelativeCohomology_eventually_zero (K : Set X) K.isCompact n b hb
  let L' : Compacts X := ⟨L,hL⟩
  rw [←Module.DirectLimit.of_f (j := L') (hij := hKL)]
  change Module.DirectLimit.of ℚ (Compacts X) _ (compactSupportCohomologySystem X n) L'
    ((HomologicalComplex.homologyMap (relativeSupportCochainMap (K : Set X) L hKL) n) b) = 0
  rw [he,map_zero]

def compactSupportColimitEquiv (X : TopCat.{u}) (n : ℕ) : compactSupportColimit X n ≃ₗ[ℚ] compactlySupportedCohomology X n :=
  LinearEquiv.ofBijective (compactSupportColimitMap X n) ⟨compactSupportColimitMap_injective X n,compactSupportColimitMap_surjective X n⟩

end Novikov
