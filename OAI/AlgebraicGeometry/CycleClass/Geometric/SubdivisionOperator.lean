module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.BarycentricSimplex
public import OAI.AlgebraicGeometry.CycleClass.Geometric.SingularChainSupport
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.SubdivisionOperator.Cycles

noncomputable section

open _root_.CategoryTheory
open scoped Simplicial BigOperators Classical

abbrev SingularSimplex (X : TopCat.{0}) (n : ℕ) :=
  (TopCat.toSSet.obj X).obj (.op ⦋n⦌)

def subdivisionSimplex (X : TopCat.{0}) (n : ℕ) (s : SingularSimplex X n)
    (σ : Equiv.Perm (Fin (n + 1))) : SingularSimplex X n :=
  (X.toSSetObjEquiv (.op ⦋n⦌)).symm
    ((X.toSSetObjEquiv (.op ⦋n⦌) s).comp (BarycentricSimplex.Cycles.barycentricSubdivisionMap σ))

@[simp]
theorem subdivisionSimplex_toContinuousMap (X : TopCat.{0}) (n : ℕ)
    (s : SingularSimplex X n) (σ : Equiv.Perm (Fin (n + 1))) :
    X.toSSetObjEquiv (.op ⦋n⦌) (subdivisionSimplex X n s σ) =
      (X.toSSetObjEquiv (.op ⦋n⦌) s).comp (BarycentricSimplex.Cycles.barycentricSubdivisionMap σ) :=
  (X.toSSetObjEquiv (.op ⦋n⦌)).apply_symm_apply _

theorem range_subdivisionSimplex_subset (X : TopCat.{0}) (n : ℕ)
    (s : SingularSimplex X n) (σ : Equiv.Perm (Fin (n + 1))) :
    Set.range (X.toSSetObjEquiv (.op ⦋n⦌) (subdivisionSimplex X n s σ)) ⊆
      Set.range (X.toSSetObjEquiv (.op ⦋n⦌) s) := by
  rw [subdivisionSimplex_toContinuousMap]
  rintro x ⟨t, rfl⟩
  exact ⟨BarycentricSimplex.Cycles.barycentricSubdivisionMap σ t, rfl⟩

def subdivisionGenerator (X : TopCat.{0}) (n : ℕ) (s : SingularSimplex X n) :
    SingularSimplex X n →₀ ℤ :=
  ∑ σ : Equiv.Perm (Fin (n + 1)),
    Finsupp.single (subdivisionSimplex X n s σ) (Equiv.Perm.sign σ : ℤ)

def subdivisionFinsupp (X : TopCat.{0}) (n : ℕ) :
    (SingularSimplex X n →₀ ℤ) →ₗ[ℤ] (SingularSimplex X n →₀ ℤ) :=
  Finsupp.linearCombination ℤ (subdivisionGenerator X n)

theorem subdivisionFinsupp_apply (X : TopCat.{0}) (n : ℕ)
    (c : SingularSimplex X n →₀ ℤ) :
    subdivisionFinsupp X n c =
      ∑ s ∈ c.support, c s • subdivisionGenerator X n s := rfl

@[simp]
theorem subdivisionFinsupp_single (X : TopCat.{0}) (n : ℕ)
    (s : SingularSimplex X n) (a : ℤ) :
    subdivisionFinsupp X n (Finsupp.single s a) =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        Finsupp.single (subdivisionSimplex X n s σ) ((Equiv.Perm.sign σ : ℤ) * a) := by
  simp [subdivisionFinsupp, subdivisionGenerator, Finset.smul_sum, Finsupp.smul_single,
    mul_comm]

theorem mem_support_subdivisionGenerator (X : TopCat.{0}) (n : ℕ)
    (s t : SingularSimplex X n) (ht : t ∈ (subdivisionGenerator X n s).support) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), subdivisionSimplex X n s σ = t := by
  obtain ⟨σ, _, hσ⟩ := Finsupp.mem_support_finsetSum t ht
  have hsingle : t ∈ ({subdivisionSimplex X n s σ} : Finset (SingularSimplex X n)) :=
    Finsupp.support_single_subset hσ
  exact ⟨σ, (Finset.mem_singleton.mp hsingle).symm⟩

theorem mem_support_subdivisionFinsupp (X : TopCat.{0}) (n : ℕ)
    (c : SingularSimplex X n →₀ ℤ) (t : SingularSimplex X n)
    (ht : t ∈ (subdivisionFinsupp X n c).support) :
    ∃ s ∈ c.support, ∃ σ : Equiv.Perm (Fin (n + 1)), subdivisionSimplex X n s σ = t := by
  rw [subdivisionFinsupp_apply] at ht
  obtain ⟨s, hs, hts⟩ := Finsupp.mem_support_finsetSum t ht
  have hgen : t ∈ (subdivisionGenerator X n s).support := Finsupp.support_smul hts
  obtain ⟨σ, hσ⟩ := mem_support_subdivisionGenerator X n s t hgen
  exact ⟨s, hs, σ, hσ⟩

theorem support_subdivisionFinsupp_subset (X : TopCat.{0}) (n : ℕ)
    (c : SingularSimplex X n →₀ ℤ) :
    (subdivisionFinsupp X n c).support ⊆ c.support.biUnion (fun s =>
      Finset.univ.image (subdivisionSimplex X n s)) := by
  intro t ht
  obtain ⟨s, hs, σ, hσ⟩ := mem_support_subdivisionFinsupp X n c t ht
  exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, hσ⟩⟩

def subdivisionDegree (X : TopCat.{0}) (n : ℕ) :
    (LocalHomology.Cycles.integralSingularChains X).X n →ₗ[ℤ] (LocalHomology.Cycles.integralSingularChains X).X n :=
  (SingularChainSupport.Cycles.singularChainCoefficients X n).symm.toLinearMap ∘ₗ subdivisionFinsupp X n ∘ₗ
    (SingularChainSupport.Cycles.singularChainCoefficients X n).toLinearMap

@[simp]
theorem subdivisionDegree_coefficients (X : TopCat.{0}) (n : ℕ)
    (c : (LocalHomology.Cycles.integralSingularChains X).X n) :
    SingularChainSupport.Cycles.singularChainCoefficients X n (subdivisionDegree X n c) =
      subdivisionFinsupp X n (SingularChainSupport.Cycles.singularChainCoefficients X n c) := by
  simp [subdivisionDegree]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in

theorem subdivisionDegree_simplex (X : TopCat.{0}) (n : ℕ)
    (s : SingularSimplex X n) (a : ℤ) :
    subdivisionDegree X n ((TopCat.toSSet.obj X).ιChainComplex
      (R := ModuleCat.of ℤ ℤ) s a) =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ)
          (subdivisionSimplex X n s σ) ((Equiv.Perm.sign σ : ℤ) * a) := by
  have hcoeff (t : SingularSimplex X n) (b : ℤ) :
      SingularChainSupport.Cycles.singularChainCoefficients X n
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) t b) =
          Finsupp.single t b := by
    simpa only using! SingularChainSupport.Cycles.singularChainCoefficients_simplex_apply X n t b
  apply (SingularChainSupport.Cycles.singularChainCoefficients X n).injective
  simp only [subdivisionDegree_coefficients, hcoeff,
    subdivisionFinsupp_single, map_sum]

theorem mem_support_subdivisionDegree (X : TopCat.{0}) (n : ℕ)
    (c : (LocalHomology.Cycles.integralSingularChains X).X n) (t : SingularSimplex X n)
    (ht : t ∈ SingularChainSupport.Cycles.singularChainSupport (subdivisionDegree X n c)) :
    ∃ s ∈ SingularChainSupport.Cycles.singularChainSupport c, ∃ σ : Equiv.Perm (Fin (n + 1)),
      subdivisionSimplex X n s σ = t := by
  change t ∈ (SingularChainSupport.Cycles.singularChainCoefficients X n (subdivisionDegree X n c)).support at ht
  rw [subdivisionDegree_coefficients] at ht
  exact mem_support_subdivisionFinsupp X n (SingularChainSupport.Cycles.singularChainCoefficients X n c) t ht

theorem support_subdivisionDegree_range (X : TopCat.{0}) (n : ℕ)
    (c : (LocalHomology.Cycles.integralSingularChains X).X n) (t : SingularSimplex X n)
    (ht : t ∈ SingularChainSupport.Cycles.singularChainSupport (subdivisionDegree X n c)) :
    ∃ s ∈ SingularChainSupport.Cycles.singularChainSupport c,
      Set.range (X.toSSetObjEquiv (.op ⦋n⦌) t) ⊆
        Set.range (X.toSSetObjEquiv (.op ⦋n⦌) s) := by
  obtain ⟨s, hs, σ, rfl⟩ := mem_support_subdivisionDegree X n c t ht
  exact ⟨s, hs, range_subdivisionSimplex_subset X n s σ⟩

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.SubdivisionOperator.Cycles
