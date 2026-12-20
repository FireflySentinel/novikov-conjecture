module

public import Novikov.RelativeCapPairing
public import Novikov.RelativePairMap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

def HasCompactCochainSupport (X : TopCat.{u}) (n : ℕ) (φ : (rationalCochainComplex X).X n) : Prop :=
  ∃ K : Set X, IsCompact K ∧ IsRelativeCochain Kᶜ n φ

lemma relativeCochain_mono {A B : Set X} (h : A ⊆ B) (n : ℕ) (φ : (rationalCochainComplex X).X n)
    (hφ : IsRelativeCochain B n φ) : IsRelativeCochain A n φ :=
  fun s hs => hφ s (hs.trans h)

lemma relativeCochain_add (A : Set X) (n : ℕ) (φ ψ : (rationalCochainComplex X).X n)
    (hφ : IsRelativeCochain A n φ) (hψ : IsRelativeCochain A n ψ) : IsRelativeCochain A n (φ+ψ) := by
  intro s hs
  change simplicialCochainValues _ n φ s + simplicialCochainValues _ n ψ s = 0
  rw [hφ s hs,hψ s hs,add_zero]

lemma relativeCochain_smul (A : Set X) (n : ℕ) (a : ℚ) (φ : (rationalCochainComplex X).X n)
    (hφ : IsRelativeCochain A n φ) : IsRelativeCochain A n (a • φ) := by
  intro s hs
  change a * simplicialCochainValues _ n φ s = 0
  rw [hφ s hs,mul_zero]

lemma relativeCochain_zero (A : Set X) (n : ℕ) : IsRelativeCochain A n 0 := by
  intro s _
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma relativeCochain_coboundary (A : Set X) (n : ℕ) (φ : (rationalCochainComplex X).X n)
    (hφ : IsRelativeCochain A n φ) : IsRelativeCochain A (n+1) ((rationalCochainComplex X).d n (n+1) φ) := by
  intro s hs
  change simplicialCochainValues _ (n+1) ((((TopCat.toSSet.obj X).chainComplex rationalCoefficient.{u}).d (n+1) n).hom.dualMap φ) s = 0
  rw [simplicialCochainValues_coboundary]
  unfold simplicialCoboundary
  apply Finset.sum_eq_zero
  intro i hi
  rw [hφ _ ((singularSimplex_face_range_subset X n s i).trans hs),mul_zero]

def compactlySupportedCochainDegree (X : TopCat.{u}) (n : ℕ) : Submodule ℚ ((rationalCochainComplex X).X n) where
  carrier := {φ | HasCompactCochainSupport X n φ}
  zero_mem' := ⟨∅,isCompact_empty,relativeCochain_zero _ _⟩
  add_mem' := by
    intro φ ψ hφ hψ
    obtain ⟨K,hK,hφ⟩ := hφ
    obtain ⟨L,hL,hψ⟩ := hψ
    exact ⟨K∪L,hK.union hL,relativeCochain_add _ _ _ _
      (relativeCochain_mono (Set.compl_subset_compl.mpr Set.subset_union_left) n φ hφ)
      (relativeCochain_mono (Set.compl_subset_compl.mpr Set.subset_union_right) n ψ hψ)⟩
  smul_mem' := by
    intro a φ hφ
    obtain ⟨K,hK,hφ⟩ := hφ
    exact ⟨K,hK,relativeCochain_smul _ _ _ _ hφ⟩

lemma compactlySupportedCochainDegree_d (X : TopCat.{u}) (n : ℕ) (φ : (rationalCochainComplex X).X n)
    (hφ : φ ∈ compactlySupportedCochainDegree X n) :
    (rationalCochainComplex X).d n (n+1) φ ∈ compactlySupportedCochainDegree X (n+1) := by
  obtain ⟨K,hK,hφ⟩ := hφ
  exact ⟨K,hK,relativeCochain_coboundary _ _ _ hφ⟩

def compactlySupportedCochainDifferential (X : TopCat.{u}) (n : ℕ) :
    compactlySupportedCochainDegree X n →ₗ[ℚ] compactlySupportedCochainDegree X (n+1) :=
  ((rationalCochainComplex X).d n (n+1)).hom.restrict (compactlySupportedCochainDegree_d X n)

def compactlySupportedCochainComplex (X : TopCat.{u}) : CochainComplex (ModuleCat.{u} ℚ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℚ (compactlySupportedCochainDegree X n))
    (fun n => ModuleCat.ofHom (compactlySupportedCochainDifferential X n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      exact ConcreteCategory.congr_hom ((rationalCochainComplex X).d_comp_d n (n+1) (n+2)) c.1)

@[simp] lemma compactlySupportedCochainComplex_d (X : TopCat.{u}) (n : ℕ) :
    (compactlySupportedCochainComplex X).d n (n+1) = ModuleCat.ofHom (compactlySupportedCochainDifferential X n) := by
  simp [compactlySupportedCochainComplex]

def compactlySupportedCochainInclusion (X : TopCat.{u}) : compactlySupportedCochainComplex X ⟶ rationalCochainComplex X :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (compactlySupportedCochainDegree X n).subtype) (by
    intro n
    rw [compactlySupportedCochainComplex_d]
    rfl)

abbrev compactlySupportedCohomology (X : TopCat.{u}) (n : ℕ) := (compactlySupportedCochainComplex X).homology n

lemma compactlySupportedCochainDegree_top (X : TopCat.{u}) [CompactSpace X] (n : ℕ) : compactlySupportedCochainDegree X n = ⊤ := by
  apply eq_top_iff.mpr
  intro φ _
  refine ⟨Set.univ,isCompact_univ,?_⟩
  intro s hs
  have he : s ∈ singularInside (∅ : Set X) n := by simpa using hs
  let t : Convexity.StdSimplex ℝ (Fin (n+1)) := Convexity.StdSimplex.single 0
  exact False.elim (he (Set.mem_range_self t))

instance compactlySupportedCochainInclusion_isIso (X : TopCat.{u}) [CompactSpace X] : IsIso (compactlySupportedCochainInclusion X) := by
  have (n : ℕ) : IsIso ((compactlySupportedCochainInclusion X).f n) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (compactlySupportedCochainDegree X n).subtype
    constructor
    · exact Subtype.val_injective
    · intro φ
      have hφ : φ ∈ compactlySupportedCochainDegree X n := by rw [compactlySupportedCochainDegree_top]; trivial
      exact ⟨⟨φ,hφ⟩,rfl⟩
  exact HomologicalComplex.Hom.isIso_of_components _

def compactlySupportedCohomologyEquiv (X : TopCat.{u}) [CompactSpace X] (n : ℕ) :
    compactlySupportedCohomology X n ≃ₗ[ℚ] rationalCohomology X n :=
  ((homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.up ℕ) n).mapIso (asIso (compactlySupportedCochainInclusion X))).toLinearEquiv.trans
    (rationalCohomologyEquiv X n)

end Novikov
