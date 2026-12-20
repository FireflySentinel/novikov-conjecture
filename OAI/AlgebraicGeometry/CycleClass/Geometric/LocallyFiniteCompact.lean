module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.LocallyFiniteChains
public import OAI.AlgebraicGeometry.CycleClass.Geometric.SingularChainSupport
public import Mathlib.Topology.Compactness.LocallyFinite

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.LocallyFiniteCompact.Cycles

noncomputable section

open Set Filter Function _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped _root_.Topology Simplicial

namespace SpatialSupport

variable {X ι : Type*} [TopologicalSpace X]
variable {R : Type*} [Semiring R]

theorem of_finiteSupport {image : ι → Set X} {c : ι → R}
    (hc : (support c).Finite) : LocallyFiniteChains.Cycles.SpatialSupport.IsLocallyFinite image c := by
  intro x
  refine ⟨univ, univ_mem, hc.subset ?_⟩
  rintro i ⟨y, ⟨hne, _⟩, _⟩
  exact hne

theorem finite_support_of_compact [CompactSpace X] {image : ι → Set X}
    (hne : ∀ i, (image i).Nonempty) {c : ι → R}
    (hc : LocallyFiniteChains.Cycles.SpatialSupport.IsLocallyFinite image c) : (support c).Finite := by
  have hfin := LocallyFinite.finite_nonempty_of_compact hc
  apply hfin.subset
  intro i hi
  obtain ⟨x, hx⟩ := hne i
  exact ⟨x, hi, hx⟩

def ofFinsupp (image : ι → Set X) : (ι →₀ R) →ₗ[R] LocallyFiniteChains.Cycles.SpatialSupport.module R image where
  toFun c := ⟨c, of_finiteSupport c.hasFiniteSupport⟩
  map_add' c d := by
    apply Subtype.ext
    funext i
    rfl
  map_smul' r c := by
    apply Subtype.ext
    funext i
    rfl

@[simp]
theorem ofFinsupp_apply (image : ι → Set X) (c : ι →₀ R) (i : ι) :
    ofFinsupp image c i = c i := rfl

theorem ofFinsupp_injective (image : ι → Set X) :
    Function.Injective (ofFinsupp (R := R) image) := by
  intro c d h
  apply Finsupp.ext
  intro i
  exact congrArg (fun z : LocallyFiniteChains.Cycles.SpatialSupport.module R image => z i) h

def equivFinsupp [CompactSpace X] (image : ι → Set X)
    (hne : ∀ i, (image i).Nonempty) : LocallyFiniteChains.Cycles.SpatialSupport.module R image ≃ₗ[R] (ι →₀ R) where
  toFun c := Finsupp.ofSupportFinite (c : ι → R)
    (finite_support_of_compact hne c.property)
  invFun c := ofFinsupp image c
  left_inv c := by
    apply Subtype.ext
    funext i
    rfl
  right_inv c := by
    apply Finsupp.ext
    intro i
    rfl
  map_add' c d := by
    apply Finsupp.ext
    intro i
    rfl
  map_smul' r c := by
    apply Finsupp.ext
    intro i
    rfl

@[simp]
theorem equivFinsupp_apply [CompactSpace X] (image : ι → Set X)
    (hne : ∀ i, (image i).Nonempty) (c : LocallyFiniteChains.Cycles.SpatialSupport.module R image) (i : ι) :
    equivFinsupp image hne c i = c i := rfl

@[simp]
theorem equivFinsupp_symm_apply [CompactSpace X] (image : ι → Set X)
    (hne : ∀ i, (image i).Nonempty) (c : ι →₀ R) (i : ι) :
    (equivFinsupp image hne).symm c i = c i := rfl

end SpatialSupport

theorem locallyFiniteSingularChains_finite_support {R : Type*} [Semiring R]
    (X : TopCat.{0}) [CompactSpace X] (n : ℕ)
    (c : LocallyFiniteChains.Cycles.LocallyFiniteSingularChains R X n) :
    (support (c : (TopCat.toSSet.obj X).obj (.op ⦋n⦌) → R)).Finite :=
  SpatialSupport.finite_support_of_compact (LocallyFiniteChains.Cycles.singularSimplexImage_nonempty X n) c.property

def locallyFiniteSingularCoefficientsEquiv (R : Type*) [Semiring R]
    (X : TopCat.{0}) [CompactSpace X] (n : ℕ) :
    LocallyFiniteChains.Cycles.LocallyFiniteSingularChains R X n ≃ₗ[R]
      ((TopCat.toSSet.obj X).obj (.op ⦋n⦌) →₀ R) :=
  SpatialSupport.equivFinsupp (LocallyFiniteChains.Cycles.singularSimplexImage X n) (LocallyFiniteChains.Cycles.singularSimplexImage_nonempty X n)

def ordinarySingularChainCoefficients (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ≃ₗ[R]
      ((TopCat.toSSet.obj X).obj (.op ⦋n⦌) →₀ R) :=
  (((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) n).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit R R
        ((TopCat.toSSet.obj X).obj (.op ⦋n⦌)))).toLinearEquiv

def ordinaryToLocallyFinite (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n →ₗ[R]
      LocallyFiniteChains.Cycles.LocallyFiniteSingularChains R X n :=
  (SpatialSupport.ofFinsupp (LocallyFiniteChains.Cycles.singularSimplexImage X n)).comp
    (ordinarySingularChainCoefficients R X n).toLinearMap

def locallyFiniteOrdinaryEquiv (R : Type) [CommRing R]
    (X : TopCat.{0}) [CompactSpace X] (n : ℕ) :
    LocallyFiniteChains.Cycles.LocallyFiniteSingularChains R X n ≃ₗ[R]
      ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n :=
  (locallyFiniteSingularCoefficientsEquiv R X n).trans
    (ordinarySingularChainCoefficients R X n).symm

theorem locallyFiniteOrdinaryEquiv_symm (R : Type) [CommRing R]
    (X : TopCat.{0}) [CompactSpace X] (n : ℕ) :
    (locallyFiniteOrdinaryEquiv R X n).symm.toLinearMap =
      ordinaryToLocallyFinite R X n := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  funext σ
  rfl

def locallyFiniteIntegralOrdinaryEquiv (X : TopCat.{0}) [CompactSpace X] (n : ℕ) :
    LocallyFiniteChains.Cycles.LocallyFiniteSingularChains ℤ X n ≃ₗ[ℤ] (LocalHomology.Cycles.integralSingularChains X).X n :=
  locallyFiniteOrdinaryEquiv ℤ X n

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.LocallyFiniteCompact.Cycles
