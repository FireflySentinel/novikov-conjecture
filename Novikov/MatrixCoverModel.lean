module

public import Novikov.CoverFiniteProjectiveModel
public import Novikov.MatrixProjectiveRealization
public import Novikov.MapExtend
public import Mathlib.CategoryTheory.Idempotents.Biproducts

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents HomologicalComplex Representation
open scoped Classical Simplicial

namespace Novikov

variable {G : Type} [Group G]

abbrev CoverMatrixCategory (G : Type) [Group G] := Mat_ (SingleObj (MonoidAlgebra ℚ G))
abbrev matrixCoverModuleFunctor := matrixProjectiveModuleFunctor (MonoidAlgebra ℚ G)
abbrev coverModuleInverse := (Rep.equivalenceModuleMonoidAlgebra (k:=ℚ) (G:=G)).inverse

instance coverModuleInverse_additive : (coverModuleInverse (G:=G)).Additive where
  map_add {_ _} f g := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rfl

abbrev matrixCoverRepFunctor := matrixCoverModuleFunctor (G:=G) ⋙ coverModuleInverse (G:=G)

abbrev matrixCoverRepChain (K : ChainComplex (Karoubi (CoverMatrixCategory G)) ℕ) :=
  ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).obj K

def coverModuleUnitComplexIso (C : ChainComplex (Rep ℚ G) ℕ) :
    ((coverModuleInverse (G:=G)).mapHomologicalComplex (.down ℕ)).obj
      (((coverModuleFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).obj C) ≅ C :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q=>((Rep.equivalenceModuleMonoidAlgebra (k:=ℚ) (G:=G)).unitIso.app (C.X q)).symm) (by
      intro p q _
      exact (Rep.equivalenceModuleMonoidAlgebra (k:=ℚ) (G:=G)).unitIso.inv.naturality (C.d p q))

structure CoverChainModel {X : TopCat.{0}} (f : X ⟶ classifyingSpace G) (n : ℕ) where
  K : ChainComplex (Karoubi (CoverMatrixCategory G)) ℕ
  bounded : ∀ q, n<q → IsZero (K.X q)
  equivalence : HomotopyEquiv (matrixCoverRepChain K) (equivariantSimplicialComplex (classifyingCoverSingularAction f))

abbrev MatrixCoverModel {n : ℕ} (M : ClosedOrientedManifold n) (f : M.space ⟶ classifyingSpace G) :=
  CoverChainModel f n

theorem coverChainModel_of_moduleModel {X : TopCat.{0}} (f : X ⟶ classifyingSpace G) (n : ℕ)
    (D : ChainComplex (ModuleCat (MonoidAlgebra ℚ G)) ℕ) (e : HomotopyEquiv D (coverGroupRingChains f))
    (hp : ∀ q, Projective (D.X q)) (hb : ∀ q, n<q → IsZero (D.X q))
    (hf : ∀ q, Module.Finite (MonoidAlgebra ℚ G) (D.X q)) : Nonempty (CoverChainModel f n) := by
  let k := realizeProjectiveChain (MonoidAlgebra ℚ G) D hp hf
  let K := k.1
  let E := k.2
  let F := matrixCoverModuleFunctor (G:=G)
  have hz (q : ℕ) (hq : n<q) : IsZero (K.X q) := by
    have hh : IsZero (F.obj (K.X q)) := (hb q hq).of_iso
      ((HomologicalComplex.eval _ _ q).mapIso E)
    apply (IsZero.iff_id_eq_zero _).mpr
    apply F.map_injective
    rw [F.map_id,F.map_zero]
    exact (IsZero.iff_id_eq_zero _).mp hh
  let H := ((HomotopyEquiv.ofIso E).trans e)
  let h := (coverModuleInverse (G:=G)).mapHomotopyEquiv H
  refine ⟨⟨K,hz,?_⟩⟩
  exact h.trans (HomotopyEquiv.ofIso (coverModuleUnitComplexIso _))

theorem matrixCoverModel_exists {n : ℕ} (M : ClosedOrientedManifold n)
    (f : M.space ⟶ classifyingSpace G) : Nonempty (MatrixCoverModel M f) := by
  obtain ⟨D,⟨e⟩,hp,hb,hf⟩ := coverModuleFiniteProjectiveModel M f
  exact coverChainModel_of_moduleModel f n D e hp hb hf

abbrev naturalChainEmbedding : ComplexShape.Embedding (.down ℕ) (.down ℤ) :=
  ComplexShape.embeddingUpNat.op

theorem naturalChainEmbedding_apply (q : ℕ) : naturalChainEmbedding.f q=(q:ℤ) := rfl

def matrixCoverModelExtended {Y : TopCat.{0}} {f : Y ⟶ classifyingSpace G} {n : ℕ}
    (P : CoverChainModel f n) : ChainComplex (Karoubi (CoverMatrixCategory G)) ℤ :=
  P.K.extend naturalChainEmbedding

theorem matrixCoverModelExtended_bounded {Y : TopCat.{0}} {f : Y ⟶ classifyingSpace G} {n : ℕ}
    (P : CoverChainModel f n) (j : ℤ) (hj : j<0 ∨ (n:ℤ) < j) :
    IsZero ((matrixCoverModelExtended P).X j) := by
  cases hj with
  | inl hj =>
    exact P.K.isZero_extend_X naturalChainEmbedding j
      (fun q h=>by rw [naturalChainEmbedding_apply] at h; omega)
  | inr hj =>
    obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0≤j)
    exact (P.bounded q (by omega)).of_iso (P.K.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply q))

end Novikov
