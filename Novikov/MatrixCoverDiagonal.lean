module

public import Novikov.MatrixCoverUnit

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Representation HomologicalComplex Novikov.AdditiveAdjoint
open scoped Classical Simplicial

namespace Novikov

variable {G : Type} [Group G] {Y : TopCat.{0}} {f : Y ⟶ classifyingSpace G} {n : ℕ}
    (P : CoverChainModel f n)

abbrev coverExtendedRepFunctor := (matrixCoverRepFunctor (G:=G))

def coverExtendedRepDegreeIso (q : ℕ) :
    (matrixCoverRepFunctor (G:=G)).obj ((matrixCoverModelExtended P).X (q:ℤ)) ≅
    (matrixCoverRepChain P.K).X q :=
  (matrixCoverRepFunctor (G:=G)).mapIso (P.K.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply q))

def coverVertexValue (q : ℕ) (x : classifyingCoverSingular f _⦋q⦌) :
    (matrixCoverRepFunctor (G:=G)).obj ((matrixCoverModelExtended P).X (q:ℤ)) :=
  (coverExtendedRepDegreeIso P q).inv.hom ((P.equivalence.inv.f q).hom (Finsupp.single x 1))

def coverVertex (q : ℕ) (x : classifyingCoverSingular f _⦋q⦌) :
    coverMatrixUnit G ⟶ (matrixCoverModelExtended P).X (q:ℤ) :=
  (matrixCoverRepFunctor (G:=G)).preimage
    ((coverMatrixUnitRepIso (G:=G)).hom ≫ Rep.leftRegularHom _ (coverVertexValue P q x))

theorem coverVertex_eval (q : ℕ) (x : classifyingCoverSingular f _⦋q⦌) :
    ((matrixCoverRepFunctor (G:=G)).map (coverVertex P q x)).hom
      (coverMatrixUnitGenerator (G:=G))=coverVertexValue P q x := by
  rw [coverVertex,Functor.map_preimage]
  change (Rep.leftRegularHom _ (coverVertexValue P q x)).hom
    ((coverMatrixUnitRepIso (G:=G)).hom.hom (coverMatrixUnitGenerator (G:=G)))=_
  rw [show (coverMatrixUnitRepIso (G:=G)).hom.hom (coverMatrixUnitGenerator (G:=G))=1 from Rep.hom_inv_apply _ _ _ _,
    MonoidAlgebra.one_def,Rep.leftRegularHom_hom_single,one_smul,map_one]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem coverVertexValue_equivariant (q : ℕ) (g : G) (x : classifyingCoverSingular f _⦋q⦌) :
    coverVertexValue P q (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul g x) =
    ((matrixCoverRepFunctor (G:=G)).obj ((matrixCoverModelExtended P).X (q:ℤ))).ρ g
      (coverVertexValue P q x) := by
  change (coverExtendedRepDegreeIso P q).inv.hom ((P.equivalence.inv.f q).hom
      (Finsupp.single (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul g x) 1))=_
  rw [←equivariantChainRep_single (classifyingCoverSingularAction f) q g x 1]
  rw [show equivariantChainRep (classifyingCoverSingularAction f) q g (Finsupp.single x 1)=
      ((equivariantSimplicialComplex (classifyingCoverSingularAction f)).X q).ρ g (Finsupp.single x 1) from rfl,
    Rep.hom_comm_apply,Rep.hom_comm_apply]
  rfl

theorem coverVertex_equivariant (q : ℕ) (g : G) (x : classifyingCoverSingular f _⦋q⦌) :
    coverVertex P q (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul g x)=
      coverMatrixUnitAction g ≫ coverVertex P q x := by
  apply coverMatrixUnitHom_ext
  rw [coverVertex_eval,coverVertexValue_equivariant,(matrixCoverRepFunctor (G:=G)).map_comp]
  change _=((matrixCoverRepFunctor (G:=G)).map (coverVertex P q x)).hom
    (((matrixCoverRepFunctor (G:=G)).map (coverMatrixUnitAction g)).hom (coverMatrixUnitGenerator (G:=G)))
  rw [coverMatrixUnitAction_generator,Rep.hom_comm_apply,coverVertex_eval]

set_option backward.isDefEq.respectTransparency false in
theorem coverVertexValue_boundary (q : ℕ) (x : classifyingCoverSingular f _⦋q+1⦌) :
    ((matrixCoverRepFunctor (G:=G)).map ((matrixCoverModelExtended P).d (q+1:ℕ) q)).hom
      (coverVertexValue P (q+1) x) =
      ∑ i : Fin (q+2), (-1:ℚ)^i.val • coverVertexValue P q ((classifyingCoverSingular f).δ i x) := by
  let F := matrixCoverRepFunctor (G:=G)
  have hq : naturalChainEmbedding.f q=(q:ℤ) := naturalChainEmbedding_apply q
  have hq1 : naturalChainEmbedding.f (q+1)=((q+1:ℕ):ℤ) := naturalChainEmbedding_apply (q+1)
  have hd : (coverExtendedRepDegreeIso P (q+1)).inv ≫
      F.map ((matrixCoverModelExtended P).d (q+1:ℕ) q) =
      (matrixCoverRepChain P.K).d (q+1) q ≫ (coverExtendedRepDegreeIso P q).inv := by
    change F.map (P.K.extendXIso naturalChainEmbedding hq1).inv ≫
      F.map ((P.K.extend naturalChainEmbedding).d _ _) =
      F.map (P.K.d (q+1) q) ≫ F.map (P.K.extendXIso naturalChainEmbedding hq).inv
    rw [HomologicalComplex.extend_d_eq _ _ hq1 hq]
    rw [←F.map_comp,←F.map_comp]
    simp
  have hmap := ConcreteCategory.congr_hom (P.equivalence.inv.comm (q+1) q) (Finsupp.single x 1)
  change (P.equivalence.inv.f (q+1) ≫ (matrixCoverRepChain P.K).d (q+1) q).hom (Finsupp.single x 1) =
    ((equivariantSimplicialComplex (classifyingCoverSingularAction f)).d (q+1) q ≫ P.equivalence.inv.f q).hom (Finsupp.single x 1) at hmap
  have he := ConcreteCategory.congr_hom hd ((P.equivalence.inv.f (q+1)).hom (Finsupp.single x 1))
  change _ = ∑ i : Fin (q+2), (-1:ℚ)^i.val •
    (coverExtendedRepDegreeIso P q).inv.hom ((P.equivalence.inv.f q).hom (Finsupp.single ((classifyingCoverSingular f).δ i x) 1))
  change (F.map ((matrixCoverModelExtended P).d (q+1:ℕ) q)).hom (coverVertexValue P (q+1) x) =
    (coverExtendedRepDegreeIso P q).inv.hom
    ((P.equivalence.inv.f (q+1) ≫ (matrixCoverRepChain P.K).d (q+1) q).hom (Finsupp.single x 1)) at he
  rw [he,hmap,equivariantSimplicialComplex_d]
  change (coverExtendedRepDegreeIso P q).inv.hom ((P.equivalence.inv.f q).hom
    (freeSimplicialBoundary (classifyingCoverSingular f) q (Finsupp.single x 1)))=_
  rw [freeSimplicialBoundary_single,map_sum,map_sum]
  simp only [map_smul]

theorem matrixCoverRepFunctor_rat_smul {P Q : Karoubi (CoverMatrixCategory G)} (r : ℚ) (h : P ⟶ Q) :
    (matrixCoverRepFunctor (G:=G)).map (r • h)=r • (matrixCoverRepFunctor (G:=G)).map h :=
  map_rat_smul ((matrixCoverRepFunctor (G:=G)).mapAddHom) r h

theorem coverVertex_boundary (q : ℕ) (x : classifyingCoverSingular f _⦋q+1⦌) :
    coverVertex P (q+1) x ≫ (matrixCoverModelExtended P).d (q+1:ℕ) q =
      ∑ i : Fin (q+2), (-1:ℚ)^i.val • coverVertex P q ((classifyingCoverSingular f).δ i x) := by
  apply coverMatrixUnitHom_ext
  rw [Functor.map_comp,Functor.map_sum]
  change ((matrixCoverRepFunctor (G:=G)).map ((matrixCoverModelExtended P).d (q+1:ℕ) q)).hom
    (((matrixCoverRepFunctor (G:=G)).map (coverVertex P (q+1) x)).hom (coverMatrixUnitGenerator (G:=G)))=_
  rw [coverVertex_eval,coverVertexValue_boundary,Rep.sum_hom,Representation.IntertwiningMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [matrixCoverRepFunctor_rat_smul]
  change _ = (-1:ℚ)^i.val • ((matrixCoverRepFunctor (G:=G)).map
    (coverVertex P q ((classifyingCoverSingular f).δ i x))).hom (coverMatrixUnitGenerator (G:=G))
  rw [coverVertex_eval]

def matrixCoverEquivariantPath : EquivariantProjectiveChainMap (classifyingCoverSingularAction f)
    (coverAdjoint G) (matrixCoverModelExtended P) where
  unit := coverMatrixUnit G
  unitPairing := coverMatrixUnitPairing G
  action := coverMatrixUnitAction
  action_preserves := coverMatrixUnitAction_preserves
  vertex := coverVertex P
  vertex_equivariant := coverVertex_equivariant P
  boundary := coverVertex_boundary P
  degreeZero := by
    intro x
    exact (matrixCoverModelExtended_bounded P (-1) (Or.inl (by omega))).eq_of_tgt _ _

end Novikov
