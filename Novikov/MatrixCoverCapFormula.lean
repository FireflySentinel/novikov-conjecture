module

public import Novikov.MatrixCoverDiagonal

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Representation HomologicalComplex Novikov.AdditiveAdjoint
open scoped Classical Simplicial

namespace Novikov

variable {G : Type} [Group G]

theorem leftRegularHom_asAlgebraHom_apply (V : Rep ℚ G) (v : V) (r : coverGroupRing G) :
    (Rep.leftRegularHom V v).hom r=V.ρ.asAlgebraHom r v := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,LinearMap.add_apply,ha,hb]
  | single g c => rw [Rep.leftRegularHom_hom_single,Representation.asAlgebraHom_single,LinearMap.smul_apply]

theorem repHom_asAlgebraHom_apply {V W : Rep ℚ G} (u : V ⟶ W) (r : coverGroupRing G) (x : V) :
    u.hom (V.ρ.asAlgebraHom r x)=W.ρ.asAlgebraHom r (u.hom x) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,ha,hb]
  | single g c =>
    rw [Representation.asAlgebraHom_single,Representation.asAlgebraHom_single,LinearMap.smul_apply,
      LinearMap.smul_apply,map_smul,Rep.hom_comm_apply]

variable {Y : TopCat.{0}} {f : Y ⟶ classifyingSpace G} {n : ℕ}
    (P : CoverChainModel f n)

abbrev coverVertexDual (p : ℕ) (x : (matrixCoverRepFunctor (G:=G)).obj
    (projectiveDualObj (coverAdjoint G) ((matrixCoverModelExtended P).X p))) :
    groupRingCochain (classifyingCoverSingularAction f) p :=
  P.equivalence.inv.f p ≫ (coverExtendedRepDegreeIso P p).inv ≫
    (coverMatrixDualRepIso ((matrixCoverModelExtended P).X p)).hom.hom x

theorem coverVertex_apply (q : ℕ) (b : classifyingCoverSingular f _⦋q⦌)
    (x : (matrixCoverRepFunctor (G:=G)).obj (coverMatrixUnit G)) :
    ((matrixCoverRepFunctor (G:=G)).map (coverVertex P q b)).hom x =
      ((matrixCoverRepFunctor (G:=G)).obj ((matrixCoverModelExtended P).X (q:ℤ))).ρ.asAlgebraHom
        ((coverMatrixUnitRepIso (G:=G)).hom.hom x) (coverVertexValue P q b) := by
  rw [coverVertex,Functor.map_preimage]
  change (Rep.leftRegularHom _ (coverVertexValue P q b)).hom
    ((coverMatrixUnitRepIso (G:=G)).hom.hom x)=_
  exact leftRegularHom_asAlgebraHom_apply _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem coverVertexPairing_cap_formula (p q : ℕ)
    (z : classifyingCoverSingular f _⦋p⦌ × classifyingCoverSingular f _⦋q⦌)
    (x : (matrixCoverRepFunctor (G:=G)).obj
      (projectiveDualObj (coverAdjoint G) ((matrixCoverModelExtended P).X p))) :
    (coverExtendedRepDegreeIso P q).hom.hom
      (((matrixCoverRepFunctor (G:=G)).map (vertexPairing (classifyingCoverSingularAction f)
        (coverAdjoint G) (matrixCoverEquivariantPath P) p q z)).hom x) =
      (P.equivalence.inv.f q).hom
        (groupRingCapPair (classifyingCoverSingularAction f) p q (coverVertexDual P p x) z) := by
  let F := matrixCoverRepFunctor (G:=G)
  let a := coverVertex P p z.1
  let b := coverVertex P q z.2
  change (coverExtendedRepDegreeIso P q).hom.hom
    ((F.map (projectiveAdjoint (coverAdjoint G) a ≫ coverMatrixUnitPairing G ≫ b)).hom x)=_
  rw [F.map_comp,F.map_comp]
  change (coverExtendedRepDegreeIso P q).hom.hom ((F.map b).hom
    ((F.map (coverMatrixUnitPairing G)).hom ((F.map (projectiveAdjoint (coverAdjoint G) a)).hom x)))=_
  dsimp only [b]
  rw [coverVertex_apply,coverMatrixUnitPairing_functional]
  have h := coverMatrixDualRepIso_natural (G:=G) a
  have he : (coverMatrixDualRepIso (coverMatrixUnit G)).hom.hom ((F.map
      (projectiveAdjoint (coverAdjoint G) a)).hom x) =
      F.map a ≫ (coverMatrixDualRepIso ((matrixCoverModelExtended P).X p)).hom.hom x := by
    exact ConcreteCategory.congr_hom h x
  rw [he]
  change (coverExtendedRepDegreeIso P q).hom.hom
    ((F.obj ((matrixCoverModelExtended P).X (q:ℤ))).ρ.asAlgebraHom
      (star (((coverMatrixDualRepIso ((matrixCoverModelExtended P).X p)).hom.hom x).hom
        ((F.map a).hom (coverMatrixUnitGenerator (G:=G))))) (coverVertexValue P q z.2))=_
  dsimp only [a]
  rw [coverVertex_eval,repHom_asAlgebraHom_apply]
  change ((matrixCoverRepChain P.K).X q).ρ.asAlgebraHom
    (star (((coverMatrixDualRepIso ((matrixCoverModelExtended P).X p)).hom.hom x).hom
      (coverVertexValue P p z.1))) ((coverExtendedRepDegreeIso P q).hom.hom (coverVertexValue P q z.2))=_
  unfold coverVertexValue
  rw [Rep.hom_inv_apply]
  change _ = (P.equivalence.inv.f q).hom
    ((((equivariantSimplicialComplex (classifyingCoverSingularAction f)).X q).ρ.asAlgebraHom
      (star (((coverMatrixDualRepIso ((matrixCoverModelExtended P).X p)).hom.hom x).hom
        ((coverExtendedRepDegreeIso P p).inv.hom ((P.equivalence.inv.f p).hom (Finsupp.single z.1 1))))))
      (Finsupp.single z.2 1))
  rw [repHom_asAlgebraHom_apply]

set_option backward.isDefEq.respectTransparency false in
theorem coverOrbitPairing_cap_formula (p q : ℕ)
    (z : diagonalOrbitChains (classifyingCoverSingularAction f) p q)
    (x : (matrixCoverRepFunctor (G:=G)).obj
      (projectiveDualObj (coverAdjoint G) ((matrixCoverModelExtended P).X p))) :
    (coverExtendedRepDegreeIso P q).hom.hom
      (((matrixCoverRepFunctor (G:=G)).map (diagonalOrbitToPairing (classifyingCoverSingularAction f)
        (coverAdjoint G) (matrixCoverEquivariantPath P) p q z)).hom x) =
      (P.equivalence.inv.f q).hom
        (groupRingOrbitCap (classifyingCoverSingularAction f) p q (coverVertexDual P p x) z) := by
  induction z using Finsupp.induction_linear with
  | zero =>
    rw [map_zero,Functor.map_zero,map_zero]
    change (coverExtendedRepDegreeIso P q).hom.hom 0=(P.equivalence.inv.f q).hom 0
    rw [map_zero,map_zero]
  | add a b ha hb =>
    rw [map_add,Functor.map_add,map_add]
    change (coverExtendedRepDegreeIso P q).hom.hom
      ((((matrixCoverRepFunctor (G:=G)).map (diagonalOrbitToPairing (classifyingCoverSingularAction f)
        (coverAdjoint G) (matrixCoverEquivariantPath P) p q a)).hom x)+
        (((matrixCoverRepFunctor (G:=G)).map (diagonalOrbitToPairing (classifyingCoverSingularAction f)
        (coverAdjoint G) (matrixCoverEquivariantPath P) p q b)).hom x))=_
    rw [map_add,map_add,ha,hb]
  | single z r =>
    induction z using Quot.inductionOn with
    | _ z =>
      rw [diagonalOrbitToPairing_single,matrixCoverRepFunctor_rat_smul,groupRingOrbitCap_single]
      change (coverExtendedRepDegreeIso P q).hom.hom (r •
        (((matrixCoverRepFunctor (G:=G)).map (vertexPairing (classifyingCoverSingularAction f)
        (coverAdjoint G) (matrixCoverEquivariantPath P) p q z)).hom x))=_
      rw [map_smul,map_smul,coverVertexPairing_cap_formula]

end Novikov
