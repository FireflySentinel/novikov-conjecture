module

public import Novikov.LFormationCanonicalMatrix
public import Novikov.LFormationUnitaryMap
public import Novikov.LFormationEvaluationData

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Matrix
open scoped Classical Matrix

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

variable {S R : Type} [Ring S] [StarRing S] [Ring R] [StarRing R]
    (f : S →⋆ₙ+* R) (hf : f 1=1) {κ : Type} [Fintype κ]

set_option backward.isDefEq.respectTransparency false in
theorem freeMatrixFormation_natural (a : MatrixHyperbolicUnitary S κ) :
    ringLMap f 1 (freeMatrixFormation a)=freeMatrixFormation (a.map f hf) := by
  let P := formationMatrixFreeObject (R:=S) κ
  let M := entrywiseAdjointMap f
  let Q := M.projectiveFunctor.obj P
  let x := freeFormationOfMatrix (P:=P) (projectiveMatrix_free P rfl) a
  have hQ : projectiveMatrix Q=1 := by
    change (projectiveMatrix P).map f=1
    rw [projectiveMatrix_free P rfl]
    exact (formationMatrix_map_one f hf).trans (matrix_one_decEq_independent _ _)
  let e := M.projectiveDualIso P
  let y := (x.map M.duality).changeBasis (Iso.refl Q) e
  let z := freeFormationOfMatrix (P:=Q) hQ (a.map f hf)
  have he : projectiveMorphismMatrix e.hom=(1 : Matrix κ κ R) := by
    change matrixHom e.hom.f=_
    rw [M.projectiveDualIso_hom_f]
    change (projectiveMatrix (projectiveDualObj (ringAdjoint S) P)).map f=_
    rw [projectiveMatrix_dual_free (projectiveMatrix_free P rfl)]
    exact formationMatrix_map_one f hf
  have hdiff : projectiveMorphismMatrix (x.map M.duality).differential=(projectiveMorphismMatrix x.differential).map f := rfl
  have hpair : projectiveMorphismMatrix (x.map M.duality).pairing=(projectiveMorphismMatrix x.pairing).map f :=
    by
      change matrixHom ((M.projectiveDualIso P).inv≫M.projectiveFunctor.map x.pairing).f=_
      rw [M.projectiveDualIso_pairing_f]
      rfl
  have hrow (b : Matrix κ κ S) :
      (fromRows (1 : Matrix κ κ S) b).map f=fromRows (1 : Matrix κ κ R) (b.map f) := by
    rw [fromRows_map,formationMatrix_map_one f hf]
  have hc (b : Matrix κ κ S) :
      (fromCols (1 : Matrix κ κ S) b).map f=fromCols (1 : Matrix κ κ R) (b.map f) := by
    rw [fromCols_map,formationMatrix_map_one f hf]
  have hfd : y.differential=z.differential := by
    apply projectiveMorphismMatrix_injective
    change projectiveMorphismMatrix (𝟙 Q≫(x.map M.duality).differential≫e.hom)=_
    rw [Category.id_comp,projectiveMorphismMatrix_comp,he,Matrix.one_mul,hdiff,
      freeFormationOfMatrix_differential,freeFormationOfMatrix_differential,Matrix.map_mul,Matrix.map_mul,hc,fromRows_map]
    simp [formationMatrix_map_one f hf,MatrixHyperbolicUnitary.map]
  have hbd : y.pairing=z.pairing := by
    apply projectiveMorphismMatrix_injective
    change projectiveMorphismMatrix (projectiveAdjoint (ringAdjoint R) (𝟙 Q)≫(x.map M.duality).pairing≫e.hom)=_
    rw [projectiveAdjoint_id,Category.id_comp,projectiveMorphismMatrix_comp,he,Matrix.one_mul,hpair,
      freeFormationOfMatrix_pairing,freeFormationOfMatrix_pairing,Matrix.map_mul,Matrix.map_mul,hc,hrow]
    simp [MatrixHyperbolicUnitary.map]
  calc
    _ = (x.map M.duality).lClass := x.map_class M.duality
    _ = y.lClass := (x.map M.duality).changeBasis_class _ _
    _ = z.lClass := class_congr y z hfd hbd
    _ = _ := freeFormationOfMatrix_class_canonical hQ _

end Novikov
