module

public import Novikov.InducedTransportProjectiveKernel
public import Novikov.InducedTransportProjectiveStages
public import Novikov.InducedTransportSurjectivity
public import Novikov.LabelledTransportZero

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov.InducedTransportProjective

section FiniteProjective

variable {G S A : Type} [Group G] [MulAction G S] [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] {ι : Type} [Fintype ι] (x : ι → S)

omit [Fintype ι] in
theorem finiteTransportStageLabels_injective (F : Finset (TransportCategory.Obj (cstarUnitizationAction α) S)) :
    Function.Injective (finiteTransportStageLabels (cstarUnitizationAction α) (F:=F)) := by
  intro i j h
  cases i with
  | mk i hi =>
    cases j with
    | mk j hj =>
      cases i
      cases j
      cases h
      rfl

theorem finiteTransportProjectiveMap_zero (hx : Function.Injective x) (n : ℤ)
    (a : ReducedProjectiveRationalL (matchingAlgebra α x) n) (ha : finiteTransportProjectiveMap α x n a=0) :
    ∃ T : Finset (TransportCategory.Obj (cstarUnitizationAction α) S),
      ∃ hT : ∀ i, (⟨x i⟩ : TransportCategory.Obj (cstarUnitizationAction α) S)∈T,
        reducedProjectiveRationalLMap (matchingCornerMap α (labelledStageEmbedding (cstarUnitizationAction α) x T hT hx)
          (x:=x) (y:=finiteTransportStageLabels _ (F:=T)) (fun _=>rfl)) n a=0 := by
  let U := cstarUnitizationAction α
  let b := labelledProjectiveMap α x n a
  have hb : labelledAmbientRationalLMap U x n b.val=0 := congrArg Subtype.val ha
  obtain ⟨T,hT,hz⟩ := labelledTransportRational_zero U x hx n b.val hb
  let e := labelledStageEmbedding U x T hT hx
  let y := finiteTransportStageLabels U (F:=T)
  let E := labelledProjectiveMap α y n
  have hr : labelledReducedTransitionLMap α e y n b=0 := Subtype.ext hz
  refine ⟨T,hT,labelledProjectiveMap_injective α y n ?_⟩
  exact (labelledProjectiveMap_corner α e y n a).symm.trans (hr.trans E.map_zero.symm)

end FiniteProjective

section Induced

variable {G A S : Type} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar] {ι : Type} [Fintype ι]

private theorem finiteInducedCorner_zero (x : ι → S) {κ : Type} [Fintype κ]
    (e : ι ↪ κ) (y : κ → S) (h : ∀ i, y (e i)=x i) (n : ℤ)
    (a : ReducedProjectiveRationalL (matchingAlgebra β x) n)
    (ha : reducedProjectiveRationalLMap (matchingCornerMap (inducedAction H β) e h) n
      (reducedProjectiveRationalLMap (baseTransportMatrixMap H β x) n a)=0) :
    reducedProjectiveRationalLMap (matchingCornerMap β e h) n a=0 := by
  let γ := inducedAction H β
  let f := matchingCornerMap β e h
  let g := baseTransportMatrixMap H β y
  let f' := baseTransportMatrixMap H β x
  let g' := matchingCornerMap γ e h
  have hs : g.comp f=g'.comp f' := baseTransportMatrix_natural H β e h
  have hz := map_square_apply f g f' g' hs n a
  exact (injective_iff_map_eq_zero _).mp (baseTransportMatrixMap_injective H β y n) _ (hz.trans ha)

private theorem finiteTransportInducedProjectiveMap_zero (x : ι → S) (hx : Function.Injective x) (n : ℤ)
    (b : ReducedProjectiveRationalL (matchingAlgebra β x) n)
    (hb : finiteTransportProjectiveMap (inducedAction H β) x n
      (reducedProjectiveRationalLMap (baseTransportMatrixMap H β x) n b)=0) :
    finiteTransportProjectiveMap β x n b=0 := by
  let γ := inducedAction H β
  let b' := reducedProjectiveRationalLMap (baseTransportMatrixMap H β x) n b
  let Hzero := finiteTransportProjectiveMap_zero γ x hx n b' hb
  let T := Classical.choose Hzero
  let hT := Classical.choose (Classical.choose_spec Hzero)
  have hz := Classical.choose_spec (Classical.choose_spec Hzero)
  let y := finiteTransportStageLabels (cstarUnitizationAction γ) (F:=T)
  let e := labelledStageEmbedding (cstarUnitizationAction γ) x T hT hx
  have hc := finiteInducedCorner_zero H β x e y (fun _=>rfl) n b hz
  exact (finiteTransportProjectiveMap_corner β e y n b).symm.trans
    ((congrArg (finiteTransportProjectiveMap β y n) hc).trans (finiteTransportProjectiveMap β y n).map_zero)

omit [Fintype ι] in
theorem inducedTransportMap_injective (n : ℤ) :
    Function.Injective (reducedInducedTransportLMap (S:=S) H β n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  let Hlift := finiteTransportProjectiveMap_lift (S:=S) β n a
  let F := Classical.choose Hlift
  let b := Classical.choose (Classical.choose_spec Hlift)
  have hb := Classical.choose_spec (Classical.choose_spec Hlift)
  let x := finiteTransportStageLabels (cstarUnitizationAction β) (F:=F)
  have hx : Function.Injective x := finiteTransportStageLabels_injective β F
  have hb' := (finiteTransportProjectiveMap_induced H β x n b).trans
    ((congrArg (reducedInducedTransportLMap H β n) hb).trans ha)
  exact hb.symm.trans (finiteTransportInducedProjectiveMap_zero H β x hx n b hb')

end Induced
end Novikov.InducedTransportProjective

namespace Novikov

open Bost Bost.CrossedProduct

variable {G A S : Type} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

theorem reducedInducedTransportLMap_bijective (n : ℤ) :
    Function.Bijective (reducedInducedTransportLMap (S:=S) H β n) :=
  ⟨InducedTransportProjective.inducedTransportMap_injective H β n,
    InducedTransportProjective.inducedTransportMap_surjective H β n⟩

end Novikov
