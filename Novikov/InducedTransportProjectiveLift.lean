module

public import Novikov.InducedTransportProjectiveMorita
public import Novikov.ReducedFormationLift

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical Matrix.Norms.Operator

namespace Novikov.InducedTransportProjective

variable {G A S : Type} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]
    {ι : Type} [Fintype ι]

theorem inducedMatchingComplete (x : ι → S) :
    CompleteSpace (matchingAlgebra (inducedAction H β) x) := by
  let : CompleteSpace (InducedAlgebra H (A:=A)) := ZeroAtInftyContinuousMap.instCompleteSpace
  let : CompleteSpace (CrossedProduct (inducedAction H β)) := Bost.CrossedProduct.instCompleteSpace
  let : CompleteSpace (Matrix ι ι (CrossedProduct (inducedAction H β))) :=
    Matrix.instCompleteSpace ι ι (CrossedProduct (inducedAction H β))
  exact (isClosed_matchingAlgebra (inducedAction H β) x).isComplete.completeSpace_coe

theorem inducedMatchingStar (x : ι → S) :
    ContinuousStar (matchingAlgebra (inducedAction H β) x) :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩

theorem resolvedStage_lift (x : ι → S) (n : ℤ)
    (a : ReducedProjectiveRationalL (matchingAlgebra (inducedAction H β) x) n) :
    ∃ L : Finset (DiscreteCosets H),
      ∃ b : ReducedProjectiveRationalL (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L)) n,
        reducedProjectiveRationalLMap (resolvedCornerStageMap H β x L) n b=a := by
  let C := collapsedAlgebra H β x
  obtain ⟨L,c,hc⟩ := ReducedProjectiveRationalL.exists_stage_lift
    (completeA:=inducedMatchingComplete H β x) (starA:=inducedMatchingStar H β x) C (collapsedAlgebra_directed H β x)
    (collapsedAlgebra_dense H β x) (collapsedAlgebra_closed H β x) n a
  let R := matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L)
  let T := C L
  let U := matchingAlgebra (inducedAction H β) x
  let E : R ≃⋆ₐ[ℂ] T := resolvedStageEquiv H β x L
  let j : T →⋆ₙₐ[ℂ] U := nonUnitalStageInclusion C L
  let m : R →⋆ₙₐ[ℂ] U := resolvedCornerStageMap H β x L
  have he : j.comp E.toNonUnitalStarAlgHom=m := resolvedStageEquiv_inclusion H β x L
  exact ⟨L,lift_via_equiv (A:=R) (B:=T) (C:=U) E j m he n c a hc⟩

def inductionEnlargement (x : ι → S) (L : Finset (DiscreteCosets H)) :
    matchingAlgebra (inducedAction H β) x →⋆ₙₐ[ℂ]
      matchingAlgebra (inducedAction H β) (inductionExtraLabels H x L) :=
  matchingCornerMap (inducedAction H β) Function.Embedding.inl
    (x:=x) (y:=inductionExtraLabels H x L) (fun _=>rfl)

private theorem inductionBaseStageCorner_lift_bijective (x : ι → S) (L : Finset (DiscreteCosets H))
    (h : coset H 1∈L) (n : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap (inductionBaseStageCorner H β x L h) n) := by
  apply matchingCorner_bijective β (inductionBaseEmbedding H L h) (inductionExtraLabels H x L)
    (inductionIntermediateLabels H x L) (inductionBaseEmbedding_label H x L h) _ n
  rintro (i|i) <;> exact ⟨Sum.inr i,1,one_smul _ _⟩

theorem inductionStage_lift_resolved (x : ι → S) (L : Finset (DiscreteCosets H))
    (h : coset H 1∈L) (n : ℤ) (a : ReducedProjectiveRationalL (matchingAlgebra β
      (reducedPoint H ∘ positionedCosets H x L)) n)
    (v₀ : ReducedProjectiveRationalL (matchingAlgebra (inducedAction H β) x) n)
    (hv₀ : reducedProjectiveRationalLMap (resolvedCornerStageMap H β x L) n a=v₀) :
    ∃ b : ReducedProjectiveRationalL (matchingAlgebra β (inductionExtraLabels H x L)) n,
      reducedProjectiveRationalLMap (baseTransportMatrixMap H β (inductionExtraLabels H x L)) n b=
        reducedProjectiveRationalLMap (inductionEnlargement H β x L) n v₀ := by
  let y := inductionExtraLabels H x L
  let B := inductionBaseStageCorner H β x L h
  let W := inductionIntermediateStageCorner H β x L h
  let I := inductionOldStageCorner H β x L
  let C := resolvedCornerStageMap H β y L
  let q := C.comp W
  let f := inductionEnlargement H β x L
  let r := resolvedCornerStageMap H β x L
  have hB : q.comp B=baseTransportMatrixMap H β y := by
    change C.comp (W.comp B)=_
    exact (congrArg (fun m => C.comp m) (inductionBaseStageCorner_comp H β x L h)).trans
      (baseResolvedStageMapOfMem_eq H β y L h)
  have hI : q.comp I=f.comp r := by
    change C.comp (W.comp I)=_
    exact (congrArg (fun m => C.comp m) (inductionOldStageCorner_comp H β x L h)).trans
      (resolvedCornerStageMap_row_natural H β Function.Embedding.inl y L)
  let v := reducedProjectiveRationalLMap I n a
  have hb₀ : Function.Surjective (reducedProjectiveRationalLMap B n) :=
    (inductionBaseStageCorner_lift_bijective H β x L h n).2
  have hv : ∃ b : ReducedProjectiveRationalL (matchingAlgebra β y) n,
      reducedProjectiveRationalLMap B n b=v := hb₀ v
  let b := Classical.choose hv
  have hb := Classical.choose_spec hv
  refine ⟨b,?_⟩
  calc
    _ = reducedProjectiveRationalLMap q n (reducedProjectiveRationalLMap B n b) :=
      (map_comp_apply_eq B q (baseTransportMatrixMap H β y) hB n b).symm
    _ = reducedProjectiveRationalLMap q n (reducedProjectiveRationalLMap I n a) :=
      congrArg (reducedProjectiveRationalLMap q n) hb
    _ = reducedProjectiveRationalLMap f n (reducedProjectiveRationalLMap r n a) :=
      map_square_apply I q r f hI n a
    _ = _ := congrArg (reducedProjectiveRationalLMap f n) hv₀

private theorem resolvedStage_lift_with_base (x : ι → S) (n : ℤ)
    (a : ReducedProjectiveRationalL (matchingAlgebra (inducedAction H β) x) n) :
    ∃ L : Finset (DiscreteCosets H), coset H 1∈L ∧
      ∃ d : ReducedProjectiveRationalL (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L)) n,
        reducedProjectiveRationalLMap (resolvedCornerStageMap H β x L) n d=a := by
  obtain ⟨K,c,hc⟩ := resolvedStage_lift H β x n a
  let L := K ∪ {coset H 1}
  have hKL : K⊆L := Finset.subset_union_left
  have hbase : coset H 1∈L := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  let d := reducedProjectiveRationalLMap (resolvedStageTransition H β x hKL) n c
  have hd : reducedProjectiveRationalLMap (resolvedCornerStageMap H β x L) n d=a :=
    (map_comp_apply_eq (resolvedStageTransition H β x hKL)
      (resolvedCornerStageMap H β x L) (resolvedCornerStageMap H β x K)
      (resolvedStage_natural H β x hKL) n c).trans hc
  exact ⟨L,hbase,d,hd⟩

theorem baseTransportMatrixMap_stage_surjective (x : ι → S) (n : ℤ)
    (a : ReducedProjectiveRationalL (matchingAlgebra (inducedAction H β) x) n) :
    ∃ L : Finset (DiscreteCosets H),
      ∃ b : ReducedProjectiveRationalL (matchingAlgebra β (inductionExtraLabels H x L)) n,
      reducedProjectiveRationalLMap (baseTransportMatrixMap H β (inductionExtraLabels H x L)) n b=
        reducedProjectiveRationalLMap (inductionEnlargement H β x L) n a := by
  obtain ⟨L,hbase,d,hd⟩ := resolvedStage_lift_with_base H β x n a
  exact ⟨L,inductionStage_lift_resolved H β x L hbase n d a hd⟩

end Novikov.InducedTransportProjective
