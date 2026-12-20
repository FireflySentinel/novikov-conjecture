module

public import Novikov.InducedTransportProjectiveMatching
public import Novikov.InducedTransportProjectiveLift

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov.InducedTransportProjective

section FiniteProjective

variable {G S A : Type} [Group G] [MulAction G S] [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] {ι : Type} [Fintype ι] (x : ι → S)

def finiteTransportProjectiveMap (n : ℤ) : ReducedProjectiveRationalL (matchingAlgebra α x) n →ₗ[ℤ]
    ReducedTransportRationalL (S:=S) α n :=
  (labelledReducedAmbientLMap α x n).comp (labelledProjectiveMap α x n)

theorem finiteTransportProjectiveMap_corner {κ : Type} [Fintype κ] (e : ι ↪ κ) (y : κ → S)
    (n : ℤ) (a : ReducedProjectiveRationalL (matchingAlgebra α (y ∘ e)) n) :
    finiteTransportProjectiveMap α y n (reducedProjectiveRationalLMap (matchingCornerMap α e (fun _=>rfl)) n a)=
      finiteTransportProjectiveMap α (y ∘ e) n a := by
  change labelledReducedAmbientLMap α y n
    (labelledProjectiveMap α y n (reducedProjectiveRationalLMap (matchingCornerMap α e (fun _=>rfl)) n a))=_
  rw [← labelledProjectiveMap_corner]
  exact DFunLike.congr_fun (labelledReducedTransitionLMap_ambient α e y n)
    (labelledProjectiveMap α (y ∘ e) n a)

theorem finiteTransportProjectiveMap_lift (n : ℤ) (a : ReducedTransportRationalL (S:=S) α n) :
    ∃ F : Finset (TransportCategory.Obj (cstarUnitizationAction α) S),
      ∃ b : ReducedProjectiveRationalL (matchingAlgebra α (finiteTransportStageLabels _ (F:=F))) n,
        finiteTransportProjectiveMap α (finiteTransportStageLabels _ (F:=F)) n b=a := by
  obtain ⟨F,b,hb⟩ := labelledReduced_lift α n a
  let y := finiteTransportStageLabels (cstarUnitizationAction α) (F:=F)
  obtain ⟨v,hv⟩ := labelledProjectiveMap_surjective α y n b
  exact ⟨F,v,(congrArg (labelledReducedAmbientLMap α y n) hv).trans hb⟩

end FiniteProjective

section Induced

variable {G A S : Type} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

theorem finiteTransportProjectiveMap_induced {ι : Type} [Fintype ι] (x : ι → S) (n : ℤ)
    (a : ReducedProjectiveRationalL (matchingAlgebra β x) n) :
    finiteTransportProjectiveMap (inducedAction H β) x n (reducedProjectiveRationalLMap (baseTransportMatrixMap H β x) n a)=
      reducedInducedTransportLMap (S:=S) H β n (finiteTransportProjectiveMap β x n a) := by
  change labelledReducedAmbientLMap (inducedAction H β) x n
    (labelledProjectiveMap (inducedAction H β) x n (reducedProjectiveRationalLMap (baseTransportMatrixMap H β x) n a))=_
  rw [← labelledProjectiveMap_induced]
  exact labelledReducedInducedLMap_ambient H β x n (labelledProjectiveMap β x n a)

theorem inducedTransportMap_surjective (n : ℤ) :
    Function.Surjective (reducedInducedTransportLMap (S:=S) H β n) := by
  intro a
  let γ := inducedAction H β
  obtain ⟨F,b,hb⟩ := finiteTransportProjectiveMap_lift (S:=S) γ n a
  let x := finiteTransportStageLabels (cstarUnitizationAction γ) (F:=F)
  obtain ⟨L,c,hc⟩ := baseTransportMatrixMap_stage_surjective H β x n b
  let y := inductionExtraLabels H x L
  refine ⟨finiteTransportProjectiveMap β y n c,?_⟩
  calc
    _ = finiteTransportProjectiveMap γ y n (reducedProjectiveRationalLMap (baseTransportMatrixMap H β y) n c) :=
      (finiteTransportProjectiveMap_induced H β y n c).symm
    _ = finiteTransportProjectiveMap γ y n
      (reducedProjectiveRationalLMap (inductionEnlargement H β x L) n b) :=
      congrArg (finiteTransportProjectiveMap γ y n) hc
    _ = finiteTransportProjectiveMap γ x n b := finiteTransportProjectiveMap_corner γ Function.Embedding.inl y n b
    _ = a := hb

end Induced
end Novikov.InducedTransportProjective
