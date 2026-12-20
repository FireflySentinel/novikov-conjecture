module

public import Novikov.LabelledTransportCorner
public import Novikov.LabelledReducedLift

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G S A : Type} [Group G] [MulAction G S] [CStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] {ι : Type} (x : ι → S)
    (F : Finset (TransportCategory.Obj α S)) (hF : ∀ i, (⟨x i⟩ : TransportCategory.Obj α S)∈F)

def labelledToFullStageFunctor : labelledTransportCategory α x ⥤ FiniteTransportStage α F where
  obj i := ⟨⟨x i⟩,hF i⟩
  map a := ObjectProperty.homMk a.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance labelledToFullStageFunctor_additive : (labelledToFullStageFunctor α x F hF).Additive where
  map_add := by intros; rfl

def labelledToFullStageLMap (n : ℤ) :
    (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n →+
      (finiteFullAdjoint (transportAdjointData α) F).matrixAdjointData.ProjectiveSymmetricL n :=
  projectiveSymmetricLMap (labelledToFullStageFunctor α x F hF) (labelledTransportAdjoint α x)
    (finiteFullAdjoint (transportAdjointData α) F) (fun _=>rfl) n

theorem labelledToFullStageLMap_ambient (n : ℤ) :
    (finiteStageAmbientLMap (transportAdjointData α) F n).comp (labelledToFullStageLMap α x F hF n)=
      labelledAmbientLMap α x n :=
  (projectiveSymmetricLMap_comp (labelledTransportAdjoint α x) (labelledToFullStageFunctor α x F hF)
    (finiteStageInclusion F) (finiteFullAdjoint (transportAdjointData α) F) (transportAdjointData α)
    (fun _=>rfl) (fun _=>rfl) n).symm

def labelledToFullStageRationalLMap (n : ℤ) :
    (ℚ ⊗[ℤ] (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n) →ₗ[ℤ]
      (ℚ ⊗[ℤ] (finiteFullAdjoint (transportAdjointData α) F).matrixAdjointData.ProjectiveSymmetricL n) :=
  (labelledToFullStageLMap α x F hF n).toIntLinearMap.lTensor ℚ

theorem labelledToFullStageRationalLMap_ambient (n : ℤ) :
    (finiteStageAmbientRationalLMap (transportAdjointData α) F n).comp
      (labelledToFullStageRationalLMap α x F hF n)=labelledAmbientRationalLMap α x n := by
  apply TensorProduct.ext'
  intro q a
  exact congrArg (q ⊗ₜ[ℤ] ·) (DFunLike.congr_fun (labelledToFullStageLMap_ambient α x F hF n) a)

def labelledStageEmbedding (hx : Function.Injective x) : ι ↪ FiniteTransportStage α F where
  toFun i := ⟨⟨x i⟩,hF i⟩
  inj' := fun _ _ h=>hx (congrArg (fun p : FiniteTransportStage α F => p.obj.point) h)

theorem labelledToFullStageLMap_transition {T : Finset (TransportCategory.Obj α S)} (h : F⊆T)
    (n : ℤ) :
    (finiteStageLMap (transportAdjointData α) h n).comp (labelledToFullStageLMap α x F hF n)=
      labelledToFullStageLMap α x T (fun i=>h (hF i)) n :=
  (projectiveSymmetricLMap_comp (labelledTransportAdjoint α x) (labelledToFullStageFunctor α x F hF)
    (finiteStageTransition h) (finiteFullAdjoint (transportAdjointData α) F)
    (finiteFullAdjoint (transportAdjointData α) T) (fun _=>rfl) (fun _=>rfl) n).symm

theorem labelledToFullStageRationalLMap_transition {T : Finset (TransportCategory.Obj α S)} (h : F⊆T)
    (n : ℤ) :
    (finiteStageRationalLinearMap (transportAdjointData α) n F T h).comp
      (labelledToFullStageRationalLMap α x F hF n)=labelledToFullStageRationalLMap α x T (fun i=>h (hF i)) n := by
  apply TensorProduct.ext'
  intro q a
  exact congrArg (q ⊗ₜ[ℤ] ·) (DFunLike.congr_fun (labelledToFullStageLMap_transition α x F hF h n) a)

theorem labelledStageEmbedding_transition (hx : Function.Injective x) (n : ℤ) :
    (fullStageToLabelledLMap α F n).comp (labelledToFullStageLMap α x F hF n)=
      labelledTransitionLMap α (labelledStageEmbedding α x F hF hx) (finiteTransportStageLabels α (F:=F)) n :=
  (projectiveSymmetricLMap_comp (labelledTransportAdjoint α x)
    (labelledToFullStageFunctor α x F hF) (fullStageToLabelledFunctor α F)
    (finiteFullAdjoint (transportAdjointData α) F)
    (labelledTransportAdjoint α (finiteTransportStageLabels α (F:=F))) (fun _=>rfl) (fun _=>rfl) n).symm

theorem labelledStageEmbedding_transition_rational (hx : Function.Injective x) (n : ℤ) :
    ((fullStageToLabelledLMap α F n).toIntLinearMap.lTensor ℚ).comp (labelledToFullStageRationalLMap α x F hF n)=
      labelledTransitionRationalLMap α (labelledStageEmbedding α x F hF hx)
        (finiteTransportStageLabels α (F:=F)) n := by
  apply TensorProduct.ext'
  intro q a
  exact congrArg (q ⊗ₜ[ℤ] ·) (DFunLike.congr_fun (labelledStageEmbedding_transition α x F hF hx n) a)

section Zero

variable [Fintype ι]

theorem labelledTransportRational_zero (hx : Function.Injective x) (n : ℤ)
    (a : ℚ ⊗[ℤ] (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n)
    (ha : labelledAmbientRationalLMap α x n a=0) :
    ∃ T : Finset (TransportCategory.Obj α S),
      ∃ hT : ∀ i, (⟨x i⟩ : TransportCategory.Obj α S)∈T,
        labelledTransitionRationalLMap α (labelledStageEmbedding α x T hT hx)
          (finiteTransportStageLabels α (F:=T)) n a=0 := by
  let F : Finset (TransportCategory.Obj α S) := Finset.univ.image (fun i : ι => ⟨x i⟩)
  let hF (i : ι) : (⟨x i⟩ : TransportCategory.Obj α S)∈F :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let b := labelledToFullStageRationalLMap α x F hF n a
  have hb : finiteStageAmbientRationalLMap (transportAdjointData α) F n b=0 :=
    (DFunLike.congr_fun (labelledToFullStageRationalLMap_ambient α x F hF n) a).trans ha
  let Hzero := finiteStageRational_zero (transportAdjointData α) (transportAdjoint_I α) n F b hb
  let T := Classical.choose Hzero
  let h := Classical.choose (Classical.choose_spec Hzero)
  have hz := Classical.choose_spec (Classical.choose_spec Hzero)
  let hT (i : ι) : (⟨x i⟩ : TransportCategory.Obj α S)∈T := h (hF i)
  refine ⟨T,hT,?_⟩
  have he := DFunLike.congr_fun (labelledStageEmbedding_transition_rational α x T hT hx n) a
  have htr := DFunLike.congr_fun (labelledToFullStageRationalLMap_transition α x F hF h n) a
  exact he.symm.trans ((congrArg ((fullStageToLabelledLMap α T n).toIntLinearMap.lTensor ℚ) htr.symm).trans
    ((congrArg ((fullStageToLabelledLMap α T n).toIntLinearMap.lTensor ℚ) hz).trans (map_zero _)))

end Zero
end Novikov
