module

public import Novikov.LabelledTransportCoefficient
public import Novikov.FiniteCategoryRationalLimit

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G S A B : Type} [Group G] [MulAction G S] [CStarAlgebra A] [CStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]

section Labels

variable {ι : Type} (x : ι → S)

abbrev labelledAmbientFunctor : labelledTransportCategory α x ⥤ TransportCategory.Obj α S :=
  inducedFunctor (fun i : ι => (⟨x i⟩ : TransportCategory.Obj α S))

instance labelledAmbientFunctor_additive : (labelledAmbientFunctor α x).Additive where
  map_add := by intros; rfl

def labelledAmbientLMap (n : ℤ) :
    (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n →+
      TransportProjectiveL (S:=S) α n :=
  Novikov.projectiveSymmetricLMap (labelledAmbientFunctor α x) (labelledTransportAdjoint α x)
    (transportAdjointData α) (fun _ => rfl) n

def labelledAmbientRationalLMap (n : ℤ) :
    (ℚ ⊗[ℤ] (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n) →ₗ[ℤ]
      (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α n) :=
  (labelledAmbientLMap α x n).toIntLinearMap.lTensor ℚ

variable (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a))

set_option backward.isDefEq.respectTransparency false in
theorem labelledAmbientLMap_natural (n : ℤ) :
    (transportCoefficientLMap (S:=S) α β f hf n).comp (labelledAmbientLMap α x n)=
      (labelledAmbientLMap β x n).comp (labelledCoefficientLMap α β x f hf n) := by
  let d := labelledTransportAdjoint α x
  let d₁ := transportAdjointData (S:=S) α
  let d₂ := labelledTransportAdjoint β x
  let d' := transportAdjointData (S:=S) β
  have h₁ := projectiveSymmetricLMap_comp d (labelledAmbientFunctor α x)
    (transportCoefficientFunctor (S:=S) α β f hf) d₁ d' (fun _=>rfl)
    (transportCoefficientFunctor_adjoint α β f hf) n
  have h₂ := projectiveSymmetricLMap_comp d (labelledCoefficientFunctor α β x f hf)
    (labelledAmbientFunctor β x) d₂ d' (labelledCoefficientFunctor_adjoint α β x f hf)
    (fun _=>rfl) n
  exact h₁.symm.trans h₂

def labelledCoefficientRationalLMap (n : ℤ) :
    (ℚ ⊗[ℤ] (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n) →ₗ[ℤ]
      (ℚ ⊗[ℤ] (labelledTransportAdjoint β x).matrixAdjointData.ProjectiveSymmetricL n) :=
  (labelledCoefficientLMap α β x f hf n).toIntLinearMap.lTensor ℚ

theorem labelledAmbientRationalLMap_natural (n : ℤ) :
    (rationalTransportCoefficientLMap (S:=S) α β f hf n).comp (labelledAmbientRationalLMap α x n)=
      (labelledAmbientRationalLMap β x n).comp (labelledCoefficientRationalLMap α β x f hf n) := by
  apply TensorProduct.ext'
  intro q a
  change q ⊗ₜ[ℤ] (transportCoefficientLMap α β f hf n (labelledAmbientLMap α x n a))=
    q ⊗ₜ[ℤ] (labelledAmbientLMap β x n (labelledCoefficientLMap α β x f hf n a))
  exact congrArg (q ⊗ₜ[ℤ] ·) (DFunLike.congr_fun (labelledAmbientLMap_natural α β x f hf n) a)

end Labels

section FullStages

variable (F : Finset (TransportCategory.Obj α S))

abbrev fullStageToLabelledFunctor : FiniteTransportStage α F ⥤
    labelledTransportCategory α (finiteTransportStageLabels α (F:=F)) where
  obj i := i
  map a := InducedCategory.homMk a.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance fullStageToLabelledFunctor_additive : (fullStageToLabelledFunctor α F).Additive where
  map_add := by intros; rfl

def fullStageToLabelledLMap (n : ℤ) :
    (finiteFullAdjoint (transportAdjointData α) F).matrixAdjointData.ProjectiveSymmetricL n →+
      (labelledTransportAdjoint α (finiteTransportStageLabels α (F:=F))).matrixAdjointData.ProjectiveSymmetricL n :=
  Novikov.projectiveSymmetricLMap (fullStageToLabelledFunctor α F) (finiteFullAdjoint (transportAdjointData α) F)
    (labelledTransportAdjoint α (finiteTransportStageLabels α (F:=F))) (fun _=>rfl) n

theorem fullStageToLabelledLMap_ambient (n : ℤ) :
    (labelledAmbientLMap α (finiteTransportStageLabels α (F:=F)) n).comp (fullStageToLabelledLMap α F n)=
      finiteStageAmbientLMap (transportAdjointData α) F n := by
  exact (projectiveSymmetricLMap_comp (finiteFullAdjoint (transportAdjointData α) F)
    (fullStageToLabelledFunctor α F) (labelledAmbientFunctor α (finiteTransportStageLabels α (F:=F)))
    (labelledTransportAdjoint α (finiteTransportStageLabels α (F:=F))) (transportAdjointData α)
    (fun _=>rfl) (fun _=>rfl) n).symm

end FullStages

end Novikov
