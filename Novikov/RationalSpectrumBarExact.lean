module

public import Novikov.RationalChainCoproduct
public import Novikov.RationalBarQuasiIso
public import Novikov.RelativeSpectrumAssembly

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial

namespace Novikov

universe u v

variable {C : Type u} [Category.{u} C]
    {F E : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ} (η : F ⟶ E)

def rationalSpectrumBarNatMap :
    rationalSpectrumBarTotal F ⟶ rationalSpectrumBarTotal E :=
  rationalSpectrumBarTotalMap F E (𝟭 C) η

theorem rationalSpectrumBarNatMap_quasiIso (hη : ∀ c, QuasiIso (η.app c)) :
    QuasiIso (rationalSpectrumBarNatMap η) := by
  apply totalQuasiIso_of_columns (rationalSpectrumBarBicomplexMap F E (𝟭 C) η)
  intro p
  change QuasiIso (rationalSpectrumBarTransformLevel F E (𝟭 C) η (op ⦋p⦌))
  unfold rationalSpectrumBarTransformLevel
  exact rationalCoproductMap_quasiIso
    (fun (x : SpectrumBarIndex (C:=C) (op ⦋p⦌)) => η.app (x.obj 0)) (fun x => hη (x.obj 0))

theorem rationalSpectrumBar_acyclic (hF : ∀ c, (F.obj c).Acyclic) :
    (rationalSpectrumBarTotal F).Acyclic := by
  apply totalAcyclic_of_columns
  intro p
  change (rationalSpectrumBarLevel F (op ⦋p⦌)).Acyclic
  exact rationalChainCoproduct_acyclic (fun x => hF (x.obj 0))

theorem rationalSpectrumBarTransform_id (F : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ) :
    rationalSpectrumBarTransform F F (𝟭 C) (𝟙 F) = 𝟙 _ := by
  apply NatTrans.ext
  funext Δ
  apply Sigma.hom_ext
  intro x
  change _ ≫ rationalSpectrumBarTransformLevel F F (𝟭 C) (𝟙 F) Δ =
    _ ≫ 𝟙 (rationalSpectrumBarLevel F Δ)
  rw [Category.comp_id]
  erw [rationalSpectrumBarTransformLevel_ι]
  simp
  rfl

theorem rationalSpectrumBarNatMap_id (F : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ) :
    rationalSpectrumBarNatMap (𝟙 F) = 𝟙 _ := by
  have hB : rationalSpectrumBarBicomplexMap F F (𝟭 C) (𝟙 F) = 𝟙 (rationalSpectrumBarBicomplex F) := by
    unfold rationalSpectrumBarBicomplexMap
    rw [rationalSpectrumBarTransform_id]
    exact (AlgebraicTopology.alternatingFaceMapComplex _).map_id _
  change HomologicalComplex₂.total.map (rationalSpectrumBarBicomplexMap F F (𝟭 C) (𝟙 F))
      (ComplexShape.down ℤ) = 𝟙 ((rationalSpectrumBarBicomplex F).total (ComplexShape.down ℤ))
  rw [hB,HomologicalComplex₂.total.map_id]

theorem rationalSpectrumBarNatMap_comp {K : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ}
    (θ : E ⟶ K) :
    rationalSpectrumBarNatMap η ≫ rationalSpectrumBarNatMap θ =
      rationalSpectrumBarNatMap (η ≫ θ) :=
  rationalSpectrumBarTotalMap_comp F E K (𝟭 C) (𝟭 C) η θ

theorem rationalSpectrumBarNatMap_zero : rationalSpectrumBarNatMap (0 : F ⟶ E)=0 := by
  have h : rationalSpectrumBarTransform F E (𝟭 C) (0 : F ⟶ E)=0 := by
    apply NatTrans.ext
    funext Δ
    apply Sigma.hom_ext
    intro x
    change _ ≫ rationalSpectrumBarTransformLevel F E (𝟭 C) (0 : F ⟶ E) Δ =
      _ ≫ (0 : rationalSpectrumBarLevel F Δ ⟶ rationalSpectrumBarLevel E Δ)
    erw [rationalSpectrumBarTransformLevel_ι]
    simp
  have hz : rationalSpectrumBarBicomplexMap F E (𝟭 C) (0 : F ⟶ E)=0 := by
    unfold rationalSpectrumBarBicomplexMap
    rw [h]
    exact (AlgebraicTopology.alternatingFaceMapComplex _).map_zero _ _
  unfold rationalSpectrumBarNatMap rationalSpectrumBarTotalMap
  rw [hz]
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  simp only [HomologicalComplex₂.ιTotal_map,HomologicalComplex.zero_f,zero_comp]
  exact (CategoryTheory.Limits.comp_zero (f:=(rationalSpectrumBarBicomplex F).ιTotal
    (ComplexShape.down ℤ) p q n h)).symm

def rationalSpectrumBarFunctor :
    (C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ) ⥤
      ChainComplex (ModuleCat.{max u v} ℚ) ℤ where
  obj := rationalSpectrumBarTotal
  map := rationalSpectrumBarNatMap
  map_id := rationalSpectrumBarNatMap_id
  map_comp η θ := (rationalSpectrumBarNatMap_comp η θ).symm

variable {P : ChainComplex (ModuleCat.{max u v} ℚ) ℤ}
    (c : E ⟶ (Functor.const C).obj P)

theorem rationalSpectrumBarAugmentation_natural :
    rationalSpectrumBarNatMap η ≫ rationalSpectrumBarAugmentation E c =
      rationalSpectrumBarAugmentation F (η ≫ c) :=
  rationalSpectrumBarAugmentation_transform F E (𝟭 C) η c

theorem rationalSpectrumBarAugmentation_postcomp
    {Q : ChainComplex (ModuleCat.{max u v} ℚ) ℤ} (f : P ⟶ Q) :
    rationalSpectrumBarAugmentation E c ≫ f =
      rationalSpectrumBarAugmentation E (c ≫ (Functor.const C).map f) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change rationalTotalAugmentationDegree (rationalSpectrumBarBicomplex E)
      (rationalSpectrumBarAugmentLevel E c (op ⦋0⦌)) n ≫ f.f n =
    rationalTotalAugmentationDegree (rationalSpectrumBarBicomplex E)
      (rationalSpectrumBarAugmentLevel E (c ≫ (Functor.const C).map f) (op ⦋0⦌)) n
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  change (p:ℤ)+q=n at h
  rw [rationalTotalAugmentationDegree_ι_assoc,rationalTotalAugmentationDegree_ι]
  cases p with
  | zero =>
    have hq : q=n := by simpa using h
    subst q
    simp only [rationalTotalAugmentationComponent_zero]
    have he : rationalSpectrumBarAugmentLevel E c (op ⦋0⦌) ≫ f =
        rationalSpectrumBarAugmentLevel E (c ≫ (Functor.const C).map f) (op ⦋0⦌) := by
      apply Sigma.hom_ext
      intro x
      rw [rationalSpectrumBarAugmentLevel_ι_assoc,rationalSpectrumBarAugmentLevel_ι]
      rfl
    exact congrArg (fun k => k.f n) he
  | succ p =>
    simp only [rationalTotalAugmentationComponent_succ,zero_comp]

end Novikov
