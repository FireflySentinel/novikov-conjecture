module

public import Novikov.RationalColumnHomology
public import Novikov.RationalBarHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite AlgebraicTopology
open scoped Classical Simplicial

namespace Novikov

universe u v w

abbrev rationalSpectrumDegreeHomology (q : ℤ) :=
  homologyFunctor (ModuleCat.{w} ℚ) (ComplexShape.down ℤ) q

section OuterSingle

variable (X : ChainComplex (ModuleCat.{w} ℚ) ℤ)

abbrev spectrumOuterSingle :
    HomologicalComplex₂ (ModuleCat.{w} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ) :=
  (ChainComplex.single₀ (ChainComplex (ModuleCat.{w} ℚ) ℤ)).obj X

def rationalSpectrumOuterSingleTotalMap :
    HomologicalComplex₂.total (spectrumOuterSingle X) (ComplexShape.down ℤ) ⟶ X :=
  rationalTotalAugmentation (spectrumOuterSingle X) (𝟙 X) (by
    change (0 : (spectrumOuterSingle X).X 1 ⟶ X) ≫ 𝟙 X=0
    exact Category.comp_id _)

theorem rationalSpectrumOuterSingleTotalMap_isIso :
    IsIso (rationalSpectrumOuterSingleTotalMap X) := by
  suffices ∀ n, IsIso ((rationalSpectrumOuterSingleTotalMap X).f n) by
    exact HomologicalComplex.Hom.isIso_of_components _
  intro n
  let K := spectrumOuterSingle X
  let t := (rationalSpectrumOuterSingleTotalMap X).f n
  let ι : X.X n ⟶ (HomologicalComplex₂.total K (ComplexShape.down ℤ)).X n :=
    HomologicalComplex₂.ιTotal K (ComplexShape.down ℤ) 0 n n (by change (0:ℤ)+n=n; simp)
  have hι : ι ≫ t=𝟙 _ := by
    change _ ≫ rationalTotalAugmentationDegree K (𝟙 X) n=_
    exact (rationalTotalAugmentationDegree_ι K (𝟙 X) n 0 n (by simp)).trans
      ((rationalTotalAugmentationComponent_zero K (𝟙 X) n).trans (HomologicalComplex.id_f X n))
  have ht : t ≫ ι=𝟙 _ := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    cases p with
    | zero =>
      have he : q=n := by change (0:ℤ)+q=n at h; omega
      subst q
      change ι ≫ t ≫ ι=ι ≫ 𝟙 _
      exact (Category.assoc ι t ι).symm.trans
        ((congrArg (fun f : X.X n ⟶ X.X n => f ≫ ι) hι).trans
          ((Category.id_comp ι).trans (Category.comp_id ι).symm))
    | succ p =>
      have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 X (p+1) (Nat.succ_ne_zero p)
      have hZ : IsZero ((K.X (p+1)).X q) :=
        Functor.map_isZero (HomologicalComplex.eval _ _ q) hz
      exact hZ.eq_of_src _ _
  exact ⟨⟨ι,ht,hι⟩⟩

def rationalSpectrumBarOuterSingleHomologyIso (q : ℤ) :
    ((rationalSpectrumDegreeHomology.{w} q).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (spectrumOuterSingle X) ≅ (ChainComplex.single₀ _).obj (X.homology q) :=
  (HomologicalComplex.singleMapHomologicalComplex
    (rationalSpectrumDegreeHomology.{w} q) (ComplexShape.down ℕ) 0).app X

end OuterSingle

variable {C : Type u} [Category.{u} C] (F : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    {X : ChainComplex (ModuleCat.{max u v} ℚ) ℤ} (c : F ⟶ (Functor.const C).obj X)

theorem rationalSpectrumBarOuterAugmentation_f_zero :
    (rationalSpectrumBarOuterAugmentation F c).f 0 = rationalSpectrumBarAugmentLevel F c (op ⦋0⦌) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

theorem rationalSpectrumBarOuterAugmentation_total :
    HomologicalComplex₂.total.map (rationalSpectrumBarOuterAugmentation F c) (ComplexShape.down ℤ) ≫
      rationalSpectrumOuterSingleTotalMap X = rationalSpectrumBarAugmentation F c := by
  ext1 n
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  let K := rationalSpectrumBarBicomplex F
  let P := spectrumOuterSingle X
  let a := rationalSpectrumBarAugmentLevel F c (op ⦋0⦌)
  simp only [HomologicalComplex.comp_f,HomologicalComplex₂.ιTotal_map_assoc]
  change ((rationalSpectrumBarOuterAugmentation F c).f p).f q ≫
      (HomologicalComplex₂.ιTotal P (ComplexShape.down ℤ) p q n h ≫
        rationalTotalAugmentationDegree P (𝟙 X) n) =
    HomologicalComplex₂.ιTotal K (ComplexShape.down ℤ) p q n h ≫ rationalTotalAugmentationDegree K a n
  rw [rationalTotalAugmentationDegree_ι P (𝟙 X) n p q h,rationalTotalAugmentationDegree_ι K a n p q h]
  cases p with
  | zero =>
    have hq : q=n := by change (0:ℤ)+q=n at h; omega
    subst q
    rw [rationalTotalAugmentationComponent_zero P (𝟙 X) n,
      rationalTotalAugmentationComponent_zero K a n,rationalSpectrumBarOuterAugmentation_f_zero]
    exact Category.comp_id _
  | succ p =>
    rw [rationalTotalAugmentationComponent_succ P (𝟙 X) n q p h,
      rationalTotalAugmentationComponent_succ K a n q p h]
    exact comp_zero

def rationalSpectrumBarOuterHomologyIso (q : ℤ) :
    moduleBarComplex (rationalSpectrumHomologyDiagram F q) ≅
      ((rationalSpectrumDegreeHomology.{max u v} q).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (rationalSpectrumBarBicomplex F) :=
  (alternatingFaceMapComplex _).mapIso (rationalBarHomologySimplicialIso F q) ≪≫
    ((alternatingFaceMapComplexCompMapHomologicalComplexIso
      (rationalSpectrumDegreeHomology.{max u v} q)).app (rationalSpectrumBarSimplicial F)).symm

theorem rationalSpectrumBarOuterHomologyIso_augmentation (q : ℤ) :
    (rationalSpectrumBarOuterHomologyIso F q).hom ≫
      ((rationalSpectrumDegreeHomology.{max u v} q).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (rationalSpectrumBarOuterAugmentation F c) ≫
      (rationalSpectrumBarOuterSingleHomologyIso X q).hom =
    moduleBarAugmentation (rationalSpectrumHomologyDiagram F q) (rationalSpectrumHomologyCocone F c q) := by
  apply HomologicalComplex.to_single_hom_ext
  change (rationalSpectrumBarOuterHomologyIso F q).hom.f 0 ≫
    homologyMap ((rationalSpectrumBarOuterAugmentation F c).f 0) q ≫
    (rationalSpectrumBarOuterSingleHomologyIso X q).hom.f 0 = _
  rw [rationalSpectrumBarOuterAugmentation_f_zero]
  have h₀ : (rationalSpectrumBarOuterHomologyIso F q).hom.f 0 =
      (rationalBarHomologySimplicialIso F q).hom.app (op ⦋0⦌) := by
    change (rationalBarHomologySimplicialIso F q).hom.app (op ⦋0⦌) ≫ 𝟙 _ = _
    exact Category.comp_id _
  have h₁ : (rationalSpectrumBarOuterSingleHomologyIso X q).hom.f 0=𝟙 _ := by
    change eqToHom (rfl : X.homology q = X.homology q) = 𝟙 _
    exact eqToHom_refl (X.homology q) rfl
  rw [h₀,h₁]
  let g := homologyMap (rationalSpectrumBarAugmentLevel F c (op ⦋0⦌)) q
  let i := (rationalBarHomologySimplicialIso F q).hom.app (op ⦋0⦌)
  exact (congrArg (fun f : (rationalSpectrumBarLevel F (op ⦋0⦌)).homology q ⟶ X.homology q => i ≫ f)
    (Category.comp_id g)).trans (rationalBarHomologySimplicialIso_augmentation F c q (op ⦋0⦌))

theorem rationalSpectrumBarAugmentation_quasiIso_of_homologyBar
    (h : ∀ q : ℤ, QuasiIso
      (moduleBarAugmentation (rationalSpectrumHomologyDiagram F q) (rationalSpectrumHomologyCocone F c q))) :
    QuasiIso (rationalSpectrumBarAugmentation F c) := by
  have hrow (q : ℤ) : QuasiIso (((rationalSpectrumDegreeHomology.{max u v} q).mapHomologicalComplex
      (ComplexShape.down ℕ)).map (rationalSpectrumBarOuterAugmentation F c)) := by
    have hh : QuasiIso ((rationalSpectrumBarOuterHomologyIso F q).hom ≫
        ((rationalSpectrumDegreeHomology.{max u v} q).mapHomologicalComplex
          (ComplexShape.down ℕ)).map (rationalSpectrumBarOuterAugmentation F c) ≫
        (rationalSpectrumBarOuterSingleHomologyIso X q).hom) := by
      rw [rationalSpectrumBarOuterHomologyIso_augmentation]
      exact h q
    have hh' := quasiIso_of_comp_left (rationalSpectrumBarOuterHomologyIso F q).hom _ (hφφ':=hh)
    exact quasiIso_of_comp_right _ (rationalSpectrumBarOuterSingleHomologyIso X q).hom (hφφ':=hh')
  rw [← rationalSpectrumBarOuterAugmentation_total F c]
  have htotal := totalQuasiIso_of_homologicalRows (rationalSpectrumBarOuterAugmentation F c) hrow
  have hIso := rationalSpectrumOuterSingleTotalMap_isIso X
  exact quasiIso_comp _ (rationalSpectrumOuterSingleTotalMap X) (hφ:=htotal)

end Novikov
