module

public import Novikov.SingularMayerVietoris
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {X : TopCat.{u}}

def pairInsideFst (A B : Set X) : pairInsideChainComplex A B ⟶ insideChainComplex A :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.fst ℚ (insideChainDegree A n) (insideChainDegree B n))) (by
    intro n
    rw [pairInsideChainComplex_d,insideChainComplex_d]
    rfl)

def pairInsideSnd (A B : Set X) : pairInsideChainComplex A B ⟶ insideChainComplex B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.snd ℚ (insideChainDegree A n) (insideChainDegree B n))) (by
    intro n
    rw [pairInsideChainComplex_d,insideChainComplex_d]
    rfl)

def pairInsideInl (A B : Set X) : insideChainComplex A ⟶ pairInsideChainComplex A B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.inl ℚ (insideChainDegree A n) (insideChainDegree B n))) (by
    intro n
    rw [pairInsideChainComplex_d,insideChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Prod.ext
    · rfl
    · exact map_zero (insideChainBoundary B n))

def pairInsideInr (A B : Set X) : insideChainComplex B ⟶ pairInsideChainComplex A B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.inr ℚ (insideChainDegree A n) (insideChainDegree B n))) (by
    intro n
    rw [pairInsideChainComplex_d,insideChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Prod.ext
    · exact map_zero (insideChainBoundary A n)
    · rfl)

lemma pairInsideInl_fst (A B : Set X) : pairInsideInl A B ≫ pairInsideFst A B = 𝟙 _ := by
  ext n : 1
  rfl

lemma pairInsideInl_snd (A B : Set X) : pairInsideInl A B ≫ pairInsideSnd A B = 0 := by
  ext n : 1
  rfl

lemma pairInsideInr_fst (A B : Set X) : pairInsideInr A B ≫ pairInsideFst A B = 0 := by
  ext n : 1
  rfl

lemma pairInsideInr_snd (A B : Set X) : pairInsideInr A B ≫ pairInsideSnd A B = 𝟙 _ := by
  ext n : 1
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma pairInside_total (A B : Set X) : pairInsideFst A B ≫ pairInsideInl A B + pairInsideSnd A B ≫ pairInsideInr A B = 𝟙 _ := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change insideChainDegree A n × insideChainDegree B n at c
  change (c.1,0)+(0,c.2) = c
  exact Prod.ext (add_zero _) (zero_add _)

def pairInsideBiprodIso (A B : Set X) : pairInsideChainComplex A B ≅ insideChainComplex A ⊞ insideChainComplex B where
  hom := biprod.lift (pairInsideFst A B) (pairInsideSnd A B)
  inv := biprod.desc (pairInsideInl A B) (pairInsideInr A B)
  hom_inv_id := by
    rw [biprod.lift_desc,pairInside_total]
  inv_hom_id := by
    apply biprod.hom_ext
    · simp only [Category.assoc,biprod.lift_fst,Category.id_comp]
      apply biprod.hom_ext' <;> simp [pairInsideInl_fst,pairInsideInr_fst]
    · simp only [Category.assoc,biprod.lift_snd,Category.id_comp]
      apply biprod.hom_ext' <;> simp [pairInsideInl_snd,pairInsideInr_snd]

def pairInsideHomologyIso (A B : Set X) (n : ℕ) :
    (pairInsideChainComplex A B).homology n ≅ (insideChainComplex A).homology n ⊞ (insideChainComplex B).homology n where
  hom := biprod.lift (HomologicalComplex.homologyMap (pairInsideFst A B) n) (HomologicalComplex.homologyMap (pairInsideSnd A B) n)
  inv := biprod.desc (HomologicalComplex.homologyMap (pairInsideInl A B) n) (HomologicalComplex.homologyMap (pairInsideInr A B) n)
  hom_inv_id := by
    rw [biprod.lift_desc,←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,
      ←HomologicalComplex.homologyMap_add,pairInside_total,HomologicalComplex.homologyMap_id]
  inv_hom_id := by
    apply biprod.hom_ext
    · simp only [Category.assoc,biprod.lift_fst,Category.id_comp]
      apply biprod.hom_ext' <;> simp [←HomologicalComplex.homologyMap_comp,pairInsideInl_fst,pairInsideInr_fst]
    · simp only [Category.assoc,biprod.lift_snd,Category.id_comp]
      apply biprod.hom_ext' <;> simp [←HomologicalComplex.homologyMap_comp,pairInsideInl_snd,pairInsideInr_snd]

def mayerVietorisConnectingSmall (A B : Set X) (n : ℕ) :
    (smallSingularComplex (twoOpenCover A B)).homology (n+1) ⟶ (insideChainComplex (A∩B)).homology n :=
  (mayerVietorisShortExact A B).δ (n+1) n (by simp)

theorem mayerVietorisExactInsideInter (A B : Set X) (n : ℕ) :
    (ShortComplex.mk (mayerVietorisConnectingSmall A B n) (homologyMap (insideInterChainMap A B) n)
      ((mayerVietorisShortExact A B).δ_comp (n+1) n (by simp))).Exact :=
  (mayerVietorisShortExact A B).homology_exact₁ (n+1) n (by simp)

theorem mayerVietorisExactInsidePair (A B : Set X) (n : ℕ) :
    (ShortComplex.mk (homologyMap (insideInterChainMap A B) n) (homologyMap (insideUnionChainMap A B) n)
      (by rw [←HomologicalComplex.homologyMap_comp,insideInterUnion_zero,HomologicalComplex.homologyMap_zero])).Exact :=
  (mayerVietorisShortExact A B).homology_exact₂ n

theorem mayerVietorisExactInsideUnion (A B : Set X) (n : ℕ) :
    (ShortComplex.mk (homologyMap (insideUnionChainMap A B) (n+1)) (mayerVietorisConnectingSmall A B n)
      ((mayerVietorisShortExact A B).comp_δ (n+1) n (by simp))).Exact :=
  (mayerVietorisShortExact A B).homology_exact₃ (n+1) n (by simp)

def mayerVietorisCoverHomologyIso (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcov : A∪B = Set.univ) (n : ℕ) :
    (smallSingularComplex (twoOpenCover A B)).homology n ≅ rationalHomology X n := by
  have : QuasiIso (smallSingularInclusion (twoOpenCover A B)) := mayerVietorisSmallComparison A B hA hB hcov
  exact asIso (homologyMap (smallSingularInclusion (twoOpenCover A B)) n) ≪≫
    (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapIso (simpChainFreeComplexIso (TopCat.toSSet.obj X)).symm

def mayerVietorisSubspaceHomologyIso (A : Set X) (n : ℕ) :
    (insideChainComplex A).homology n ≅ rationalHomology (TopCat.of A) n :=
  (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapIso
    ((simpChainFreeComplexIso (TopCat.toSSet.obj (TopCat.of A))) ≪≫ singularSubspaceInsideIso A).symm

def mayerVietorisSumHomologyIso (A B : Set X) (n : ℕ) :
    (pairInsideChainComplex A B).homology n ≅ rationalHomology (TopCat.of A) n ⊞ rationalHomology (TopCat.of B) n :=
  pairInsideHomologyIso A B n ≪≫ biprod.mapIso (mayerVietorisSubspaceHomologyIso A n) (mayerVietorisSubspaceHomologyIso B n)

def mayerVietorisConnecting (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcov : A∪B = Set.univ) (n : ℕ) :
    rationalHomology X (n+1) ⟶ rationalHomology (TopCat.of (A ∩ B : Set X)) n :=
  (mayerVietorisCoverHomologyIso A B hA hB hcov (n+1)).inv ≫ mayerVietorisConnectingSmall A B n ≫
    (mayerVietorisSubspaceHomologyIso (A∩B) n).hom

def mayerVietorisFirst (A B : Set X) (n : ℕ) : rationalHomology (TopCat.of (A∩B : Set X)) n ⟶
    rationalHomology (TopCat.of A) n ⊞ rationalHomology (TopCat.of B) n :=
  (mayerVietorisSubspaceHomologyIso (A∩B) n).inv ≫ homologyMap (insideInterChainMap A B) n ≫
    (mayerVietorisSumHomologyIso A B n).hom

def mayerVietorisSecond (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcov : A∪B = Set.univ) (n : ℕ) :
    rationalHomology (TopCat.of A) n ⊞ rationalHomology (TopCat.of B) n ⟶ rationalHomology X n :=
  (mayerVietorisSumHomologyIso A B n).inv ≫ homologyMap (insideUnionChainMap A B) n ≫
    (mayerVietorisCoverHomologyIso A B hA hB hcov n).hom

theorem mayerVietorisHomologyExactFirst (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcov : A∪B = Set.univ) (n : ℕ) :
    (ShortComplex.mk (mayerVietorisConnecting A B hA hB hcov n) (mayerVietorisFirst A B n)
      (by simp only [mayerVietorisConnecting,mayerVietorisFirst,Category.assoc,Iso.hom_inv_id_assoc];
          rw [←Category.assoc (mayerVietorisConnectingSmall A B n),show mayerVietorisConnectingSmall A B n ≫ homologyMap (insideInterChainMap A B) n = 0 from (mayerVietorisShortExact A B).δ_comp (n+1) n (by simp)]; simp)).Exact := by
  apply ShortComplex.exact_of_iso _ (mayerVietorisExactInsideInter A B n)
  exact ShortComplex.isoMk (mayerVietorisCoverHomologyIso A B hA hB hcov (n+1))
    (mayerVietorisSubspaceHomologyIso (A∩B) n) (mayerVietorisSumHomologyIso A B n)
    (by simp [mayerVietorisConnecting]) (by simp [mayerVietorisFirst])

theorem mayerVietorisHomologyExactSecond (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcov : A∪B = Set.univ) (n : ℕ) :
    (ShortComplex.mk (mayerVietorisFirst A B n) (mayerVietorisSecond A B hA hB hcov n)
      (by simp only [mayerVietorisFirst,mayerVietorisSecond,Category.assoc,Iso.hom_inv_id_assoc];
          rw [←Category.assoc (homologyMap (insideInterChainMap A B) n),←HomologicalComplex.homologyMap_comp,insideInterUnion_zero,HomologicalComplex.homologyMap_zero]; simp)).Exact := by
  apply ShortComplex.exact_of_iso _ (mayerVietorisExactInsidePair A B n)
  exact ShortComplex.isoMk (mayerVietorisSubspaceHomologyIso (A∩B) n) (mayerVietorisSumHomologyIso A B n)
    (mayerVietorisCoverHomologyIso A B hA hB hcov n) (by simp [mayerVietorisFirst]) (by simp [mayerVietorisSecond])

theorem mayerVietorisHomologyExactThird (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcov : A∪B = Set.univ) (n : ℕ) :
    (ShortComplex.mk (mayerVietorisSecond A B hA hB hcov (n+1)) (mayerVietorisConnecting A B hA hB hcov n)
      (by simp only [mayerVietorisSecond,mayerVietorisConnecting,Category.assoc,Iso.hom_inv_id_assoc];
          rw [←Category.assoc (homologyMap (insideUnionChainMap A B) (n+1)),show homologyMap (insideUnionChainMap A B) (n+1) ≫ mayerVietorisConnectingSmall A B n = 0 from (mayerVietorisShortExact A B).comp_δ (n+1) n (by simp)]; simp)).Exact := by
  apply ShortComplex.exact_of_iso _ (mayerVietorisExactInsideUnion A B n)
  exact ShortComplex.isoMk (mayerVietorisSumHomologyIso A B (n+1)) (mayerVietorisCoverHomologyIso A B hA hB hcov (n+1))
    (mayerVietorisSubspaceHomologyIso (A∩B) n) (by simp [mayerVietorisSecond]) (by simp [mayerVietorisConnecting])

theorem mayerVietorisSecond_zero_epi (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcov : A∪B = Set.univ) :
    Epi (mayerVietorisSecond A B hA hB hcov 0) := by
  have h := mayerVietorisShortExact A B
  have := h.mono_f
  have := h.epi_g
  have : Epi ((insideUnionChainMap A B).f 0) := (h.map (eval (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) 0)).epi_g
  have : Epi (HomologicalComplex.homologyMap (insideUnionChainMap A B) 0) :=
    epi_homologyMap_of_epi_of_not_rel _ 0 (by intro j; simp)
  unfold mayerVietorisSecond
  infer_instance

lemma mayerVietorisConnecting_first_zero (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcov : A∪B = Set.univ) (n : ℕ) :
    mayerVietorisConnecting A B hA hB hcov n ≫ mayerVietorisFirst A B n = 0 := by
  simp only [mayerVietorisConnecting,mayerVietorisFirst,Category.assoc,Iso.hom_inv_id_assoc]
  rw [←Category.assoc (mayerVietorisConnectingSmall A B n),show mayerVietorisConnectingSmall A B n ≫ homologyMap (insideInterChainMap A B) n = 0 from (mayerVietorisShortExact A B).δ_comp (n+1) n (by simp)]
  simp

lemma mayerVietorisFirst_second_zero (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcov : A∪B = Set.univ) (n : ℕ) :
    mayerVietorisFirst A B n ≫ mayerVietorisSecond A B hA hB hcov n = 0 := by
  simp only [mayerVietorisFirst,mayerVietorisSecond,Category.assoc,Iso.hom_inv_id_assoc]
  rw [←Category.assoc (homologyMap (insideInterChainMap A B) n),←HomologicalComplex.homologyMap_comp,insideInterUnion_zero,HomologicalComplex.homologyMap_zero]
  simp

end Novikov
