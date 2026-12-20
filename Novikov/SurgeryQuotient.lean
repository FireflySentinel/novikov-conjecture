module

public import Novikov.SurgeryBoundary
public import Novikov.SurgeryTopSplit
public import Novikov.SurgeryConeSplit

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def binarySecondSplitting (X Y : ChainComplex V ℤ) :
    DegreewiseSplit (binaryChainInr X Y) (binaryChainFst X Y) where
  retract _ := biprod.snd
  sectionHom _ := biprod.inl
  inclusion_retract _ := biprod.inr_snd
  section_projection _ := biprod.inl_fst
  inclusion_projection _ := biprod.inr_fst
  section_retract _ := biprod.inl_snd
  split_identity i := by
    change (biprod.snd ≫ biprod.inr + biprod.fst ≫ biprod.inl :
      (X.X i ⊞ Y.X i) ⟶ _) = 𝟙 _
    apply biprod.hom_ext <;> simp

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject (Karoubi C)]
    [HasFiniteBiproducts C] (d : AdditiveAdjoint C)

def projectiveSurgeryPairProjection (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) :
    projectiveSurgeryPairChain d X ht hb φ ⟶ chainConcentrated (X.X t) t :=
  desc _ (chainTopProjection X t hb) (Homotopy.ofEq
    ((Category.assoc _ _ _).trans (projectiveTopIsotropic d X ht hb φ)))

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem projectiveSurgeryPairProjection_inl (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ) j i hij ≫
      (projectiveSurgeryPairProjection d X ht hb φ).f i = 0 :=
  inlX_desc_f _ _ _ _ _ hij

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem projectiveSurgeryPairProjection_inr (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) (i : ℤ) :
    inrX (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ) i ≫
      (projectiveSurgeryPairProjection d X ht hb φ).f i = (chainTopProjection X t hb).f i :=
  inrX_desc_f _ _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryPairMap_projection (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) :
    projectiveSurgeryPairMap d X ht hb φ ≫ projectiveSurgeryPairProjection d X ht hb φ = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  apply ext_from_X (projectiveTopTruncationArrow d X ht hb φ) j i hij
  · change _ ≫ ((projectiveSurgeryPairMap d X ht hb φ).f i ≫
      (projectiveSurgeryPairProjection d X ht hb φ).f i) = _ ≫ (0 : _ ⟶ _)
    unfold projectiveSurgeryPairMap
    rw [chainConeMap_inl_assoc,projectiveSurgeryPairProjection_inl,comp_zero,comp_zero]
  · change _ ≫ ((projectiveSurgeryPairMap d X ht hb φ).f i ≫
      (projectiveSurgeryPairProjection d X ht hb φ).f i) = _ ≫ (0 : _ ⟶ _)
    unfold projectiveSurgeryPairMap
    rw [chainConeMap_inr_assoc,projectiveSurgeryPairProjection_inr,comp_zero]
    exact congrArg (fun m => HomologicalComplex.Hom.f m i) (chainTruncation_topProjection_zero X t hb)

set_option backward.isDefEq.respectTransparency false in
def projectiveSurgeryPairSplitting (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) :
    DegreewiseSplit (projectiveSurgeryPairMap d X ht hb φ) (projectiveSurgeryPairProjection d X ht hb φ) where
  retract := projectiveSurgeryGradedRetract d X ht hb φ
  sectionHom i := chainTopGradedSection X t i ≫ inrX (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ) i
  inclusion_retract := projectiveSurgeryPairMap_retract d X ht hb φ
  section_projection i := by
    rw [Category.assoc,projectiveSurgeryPairProjection_inr]
    exact chainTopGradedSection_projection X t i hb
  inclusion_projection i := congrArg (fun m => HomologicalComplex.Hom.f m i)
    (projectiveSurgeryPairMap_projection d X ht hb φ)
  section_retract i := by
    rw [Category.assoc, projectiveSurgeryGradedRetract_inr,← Category.assoc,
      chainTopGradedSection_truncation,zero_comp]
  split_identity i := by
    let j := i-1
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    let a := projectiveTopTruncationArrow d X ht hb φ
    let b := projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ
    apply ext_from_X b j i hij
    · rw [comp_add,projectiveSurgeryGradedRetract_inl_assoc,projectiveSurgeryPairProjection_inl_assoc,zero_comp,add_zero]
      unfold projectiveSurgeryPairMap
      rw [chainConeMap_inl,HomologicalComplex.id_f,Category.id_comp]
      exact (Category.comp_id _).symm
    · rw [comp_add,projectiveSurgeryGradedRetract_inr_assoc,projectiveSurgeryPairProjection_inr_assoc]
      unfold projectiveSurgeryPairMap
      rw [chainConeMap_inr]
      change complexTruncationProjection X t i ≫ complexTruncationComponent X t i ≫ inrX b i +
        (chainTopProjection X t hb).f i ≫ chainTopGradedSection X t i ≫ inrX b i = inrX b i ≫ 𝟙 _
      rw [← Category.assoc (complexTruncationProjection X t i),← Category.assoc ((chainTopProjection X t hb).f i),
        ← add_comp,chainTopGradedSection_split_identity X t i hb,Category.id_comp]
      exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryBoundary_quotient (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0) :
    projectiveSurgeryBoundaryMap d X ht hb p ≫ projectiveSurgeryPairProjection d X ht hb (p.chainMap d) =
      binaryChainFst X _ ≫ chainTopProjection X t hb := by
  unfold projectiveSurgeryBoundaryMap binaryChainDesc
  rw [add_comp,Category.assoc,Category.assoc,projectiveSurgeryPairMap_projection,comp_zero,add_zero]
  congr 1
  apply HomologicalComplex.Hom.ext
  funext i
  exact projectiveSurgeryPairProjection_inr d X ht hb (p.chainMap d) i

def projectiveSurgeryBoundaryCofiberProjection (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0) :
    HomologicalComplex.homotopyCofiber (projectiveSurgeryBoundaryMap d X ht hb p) ⟶
      HomologicalComplex.homotopyCofiber (chainTopProjection X t hb) :=
  chainConeMap (binaryChainFst X _) (projectiveSurgeryPairProjection d X ht hb (p.chainMap d))
    (projectiveSurgeryBoundary_quotient d X ht hb p)

set_option backward.isDefEq.respectTransparency false in
def projectiveSurgeryBoundaryCofiberProjectionEquiv (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0) :
    HomotopyEquiv (HomologicalComplex.homotopyCofiber (projectiveSurgeryBoundaryMap d X ht hb p))
      (HomologicalComplex.homotopyCofiber (chainTopProjection X t hb)) := by
  let Y := projectiveSurgeryChain d X ht hb (p.chainMap d)
  let f := projectiveSurgeryBoundaryMap d X ht hb p
  let j := projectiveSurgeryPairMap d X ht hb (p.chainMap d)
  have h₁ : 𝟙 Y ≫ j = binaryChainInr X Y ≫ f := by
    rw [Category.id_comp]
    exact (binaryChainInr_desc _ _).symm
  have hs := coneDegreewiseSplit (binarySecondSplitting X Y) (projectiveSurgeryPairSplitting d X ht hb (p.chainMap d))
    h₁ (projectiveSurgeryBoundary_quotient d X ht hb p)
  have hc := (chainCone_contractible_iff (𝟙 Y)).mpr ⟨HomotopyEquiv.refl Y,rfl⟩
  exact hs.projectionHomotopyEquiv (Classical.choice hc)

theorem projectiveSurgeryBoundaryCofiberProjectionEquiv_hom (X : ProjectiveChain (C := C)) {t : ℤ}
    (ht : 0 < t) (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0) :
    (projectiveSurgeryBoundaryCofiberProjectionEquiv d X ht hb p).hom =
      projectiveSurgeryBoundaryCofiberProjection d X ht hb p := rfl

end AdditiveAdjoint

end Novikov
