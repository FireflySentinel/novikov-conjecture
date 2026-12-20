module

public import Novikov.LFormationComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
theorem formationPairing_shear_boundary {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (c : projectiveDualObj d P ⟶ P) (hc : pairingTranspose d c = -c) :
    let X := formationChain f
    let A := sparsePairing d X (n := 2) (a := 1) (b := 1) rfl (-c)
    ∀ t : GradingIndex 1, pairingBoundary d X 2 A ⟨t.val,by have _h := t.property; omega⟩ =
      formationPairing d f (b+c≫f) t - formationPairing d f b t := by
  dsimp only
  intro t
  obtain ⟨⟨i,j⟩,hij⟩ := t
  change i+j=1 at hij
  let X := formationChain f
  let A := sparsePairing d X (n := 2) (a := 1) (b := 1) rfl (-c)
  by_cases hi : i=1
  · subst i
    have hj : j=0 := by omega
    subst j
    let c' : projectiveDualObj d (X.X 1) ⟶ X.X 1 := -c
    have h₁ : A ⟨(2,0),rfl⟩=0 := sparsePairing_off d (X := X) (n := 2) (a := 1) (b := 1)
      rfl c' ⟨(2,0),rfl⟩ (by decide)
    have h₂ : A ⟨(1,1),rfl⟩=c' := sparsePairing_entry d X (n := 2) (a := 1) (b := 1) rfl c'
    have h : pairingBoundary d X 2 A ⟨(1,0),rfl⟩=orientationSign 1 • (c'≫X.d 1 0) := by
      change projectiveAdjoint d (X.d 2 1)≫A ⟨(2,0),rfl⟩ +
        orientationSign 1 • (A ⟨(1,1),rfl⟩≫X.d 1 0) = _
      rw [h₁,h₂,comp_zero,zero_add]
    change pairingBoundary d X 2 A ⟨(1,0),rfl⟩ =
      formationPairing d f (b+c≫f) ⟨(1,0),rfl⟩ - formationPairing d f b ⟨(1,0),rfl⟩
    rw [formationPairing_one_zero,formationPairing_one_zero,h]
    change orientationSign 1 • ((-c)≫(formationChain f).d 1 0) = b+c≫f-b
    rw [formationChain_d]
    have hsign : orientationSign 1 = -1 := by norm_num [orientationSign]
    rw [hsign,neg_one_zsmul,neg_comp,neg_neg,add_sub_cancel_left]
  by_cases hi₀ : i=0
  · subst i
    have hj : j=1 := by omega
    subst j
    change projectiveAdjoint d (X.d 1 0)≫A ⟨(1,1),rfl⟩ +
      orientationSign 0 • (A ⟨(0,2),rfl⟩≫X.d 2 1) =
      formationPairing d f (b+c≫f) ⟨(0,1),rfl⟩ - formationPairing d f b ⟨(0,1),rfl⟩
    let c' : projectiveDualObj d (X.X 1) ⟶ X.X 1 := -c
    have ha : A ⟨(0,2),rfl⟩=0 := sparsePairing_off d (X := X) (n := 2) (a := 1) (b := 1)
      rfl c' ⟨(0,2),rfl⟩ (by decide)
    have hc' : A ⟨(1,1),rfl⟩=-c := sparsePairing_entry d X (n := 2) (a := 1) (b := 1) rfl c'
    rw [ha,hc',zero_comp,smul_zero,add_zero,formationPairing_zero_one,formationPairing_zero_one]
    change projectiveAdjoint d ((formationChain f).d 1 0)≫(-c) =
      pairingTranspose d (b+c≫f)-pairingTranspose d b
    rw [formationChain_d,pairingTranspose_add,pairingTranspose_comp,hc,add_sub_cancel_left]
  exact (projectiveDualObj_isZero d (formationChain_isZero f hi₀ hi)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
theorem formationPairing_shear_symm {P Q : Karoubi C} (f : P ⟶ Q)
    (c : projectiveDualObj d P ⟶ P) (hc : pairingTranspose d c = -c) :
    let X := formationChain f
    let A := sparsePairing d X (n := 2) (a := 1) (b := 1) rfl (-c)
    gradedTranspose d X 2 A = A := by
  dsimp only
  let X := formationChain f
  let A := sparsePairing d X (n := 2) (a := 1) (b := 1) rfl (-c)
  funext t
  obtain ⟨⟨i,j⟩,hij⟩ := t
  change i+j=2 at hij
  by_cases hi : i=1
  · subst i
    have hj : j=1 := by omega
    subst j
    change orientationSign (1*1) • pairingTranspose d (A ⟨(1,1),rfl⟩)=A ⟨(1,1),rfl⟩
    let c' : projectiveDualObj d (X.X 1) ⟶ X.X 1 := -c
    have hc' : A ⟨(1,1),rfl⟩=-c := sparsePairing_entry d X (n := 2) (a := 1) (b := 1) rfl c'
    rw [hc',show orientationSign (1*1) = -1 by norm_num [orientationSign],neg_one_zsmul]
    have h : pairingTranspose d (-c) = -(pairingTranspose d c) := by
      simpa only [neg_one_zsmul] using (pairingTranspose_zsmul d (-1) c)
    rw [h,hc,neg_neg]
  by_cases hi₀ : i=0
  · exact (formationChain_isZero f (i := j) (by omega) (by omega)).eq_of_tgt _ _
  exact (projectiveDualObj_isZero d (formationChain_isZero f hi₀ hi)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
theorem formation_shear_structure_homotopic {P Q : Karoubi C} (f : P ⟶ Q)
    (b : projectiveDualObj d P ⟶ Q) (c : projectiveDualObj d P ⟶ P)
    (hc : pairingTranspose d c = -c)
    (hb : formationInclusion d f b ≫ formationProjection d f b = 0)
    (hb' : formationInclusion d f (b+c≫f) ≫ formationProjection d f (b+c≫f) = 0) :
    structureHomotopic d (formationSymmetricStructure d f b hb)
      (formationSymmetricStructure d f (b+c≫f) hb') := by
  let X := formationChain f
  let A := sparsePairing d X (n := 2) (a := 1) (b := 1) rfl (-c)
  refine ⟨A,fun _ => 0,formationPairing_shear_boundary d f b c hc,?_,?_⟩
  · intro t
    have h : gradedTranspose d X 2 A t = A t := congrFun (formationPairing_shear_symm d f c hc) t
    change pairingBoundary d X 3 0 _ = 0-0-(A t-gradedTranspose d X 2 A t)
    rw [map_zero,h,sub_self]
    change (0 : projectiveDualObj d (X.X t.val.1) ⟶ X.X t.val.2) = 0-(A t-A t)
    simp only [sub_self]
  · intro s t
    change pairingBoundary d X _ 0 _ = 0 - 0 -
      (0 + orientationSign ((s+2 : ℕ) : ℤ) • gradedTranspose d X _ 0 t)
    simp only [map_zero,Pi.zero_apply,smul_zero,add_zero,sub_self]

set_option backward.isDefEq.respectTransparency false in
theorem formation_shear_class {P Q : Karoubi C} (f : P ⟶ Q)
    (b : projectiveDualObj d P ⟶ Q) (c : projectiveDualObj d P ⟶ P)
    (hc : pairingTranspose d c = -c)
    (s s' : Q ⟶ (projectiveDualObj d P ⊞ P)) (k k' : (projectiveDualObj d P ⊞ P) ⟶ projectiveDualObj d Q)
    (hs : s≫formationProjection d f b=𝟙 _) (hk : formationInclusion d f b≫k=𝟙 _)
    (hi : formationInclusion d f b≫formationProjection d f b=0)
    (hsk : formationProjection d f b≫s+k≫formationInclusion d f b=𝟙 _)
    (hs' : s'≫formationProjection d f (b+c≫f)=𝟙 _) (hk' : formationInclusion d f (b+c≫f)≫k'=𝟙 _)
    (hi' : formationInclusion d f (b+c≫f)≫formationProjection d f (b+c≫f)=0)
    (hsk' : formationProjection d f (b+c≫f)≫s'+k'≫formationInclusion d f (b+c≫f)=𝟙 _) :
    symmetricLClass d (formationPoincareComplex d f b s k hs hk hi hsk) =
      symmetricLClass d (formationPoincareComplex d f (b+c≫f) s' k' hs' hk' hi' hsk') := by
  apply symmetricLClass_equivalent
  refine ⟨HomotopyEquiv.refl (formationChain f),?_⟩
  change structureHomotopic d (pushSymmetricStructure d (𝟙 _) (formationSymmetricStructure d f b hi))
    (formationSymmetricStructure d f (b+c≫f) hi')
  have h : pushSymmetricStructure d (𝟙 (formationChain f)) (formationSymmetricStructure d f b hi) =
      formationSymmetricStructure d f b hi := by
    apply symmetricStructure_eq_of_components
    · exact pushPairing_id d _ _ _
    · intro j
      change pushPairing d (𝟙 _) _ 0=0
      exact map_zero _
  rw [h]
  exact formation_shear_structure_homotopic d f b c hc hi hi'

end Novikov.AdditiveAdjoint
