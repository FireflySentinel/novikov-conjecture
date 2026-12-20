module

public import Novikov.LFormationMorphisms

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def formationBasisComponent {P Q P' Q' : Karoubi C} (f : P ⟶ Q) (f' : P' ⟶ Q')
    (u : P≅P') (v : Q≅Q') (i : ℤ) : (formationChain f).X i ≅ (formationChain f').X i :=
  if h₀ : i=0 then eqToIso (by rw [h₀]; rfl) ≪≫ v ≪≫ eqToIso (by rw [h₀]; rfl)
  else if h₁ : i=1 then eqToIso (by rw [h₁]; rfl) ≪≫ u ≪≫ eqToIso (by rw [h₁]; rfl)
  else (formationChain_isZero f h₀ h₁).iso (formationChain_isZero f' h₀ h₁)

set_option backward.isDefEq.respectTransparency false in
theorem formationBasisComponent_zero {P Q P' Q' : Karoubi C} (f : P ⟶ Q) (f' : P' ⟶ Q')
    (u : P≅P') (v : Q≅Q') : (formationBasisComponent f f' u v 0).hom=v.hom := by
  rw [formationBasisComponent,dite_eq_left (show (0 : ℤ)=0 from rfl)]
  change 𝟙 Q≫v.hom≫𝟙 Q'=v.hom
  rw [Category.id_comp,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem formationBasisComponent_one {P Q P' Q' : Karoubi C} (f : P ⟶ Q) (f' : P' ⟶ Q')
    (u : P≅P') (v : Q≅Q') : (formationBasisComponent f f' u v 1).hom=u.hom := by
  rw [formationBasisComponent,dite_eq_right (show (1 : ℤ)≠0 by decide),dite_eq_left (show (1 : ℤ)=1 from rfl)]
  change 𝟙 P≫u.hom≫𝟙 P'=u.hom
  rw [Category.id_comp,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
def formationBasisIso {P Q P' Q' : Karoubi C} (f : P ⟶ Q) (f' : P' ⟶ Q')
    (u : P≅P') (v : Q≅Q') (h : u.hom≫f'=f≫v.hom) : formationChain f ≅ formationChain f' :=
  HomologicalComplex.Hom.isoOfComponents (formationBasisComponent f f' u v) (by
    intro i j hij
    have hij' : j+1=i := hij
    by_cases h₁ : i=1
    · subst i
      have h₀ : j=0 := by omega
      subst j
      change (formationBasisComponent f f' u v 1).hom≫(formationChain f').d 1 0 =
        (formationChain f).d 1 0≫(formationBasisComponent f f' u v 0).hom
      rw [formationBasisComponent_zero,formationBasisComponent_one,formationChain_d,formationChain_d]
      exact h
    by_cases h₀ : i=0
    · subst i
      have hj : j=(-1) := by omega
      subst j
      exact (formationChain_isZero f' (by decide) (by decide)).eq_of_tgt _ _
    exact (formationChain_isZero f h₀ h₁).eq_of_src _ _)

set_option backward.isDefEq.respectTransparency false in
theorem formationPairing_basis {P Q P' Q' : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (f' : P' ⟶ Q') (b' : projectiveDualObj d P' ⟶ Q')
    (u : P≅P') (v : Q≅Q') (h : u.hom≫f'=f≫v.hom)
    (hb : projectiveAdjoint d u.hom≫b≫v.hom=b') :
    pushPairing d (formationBasisIso f f' u v h).hom 1 (formationPairing d f b) =
      formationPairing d f' b' := by
  let A := pushPairing d (formationBasisIso f f' u v h).hom 1 (formationPairing d f b)
  let B := formationPairing d f' b'
  have hs : gradedTranspose d (formationChain f') 1 A=A := by
    unfold A
    rw [pushPairing_transpose,formationPairing_symmetric]
  have ht : gradedTranspose d (formationChain f') 1 B=B := formationPairing_symmetric d f' b'
  have h₁ : A ⟨(1,0),rfl⟩=B ⟨(1,0),rfl⟩ := by
    change projectiveAdjoint d (formationBasisComponent f f' u v 1).hom≫
      formationPairing d f b ⟨(1,0),rfl⟩≫(formationBasisComponent f f' u v 0).hom =
      formationPairing d f' b' ⟨(1,0),rfl⟩
    rw [formationBasisComponent_zero,formationBasisComponent_one,formationPairing_one_zero,formationPairing_one_zero]
    exact hb
  have h₀ : A ⟨(0,1),rfl⟩=B ⟨(0,1),rfl⟩ :=
    (strictDegreeOne_pairingTranspose_at d A hs 0 1 rfl).symm.trans
      ((congrArg (pairingTranspose d) h₁).trans (strictDegreeOne_pairingTranspose_at d B ht 0 1 rfl))
  exact twoTermPairing_ext d (fun _ => formationChain_isZero f') A B h₀ h₁

set_option backward.isDefEq.respectTransparency false in
theorem formation_basis_class {P Q P' Q' : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (f' : P' ⟶ Q') (b' : projectiveDualObj d P' ⟶ Q')
    (u : P≅P') (v : Q≅Q') (h : u.hom≫f'=f≫v.hom)
    (hb : projectiveAdjoint d u.hom≫b≫v.hom=b')
    (s : Q ⟶ (projectiveDualObj d P ⊞ P)) (k : (projectiveDualObj d P ⊞ P) ⟶ projectiveDualObj d Q)
    (hs : s≫formationProjection d f b=𝟙 _) (hk : formationInclusion d f b≫k=𝟙 _)
    (hi : formationInclusion d f b≫formationProjection d f b=0)
    (hsk : formationProjection d f b≫s+k≫formationInclusion d f b=𝟙 _)
    (s' : Q' ⟶ (projectiveDualObj d P' ⊞ P')) (k' : (projectiveDualObj d P' ⊞ P') ⟶ projectiveDualObj d Q')
    (hs' : s'≫formationProjection d f' b'=𝟙 _) (hk' : formationInclusion d f' b'≫k'=𝟙 _)
    (hi' : formationInclusion d f' b'≫formationProjection d f' b'=0)
    (hsk' : formationProjection d f' b'≫s'+k'≫formationInclusion d f' b'=𝟙 _) :
    symmetricLClass d (formationPoincareComplex d f b s k hs hk hi hsk) =
      symmetricLClass d (formationPoincareComplex d f' b' s' k' hs' hk' hi' hsk') := by
  apply symmetricLClass_equivalent
  let e := formationBasisIso f f' u v h
  refine ⟨HomotopyEquiv.ofIso e,?_⟩
  have H : pushSymmetricStructure d e.hom (formationSymmetricStructure d f b hi) =
      formationSymmetricStructure d f' b' hi' := by
    apply symmetricStructure_eq_of_components d
    · exact formationPairing_basis d f b f' b' u v h hb
    · intro j
      change pushPairing d e.hom _ 0=0
      exact map_zero _
  change structureHomotopic d (pushSymmetricStructure d e.hom (formationSymmetricStructure d f b hi))
    (formationSymmetricStructure d f' b' hi')
  rw [H]
  exact structureHomotopic_refl d _

end Novikov.AdditiveAdjoint
