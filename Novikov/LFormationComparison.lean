module

public import Novikov.SurgeryOddLower

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def formationComponentIso (X : ProjectiveChain (C := C))
    (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i)) (i : ℤ) :
    X.X i ≅ (formationChain (X.d 1 0)).X i :=
  if h₀ : i=0 then eqToIso (by rw [h₀]; rfl)
  else if h₁ : i=1 then eqToIso (by rw [h₁]; rfl)
  else (hX i h₀ h₁).iso (formationChain_isZero (X.d 1 0) h₀ h₁)

theorem formationComponentIso_zero (X : ProjectiveChain (C := C)) (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i)) :
    (formationComponentIso X hX 0).hom=𝟙 (X.X 0) := by
  rw [formationComponentIso,dite_eq_left (show (0 : ℤ)=0 from rfl)]
  rfl

theorem formationComponentIso_one (X : ProjectiveChain (C := C)) (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i)) :
    (formationComponentIso X hX 1).hom=𝟙 (X.X 1) := by
  rw [formationComponentIso,dite_eq_right (show (1 : ℤ)≠0 by decide),dite_eq_left (show (1 : ℤ)=1 from rfl)]
  rfl

set_option backward.isDefEq.respectTransparency false in
def formationChainIso (X : ProjectiveChain (C := C)) (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i)) :
    X ≅ formationChain (X.d 1 0) :=
  HomologicalComplex.Hom.isoOfComponents (formationComponentIso X hX) (by
    intro i j hij
    have h : j+1=i := hij
    by_cases h₁ : i=1
    · subst i
      have h₀ : j=0 := by omega
      subst j
      change (formationComponentIso X hX 1).hom ≫ (formationChain (X.d 1 0)).d 1 0 =
        X.d 1 0 ≫ (formationComponentIso X hX 0).hom
      rw [formationComponentIso_zero,formationComponentIso_one,formationChain_d]
      change 𝟙 _≫X.d 1 0=X.d 1 0≫𝟙 _
      rw [Category.id_comp,Category.comp_id]
    by_cases h₀ : i=0
    · subst i
      have hj : j=(-1) := by omega
      subst j
      exact (formationChain_isZero (X.d 1 0) (by decide) (by decide)).eq_of_tgt _ _
    exact (hX i h₀ h₁).eq_of_src _ _)

set_option backward.isDefEq.respectTransparency false in
theorem formationPairing_push {X : ProjectiveChain (C := C)} (p : SymmetricStructure d X 1)
    (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i))
    (hs : gradedTranspose d X 1 p.leading=p.leading) :
    pushPairing d (formationChainIso X hX).hom 1 p.leading =
      formationPairing d (X.d 1 0) ((p.chainMap d).f 0) := by
  funext q
  obtain ⟨⟨i,j⟩,hij⟩ := q
  change i+j=1 at hij
  by_cases hi : i=0
  · subst i
    have hj : j=1 := by omega
    subst j
    change projectiveAdjoint d (formationComponentIso X hX 0).hom≫p.leading ⟨(0,1),rfl⟩≫
      (formationComponentIso X hX 1).hom =
      formationPairing d (X.d 1 0) ((p.chainMap d).f 0) ⟨(0,1),rfl⟩
    rw [formationComponentIso_zero,formationComponentIso_one,formationPairing_zero_one]
    change projectiveAdjoint d (𝟙 (X.X 0))≫p.leading ⟨(0,1),rfl⟩≫𝟙 (X.X 1)=_
    rw [projectiveAdjoint_id,Category.id_comp,Category.comp_id]
    exact (strictDegreeOne_pairingTranspose_at d p.leading hs 0 1 rfl).symm
  by_cases hi₁ : i=1
  · subst i
    have hj : j=0 := by omega
    subst j
    change projectiveAdjoint d (formationComponentIso X hX 1).hom≫p.leading ⟨(1,0),rfl⟩≫
      (formationComponentIso X hX 0).hom = formationPairing d (X.d 1 0) ((p.chainMap d).f 0) ⟨(1,0),rfl⟩
    rw [formationComponentIso_zero,formationComponentIso_one,formationPairing_one_zero]
    change projectiveAdjoint d (𝟙 (X.X 1))≫p.leading ⟨(1,0),rfl⟩≫𝟙 (X.X 0)=_
    rw [projectiveAdjoint_id,Category.id_comp,Category.comp_id]
    rfl
  have h := projectiveDualObj_isZero d (formationChain_isZero (X.d 1 0) hi hi₁)
  exact h.eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
theorem degreeOnePoincare_equivalent_formation (p : SymmetricPoincareComplex d 1)
    (hX : ∀ i, i≠0 → i≠1 → IsZero (p.chain.X i))
    (hs : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading)
    (hz : ∀ s, p.structureData.higher s=0) :
    let P := p.chain.X 1
    let Q := p.chain.X 0
    let f := p.chain.d 1 0
    let b := (p.structureData.chainMap d).f 0
    let I := formationInclusion d f b
    let F := formationProjection d f b
    ∃ (s : Q ⟶ (projectiveDualObj d P ⊞ P))
      (k : (projectiveDualObj d P ⊞ P) ⟶ projectiveDualObj d Q)
      (hs' : s≫F=𝟙 _) (hk : I≫k=𝟙 _) (hi : I≫F=0) (hsk : F≫s+k≫I=𝟙 _),
      p.equivalent d (formationPoincareComplex d f b s k hs' hk hi hsk) := by
  dsimp only
  obtain ⟨s,k,hs',hk,hi,hsk⟩ := degreeOnePoincare_splitFormation d p hX hs
  refine ⟨s,k,hs',hk,hi,hsk,?_⟩
  let e := formationChainIso p.chain hX
  let q := formationPoincareComplex d (p.chain.d 1 0) ((p.structureData.chainMap d).f 0) s k hs' hk hi hsk
  refine ⟨HomotopyEquiv.ofIso e,?_⟩
  have h : pushSymmetricStructure d e.hom p.structureData = q.structureData := by
    apply symmetricStructure_eq_of_components
    · exact formationPairing_push d p.structureData hX hs
    · intro i
      change pushPairing d e.hom _ (p.structureData.higher i)=0
      rw [hz,map_zero]
  change structureHomotopic d (pushSymmetricStructure d e.hom p.structureData) q.structureData
  rw [h]
  exact structureHomotopic_refl d _

end Novikov.AdditiveAdjoint
