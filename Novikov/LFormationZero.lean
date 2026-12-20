module

public import Novikov.LFormationSum
public import Novikov.LOneGeometric

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex
open scoped ZeroObject

namespace Novikov.AdditiveAdjoint.SplitFormation

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (P : Karoubi C)

theorem identity_projection :
    formationProjection d (𝟙 P) (0 : projectiveDualObj d P ⟶ P)=biprod.snd := by
  apply biprod.hom_ext' <;> simp [formationProjection]

theorem identity_inclusion :
    formationInclusion d (𝟙 P) (0 : projectiveDualObj d P ⟶ P)=biprod.inl := by
  apply biprod.hom_ext
  · simp [formationInclusion,projectiveAdjoint_id]
  · rw [formationInclusion,biprod.lift_snd,biprod.inl_snd]
    exact pairingTranspose_zero d P P

def identity : SplitFormation d P P where
  differential := 𝟙 P
  pairing := 0
  sectionHom := biprod.inr
  retract := biprod.fst
  section_projection := by rw [identity_projection,biprod.inr_snd]
  inclusion_retract := by rw [identity_inclusion,biprod.inl_fst]
  inclusion_projection := by rw [identity_inclusion,identity_projection,biprod.inl_snd]
  split_identity := by rw [identity_inclusion,identity_projection,add_comm,biprod.total]

def identity_contraction : Homotopy (𝟙 (identity d P).complex.chain) 0 := by
  let X := formationChain (𝟙 P)
  change Homotopy (𝟙 X) 0
  have hz : IsZero (X.X 2) := formationChain_isZero _ (by decide) (by decide)
  exact threeTermChainContraction X (fun _ h₀ h₁ _=>formationChain_isZero _ h₀ h₁)
    (𝟙 P) 0 (by
      change 𝟙 P≫(formationChain (𝟙 P)).d 1 0=𝟙 P
      rw [formationChain_d]
      exact Category.id_comp _)
    (hz.eq_of_src _ _)
    (by 
      rw [zero_comp,add_zero]
      change (formationChain (𝟙 P)).d 1 0≫𝟙 P=𝟙 P
      rw [formationChain_d]
      exact Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
theorem identity_class : (identity d P).lClass=0 := by
  let p := (identity d P).strictComplex
  let q := StrictOddComplex.zero d
  have hI : 𝟙 q.complex.chain=0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (StrictOddComplex.zero_chain_isZero d i).eq_of_src _ _
  let e : HomotopyEquiv p.complex.chain q.complex.chain :=
    ⟨0,0,by rw [zero_comp]; exact (identity_contraction d P).symm,
      Homotopy.ofEq (by rw [zero_comp,hI])⟩
  have h : p.complex.equivalent d q.complex := by
    refine ⟨e,?_⟩
    have hS : pushSymmetricStructure d e.hom p.complex.structureData=q.complex.structureData := by
      apply symmetricStructure_eq_of_components
      · funext t
        exact (projectiveDualObj_isZero d (StrictOddComplex.zero_chain_isZero d t.val.1)).eq_of_src _ _
      · intro s
        funext t
        exact (projectiveDualObj_isZero d (StrictOddComplex.zero_chain_isZero d t.val.1)).eq_of_src _ _
    rw [hS]
    exact structureHomotopic_refl d _
  obtain ⟨N,hN⟩ := StrictOddComplex.geometricallyZero_zero d
  change symmetricLClass d p.complex=0
  rw [symmetricLClass_equivalent d _ _ h]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (.boundary q.complex ⟨N,hN⟩))

end Novikov.AdditiveAdjoint.SplitFormation
