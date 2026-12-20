module

public import Novikov.LFormationBalancedClutch
public import Novikov.FormationNullPairRegular

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation BottIndex

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R]
    [StarModule ℝ R]

local notation "adjR" => ringAdjoint R
local notation "Hyp" => formationHyperbolicObject adjR
local notation "Dual" => projectiveDualObj adjR

theorem balancedFormationClutch_row_eq {P : Karoubi (RingFree R)}
    (a b : SplitFormation adjR P (Dual P)) (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (h : a.projection=b.projection) :
    balancedFormationClutch a H=balancedFormationClutch b H := by
  apply formationHyperbolicClutch_row
  rw [unitaryIso_row,unitaryIso_row,h]

omit [NormedAlgebra ℝ R] [ContinuousStar R] [StarModule ℝ R] in
theorem hyperbolicBasisIso_refl_inv (P : Karoubi (RingFree R)) :
    (hyperbolicBasisIso (d:=adjR) (Iso.refl P)).inv=𝟙 _ := by
  change biprod.map (projectiveAdjoint adjR (𝟙 P)) (𝟙 P)=𝟙 _
  rw [projectiveAdjoint_id]
  apply biprod.hom_ext
  · rw [biprod.map_fst,Category.comp_id,Category.id_comp]
  · rw [biprod.map_snd,Category.comp_id,Category.id_comp]

omit [NormedAlgebra ℝ R] [ContinuousStar R] [StarModule ℝ R] in
theorem changeTarget_projection {P Q Q' : Karoubi (RingFree R)}
    (a : SplitFormation adjR P Q) (v : Q≅Q') :
    (a.changeBasis (Iso.refl P) v).projection=a.projection≫v.hom := by
  rw [show (a.changeBasis (Iso.refl P) v).projection=
    (hyperbolicBasisIso (d:=adjR) (Iso.refl P)).inv≫a.projection≫v.hom from basis_projection a (Iso.refl P) v,
    hyperbolicBasisIso_refl_inv,Category.id_comp]

omit [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R] [StarModule ℝ R] in
theorem clutchBiprodMap_comp {P Q T P' Q' T' : Karoubi (RingFree R)}
    (a : P⟶Q) (b : P'⟶Q') (f : Q⟶T) (g : Q'⟶T') :
    biprod.map a b≫biprod.map f g=biprod.map (a≫f) (b≫g) := by
  apply biprod.hom_ext
  · simp only [Category.assoc,biprod.map_fst,biprod.map_fst_assoc]
  · simp only [Category.assoc,biprod.map_snd,biprod.map_snd_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem exists_balancedFormationClutch_regular_of_zero {P : Karoubi (RingFree R)}
    (a : SplitFormation adjR P (Dual P)) (H : ProjectiveHomUniqueHalf (C:=RingFree R)) (ha : a.lClass=0) :
    ∃ (T : Karoubi (RingFree R)) (b : SplitFormation adjR T (Dual T)) (r : Dual T⟶T),
      b.differential≫r≫b.differential=b.differential ∧
      balancedFormationClutch b H=balancedFormationClutch a H := by
  obtain ⟨p,u,v,hJ,r,hr⟩ := exists_formationNullPairRegular adjR a H ha
  let P' := p.boundaryChain.X 1
  let Q' := p.boundaryChain.X 0
  let E := Dual (p.chain.X 1)⊞p.chain.X 2
  let F := Dual (p.chain.X 2)⊞p.chain.X 1
  let a₀ := a.changeBasis u v
  let w := formationAdjointIso adjR u.symm
  let t : Dual P'≅Q' := w.symm≪≫v
  let z := formationPairZeroIso adjR p
  let a₁ := a₀.changeBasis (Iso.refl P') t.symm
  have h₁ : balancedFormationClutch a₁ H=balancedFormationClutch a H := by
    have he : a₁.projection=(a.changeBasis u (v≪≫t.symm)).projection := by
      rw [show a₁.projection=a₀.projection≫t.inv from changeTarget_projection a₀ t.symm]
      change ((a.changeBasis u v).projection)≫t.inv=(a.changeBasis u (v≪≫t.symm)).projection
      rw [show (a.changeBasis u v).projection=(hyperbolicBasisIso (d:=adjR) u).inv≫a.projection≫v.hom
        from basis_projection a u v,
        show (a.changeBasis u (v≪≫t.symm)).projection=
          (hyperbolicBasisIso (d:=adjR) u).inv≫a.projection≫(v≪≫t.symm).hom
        from basis_projection a u (v≪≫t.symm)]
      simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc]
    exact (balancedFormationClutch_row_eq _ _ H he).trans (balancedFormationClutch_changeBasis a H u _)
  let s := formationPairStabilized adjR p a₀
  let k : Q'⊞F≅Dual P'⊞Dual E := biprod.mapIso t.symm z.symm
  let j : Q'⊞F≅Dual (P'⊞E) := k≪≫(formationDualBiprodIso adjR P' E).symm
  let c := s.changeBasis (Iso.refl _) k
  let s₁ := s.changeBasis (Iso.refl _) j
  have hsF : s.differential=biprod.map a₀.differential (formationPairZero adjR p).differential :=
    (SplitFormation.exists_sum_rows a₀ (formationPairZero adjR p)).choose_spec.1
  have hsB : s.pairing=(formationDualBiprodIso adjR P' E).hom≫biprod.map a₀.pairing (formationPairZero adjR p).pairing :=
    (SplitFormation.exists_sum_rows a₀ (formationPairZero adjR p)).choose_spec.2.1
  have hcF : c.differential=biprod.map a₁.differential (zeroBalanced adjR E).differential := by
    change 𝟙 (P'⊞E)≫s.differential≫biprod.map t.inv z.inv=
      biprod.map (𝟙 P'≫a₀.differential≫t.inv) (zeroBalanced adjR E).differential
    rw [Category.id_comp,Category.id_comp,hsF,clutchBiprodMap_comp,formationPairZero_f,zero_comp,SplitFormation.zeroBalanced_differential]
  have hcB : c.pairing=(formationDualBiprodIso adjR P' E).hom≫biprod.map a₁.pairing (zeroBalanced adjR E).pairing := by
    change projectiveAdjoint adjR (𝟙 (P'⊞E))≫s.pairing≫biprod.map t.inv z.inv=
      (formationDualBiprodIso adjR P' E).hom≫biprod.map
        (projectiveAdjoint adjR (𝟙 P')≫a₀.pairing≫t.inv) (zeroBalanced adjR E).pairing
    rw [projectiveAdjoint_id,projectiveAdjoint_id,Category.id_comp,Category.id_comp,hsB,
      Category.assoc,clutchBiprodMap_comp,formationPairZero_b,z.hom_inv_id,SplitFormation.zeroBalanced_pairing]
  have hs₁ : balancedFormationClutch s₁ H=balancedFormationClutch a H := by
    have he : s₁.projection=(c.changeBasis (Iso.refl _) (formationDualBiprodIso adjR P' E).symm).projection := by
      rw [show s₁.projection=s.projection≫j.hom from changeTarget_projection s j,
        changeTarget_projection,show c.projection=s.projection≫k.hom from changeTarget_projection s k]
      change s.projection≫k.hom≫(formationDualBiprodIso adjR P' E).inv=
        (s.projection≫k.hom)≫(formationDualBiprodIso adjR P' E).inv
      rw [Category.assoc]
    rw [balancedFormationClutch_row_eq _ _ H he,balancedFormationClutch_sum_of_rows a₁ (zeroBalanced adjR E) c hcF hcB H,
      balancedFormationClutch_zeroBalanced,add_zero,h₁]
  let C := formationPairLowerShear adjR p
  let U := formationLowerIso adjR C
  let hc := formationPairLowerShear_skew adjR p hJ
  let hU := formationLowerIso_isometry adjR C hc
  let b₀ := formationPairSheared adjR p a₀ hJ
  let b := b₀.changeBasis (Iso.refl _) j
  refine ⟨P'⊞E,b,j.inv≫r,?_,?_⟩
  · change (𝟙 _≫b₀.differential≫j.hom)≫(j.inv≫r)≫(𝟙 _≫b₀.differential≫j.hom)=
      𝟙 _≫b₀.differential≫j.hom
    simp only [Category.assoc,Category.id_comp,Iso.hom_inv_id_assoc]
    have h : b₀.differential≫r≫b₀.differential=b₀.differential := hr
    simpa only [Category.assoc] using congrArg (fun f => f≫j.hom) h
  · have he : b.projection=(s₁.changeAmbient U hU).projection := by
      rw [show b.projection=b₀.projection≫j.hom from changeTarget_projection b₀ j]
      change (s.changeAmbient U hU).projection≫j.hom=(s₁.changeAmbient U hU).projection
      rw [changeAmbient_projection s U hU,changeAmbient_projection s₁ U hU,
        show s₁.projection=s.projection≫j.hom from changeTarget_projection s j,Category.assoc]
    rw [balancedFormationClutch_row_eq _ _ H he,balancedFormationClutch_lower s₁ H C hc,hs₁]

end Novikov
