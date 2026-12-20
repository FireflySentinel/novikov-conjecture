module

public import Novikov.LFormationPerturbation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Filter
open scoped Classical Matrix Matrix.Norms.Operator Topology

namespace Novikov.AdditiveAdjoint.SplitFormation

open Banach ProjectiveLFunctor

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] [StarRing R] [ContinuousStar R]
  {P Q : Karoubi (RingFree R)} {Z : Type*} {l : Filter Z}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

local notation "d" => ringAdjoint R

omit [NormedAlgebra ℂ R] [CompleteSpace R] [ContinuousStar R] in
theorem section_retract_zero (x : SplitFormation d P Q) : x.sectionHom≫x.retract=0 := by
  have h := congrArg (fun t => x.sectionHom≫t≫x.retract) x.split_identity
  simp only [comp_add,add_comp,Category.assoc,Category.id_comp] at h
  rw [← Category.assoc x.sectionHom,x.section_projection,Category.id_comp,
    x.inclusion_retract,Category.comp_id] at h
  exact add_left_cancel (show x.sectionHom≫x.retract+x.sectionHom≫x.retract = x.sectionHom≫x.retract+0 by
    rwa [add_zero])

set_option backward.isDefEq.respectTransparency false in
theorem eventually_class_eq_of_row (y : Z → SplitFormation d P Q) (x : SplitFormation d P Q)
    (H : ProjectiveHomUniqueHalf (C := RingFree R))
    (hf : MatrixHomTendsto (fun z => (y z).differential) l x.differential)
    (hb : MatrixHomTendsto (fun z => (y z).pairing) l x.pairing) :
    ∀ᶠ z in l, (y z).lClass=x.lClass := by
  have hF := MatrixHomTendsto_formationProjection hf hb
  have hI := MatrixHomTendsto_formationInclusion hf hb
  have hS₀ : MatrixHomTendsto (fun z => x.sectionHom≫(y z).projection) l (𝟙 Q) := by
    have h := MatrixHomTendsto_comp (MatrixHomTendsto_const x.sectionHom) hF
    rw [x.section_projection] at h
    exact h
  have hK₀ : MatrixHomTendsto (fun z => (y z).inclusion≫x.retract) l (𝟙 (projectiveDualObj d Q)) := by
    have h := MatrixHomTendsto_comp hI (MatrixHomTendsto_const x.retract)
    rw [x.inclusion_retract] at h
    exact h
  have hS : MatrixHomTendsto (fun z => x.perturbationSection (y z)) l x.sectionHom := by
    have h := MatrixHomTendsto_comp (MatrixHomTendsto_inverse hS₀) (MatrixHomTendsto_const x.sectionHom)
    rw [Category.id_comp] at h
    exact h
  have hK : MatrixHomTendsto (fun z => x.perturbationRawRetract (y z)) l x.retract := by
    have h := MatrixHomTendsto_comp (MatrixHomTendsto_const x.retract) (MatrixHomTendsto_inverse hK₀)
    rw [Category.comp_id] at h
    exact h
  have hK' : MatrixHomTendsto (fun z => x.perturbationRetract (y z)) l x.retract := by
    have h := MatrixHomTendsto_comp (MatrixHomTendsto_sub (MatrixHomTendsto_const (𝟙 (formationHyperbolicObject d P)))
      (MatrixHomTendsto_comp hF hS)) hK
    have h' : (𝟙 _-x.projection≫x.sectionHom)≫x.retract=x.retract := by
      rw [sub_comp,Category.id_comp,Category.assoc,section_retract_zero,comp_zero,sub_zero]
    rw [h'] at h
    exact h
  let y' := fun z =>
    if hs : ‖projectiveMorphismMatrix (x.sectionHom≫(y z).projection)-projectiveMatrix Q‖<1 then
      if hk : ‖projectiveMorphismMatrix ((y z).inclusion≫x.retract)-
          projectiveMatrix (projectiveDualObj d Q)‖<1 then x.perturbation (y z) hs hk
      else y z
    else y z
  have hf' (z : Z) : (y' z).differential=(y z).differential := by
    dsimp only [y']
    split <;> try rfl
    split <;> rfl
  have hb' (z : Z) : (y' z).pairing=(y z).pairing := by
    dsimp only [y']
    split <;> try rfl
    split <;> rfl
  have hK'' : MatrixHomTendsto (fun z => (y' z).retract) l x.retract :=
    hK'.congr' (by
      filter_upwards [MatrixHomTendsto_eventually_close hS₀,MatrixHomTendsto_eventually_close hK₀] with z hs hk
      dsimp only [y']
      rw [dite_eq_left hs,dite_eq_left hk]
      rfl)
  have hf'' : MatrixHomTendsto (fun z => (y' z).differential) l x.differential := by
    simpa only [hf'] using hf
  have hb'' : MatrixHomTendsto (fun z => (y' z).pairing) l x.pairing := by
    simpa only [hb'] using hb
  filter_upwards [eventually_formationClass_eq_of_coordinates y' x H hf'' hb'' hK''] with z hz
  exact (class_congr (y z) (y' z) (hf' z).symm (hb' z).symm).trans hz

end Novikov.AdditiveAdjoint.SplitFormation
