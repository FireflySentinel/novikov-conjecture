module

public import Novikov.LFormationMatrixInverse

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix Filter
open scoped Classical Matrix Matrix.Norms.Operator Topology

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] [StarRing R] [ContinuousStar R]
  {Z : Type*} {l : Filter Z} {P Q : Karoubi (RingFree R)}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

omit [CompleteSpace R] [StarRing R] [ContinuousStar R] in
theorem MatrixHomTendsto_half {f : Z → (P ⟶ Q)} {a : P ⟶ Q}
    (H : ProjectiveHomUniqueHalf (C := RingFree R)) (hf : MatrixHomTendsto f l a) :
    MatrixHomTendsto (fun z => halfAddEquiv (H P Q) (f z)) l (halfAddEquiv (H P Q) a) := by
  have h (x : P ⟶ Q) : projectiveMorphismMatrix (halfAddEquiv (H P Q) x) =
      (1/2 : ℂ) • projectiveMorphismMatrix x := by
    have hh := congrArg projectiveMorphismMatrix (halfAddEquiv_double (H P Q) x)
    change projectiveMorphismMatrix (halfAddEquiv (H P Q) x)+
      projectiveMorphismMatrix (halfAddEquiv (H P Q) x)=projectiveMorphismMatrix x at hh
    rw [← hh,← two_smul ℂ,smul_smul]
    norm_num
  unfold MatrixHomTendsto
  simp only [h]
  exact hf.const_smul _

local notation "d" => ringAdjoint R

omit [NormedAlgebra ℂ R] [CompleteSpace R] [ContinuousStar R] in
theorem MatrixHomTendsto_formationProjection
    {f : Z → (P ⟶ Q)} {b : Z → (projectiveDualObj d P ⟶ Q)}
    {f₀ : P ⟶ Q} {b₀ : projectiveDualObj d P ⟶ Q}
    (hf : MatrixHomTendsto f l f₀) (hb : MatrixHomTendsto b l b₀) :
    MatrixHomTendsto (fun z => formationProjection d (f z) (b z)) l (formationProjection d f₀ b₀) :=
  MatrixHomTendsto_desc hb hf

omit [NormedAlgebra ℂ R] [CompleteSpace R] in
theorem MatrixHomTendsto_formationInclusion
    {f : Z → (P ⟶ Q)} {b : Z → (projectiveDualObj d P ⟶ Q)}
    {f₀ : P ⟶ Q} {b₀ : projectiveDualObj d P ⟶ Q}
    (hf : MatrixHomTendsto f l f₀) (hb : MatrixHomTendsto b l b₀) :
    MatrixHomTendsto (fun z => formationInclusion d (f z) (b z)) l (formationInclusion d f₀ b₀) :=
  MatrixHomTendsto_lift (MatrixHomTendsto_adjoint hf) (MatrixHomTendsto_transpose hb)

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace R] in
theorem MatrixHomTendsto_completion_inv
    (y : Z → SplitFormation d P Q) (x : SplitFormation d P Q)
    (H : ProjectiveHomUniqueHalf (C := RingFree R))
    (hf : MatrixHomTendsto (fun z => (y z).differential) l x.differential)
    (hb : MatrixHomTendsto (fun z => (y z).pairing) l x.pairing)
    (hk : MatrixHomTendsto (fun z => (y z).retract) l x.retract) :
    MatrixHomTendsto (fun z => ((y z).completion H).inv) l (x.completion H).inv := by
  have hF := MatrixHomTendsto_formationProjection hf hb
  have hT : MatrixHomTendsto (fun z => formationCompletionSelf d (y z).retract) l
      (formationCompletionSelf d x.retract) :=
    MatrixHomTendsto_comp (MatrixHomTendsto_adjoint hk)
      (MatrixHomTendsto_comp (MatrixHomTendsto_const _) hk)
  have hC : MatrixHomTendsto (fun z => formationCompletionCorrection d (y z).retract H) l
      (formationCompletionCorrection d x.retract H) :=
    MatrixHomTendsto_comp (MatrixHomTendsto_const _) (MatrixHomTendsto_half H hT)
  have hR : MatrixHomTendsto (fun z => formationCompletionRetract d (y z).differential
      (y z).pairing (y z).retract H) l
      (formationCompletionRetract d x.differential x.pairing x.retract H) :=
    MatrixHomTendsto_sub hk (MatrixHomTendsto_comp hF hC)
  exact MatrixHomTendsto_lift hR hF

set_option backward.isDefEq.respectTransparency false in
theorem eventually_formationClass_eq_of_coordinates
    (y : Z → SplitFormation d P Q) (x : SplitFormation d P Q)
    (H : ProjectiveHomUniqueHalf (C := RingFree R))
    (hf : MatrixHomTendsto (fun z => (y z).differential) l x.differential)
    (hb : MatrixHomTendsto (fun z => (y z).pairing) l x.pairing)
    (hk : MatrixHomTendsto (fun z => (y z).retract) l x.retract) :
    ∀ᶠ z in l, (y z).lClass=x.lClass := by
  let E := formationHyperbolicObject d P
  let a := fun z => (biprod.inl : projectiveDualObj d P ⟶ E)≫(x.relativeIso (y z) H).hom≫biprod.fst
  have hU : MatrixHomTendsto (fun z => (x.relativeIso (y z) H).hom) l (𝟙 E) := by
    change MatrixHomTendsto (fun z => ((y z).completion H).inv≫(x.completion H).hom) l (𝟙 E)
    rw [← (x.completion H).inv_hom_id]
    exact MatrixHomTendsto_comp (MatrixHomTendsto_completion_inv y x H hf hb hk) (MatrixHomTendsto_const _)
  have ha : MatrixHomTendsto a l (𝟙 (projectiveDualObj d P)) := by
    have h := MatrixHomTendsto_comp (MatrixHomTendsto_const (biprod.inl : projectiveDualObj d P⟶E))
      (MatrixHomTendsto_comp hU (MatrixHomTendsto_const (biprod.fst : E⟶projectiveDualObj d P)))
    have h₀ : (biprod.inl : projectiveDualObj d P⟶E)≫𝟙 E≫biprod.fst=𝟙 (projectiveDualObj d P) := by
      rw [Category.id_comp,biprod.inl_fst]
    rw [h₀] at h
    exact h
  filter_upwards [MatrixHomTendsto_eventually_close ha] with z hz
  exact (x.relativeIso_class (y z) H (matrixCornerIsoNear (a z) hz) rfl).symm

end Novikov
