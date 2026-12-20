module

public import Novikov.LFormationUnitaryRow
public import Novikov.LFormationLocalClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Filter Matrix
open scoped Classical Matrix Matrix.Norms.Operator Topology

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
  [StarRing R] [ContinuousStar R] {P : Karoubi (RingFree R)} (hP : projectiveMatrix P=1)

local notation "ι" => P.X.ι

set_option backward.isDefEq.respectTransparency false in
theorem freeFormationOfMatrix_class_local (a : MatrixHyperbolicUnitary R ι)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ b : MatrixHyperbolicUnitary R ι, ‖b.forward-a.forward‖<ε →
      (freeFormationOfMatrix hP b).lClass=(freeFormationOfMatrix hP a).lClass := by
  let l := comap (MatrixHyperbolicUnitary.forward : MatrixHyperbolicUnitary R ι → _) (𝓝 a.forward)
  have ht : Tendsto (MatrixHyperbolicUnitary.forward : MatrixHyperbolicUnitary R ι → _) l (𝓝 a.forward) :=
    map_comap_le
  have hf : MatrixHomTendsto (freeFormationOfMatrix hP · |>.differential) l
      (freeFormationOfMatrix hP a).differential := by
    unfold MatrixHomTendsto
    simp only [freeFormationOfMatrix_differential]
    have hc : Continuous (fun A : Matrix (ι⊕ι) (ι⊕ι) R =>
        fromCols (1 : Matrix ι ι R) (0 : Matrix ι ι R)*A*fromRows (0 : Matrix ι ι R) (1 : Matrix ι ι R)) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hc.continuousAt.tendsto.comp ht
  have hb : MatrixHomTendsto (freeFormationOfMatrix hP · |>.pairing) l
      (freeFormationOfMatrix hP a).pairing := by
    unfold MatrixHomTendsto
    simp only [freeFormationOfMatrix_pairing]
    have hc : Continuous (fun A : Matrix (ι⊕ι) (ι⊕ι) R =>
        fromCols (1 : Matrix ι ι R) (0 : Matrix ι ι R)*A*fromRows (1 : Matrix ι ι R) (0 : Matrix ι ι R)) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hc.continuousAt.tendsto.comp ht
  have h := eventually_class_eq_of_row (freeFormationOfMatrix hP) (freeFormationOfMatrix hP a) H hf hb
  obtain ⟨s, hs, hsub⟩ := h
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨ε,hε,?_⟩
  intro b hb
  exact hsub (hball (by simpa only [Metric.mem_ball,dist_eq_norm] using hb))

end Novikov
