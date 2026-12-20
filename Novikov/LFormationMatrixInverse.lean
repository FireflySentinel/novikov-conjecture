module

public import Novikov.LFormationMatrixTopology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Matrix Filter
open scoped Classical Matrix Matrix.Norms.Operator Topology

namespace Novikov

open Banach ProjectiveLFunctor

variable {R : Type} [NormedRing R] [CompleteSpace R]
  {P : Karoubi (RingFree R)}

def matrixCornerInverse (a : P ⟶ P) : P ⟶ P := by
  let p := projectiveMatrix P
  let r := projectiveMorphismMatrix a
  let b := p*Ring.inverse (r+1-p)*p
  have hp : p*p=p := projectiveMatrix_sq P
  have hb : p*b*p=b := by
    unfold b
    calc
      _ = (p*p)*Ring.inverse (r+1-p)*(p*p) := by noncomm_ring
      _ = _ := by rw [hp]
  exact projectiveMorphismOfMatrix b hb

omit [CompleteSpace R] in
theorem matrixCornerInverse_matrix (a : P ⟶ P) :
    projectiveMorphismMatrix (matrixCornerInverse a) =
      projectiveMatrix P*Ring.inverse (projectiveMorphismMatrix a+1-projectiveMatrix P)*projectiveMatrix P := rfl

theorem matrixCornerInverse_spec (a : P ⟶ P)
    (hn : ‖projectiveMorphismMatrix a-projectiveMatrix P‖<1) :
    a≫matrixCornerInverse a=𝟙 P ∧ matrixCornerInverse a≫a=𝟙 P := by
  have h := cornerInverse_sandwich (projectiveMatrix_sq P) (projectiveMorphismMatrix_sandwich a) hn
  exact ⟨projectiveMorphismMatrix_injective h.2,projectiveMorphismMatrix_injective h.1⟩

theorem matrixCornerInverse_id (P : Karoubi (RingFree R)) : matrixCornerInverse (𝟙 P)=𝟙 P := by
  have hn : ‖projectiveMorphismMatrix (𝟙 P)-projectiveMatrix P‖<1 := by
    change ‖projectiveMatrix P-projectiveMatrix P‖<1
    simp
  simpa only [Category.id_comp] using (matrixCornerInverse_spec (𝟙 P) hn).1

variable {Z : Type*} {l : Filter Z}

theorem MatrixHomTendsto_inverse {f : Z → (P ⟶ P)} (hf : MatrixHomTendsto f l (𝟙 P)) :
    MatrixHomTendsto (fun z => matrixCornerInverse (f z)) l (𝟙 P) := by
  let p := projectiveMatrix P
  let F := fun r : Matrix P.X.ι P.X.ι R => r+1-p
  let G := fun r : Matrix P.X.ι P.X.ι R => p*Ring.inverse (F r)*p
  have hF₀ : F p=1 := by unfold F; abel
  have hG₀ : G p=p := by unfold G; rw [hF₀,Ring.inverse_one,mul_one,projectiveMatrix_sq P]
  have hF : ContinuousAt F p := by unfold F; fun_prop
  have hInv : ContinuousAt (Ring.inverse : Matrix P.X.ι P.X.ι R → Matrix P.X.ι P.X.ι R) (F p) := by
    rw [hF₀]
    exact NormedRing.inverse_continuousAt (1 : (Matrix P.X.ι P.X.ι R)ˣ)
  have hG : ContinuousAt G p := (continuousAt_const.mul (ContinuousAt.comp (f:=F) hInv hF)).mul continuousAt_const
  change Tendsto (G ∘ fun z => projectiveMorphismMatrix (f z)) l (𝓝 p)
  rw [← hG₀]
  exact hG.tendsto.comp hf

omit [CompleteSpace R] in
theorem MatrixHomTendsto_eventually_close {f : Z → (P ⟶ P)} (hf : MatrixHomTendsto f l (𝟙 P)) :
    ∀ᶠ z in l, ‖projectiveMorphismMatrix (f z)-projectiveMatrix P‖<1 := by
  change Tendsto (fun z => projectiveMorphismMatrix (f z)) l (𝓝 (projectiveMatrix P)) at hf
  have h := hf.eventually (Metric.ball_mem_nhds (projectiveMatrix P) zero_lt_one)
  simpa only [Metric.mem_ball,dist_eq_norm] using h

end Novikov
