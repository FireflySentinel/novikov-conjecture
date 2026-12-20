module

public import Novikov.LFormationEvaluationFixed

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Filter Matrix
open scoped Classical Matrix Matrix.Norms.Operator Topology

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

section MatrixFamily

variable {R : Type} [NormedRing R] {Z : Type*} {l : Filter Z}
  {ι κ υ : Type*} [Fintype κ]

theorem matrixTendsto_mul {f : Z→Matrix ι κ R} {g : Z→Matrix κ υ R}
    {a : Matrix ι κ R} {b : Matrix κ υ R}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun z => f z*g z) l (𝓝 (a*b)) := by
  have h : Continuous (fun x : Matrix ι κ R×Matrix κ υ R => x.1*x.2) :=
    continuous_fst.matrix_mul continuous_snd
  exact h.continuousAt.tendsto.comp (hf.prodMk_nhds hg)

end MatrixFamily

variable {S R : Type} [Ring S] [StarRing S] [NormedRing R] [NormedAlgebra ℂ R]
  [StarRing R] [ContinuousStar R] [CompleteSpace R]
  {Z : Type*} [TopologicalSpace Z] (f : Z → S →⋆ₙ+* R)
  (hc : ∀ a : S, Continuous fun z => f z a)
  {P Q : Karoubi (RingFree S)} (x : SplitFormation (ringAdjoint S) P Q) (z₀ : Z)

include hc

local notation "p" => formationEvalMatrix f P
local notation "q" => formationEvalMatrix f Q

omit [NormedAlgebra ℂ R] [ContinuousStar R] [CompleteSpace R] in
theorem formationEvalMatrix_continuous (P : Karoubi (RingFree S)) :
    Continuous (formationEvalMatrix f P) := continuous_matrix fun i j => hc (projectiveMatrix P i j)

omit [NormedAlgebra ℂ R] [ContinuousStar R] [CompleteSpace R] in
theorem formationEvalMatrix_eventually_close (P : Karoubi (RingFree S)) :
    ∀ᶠ z in 𝓝 z₀, ‖formationEvalMatrix f P z₀-formationEvalMatrix f P z‖<1 := by
  have h := (formationEvalMatrix_continuous f hc P).continuousAt (x:=z₀)
  have hh := h.tendsto.eventually (Metric.ball_mem_nhds (formationEvalMatrix f P z₀) zero_lt_one)
  simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hh

omit [NormedAlgebra ℂ R] [ContinuousStar R] [CompleteSpace R] in
theorem formationEvalTransport_tendsto (P : Karoubi (RingFree S)) :
    Tendsto (fun z => idempotentTransport (formationEvalMatrix f P z₀) (formationEvalMatrix f P z))
      (𝓝 z₀) (𝓝 (formationEvalMatrix f P z₀)) := by
  have hp : (formationEvalMatrix f P z₀)*(formationEvalMatrix f P z₀)=formationEvalMatrix f P z₀ :=
    projectiveMatrix_sq (formationEvalObject f P z₀)
  let a : Matrix P.X.ι P.X.ι R := formationEvalMatrix f P z₀
  have h : Tendsto (fun z => idempotentTransport a (formationEvalMatrix f P z)) (𝓝 z₀)
      (𝓝 (idempotentTransport a a)) :=
    (idempotentTransport_continuous a).continuousAt.tendsto.comp
      (formationEvalMatrix_continuous f hc P).continuousAt.tendsto
  rw [idempotentTransport_self hp] at h
  exact h

omit [NormedAlgebra ℂ R] [ContinuousStar R] in
theorem formationEvalTransportInv_tendsto (P : Karoubi (RingFree S)) :
    Tendsto (fun z => idempotentTransportInv (formationEvalMatrix f P z₀) (formationEvalMatrix f P z))
      (𝓝 z₀) (𝓝 (formationEvalMatrix f P z₀)) := by
  have hp : (formationEvalMatrix f P z₀)*(formationEvalMatrix f P z₀)=formationEvalMatrix f P z₀ :=
    projectiveMatrix_sq (formationEvalObject f P z₀)
  let a : Matrix P.X.ι P.X.ι R := formationEvalMatrix f P z₀
  have h : Tendsto (fun z => idempotentTransportInv a (formationEvalMatrix f P z)) (𝓝 z₀)
      (𝓝 (idempotentTransportInv a a)) :=
    (idempotentTransportInv_continuousAt a).tendsto.comp
      (formationEvalMatrix_continuous f hc P).continuousAt.tendsto
  rw [idempotentTransportInv_self hp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
omit [NormedAlgebra ℂ R] [ContinuousStar R] in
theorem formationEvalFixed_differential_tendsto :
    MatrixHomTendsto (fun z => (formationEvalFixed f x z₀ z).differential) (𝓝 z₀)
      (formationEvalData f x z₀).differential := by
  have hf : Continuous (fun z => (projectiveMorphismMatrix x.differential).map (f z)) :=
    continuous_matrix fun i j => hc (projectiveMorphismMatrix x.differential i j)
  have h := matrixTendsto_mul
    (matrixTendsto_mul (formationEvalTransportInv_tendsto f hc z₀ Q) hf.continuousAt.tendsto)
    (formationEvalTransport_tendsto f hc z₀ P)
  have h₀ : q z₀*(projectiveMorphismMatrix x.differential).map (f z₀)*p z₀ =
      projectiveMorphismMatrix (formationEvalData f x z₀).differential := by
    rw [← formationEvalData_differential f x z₀]
    exact projectiveMorphismMatrix_sandwich (formationEvalData f x z₀).differential
  rw [h₀] at h
  exact h.congr' (by
    filter_upwards [formationEvalMatrix_eventually_close f hc z₀ P,
      formationEvalMatrix_eventually_close f hc z₀ Q] with z hp hq
    exact (formationEvalFixed_differential_of_close f x z₀ z hp hq).symm)

set_option backward.isDefEq.respectTransparency false in
omit [NormedAlgebra ℂ R] in
theorem formationEvalFixed_pairing_tendsto :
    MatrixHomTendsto (fun z => (formationEvalFixed f x z₀ z).pairing) (𝓝 z₀)
      (formationEvalData f x z₀).pairing := by
  have hf : Continuous (fun z => (formationPairingMatrix x).map (f z)) :=
    continuous_matrix fun i j => hc (formationPairingMatrix x i j)
  have hs : Continuous (fun m : Matrix P.X.ι P.X.ι R => mᴴ) :=
    continuous_matrix fun i j => continuous_star.comp (continuous_id.matrix_elem j i)
  have h := matrixTendsto_mul
    (matrixTendsto_mul (formationEvalTransportInv_tendsto f hc z₀ Q) hf.continuousAt.tendsto)
    (hs.continuousAt.tendsto.comp (formationEvalTransportInv_tendsto f hc z₀ P))
  have h₀ : q z₀*(formationPairingMatrix x).map (f z₀)*(p z₀)ᴴ =
      projectiveMorphismMatrix (formationEvalData f x z₀).pairing := by
    have hm : projectiveMorphismMatrix (formationEvalData f x z₀).pairing =
        (formationPairingMatrix x).map (f z₀) := formationEvalData_pairing f x z₀
    rw [← hm]
    exact projectiveMorphismMatrix_sandwich (formationEvalData f x z₀).pairing
  rw [h₀] at h
  exact h.congr' (by
    filter_upwards [formationEvalMatrix_eventually_close f hc z₀ P,
      formationEvalMatrix_eventually_close f hc z₀ Q] with z hp hq
    exact (formationEvalFixed_pairing_of_close f x z₀ z hp hq).symm)

theorem formationEval_class_eventually_eq (H : ProjectiveHomUniqueHalf (C := RingFree R)) :
    ∀ᶠ z in 𝓝 z₀, (formationEvalData f x z).lClass=(formationEvalData f x z₀).lClass := by
  have h := eventually_class_eq_of_row (formationEvalFixed f x z₀) (formationEvalData f x z₀) H
    (formationEvalFixed_differential_tendsto f hc x z₀) (formationEvalFixed_pairing_tendsto f hc x z₀)
  filter_upwards [h,formationEvalMatrix_eventually_close f hc z₀ P,
    formationEvalMatrix_eventually_close f hc z₀ Q] with z hz hp hq
  exact (formationEvalFixed_class_of_close f x z₀ z hp hq).symm.trans hz

end Novikov
