module

public import Novikov.LFormationClutchPath

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R]
  [ContinuousStar R] {d : Type} [Fintype d] (a : HermitianFormData R d)

def rotationFormIso (c s : ℝ) (h : c*c+s*s=1) : (a.orthogonalSum a).Isometry (a.orthogonalSum a) := by
  let p := a.projection
  let g := a.gram
  have hp : p*p=p := a.projection_sq
  have hpg : pᴴ*g=g := a.projection_star_gram
  have hgp : g*p=g := a.gram_projection
  have hc : c • c • p+s • s • p=p := by rw [smul_smul,smul_smul,← add_smul,h,one_smul]
  have hcg : c • c • g+s • s • g=g := by rw [smul_smul,smul_smul,← add_smul,h,one_smul]
  have hc' : s • s • p+c • c • p=p := (add_comm _ _).trans hc
  have hcg' : s • s • g+c • c • g=g := (add_comm _ _).trans hcg
  have hs (x : Matrix d d R) : c • s • x=s • c • x := by rw [smul_smul,smul_smul,mul_comm c s]
  refine ⟨fromBlocks (c•p) (-(s•p)) (s•p) (c•p),
    fromBlocks (c•p) (s•p) (-(s•p)) (c•p),?_,?_,?_,?_,?_⟩
  · simp [orthogonalSum,fromBlocks_multiply,p,a.projection_sq]
  · simp [orthogonalSum,fromBlocks_multiply,p,a.projection_sq]
  · simp [orthogonalSum,fromBlocks_multiply,p,hp,hc,hc',hs]
  · simp [orthogonalSum,fromBlocks_multiply,p,hp,hc,hc',hs]
  · change (fromBlocks (c•p) (-(s•p)) (s•p) (c•p))ᴴ*fromBlocks g 0 0 g*
      fromBlocks (c•p) (-(s•p)) (s•p) (c•p)=fromBlocks g 0 0 g
    simp [fromBlocks_conjTranspose,fromBlocks_multiply,Matrix.conjTranspose_smul,hpg,hgp,hcg,hcg',hs]

def rotationAngle (t : I) : ℝ := Real.pi*(t:ℝ)/2

def rotationFormAt (t : I) : (a.orthogonalSum a).Isometry (a.orthogonalSum a) :=
  rotationFormIso a (Real.cos (rotationAngle t)) (Real.sin (rotationAngle t))
    (by nlinarith [Real.sin_sq_add_cos_sq (rotationAngle t)])

def rotationIntervalForward : Matrix (d⊕d) (d⊕d) C(I,R) :=
  fun i j=>⟨fun t=>(rotationFormAt a t).forward i j,by
    rcases i with i|i <;> rcases j with j|j
    all_goals
      simp only [rotationFormAt,rotationFormIso,fromBlocks]
      first
      | exact (Real.continuous_cos.comp ((continuous_const.mul continuous_subtype_val).div_const 2)).smul continuous_const
      | exact (Real.continuous_sin.comp ((continuous_const.mul continuous_subtype_val).div_const 2)).smul continuous_const
      | exact ((Real.continuous_sin.comp ((continuous_const.mul continuous_subtype_val).div_const 2)).smul continuous_const).neg⟩

def rotationIntervalBackward : Matrix (d⊕d) (d⊕d) C(I,R) :=
  fun i j=>⟨fun t=>(rotationFormAt a t).backward i j,by
    rcases i with i|i <;> rcases j with j|j
    all_goals
      simp only [rotationFormAt,rotationFormIso,fromBlocks]
      first
      | exact (Real.continuous_cos.comp ((continuous_const.mul continuous_subtype_val).div_const 2)).smul continuous_const
      | exact (Real.continuous_sin.comp ((continuous_const.mul continuous_subtype_val).div_const 2)).smul continuous_const
      | exact ((Real.continuous_sin.comp ((continuous_const.mul continuous_subtype_val).div_const 2)).smul continuous_const).neg⟩

def rotationIntervalIso : ((a.orthogonalSum a).map (constantStar I R)).Isometry
    ((a.orthogonalSum a).map (constantStar I R)) where
  forward := rotationIntervalForward a
  backward := rotationIntervalBackward a
  forward_corner := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul,Matrix.map_mul]
    exact (rotationFormAt a t).forward_corner
  backward_corner := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul,Matrix.map_mul]
    exact (rotationFormAt a t).backward_corner
  backward_forward := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul]
    exact (rotationFormAt a t).backward_forward
  forward_backward := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul]
    exact (rotationFormAt a t).forward_backward
  preserves_gram := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul,Matrix.map_mul,
      HermitianFormData.map_conjTranspose (torusEvaluation t) (rotationIntervalForward a)]
    exact (rotationFormAt a t).preserves_gram

omit [ContinuousStar R] in
theorem rotationFormAt_zero_forward : (rotationFormAt a 0).forward=(a.orthogonalSum a).projection := by
  simp [rotationFormAt,rotationFormIso,rotationAngle,orthogonalSum]

omit [ContinuousStar R] in
theorem rotationFormAt_zero_backward : (rotationFormAt a 0).backward=(a.orthogonalSum a).projection := by
  simp [rotationFormAt,rotationFormIso,rotationAngle,orthogonalSum]

omit [ContinuousStar R] in
theorem rotationFormAt_one_forward :
    (rotationFormAt a 1).forward=fromBlocks 0 (-a.projection) a.projection 0 := by
  simp [rotationFormAt,rotationFormIso,rotationAngle,Real.cos_pi_div_two,Real.sin_pi_div_two]

omit [ContinuousStar R] in
theorem rotationFormAt_one_backward :
    (rotationFormAt a 1).backward=fromBlocks 0 a.projection (-a.projection) 0 := by
  simp [rotationFormAt,rotationFormIso,rotationAngle,Real.cos_pi_div_two,Real.sin_pi_div_two]

variable (U V : a.Isometry a)

def automorphismProductInterval : ((a.orthogonalSum a).map (constantStar I R)).Isometry
    ((a.orthogonalSum a).map (constantStar I R)) :=
  let H := rotationIntervalIso a
  (((H.symm.trans ((Isometry.refl a).orthogonalSum V |>.map (constantStar I R))).trans H).trans
    ((U.orthogonalSum (Isometry.refl a)).map (constantStar I R)))

theorem automorphismProductInterval_zero :
    (automorphismProductInterval a U V).forward.map (torusEvaluation (0:I))=(U.orthogonalSum V).forward := by
  simp only [automorphismProductInterval,Isometry.trans,Isometry.symm,Isometry.map,Matrix.map_mul,circle_eval_constant_matrix]
  change fromBlocks U.forward 0 0 a.projection*((rotationFormAt a 0).forward*
    (fromBlocks a.projection 0 0 V.forward*(rotationFormAt a 0).backward))=_
  rw [rotationFormAt_zero_forward,rotationFormAt_zero_backward]
  simp [orthogonalSum,Isometry.orthogonalSum,fromBlocks_multiply,a.projection_sq,
    U.forward_projection,V.forward_projection,V.projection_forward]

theorem automorphismProductInterval_one :
    (automorphismProductInterval a U V).forward.map (torusEvaluation (1:I))=((V.trans U).orthogonalSum (Isometry.refl a)).forward := by
  simp only [automorphismProductInterval,Isometry.trans,Isometry.symm,Isometry.map,Matrix.map_mul,circle_eval_constant_matrix]
  change fromBlocks U.forward 0 0 a.projection*((rotationFormAt a 1).forward*
    (fromBlocks a.projection 0 0 V.forward*(rotationFormAt a 1).backward))=_
  rw [rotationFormAt_one_forward,rotationFormAt_one_backward]
  simp [Isometry.orthogonalSum,Isometry.refl,fromBlocks_multiply,a.projection_sq,V.forward_projection,
    V.projection_forward]

theorem automorphismClutchWitt_mul :
    automorphismClutchWitt a (V.trans U)=automorphismClutchWitt a U+automorphismClutchWitt a V := by
  have h := automorphismClutchWitt_homotopy
    (actualClutchDatum (a.orthogonalSum a) (U.orthogonalSum V)) (automorphismProductInterval a U V)
    (automorphismProductInterval_zero a U V) (automorphismProductInterval_one a U V)
  rw [automorphismClutchWitt_sum,automorphismClutchWitt_sum,automorphismClutchWitt_identity,add_zero] at h
  exact h.symm

end Novikov
