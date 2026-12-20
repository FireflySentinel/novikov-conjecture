module

public import Novikov.BottDoubledIndex
public import Novikov.BottPhase

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix

namespace Novikov.BottIndex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]

def phasePair (p J : A) (hJ : star J=J) (hJJ : J*J=1)
    (hp : p*p=p) (hpJ : star p*J=J*p) (s : I) :
    RelativePair (ContinuousMap.const LoopCircle J) := by
  let u := closedLoopFamily (phaseProjectionLoop p) (phaseProjectionLoop_closed p) s
  let v := ContinuousMap.const LoopCircle J*star u*ContinuousMap.const LoopCircle J
  have hu (t : LoopCircle) : u t*v t=1 ∧ v t*u t=1 := by
    obtain ⟨r,rfl⟩ := loopCircle_surjective t
    change u ((r:ℝ):LoopCircle)*(J*star (u ((r:ℝ):LoopCircle))*J)=1 ∧
      (J*star (u ((r:ℝ):LoopCircle))*J)*u ((r:ℝ):LoopCircle)=1
    have he : u ((r:ℝ):LoopCircle)=phaseProjectionLoop p (s,r) := closedLoopFamily_apply _ _ _ _
    rw [he]
    exact (phaseProjectionLoop_unitary p J hJ hJJ hp hpJ s r).symm
  refine ⟨(u,v),?_,?_,?_⟩
  · ext t
    exact (hu t).1
  · ext t
    exact (hu t).2
  · ext t
    change star (u t)*J*u t=J
    have hv : (J*star (u t)*J)*u t=1 := (hu t).2
    calc
      _ = (J*J)*star (u t)*J*u t := by rw [hJJ,one_mul]
      _ = J*((J*star (u t)*J)*u t) := by noncomm_ring
      _ = _ := by rw [hv,mul_one]

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] in
theorem continuous_phasePair (p J : A) (hJ : star J=J) (hJJ : J*J=1)
    (hp : p*p=p) (hpJ : star p*J=J*p) : Continuous (phasePair p J hJ hJJ hp hpJ) := by
  let u := closedLoopFamily (phaseProjectionLoop p) (phaseProjectionLoop_closed p)
  have hu : Continuous u := continuous_closedLoopFamily _ _
  let : ContinuousStar C(LoopCircle,A) := ⟨by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_star.comp continuous_eval⟩
  have hv : Continuous (fun s => ContinuousMap.const LoopCircle J*star (u s)*ContinuousMap.const LoopCircle J) :=
    (continuous_const.mul (continuous_star.comp hu)).mul continuous_const
  exact (hu.prodMk hv).subtype_mk _

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem phasePair_zero (p J : A) (hJ : star J=J) (hJJ : J*J=1)
    (hp : p*p=p) (hpJ : star p*J=J*p) :
    phasePair p J hJ hJJ hp hpJ 0=monomialRelativePair p J hp hJ hJJ hpJ := by
  apply RelativePair.ext_u
  exact phaseProjectionLoop_zero p

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] in
theorem phasePair_one_apply (p J : A) (hJ : star J=J) (hJJ : J*J=1)
    (hp : p*p=p) (hpJ : star p*J=J*p) (t : I) :
    (phasePair p J hJ hJJ hp hpJ 1).u ((t:ℝ):LoopCircle)=1-p+Cut.loop (squareX t) • p :=
  phaseProjectionLoop_one p t

def phasePairPath (p J : A) (hJ : star J=J) (hJJ : J*J=1)
    (hp : p*p=p) (hpJ : star p*J=J*p) :
    Path (monomialRelativePair p J hp hJ hJJ hpJ) (phasePair p J hJ hJJ hp hpJ 1) where
  toFun := phasePair p J hJ hJJ hp hpJ
  continuous_toFun := continuous_phasePair p J hJ hJJ hp hpJ
  source' := phasePair_zero p J hJ hJJ hp hpJ
  target' := rfl

theorem doubled_clipped_phase_witt_zero (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) (x : RelativePair (ContinuousMap.const LoopCircle J))
    (hx : ∀ t : I, x.v ((t:ℝ):LoopCircle)=1-p+Cut.loop (squareX t) • p)
    (h : Path (RelativePair.double x) (RelativePair.one
      (RelativePair.negativePairing (ContinuousMap.const LoopCircle J)))) :
    (1:ℚ) ⊗ₜ[ℤ] (Witt.ofData (oneDimForm p J hp hJ hJJ hpJ))=0 := by
  have he : RelativePair.inv x=phasePair p J hJ hJJ hp hpJ 1 := by
    apply RelativePair.ext_u
    ext t
    obtain ⟨s,rfl⟩ := loopCircle_surjective t
    exact (hx s).trans (phasePair_one_apply p J hJ hJJ hp hpJ s).symm
  let H := h.map RelativePair.continuous_inv
  let H' : Path (RelativePair.double (phasePair p J hJ hJJ hp hpJ 1))
      (RelativePair.one (RelativePair.negativePairing (ContinuousMap.const LoopCircle J))) :=
    { toFun := H
      continuous_toFun := H.continuous
      source' := H.source.trans (by rw [← RelativePair.double_inv,he])
      target' := H.target.trans RelativePair.inv_one }
  exact doubled_monomial_witt_zero p J hp hJ hJJ hpJ
    ((phasePairPath p J hJ hJJ hp hpJ).map RelativePair.continuous_double |>.trans H')

end Novikov.BottIndex
