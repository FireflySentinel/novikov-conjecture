module

public import Novikov.BottStableIndexComparison
public import Novikov.BottBaseClass

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix Bost

namespace Novikov.BottIndex

set_option backward.isDefEq.respectTransparency false

variable {R d : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype d] [DecidableEq d]

local notation "A" => Matrix d d R

local instance lineIndexTopology : TopologicalSpace A :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
      (Matrix.linftyOpNormedRing : NormedRing A)))))

local instance lineIndexStar : ContinuousStar A :=
  inferInstanceAs (@ContinuousStar A instTopologicalSpaceMatrix inferInstance)

def negativePhasePath (p J : A) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p) :
    Path (RelativePair.inv (monomialRelativePair p J hp hJ hJJ hpJ))
      (RelativePair.inv (phasePair p J hJ hJJ hp hpJ 1)) :=
  (phasePairPath p J hJ hJJ hp hpJ).map RelativePair.continuous_inv

def negativePhaseIndexFamily (p J : A) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p) : IndexLoopFamily :=
  indexFamilyOfRelativePath J hJ hJJ (negativePhasePath p J hp hJ hJJ hpJ)
    (negativePhasePath p J hp hJ hJJ hpJ).continuous

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
theorem negativePhase_clutch (p J : A) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)
    (x : RelativePair (ContinuousMap.const LoopCircle J))
    (hx : ∀ t : I, x.u ((t:ℝ):LoopCircle)=1+(star (Cut.loop (squareX t))-1) • p) :
    (RelativePair.inv (phasePair p J hJ hJJ hp hpJ 1))=x := by
  have he : RelativePair.inv x=phasePair p J hJ hJJ hp hpJ 1 := by
    apply RelativePair.ext_u
    apply ContinuousMap.ext
    intro z
    obtain ⟨t,rfl⟩ := loopCircle_surjective z
    exact (relativePair_inverse_phase p J hJJ hpJ x hx t).trans
      (phasePair_one_apply p J hJ hJJ hp hpJ t).symm
  rw [← he,RelativePair.inv_inv]

theorem sampledMatrixIndex_negativePhase (m N : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (hm : 4*N ≤ m) (hN : 1 ≤ N) (p J : A) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)
    (x : RelativePair (ContinuousMap.const LoopCircle J))
    (hx : ∀ t : I, x.u ((t:ℝ):LoopCircle)=1+(star (Cut.loop (squareX t))-1) • p)
    (r : ℕ) (hg : (negativePhaseIndexFamily p J hp hJ hJJ hpJ).Good r F c N)
    (ha : indexAdmissible m J (sampledLaurent F c N J x.u)) :
    sampledMatrixIndex m N F c J hJ hJJ x.u ha=(1:ℚ)⊗ₜ[ℤ]
      Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ) := by
  let H := negativePhasePath p J hp hJ hJJ hpJ
  have hdef t : indexAdmissible m J (sampledLaurent F c N J (H t).u) := hg.2 N le_rfl m hm t
  have hGood t : polarSamplingGood F c J (H t).u r := hg.1 t
  have he := sampledMatrixIndex_path m N F c J hJ hJJ (fun t => (H t).u)
    (RelativePair.continuous_u.comp H.continuous) r hGood hdef 0 1
  have hend : H 1=x := H.target.trans (negativePhase_clutch p J hp hJ hJJ hpJ x hx)
  have hstart : (H 0).u=evalLaurent (monomial p (-1)) := by rw [H.source]; rfl
  have hpol : sampledLaurent F c N J (H 0).u=monomial p (-1) := by
    unfold sampledLaurent
    rw [hstart,polarSampling_monomial F c J p hJ hJJ hp hpJ (-1) (by norm_num),
      trunc_eq_of_radius (radius_mono_approx (radius_monomial_one p (-1) (by norm_num)) hN)]
  have hmon : indexAdmissible m J (monomial p (-1)) := by rw [← hpol]; exact hdef 0
  have he0 : finiteIndexClass m J hJ hJJ (sampledLaurent F c N J (H 0).u) (hdef 0)=
      finiteIndexClass m J hJ hJJ (monomial p (-1)) hmon := by
    simp only [hpol]
  have hidx : sampledMatrixIndex m N F c J hJ hJJ (H 0).u (hdef 0)=
      (1:ℚ)⊗ₜ[ℤ] Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ) := by
    unfold sampledMatrixIndex
    rw [he0,finiteIndexClass_negMonomial (by omega) p J hp hJ hJJ hpJ,oneDim_flatten_class]
  rw [← hidx,he]
  simp only [hend]

end Novikov.BottIndex
