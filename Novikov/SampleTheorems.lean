module

public import NovikovDefinitions.SamplePairing
public import Novikov.TestSeparation
public import Novikov.SamplingAtomic
public import Novikov.SampleMoment
public import Novikov.FlatDiagonal
public import Novikov.FlatColumn
public import Novikov.WittHomotopy

@[expose] public section

noncomputable section

namespace Novikov

open Matrix
open HermitianFormData
open scoped Matrix.Norms.Operator

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Algebra ℝ R] [StarModule ℝ R] [Fintype ι] [DecidableEq ι] in
theorem fourPairing_selfAdjoint (J : Matrix ι ι R) (hJ : Jᴴ = J) : (fourPairing J)ᴴ = fourPairing J := by
  simp [fourPairing, fromBlocks_conjTranspose, exchangeForm_selfAdjoint J hJ, hJ]

omit [StarRing R] [Algebra ℝ R] [StarModule ℝ R] in
theorem fourPairing_sq (J : Matrix ι ι R) (hJJ : J*J=1) : fourPairing J * fourPairing J = 1 := by
  simp [fourPairing, fromBlocks_multiply, exchangeForm_sq J hJJ, hJJ, fromBlocks_one]

theorem flatProjectionForm_eq (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p)
    (hfJ : (flatProjectionData p J hp hJ hJJ hpJ).projectionᴴ * fourPairing J =
      fourPairing J * (flatProjectionData p J hp hJ hJJ hpJ).projection) :
    HermitianFormData.projectionForm (flatProjectionData p J hp hJ hJJ hpJ).projection (fourPairing J)
      (flatProjectionData p J hp hJ hJJ hpJ).projection_sq
      (fourPairing_selfAdjoint J hJ) (fourPairing_sq J hJJ) hfJ =
      flatProjectionData p J hp hJ hJJ hpJ := by
  apply HermitianFormData.ext'
  · rfl
  · simp [HermitianFormData.projectionForm, flatProjectionData, fourPairing, diagonalProjectionForm,
      orthogonalSum, negative, complementaryProjection, zeroForm, fromBlocks_multiply]
  · simp [HermitianFormData.projectionForm, flatProjectionData, fourPairing, diagonalProjectionForm,
      orthogonalSum, negative, complementaryProjection, zeroForm, fromBlocks_multiply]

omit [Algebra ℝ R] [StarModule ℝ R] in
theorem initialProjectionForm_eq (J : Matrix ι ι R) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hfJ : (initialProjectionData J hJ hJJ).projectionᴴ * fourPairing J =
      fourPairing J * (initialProjectionData J hJ hJJ).projection) :
    HermitianFormData.projectionForm (initialProjectionData J hJ hJJ).projection (fourPairing J)
      (initialProjectionData J hJ hJJ).projection_sq
      (fourPairing_selfAdjoint J hJ) (fourPairing_sq J hJJ) hfJ =
      initialProjectionData J hJ hJJ := by
  apply HermitianFormData.ext'
  · rfl
  · simp [HermitianFormData.projectionForm, initialProjectionData, fourPairing,
      orthogonalSum, negative, zeroForm, fromBlocks_multiply]
  · simp [HermitianFormData.projectionForm, initialProjectionData, fourPairing,
      orthogonalSum, negative, zeroForm, fromBlocks_multiply]

end Novikov

namespace Novikov

open Matrix HermitianFormData
open scoped Matrix.Norms.Operator

variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  {ι κ T : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace T] [PreconnectedSpace T]

omit [NormOneClass R] [Nonempty ι] in
theorem classEnd_of_corrected_path
    (J : Matrix ι ι R) (hJ : Jᴴ = J) (hJJ : J*J=1)
    (r : Matrix ι ι R) (hr : r*r=r) (hrJ : rᴴ*J=J*r)
    (b : HermitianFormData R κ)
    (hb : b.Isometry (HermitianFormData.projectionForm r J hr hJ hJJ hrJ))
    (E : T → Matrix (FourIndex ι) (FourIndex ι) R)
    (hE : Continuous E) (hEsq : ∀ t, E t * E t = E t)
    (hEJ : ∀ t, (E t)ᴴ * fourPairing J = fourPairing J * E t)
    (tflat : T) (hflat : E tflat = (flatProjectionData r J hr hJ hJJ hrJ).projection)
    (t : T) :
    Witt.ofData (HermitianFormData.projectionForm (E t) (fourPairing J) (hEsq t)
      (fourPairing_selfAdjoint J hJ) (fourPairing_sq J hJJ) (hEJ t)) -
      Witt.ofData (initialProjectionData J hJ hJJ) = 2 • Witt.ofData b := by
  rw [projectionForm_class_constant E hE (fourPairing J) hEsq
    (fourPairing_selfAdjoint J hJ) (fourPairing_sq J hJJ) hEJ t tflat]
  have hJflat := hEJ tflat
  rw [hflat] at hJflat
  have heq :
      HermitianFormData.projectionForm (E tflat) (fourPairing J) (hEsq tflat)
        (fourPairing_selfAdjoint J hJ) (fourPairing_sq J hJJ) (hEJ tflat) =
      flatProjectionData r J hr hJ hJJ hrJ := by
    have h := flatProjectionForm_eq r J hr hJ hJJ hrJ hJflat
    apply HermitianFormData.ext'
    · exact hflat
    · change fourPairing J * E tflat = _
      rw [hflat]
      exact congrArg HermitianFormData.gram h
    · change E tflat * fourPairing J = _
      rw [hflat]
      exact congrArg HermitianFormData.inverse h
  rw [heq]
  exact Witt.flatProjection_relativeClass r J hr hJ hJJ hrJ b hb

end Novikov

namespace Novikov

open Matrix HermitianFormData Sampling
open scoped Matrix.Norms.Operator Topology

variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]

omit [Nonempty ι] [Nonempty κ] [NormOneClass R] in
theorem classEnd_at_sample
    (p Jp : Matrix κ κ R) (hp : p*p=p) (hJp : Jpᴴ=Jp) (hJp₂ : Jp*Jp=1)
    (hpJ : pᴴ*Jp=Jp*p)
    (J : Matrix ι ι R) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (i : Matrix ι κ R) (hip : i*p=i)
    (E : T → Matrix (FourIndex ι) (FourIndex ι) R)
    (hE : Continuous (fun t => idemFix (E t)))
    (hEsq : ∀ t, idemFix (E t) * idemFix (E t) = idemFix (E t))
    (hEJ : ∀ t, (idemFix (E t))ᴴ * fourPairing J = fourPairing J * idemFix (E t))
    (tflat : T)
    (hflat : E tflat = flatApproximation (i * adjointBetween Jp J i))
    (hclose : ‖p - adjointBetween Jp J i * i‖ < 1)
    (hgfix : idemFix (adjointBetween Jp J i * i) = p)
    (hsE : Summable (fun k => tc k • (E tflat - E tflat * E tflat)^k))
    (hsg : Summable (fun k => tc k • ((adjointBetween Jp J i * i) -
      (adjointBetween Jp J i * i) * (adjointBetween Jp J i * i))^k))
    (t : T) :
    Witt.ofData (HermitianFormData.projectionForm (idemFix (E t)) (fourPairing J) (hEsq t)
      (fourPairing_selfAdjoint J hJ) (fourPairing_sq J hJJ) (hEJ t)) -
      Witt.ofData (initialProjectionData J hJ hJJ) =
      2 • Witt.ofData (HermitianFormData.projectionForm p Jp hp hJp hJp₂ hpJ) := by
  let j := adjointBetween Jp J i
  let g := j*i
  let a := i*j
  let r := cornerInverseSqrt p g
  let q := gramRangeProjection Jp J i r
  have hsa : Summable (fun k => tc k • (a-a*a)^k) := by
    rw [hflat] at hsE
    exact summable_tc_flatApproximation_right a hsE
  have hpJ' : p*Jp=Jp*pᴴ := by
    calc
      _ = Jp*Jp*p*Jp := by rw [hJp₂, Matrix.one_mul]
      _ = Jp*(Jp*p)*Jp := by simp only [Matrix.mul_assoc]
      _ = Jp*(pᴴ*Jp)*Jp := by rw [hpJ]
      _ = _ := by simp only [Matrix.mul_assoc, hJp₂, Matrix.mul_one]
  have hjp : p*j=j := by
    have hh : pᴴ*iᴴ=iᴴ := by simpa [conjTranspose_mul] using congrArg Matrix.conjTranspose hip
    unfold j adjointBetween
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpJ', Matrix.mul_assoc Jp pᴴ iᴴ, hh]
  have hpg : p*g=g := by
    change p*(j*i)=j*i
    rw [← Matrix.mul_assoc, hjp]
  have hgp : g*p=g := by
    change j*i*p=j*i
    rw [Matrix.mul_assoc, hip]
  have hgJ : gᴴ*Jp=Jp*g := by
    unfold g j adjointBetween
    simp only [conjTranspose_mul, hJp, hJ, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, hJp₂, Matrix.mul_one]
    rw [← Matrix.mul_assoc Jp Jp (iᴴ * (J * i)), hJp₂, Matrix.one_mul]
  let _ : @ContinuousStar (Matrix κ κ R) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar (Matrix κ κ R) (instTopologicalSpaceMatrix) inferInstance)
  obtain ⟨hpr,hrp,hrJ,hrgr⟩ := cornerInverseSqrt_properties p g Jp hp hpg hgp hpJ hgJ hclose
  have hrg : (r*j)*(i*r)=p := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc j i r]
    change r*(g*r)=p
    rw [← Matrix.mul_assoc, hrgr]
  have hq : q*q=q := gramRangeProjection_sq p Jp J i r hrp hrg
  have hqJ : qᴴ*J=J*q := gramRangeProjection_orthogonal Jp J hJp hJp₂ hJ hJJ i r hrJ
  have hfixa : idemFix a = q :=
    gramRangeCorrection_of_summable p Jp J i hp hJp₂ hpJ hip hclose hgfix hsa hsg
  have heq : idemFix (E tflat) = (flatProjectionData q J hq hJ hJJ hqJ).projection := by
    rw [hflat, idemFix_flatApproximation _ hsa]
    change flatApproximation (idemFix a) = (flatProjectionData q J hq hJ hJJ hqJ).projection
    rw [hfixa]
    rfl
  exact classEnd_of_corrected_path J hJ hJJ q hq hqJ _
    (gramRangeIsometry p Jp J hp hJp hJp₂ hpJ hJ hJJ i r hrp hpr hrJ hrg)
    (fun t => idemFix (E t)) hE hEsq hEJ tflat heq t

end Novikov

namespace Novikov

open Matrix HermitianFormData Sampling Filter
open scoped Matrix.Norms.Operator Topology

variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]

theorem classEnd_of_gram_convergence
    (p Jp : Matrix κ κ R) (hp : p*p=p) (hJp : Jpᴴ=Jp) (hJp₂ : Jp*Jp=1)
    (hpJ : pᴴ*Jp=Jp*p)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    (J : ∀ n, Matrix (ι n) (ι n) R) (hJ : ∀ n, (J n)ᴴ=J n) (hJJ : ∀ n, J n*J n=1)
    (i : ∀ n, Matrix (ι n) κ R) (hip : ∀ n, i n*p=i n)
    (E : ∀ n, T → Matrix (FourIndex (ι n)) (FourIndex (ι n)) R)
    (tflat : T)
    (hE : ∀ᶠ n : ℕ in atTop,
      Continuous (fun t => idemFix (E n t)) ∧
      (∀ t, idemFix (E n t)*idemFix (E n t)=idemFix (E n t)) ∧
      (∀ t, (idemFix (E n t))ᴴ * fourPairing (J n) = fourPairing (J n) * idemFix (E n t)) ∧
      E n tflat = flatApproximation (i n * adjointBetween Jp (J n) (i n)) ∧
      Summable (fun k => tc k • (E n tflat - E n tflat * E n tflat)^k))
    (hmoment : Tendsto (fun n => adjointBetween Jp (J n) (i n) * i n) atTop (𝓝 p)) :
    ∀ᶠ n : ℕ in atTop, ∀ t : T,
      ∃ (hpr : idemFix (E n t)*idemFix (E n t)=idemFix (E n t))
        (hjr : (idemFix (E n t))ᴴ * fourPairing (J n) = fourPairing (J n) * idemFix (E n t)),
        Witt.ofData (HermitianFormData.projectionForm (idemFix (E n t)) (fourPairing (J n)) hpr
          (fourPairing_selfAdjoint (J n) (hJ n)) (fourPairing_sq (J n) (hJJ n)) hjr) -
          Witt.ofData (initialProjectionData (J n) (hJ n) (hJJ n)) =
          2 • Witt.ofData (HermitianFormData.projectionForm p Jp hp hJp hJp₂ hpJ) := by
  let g := fun n => adjointBetween Jp (J n) (i n) * i n
  have hpJ' : p*Jp=Jp*pᴴ := by
    calc
      _ = Jp*Jp*p*Jp := by rw [hJp₂, Matrix.one_mul]
      _ = Jp*(Jp*p)*Jp := by simp only [Matrix.mul_assoc]
      _ = Jp*(pᴴ*Jp)*Jp := by rw [hpJ]
      _ = _ := by simp only [Matrix.mul_assoc, hJp₂, Matrix.mul_one]
  have hcorner (n : ℕ) : p*g n=g n ∧ g n*p=g n := by
    let j := adjointBetween Jp (J n) (i n)
    have hjp : p*j=j := by
      have hh : pᴴ*(i n)ᴴ=(i n)ᴴ := by
        simpa [conjTranspose_mul] using congrArg Matrix.conjTranspose (hip n)
      unfold j adjointBetween
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpJ', Matrix.mul_assoc Jp pᴴ (i n)ᴴ, hh]
    change p*(j*i n)=j*i n ∧ j*i n*p=j*i n
    exact ⟨by rw [← Matrix.mul_assoc, hjp], by rw [Matrix.mul_assoc, hip n]⟩
  have hevg := eventually_idemFix_eq_of_tendsto atTop g p hp hmoment hcorner
  filter_upwards [hE,hevg] with n hn hg
  obtain ⟨hcont, hproj, horth, hflat, hsa⟩ := hn
  obtain ⟨hgfix,hclose,hsg⟩ := hg
  intro t
  refine ⟨hproj t, horth t, ?_⟩
  exact classEnd_at_sample p Jp hp hJp hJp₂ hpJ (J n) (hJ n) (hJJ n)
    (i n) (hip n) (E n) hcont hproj horth tflat hflat hclose hgfix hsa hsg t

end Novikov

namespace Novikov

open Matrix HermitianFormData Sampling Filter
open scoped Matrix.Norms.Operator Topology

variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]

theorem classEnd_of_column
    (p Jp : R) (hp : p*p=p) (hJp : star Jp=Jp) (hJp₂ : Jp*Jp=1)
    (hpJ : star p*Jp=Jp*p)
    (X : ℕ → Type*) [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    (zero : ∀ n, X n → Prop) (w : ∀ n, X n → ℝ) (hw : ∀ n x, w n x ≠ 0)
    (deg : ∀ n, X n → ZMod 2) (hz : ∀ n x, zero n x → deg n x=0)
    (c : ∀ n, X n → R) (hzero : ∀ n x, ¬zero n x → c n x=0) (hpc : ∀ n x, p*c n x=c n x)
    (E : ∀ n, T → Matrix (FourIndex (X n × X n)) (FourIndex (X n × X n)) R)
    (tflat : T)
    (hE : ∀ᶠ n : ℕ in atTop,
      Continuous (fun t => idemFix (E n t)) ∧
      (∀ t, idemFix (E n t)*idemFix (E n t)=idemFix (E n t)) ∧
      (∀ t, (idemFix (E n t))ᴴ * fourPairing (Cut.pair (deg n) Jp) =
        fourPairing (Cut.pair (deg n) Jp) * idemFix (E n t)) ∧
      E n tflat = flatApproximation (flatColumn (zero n) (w n) Jp (c n) *
        adjointBetween (scalarUnit Jp) (Cut.pair (deg n) Jp) (flatColumn (zero n) (w n) Jp (c n))) ∧
      Summable (fun k => tc k • (E n tflat - E n tflat * E n tflat)^k))
    (hmoment : Tendsto (fun n => ∑ x, c n x) atTop (𝓝 p)) :
    ∀ᶠ n : ℕ in atTop, ∀ t : T,
      ∃ (hpr : idemFix (E n t)*idemFix (E n t)=idemFix (E n t))
        (hjr : (idemFix (E n t))ᴴ * fourPairing (Cut.pair (deg n) Jp) =
          fourPairing (Cut.pair (deg n) Jp) * idemFix (E n t)),
        Witt.ofData (HermitianFormData.projectionForm (idemFix (E n t)) (fourPairing (Cut.pair (deg n) Jp)) hpr
          (fourPairing_selfAdjoint _ (Cut.pair_star _ hJp))
          (fourPairing_sq _ (Cut.pair_sq _ hJp₂)) hjr) -
          Witt.ofData (initialProjectionData (Cut.pair (deg n) Jp)
            (Cut.pair_star _ hJp) (Cut.pair_sq _ hJp₂)) =
          2 • Witt.ofData (HermitianFormData.projectionForm (scalarUnit p) (scalarUnit Jp)
            (by ext u v; cases u; cases v; simp [scalarUnit, Matrix.mul_apply, hp])
            (by ext u v; simp [scalarUnit,hJp])
            (by ext u v; cases u; cases v; simp [scalarUnit, Matrix.mul_apply, hJp₂])
            (by ext u v; cases u; cases v; simp [scalarUnit, Matrix.mul_apply, hpJ])) := by
  have hp' : scalarUnit p * scalarUnit p = scalarUnit p := by
    ext u v
    cases u; cases v
    simp [scalarUnit, Matrix.mul_apply, hp]
  have hJp' : (scalarUnit Jp)ᴴ = scalarUnit Jp := by ext u v; simp [scalarUnit,hJp]
  have hJp₂' : scalarUnit Jp * scalarUnit Jp = 1 := by
    ext u v
    cases u; cases v
    simp [scalarUnit, Matrix.mul_apply, hJp₂]
  have hpJ' : (scalarUnit p)ᴴ * scalarUnit Jp = scalarUnit Jp * scalarUnit p := by
    ext u v
    cases u; cases v
    simp [scalarUnit, Matrix.mul_apply, hpJ]
  let I := fun n => flatColumn (zero n) (w n) Jp (c n)
  let J := fun n => Cut.pair (deg n) Jp
  have hJ (n : ℕ) : (J n)ᴴ=J n := Cut.pair_star _ hJp
  have hJJ (n : ℕ) : J n*J n=1 := Cut.pair_sq _ hJp₂
  have hip (n : ℕ) : I n*scalarUnit p=I n :=
    flatColumn_corner (zero n) (w n) Jp p (c n) hJp hpJ (hpc n)
  have hm := flatColumn_gram_tendsto X zero w hw deg hz Jp p hp hJp hJp₂ hpJ c hzero hmoment
  exact classEnd_of_gram_convergence (scalarUnit p) (scalarUnit Jp) hp' hJp' hJp₂' hpJ'
    (fun n => X n × X n) J hJ hJJ I hip E tflat hE hm

end Novikov
