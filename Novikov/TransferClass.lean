module

public import Novikov.SamplingBlockBridge
public import Novikov.FlatSampleRange

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Matrix HermitianFormData Filter
open scoped Matrix.Norms.Operator Topology

variable {R S d : Type*} [NormedRing R] [StarRing R] [Fintype S] [DecidableEq S]
  [Fintype d] [DecidableEq d]

omit [StarRing R] [DecidableEq S] [DecidableEq d] in
theorem continuous_rearrangeFour :
    Continuous (rearrangeFour (R := R) (S := S) (d := d)) := by
  apply continuous_matrix
  intro i j
  apply continuous_matrix
  intro r s
  change Continuous fun a : Matrix S S (Matrix (FourIndex d) (FourIndex d) R) =>
    a ((fourSplit S d).symm (sampleSplit S d (i,r))).1
      ((fourSplit S d).symm (sampleSplit S d (j,s))).1
      ((fourSplit S d).symm (sampleSplit S d (i,r))).2
      ((fourSplit S d).symm (sampleSplit S d (j,s))).2
  fun_prop

omit [StarRing R] in
theorem rearrangeFour_initial :
    rearrangeFour (initialRaw (R := R) (S := S) (d := d)) = fromBlocks 0 0 0 1 := by
  classical
  ext x y i j
  change (initialRaw (R := R) (S := S) (d := d))
    ((fourSplit S d).symm (sampleSplit S d (x,i))).1
    ((fourSplit S d).symm (sampleSplit S d (y,j))).1
    ((fourSplit S d).symm (sampleSplit S d (x,i))).2
    ((fourSplit S d).symm (sampleSplit S d (y,j))).2 =
    (fromBlocks 0 0 0 (1 : Matrix S S (Matrix d d R)) :
      Matrix (FourIndex S) (FourIndex S) (Matrix d d R)) x y i j
  rcases x with ((x | x) | x) | x <;> rcases y with ((y | y) | y) | y <;>
    by_cases h : x=y <;>
    simp [sampleSplit,initialRaw,Matrix.one_apply,h]

theorem flatten_scalarProjectionClass
    (p J : Matrix d d R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (ho : pᴴ*J=J*p) :
    Witt.flatten R d (Witt.ofData (HermitianFormData.projectionForm (scalarUnit p) (scalarUnit J)
      (by ext i j; cases i; cases j; simp [scalarUnit,Matrix.mul_apply,hp])
      (by apply Matrix.ext; intro _i _j; exact hJ)
      (by ext i j; cases i; cases j; simp [scalarUnit,Matrix.mul_apply,hJJ])
      (by apply Matrix.ext; intro i j; simp only [scalarUnit,Matrix.mul_apply,Fintype.sum_unique,Matrix.of_apply,conjTranspose_apply]; exact ho))) =
      Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ ho) := by
  rw [Witt.flatten_ofData]
  let a := HermitianFormData.projectionForm (scalarUnit p) (scalarUnit J)
    (by ext i j; cases i; cases j; simp [scalarUnit,Matrix.mul_apply,hp])
    (by apply Matrix.ext; intro i j; exact hJ)
    (by ext i j; cases i; cases j; simp [scalarUnit,Matrix.mul_apply,hJJ])
    (by apply Matrix.ext; intro i j; simp only [scalarUnit,Matrix.mul_apply,Fintype.sum_unique,Matrix.of_apply,conjTranspose_apply]; exact ho)
  let e : Unit × d ≃ d := Equiv.uniqueProd d Unit
  have h : a.flatten.reindex e = HermitianFormData.projectionForm p J hp hJ hJJ ho := by
    apply HermitianFormData.ext'
    · ext i j; rfl
    · ext i j; change (scalarUnit J * scalarUnit p) () () i j = _
      simp [scalarUnit,Matrix.mul_apply,HermitianFormData.projectionForm]
    · ext i j; change (scalarUnit p * scalarUnit J) () () i j = _
      simp [scalarUnit,Matrix.mul_apply,HermitianFormData.projectionForm]
  rw [← h,Witt.ofData_reindex]

end Novikov.Sampling

namespace Novikov.Sampling

open Matrix HermitianFormData Filter
open scoped Matrix.Norms.Operator Topology

variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]

local instance transferClassMatrixComplete : CompleteSpace (Matrix d d R) :=
  inferInstanceAs (CompleteSpace (d → d → R))

local instance transferClassMatrixContinuousStar : @ContinuousStar (Matrix d d R)
    (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
      (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
  inferInstanceAs (@ContinuousStar (Matrix d d R) instTopologicalSpaceMatrix inferInstance)

theorem classEnd_block
    (p Jp : Matrix d d R) (hp : p*p=p) (hJp : Jpᴴ=Jp) (hJp₂ : Jp*Jp=1)
    (hpJ : pᴴ*Jp=Jp*p)
    (X : ℕ → Type*) [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    (zero : ∀ n, X n → Prop) (w : ∀ n, X n → ℝ) (hw : ∀ n x, w n x ≠ 0)
    (deg : ∀ n, X n → ZMod 2) (hz : ∀ n x, zero n x → deg n x=0)
    (c : ∀ n, X n → Matrix d d R)
    (hzero : ∀ n x, ¬zero n x → c n x=0) (hpc : ∀ n x, p*c n x=c n x)
    (E : ∀ n, T → Matrix (X n × X n) (X n × X n)
      (Matrix (FourIndex d) (FourIndex d) R))
    (tflat : T)
    (hE : ∀ᶠ n : ℕ in atTop,
      Continuous (E n) ∧
      (∀ t, 4*domNorm (E n t-E n t*E n t)<1) ∧
      (∀ t, star (E n t) * Cut.pair (deg n) (fourPairing Jp) =
        Cut.pair (deg n) (fourPairing Jp)*E n t) ∧
      rearrangeFour (E n tflat) = flatApproximation (sampledFlatR (zero n) (w n) Jp (c n)))
    (hmoment : Tendsto (fun n => ∑ x, c n x) atTop (𝓝 p)) :
    ∀ᶠ n : ℕ in atTop, ∀ t : T,
      ∃ (hd : 4*domNorm (E n t-E n t*E n t)<1)
        (horth : star (E n t) * Cut.pair (deg n) (fourPairing Jp) =
          Cut.pair (deg n) (fourPairing Jp)*E n t)
        (hinit : (initialRaw (R := R) (S := X n × X n) (d := d))^2=initialRaw)
        (hinitO : star (initialRaw (R := R) (S := X n × X n) (d := d)) * Cut.pair (deg n) (fourPairing Jp) =
          Cut.pair (deg n) (fourPairing Jp) * initialRaw),
        correctedClass (E n t) (Cut.pair (deg n) (fourPairing Jp)) hd
          (Cut.pair_star _ (fourPairing_selfAdjoint _ hJp))
          (Cut.pair_sq _ (fourPairing_sq _ hJp₂)) horth -
          blockClass initialRaw (Cut.pair (deg n) (fourPairing Jp)) (by simpa [pow_two] using hinit)
            (Cut.pair_star _ (fourPairing_selfAdjoint _ hJp))
            (Cut.pair_sq _ (fourPairing_sq _ hJp₂)) hinitO =
          2 • Witt.ofData (HermitianFormData.projectionForm p Jp hp hJp hJp₂ hpJ) := by
  let J n := Cut.pair (deg n) (fourPairing Jp)
  let J' n := Cut.pair (deg n) Jp
  let E' := fun n t => rearrangeFour (E n t)
  have hJ (n : ℕ) : star (J n)=J n := Cut.pair_star _ (fourPairing_selfAdjoint _ hJp)
  have hJJ (n : ℕ) : J n*J n=1 := Cut.pair_sq _ (fourPairing_sq _ hJp₂)
  have hJ' (n : ℕ) : (J' n)ᴴ=J' n := Cut.pair_star _ hJp
  have hJJ' (n : ℕ) : J' n * J' n=1 := Cut.pair_sq _ hJp₂
  have hpairs (n : ℕ) : rearrangeFour (J n)=fourPairing (J' n) :=
    rearrangeFour_pairing _ _
  have hmap (n : ℕ) (t : T) (hd : 4*domNorm (E n t-E n t*E n t)<1) :
      rearrangeFour (idemFix (E n t)) = idemFix (E' n t) := by
    have hs := (summable_norm_of_domNorm (summable_domNorm_tc hd)).of_norm
    let e := rearrangeFour (R := R) (S := X n × X n) (d := d)
    have hc : Continuous e.toRingHom := continuous_rearrangeFour
    exact idemFix_map e.toRingHom hc _ hs
  have hE' : ∀ᶠ n : ℕ in atTop,
      Continuous (fun t => idemFix (E' n t)) ∧
      (∀ t, idemFix (E' n t)*idemFix (E' n t)=idemFix (E' n t)) ∧
      (∀ t, (idemFix (E' n t))ᴴ * fourPairing (J' n) =
        fourPairing (J' n) * idemFix (E' n t)) ∧
      E' n tflat = flatApproximation (flatColumn (zero n) (w n) Jp (c n) *
        adjointBetween (scalarUnit Jp) (J' n) (flatColumn (zero n) (w n) Jp (c n))) ∧
      Summable (fun k => tc k • (E' n tflat-E' n tflat*E' n tflat)^k) := by
    filter_upwards [hE] with n hn
    obtain ⟨hcont,hdef,horth,hflat⟩ := hn
    have hflat' : E' n tflat = flatApproximation (flatColumn (zero n) (w n) Jp (c n) *
        adjointBetween (scalarUnit Jp) (J' n) (flatColumn (zero n) (w n) Jp (c n))) := by
      rw [show E' n tflat = rearrangeFour (E n tflat) from rfl,hflat,
        sampledFlatR_factor (zero n) (w n) (deg n) (hz n) Jp hJp hJp₂ (c n) (hzero n)]
    refine ⟨?_,?_,?_,hflat',?_⟩
    · have he : (fun t => idemFix (E' n t)) = fun t => rearrangeFour (idemFix (E n t)) :=
        funext fun t => (hmap n t (hdef t)).symm
      rw [he]
      exact continuous_rearrangeFour.comp (continuous_idemFix_domNorm hcont hdef)
    · intro t
      rw [← hmap n t (hdef t),← map_mul,idemFix_mul_self_of_domNorm (hdef t)]
    · intro t
      rw [← hmap n t (hdef t),← hpairs,← rearrangeFour_star,← map_mul,← map_mul]
      exact congrArg rearrangeFour (block_idemFix_adjoint (horth t))
    · have hs := (summable_norm_of_domNorm (summable_domNorm_tc (hdef tflat))).of_norm
      exact (hs.hasSum.map rearrangeFour.toAddMonoidHom continuous_rearrangeFour).summable.congr
        (fun k => by simp [E'])
  have H := Novikov.classEnd_of_column p Jp hp hJp hJp₂ hpJ X zero w hw deg hz c hzero hpc E' tflat hE' hmoment
  filter_upwards [hE,H] with n hn hh
  intro t
  obtain ⟨hcont,hdef,horth,hflat⟩ := hn
  let E₀ : Matrix (X n × X n) (X n × X n) (Matrix (FourIndex d) (FourIndex d) R) := initialRaw
  have hE₀e : rearrangeFour E₀ = (initialProjectionData (J' n) (hJ' n) (hJJ' n)).projection := by
    rw [rearrangeFour_initial]
    simp [initialProjectionData,orthogonalSum,negative,zeroForm,HermitianFormData.projectionForm,fromBlocks_zero]
  have hE₀sq : E₀*E₀=E₀ := by
    apply rearrangeFour.injective
    rw [map_mul,hE₀e,(initialProjectionData _ _ _).projection_sq]
  have hE₀O : star E₀*J n=J n*E₀ := by
    apply rearrangeFour.injective
    rw [map_mul,map_mul]
    change rearrangeFour E₀ᴴ * rearrangeFour (J n) = _
    rw [rearrangeFour_star,hE₀e,hpairs]
    exact initialProjection_orthogonal (J' n) (hJ' n) (hJJ' n)
  refine ⟨hdef t,horth t,by simpa [pow_two] using hE₀sq,hE₀O,?_⟩
  change correctedClass (E n t) (J n) (hdef t) (hJ n) (hJJ n) (horth t) -
    blockClass E₀ (J n) hE₀sq (hJ n) (hJJ n) hE₀O = _
  rw [correctedClass_eq_blockClass]
  rw [blockClass_rearrangeFour,blockClass_rearrangeFour]
  obtain ⟨hq,hqJ,Ht⟩ := hh t
  have he : rearrangeFour (idemFix (E n t))=idemFix (E' n t) := hmap n t (hdef t)
  have hproj : Witt.ofData
      (HermitianFormData.projectionForm (rearrangeFour (idemFix (E n t))) (rearrangeFour (J n))
        (by rw [← map_mul,idemFix_mul_self_of_domNorm (hdef t)])
        (by rw [← rearrangeFour_star]; exact congrArg rearrangeFour (hJ n))
        (by rw [← map_mul,hJJ,map_one])
        (by rw [← rearrangeFour_star,← map_mul,← map_mul]; exact congrArg rearrangeFour (block_idemFix_adjoint (horth t)))) =
      Witt.ofData (HermitianFormData.projectionForm (idemFix (E' n t)) (fourPairing (J' n)) hq
        (fourPairing_selfAdjoint _ (hJ' n)) (fourPairing_sq _ (hJJ' n)) hqJ) := by
    congr 1
    apply HermitianFormData.ext' <;> simp [HermitianFormData.projectionForm,he,hpairs]
  have hinit : Witt.ofData (HermitianFormData.projectionForm (rearrangeFour E₀) (rearrangeFour (J n))
      (by rw [← map_mul,hE₀sq]) (by rw [← rearrangeFour_star]; exact congrArg rearrangeFour (hJ n))
      (by rw [← map_mul,hJJ,map_one])
      (by rw [← rearrangeFour_star,← map_mul,← map_mul]; exact congrArg rearrangeFour hE₀O)) =
      Witt.ofData (initialProjectionData (J' n) (hJ' n) (hJJ' n)) := by
    congr 1
    apply HermitianFormData.ext' <;>
      simp [HermitianFormData.projectionForm,hE₀e,hpairs,initialProjectionData,fourPairing,
        orthogonalSum,negative,zeroForm,fromBlocks_multiply]
  rw [hproj,hinit,← map_sub,Ht,map_nsmul,flatten_scalarProjectionClass]

end Novikov.Sampling
