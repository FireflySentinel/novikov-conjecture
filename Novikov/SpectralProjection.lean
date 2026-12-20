module

public import Novikov.SpectralCorrection
public import Novikov.WittStableContinuity

@[expose] public section

noncomputable section

open Matrix Filter
open scoped Classical Matrix Matrix.Norms.Operator Topology

namespace Novikov

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  (f : A →ₐ[ℂ] B) (hcont : Continuous f) (hDense : DenseRange f)
  (hUnit : ∀ a,IsUnit (f a) → IsUnit a) (hInjective : Function.Injective f)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def spectralMatrixMap : Matrix ι ι A →ₐ[ℂ] Matrix ι ι B where
  toRingHom := f.toRingHom.mapMatrix
  commutes' c := by
    ext i j
    change f (algebraMap ℂ (Matrix ι ι A) c i j)=algebraMap ℂ (Matrix ι ι B) c i j
    simp only [Matrix.algebraMap_matrix_apply]
    split <;> simp

omit [CompleteSpace A] [CompleteSpace B] in
@[simp] theorem spectralMatrixMap_apply (a : Matrix ι ι A) :
    spectralMatrixMap f a=a.map f := rfl

include hcont in
omit [CompleteSpace A] [CompleteSpace B] in
theorem spectralMatrixMap_continuous : Continuous (spectralMatrixMap (ι:=ι) f) :=
  continuous_matrix (fun i j=>hcont.comp (continuous_apply_apply i j))

include hDense in
omit [CompleteSpace A] [CompleteSpace B] in
theorem spectralMatrixMap_dense : DenseRange (spectralMatrixMap (ι:=ι) f) :=
  DenseRange.piMap fun _=>DenseRange.piMap fun _=>hDense

include hInjective in
omit [CompleteSpace A] [CompleteSpace B] in
theorem spectralMatrixMap_injective : Function.Injective (spectralMatrixMap (ι:=ι) f) := by
  intro a b h
  ext i j
  exact hInjective (congrArg (fun M : Matrix ι ι B=>M i j) h)

include hUnit hDense in
omit [CompleteSpace A] in
theorem spectralMatrixMap_inverseClosed (a : Matrix ι ι A) (ha : IsUnit (spectralMatrixMap f a)) :
    IsUnit a :=
  (Bost.Analytic.isUnit_dense_mapMatrix_iff f.toRingHom hDense hUnit a).mp ha

include hcont hDense hUnit hInjective in
theorem exists_spectral_idempotent_approx (p : Matrix ι ι B) (hp : p*p=p) :
    ∃ q : Matrix ι ι A, q*q=q ∧ ‖p-q.map f‖<1 := by
  let g := spectralMatrixMap (ι:=ι) f
  have hfix : ContinuousAt idemFix p := continuousAt_idemFix (by simp [hp])
  have hnear : ∀ᶠ a in 𝓝 p, ‖p-idemFix a‖<1 := by
    rw [ContinuousAt,idemFix_of_idem hp] at hfix
    filter_upwards [Metric.tendsto_nhds.mp hfix 1 zero_lt_one] with a ha
    simpa only [dist_comm _ p,dist_eq_norm] using ha
  have herr : ∀ᶠ a in 𝓝 p, 4*‖a-a*a‖<1 := by
    have h : Continuous fun a : Matrix ι ι B=>4*‖a-a*a‖ := by fun_prop
    have ht := h.continuousAt (x:=p)
    rw [ContinuousAt,hp,sub_self,norm_zero,mul_zero] at ht
    exact ht (Iio_mem_nhds zero_lt_one)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hnear.and herr)
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp (spectralMatrixMap_dense (ι:=ι) f hDense p) ε hε
  have hab : g a ∈ Metric.ball p ε := by simpa only [Metric.mem_ball,dist_comm] using ha
  obtain ⟨hn,he⟩ := hball hab
  have hmap : g (idemFix a)=idemFix (g a) :=
    map_idemFix_of_inverseClosed g (spectralMatrixMap_inverseClosed f hDense hUnit) (spectralMatrixMap_continuous f hcont) a he
  refine ⟨idemFix a,spectralMatrixMap_injective f hInjective ?_,?_⟩
  · change g (idemFix a*idemFix a)=g (idemFix a)
    rw [map_mul,hmap,idemFix_mul_self he]
  · change ‖p-g (idemFix a)‖<1
    rw [hmap]
    exact hn

end Novikov

namespace Novikov

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [StarRing B] [StarModule ℂ B] [ContinuousStar B]
  (f : A →ₐ[ℂ] B) (hcont : Continuous f) (hDense : DenseRange f)
  (hUnit : ∀ a,IsUnit (f a) → IsUnit a) (hInjective : Function.Injective f)
  (hstar : ∀ a,f (star a)=star (f a))
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def spectralStarMap : A →⋆ₙ+* B where
  __ := f.toRingHom.toNonUnitalRingHom
  map_star' := hstar

def complexHermitianSymmetrize (J a : Matrix ι ι A) : Matrix ι ι A :=
  (1/2:ℂ) • (a+J*aᴴ*J)

omit [CompleteSpace A] [ContinuousStar A] in
theorem complexHermitianSymmetrize_orthogonal (J a : Matrix ι ι A) (hJ : Jᴴ=J) (hJJ : J*J=1) :
    (complexHermitianSymmetrize J a)ᴴ*J=J*complexHermitianSymmetrize J a := by
  simp only [complexHermitianSymmetrize,conjTranspose_smul,star_div₀,star_one,star_ofNat,conjTranspose_add,conjTranspose_mul,
    conjTranspose_conjTranspose,hJ,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add]
  rw [Matrix.mul_assoc J (a*J) J,Matrix.mul_assoc a J J,hJJ,Matrix.mul_one]
  rw [← Matrix.mul_assoc J (J*aᴴ) J,← Matrix.mul_assoc J J aᴴ,hJJ,Matrix.one_mul,add_comm]

omit [CompleteSpace A] [StarModule ℂ A] [ContinuousStar A] in
theorem complexHermitianSymmetrize_fixed (J p : Matrix ι ι A) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p) :
    complexHermitianSymmetrize J p=p := by
  rw [complexHermitianSymmetrize,Matrix.mul_assoc,hpJ,← Matrix.mul_assoc,hJJ,Matrix.one_mul,← two_smul ℂ p,smul_smul]
  norm_num

include hcont hDense hUnit hInjective hstar in
omit [StarModule ℂ B] in
theorem exists_spectral_projection_approx (p : Matrix ι ι B) (J : Matrix ι ι A)
    (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*(J.map f)=(J.map f)*p) :
    ∃ q : Matrix ι ι A, q*q=q ∧ qᴴ*J=J*q ∧ ‖p-q.map f‖<1 := by
  let g := spectralMatrixMap (ι:=ι) f
  let j := J.map f
  let J' := spectralStarMap f hstar
  have hj : jᴴ=j := by
    change (J.map J')ᴴ=J.map J'
    rw [← HermitianFormData.map_conjTranspose,hJ]
  have hjj : j*j=1 := by
    change J.map f*J.map f=1
    rw [← Matrix.map_mul,hJJ,Matrix.map_one _ (map_zero _) (map_one _)]
  let sym := complexHermitianSymmetrize j
  have hsym : Continuous sym := by
    change Continuous (fun a : Matrix ι ι B=>(1/2:ℂ) • (a+j*aᴴ*j))
    fun_prop
  have hsp : sym p=p := complexHermitianSymmetrize_fixed j p hjj hpJ
  have hfix : ContinuousAt idemFix (sym p) := continuousAt_idemFix (by rw [hsp,hp,sub_self,norm_zero,mul_zero]; norm_num)
  have hnear : ∀ᶠ a in 𝓝 p, ‖p-idemFix (sym a)‖<1 := by
    have ht := hfix.comp (hsym.continuousAt : ContinuousAt sym p)
    change Tendsto (fun a=>idemFix (sym a)) (𝓝 p) (𝓝 (idemFix (sym p))) at ht
    rw [hsp,idemFix_of_idem hp] at ht
    filter_upwards [Metric.tendsto_nhds.mp ht 1 zero_lt_one] with a ha
    simpa only [dist_comm _ p,dist_eq_norm] using ha
  have herr : ∀ᶠ a in 𝓝 p, 4*‖sym a-sym a*sym a‖<1 := by
    have h : Continuous (fun a=>4*‖sym a-sym a*sym a‖) :=
      continuous_const.mul ((hsym.sub (hsym.mul hsym)).norm)
    have ht := h.continuousAt (x:=p)
    rw [ContinuousAt,hsp,hp,sub_self,norm_zero,mul_zero] at ht
    exact ht (Iio_mem_nhds zero_lt_one)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hnear.and herr)
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp (spectralMatrixMap_dense (ι:=ι) f hDense p) ε hε
  have hab : g a ∈ Metric.ball p ε := by simpa only [Metric.mem_ball,dist_comm] using ha
  obtain ⟨hn,he⟩ := hball hab
  let b := complexHermitianSymmetrize J a
  have hb : g b=sym (g a) := by
    rw [show b=(1/2:ℂ) • (a+J*aᴴ*J) from rfl,map_smul,map_add,map_mul,map_mul]
    have hStar : g aᴴ=(g a)ᴴ := by
      change aᴴ.map J'=(a.map J')ᴴ
      exact HermitianFormData.map_conjTranspose _ _
    rw [hStar]
    rfl
  have hmap : g (idemFix b)=idemFix (g b) :=
    map_idemFix_of_inverseClosed g (spectralMatrixMap_inverseClosed f hDense hUnit) (spectralMatrixMap_continuous f hcont) b (by rwa [hb])
  let : @ContinuousStar (Matrix ι ι A) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar (Matrix ι ι A) instTopologicalSpaceMatrix inferInstance)
  refine ⟨idemFix b,spectralMatrixMap_injective f hInjective ?_,?_,?_⟩
  · change g (idemFix b*idemFix b)=g (idemFix b)
    rw [map_mul,hmap,hb,idemFix_mul_self he]
  · exact star_idemFix_intertwine (complexHermitianSymmetrize_orthogonal J a hJ hJJ)
  · change ‖p-g (idemFix b)‖<1
    rw [hmap,hb]
    exact hn

end Novikov
