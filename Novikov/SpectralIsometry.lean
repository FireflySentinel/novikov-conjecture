module

public import Novikov.SpectralProjection
public import Novikov.SpectralPolar

@[expose] public section

noncomputable section

open Matrix Filter
open scoped Classical Matrix Matrix.Norms.Operator Topology

namespace Novikov

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [StarRing B] [StarModule ℂ B] [ContinuousStar B]
  (f : A →ₐ[ℂ] B) (hcont : Continuous f) (hDense : DenseRange f)
  (hUnit : ∀ a,IsUnit (f a) → IsUnit a) (hInjective : Function.Injective f)
  (hstar : ∀ a,f (star a)=star (f a))
  {ι : Type*} [Fintype ι] [DecidableEq ι]

include hDense hUnit hstar in
omit [StarModule ℂ B] in
theorem exists_spectral_projection_isometry (P Q J : Matrix ι ι A) (w : Matrix ι ι B)
    (hP : P*P=P) (hQ : Q*Q=Q) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hPJ : Pᴴ*J=J*P) (hQJ : Qᴴ*J=J*Q)
    (hw : Q.map f*w*P.map f=w)
    (hwp : relativeAdjoint (J.map f) w*w=P.map f)
    (hwq : w*relativeAdjoint (J.map f) w=Q.map f) :
    ∃ u v : Matrix ι ι A, Q*u*P=u ∧ P*v*Q=v ∧ v*u=P ∧ u*v=Q ∧ uᴴ*J=J*v := by
  let p := P.map f
  let q := Q.map f
  let j := J.map f
  let g := spectralMatrixMap (ι:=ι) f
  let : @ContinuousStar (Matrix ι ι B) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar (Matrix ι ι B) instTopologicalSpaceMatrix inferInstance)
  let c := fun a : Matrix ι ι B=>q*a*p
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hcw : c w=w := hw
  have hadj : Continuous (relativeAdjoint j) := by unfold relativeAdjoint; fun_prop
  have hcp : Continuous fun a=>‖p-relativeAdjoint j (c a)*c a‖ :=
    (continuous_const.sub ((hadj.comp hc).mul hc)).norm
  have hcq : Continuous fun a=>‖q-c a*relativeAdjoint j (c a)‖ :=
    (continuous_const.sub (hc.mul (hadj.comp hc))).norm
  have he₁ : ∀ᶠ a in 𝓝 w,‖p-relativeAdjoint j (c a)*c a‖<1 := by
    have ht := hcp.continuousAt (x:=w)
    rw [ContinuousAt,hcw,hwp,sub_self,norm_zero] at ht
    exact ht (Iio_mem_nhds zero_lt_one)
  have he₂ : ∀ᶠ a in 𝓝 w,‖q-c a*relativeAdjoint j (c a)‖<1 := by
    have ht := hcq.continuousAt (x:=w)
    rw [ContinuousAt,hcw,hwq,sub_self,norm_zero] at ht
    exact ht (Iio_mem_nhds zero_lt_one)
  obtain ⟨ε,hε,ht⟩ := Metric.mem_nhds_iff.mp (he₁.and he₂)
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp (spectralMatrixMap_dense (ι:=ι) f hDense w) ε hε
  have ha' : g a∈Metric.ball w ε := by simpa only [Metric.mem_ball,dist_comm] using ha
  obtain ⟨ha₁,ha₂⟩ := ht ha'
  let W := Q*a*P
  have hwc : Q*W*P=W := by
    dsimp [W]
    rw [← mul_assoc,← mul_assoc Q Q a,hQ,mul_assoc (Q*a) P P,hP]
  have hmapW : g W=c (g a) := by simp [W,c,g,Matrix.map_mul,p,q]
  have hmapAdj : g (relativeAdjoint J W)=relativeAdjoint j (g W) := by
    have hStar : g (star W)=star (g W) := by
      change Wᴴ.map (spectralStarMap f hstar)=(W.map (spectralStarMap f hstar))ᴴ
      exact HermitianFormData.map_conjTranspose _ _
    simp only [relativeAdjoint,map_mul,hStar]
    rfl
  have hnp : ‖g (P-relativeAdjoint J W*W)‖<1 := by
    rw [map_sub,map_mul,hmapAdj,hmapW]
    exact ha₁
  have hnq : ‖g (Q-W*relativeAdjoint J W)‖<1 := by
    rw [map_sub,map_mul,hmapAdj,hmapW]
    exact ha₂
  let : @ContinuousStar (Matrix ι ι A) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar (Matrix ι ι A) instTopologicalSpaceMatrix inferInstance)
  exact spectralPolar_corner_isometry g (spectralMatrixMap_inverseClosed f hDense hUnit)
    J P Q W hJ hJJ hP hQ hPJ hQJ hwc hnp hnq

end Novikov

namespace Novikov

open HermitianFormData

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [StarRing B] [StarModule ℂ B] [ContinuousStar B]
  (f : A →ₐ[ℂ] B) (hDense : DenseRange f) (hUnit : ∀ a,IsUnit (f a) → IsUnit a)
  (hstar : ∀ a,f (star a)=star (f a))
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

include hDense hUnit in
omit [StarModule ℂ B] in
theorem exists_spectral_form_isometry (a : HermitianFormData A ι) (b : HermitianFormData A κ)
    (h : (a.map (spectralStarMap f hstar)).Isometry (b.map (spectralStarMap f hstar))) :
    Nonempty (a.Isometry b) := by
  let : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A
  let : StarModule ℝ A := ⟨fun r a=>by change star ((r:ℂ) • a)=(↑(star r):ℂ) • star a; simp⟩
  obtain ⟨P,Q,hP,hQ,hPJ,hQJ,⟨ha⟩,⟨hb⟩⟩ := exists_common_projection a b
  let η := ((ι⊕ι)⊕(κ⊕κ))
  let J : Matrix η η A := commonPairing
  have hJ : Jᴴ=J := commonPairing_selfAdjoint
  have hJJ : J*J=1 := commonPairing_sq
  let g := spectralStarMap f hstar
  let p := P.map g
  let q := Q.map g
  let j := J.map g
  have hp : p*p=p := by simpa only [p,Matrix.map_mul] using congrArg (fun M=>M.map g) hP
  have hq : q*q=q := by simpa only [q,Matrix.map_mul] using congrArg (fun M=>M.map g) hQ
  have hj : jᴴ=j := by simpa only [j,HermitianFormData.map_conjTranspose] using congrArg (fun M=>M.map g) hJ
  have hjj : j*j=1 := by simpa only [j,Matrix.map_mul,Matrix.map_one _ (map_zero g) (show g 1=1 from map_one f)] using congrArg (fun M=>M.map g) hJJ
  have hpj : pᴴ*j=j*p := by simpa only [p,j,Matrix.map_mul,HermitianFormData.map_conjTranspose] using congrArg (fun M=>M.map g) hPJ
  have hqj : qᴴ*j=j*q := by simpa only [q,j,Matrix.map_mul,HermitianFormData.map_conjTranspose] using congrArg (fun M=>M.map g) hQJ
  have haMap := ha.map g
  rw [map_projectionForm g (map_one f) P J hP hJ hJJ hPJ] at haMap
  have hbMap := hb.map g
  rw [map_projectionForm g (map_one f) Q J hQ hJ hJJ hQJ] at hbMap
  let iso := (haMap.symm.trans h).trans hbMap
  have hr : relativeAdjoint j iso.forward=iso.backward := isometry_relative_adjoint hp hq hj hjj hpj hqj iso
  have hw₁ : relativeAdjoint j iso.forward*iso.forward=p := by rw [hr]; exact iso.backward_forward
  have hw₂ : iso.forward*relativeAdjoint j iso.forward=q := by rw [hr]; exact iso.forward_backward
  obtain ⟨u,v,hu,hv,hvu,huv,huJ⟩ := exists_spectral_projection_isometry f hDense hUnit hstar P Q J iso.forward
    hP hQ hJ hJJ hPJ hQJ iso.forward_corner hw₁ hw₂
  have isoJ : (projectionForm P J hP hJ hJJ hPJ).Isometry (projectionForm Q J hQ hJ hJJ hQJ) := by
    refine ⟨u,v,hu,hv,hvu,huv,?_⟩
    change uᴴ*(J*Q)*u=J*P
    have hQU : Q*u=u := by rw [← huv,mul_assoc,hvu]; calc
      u*P=Q*u*P*P := by rw [hu]
      _=u := by rw [Matrix.mul_assoc,hP,hu]
    calc
      uᴴ*(J*Q)*u=(uᴴ*J)*(Q*u) := by simp only [Matrix.mul_assoc]
      _=J*P := by rw [hQU,huJ,Matrix.mul_assoc,hvu]
  exact ⟨(ha.trans isoJ).trans hb.symm⟩

end Novikov
