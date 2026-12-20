module

public import Novikov.SpectralIsometry
public import Novikov.WittEquiv

@[expose] public section

noncomputable section

open Matrix Filter
open scoped Classical Matrix Matrix.Norms.Operator TensorProduct

namespace Novikov

open HermitianFormData

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [StarRing B] [StarModule ℂ B] [ContinuousStar B]
  (f : A →ₐ[ℂ] B) (hcont : Continuous f) (hDense : DenseRange f)
  (hUnit : ∀ a,IsUnit (f a) → IsUnit a) (hInjective : Function.Injective f)
  (hstar : ∀ a,f (star a)=star (f a))

include hcont hDense hUnit hInjective in
theorem spectralWitt_surjective : Function.Surjective (Witt.map (spectralStarMap f hstar)) := by
  let : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B
  let : StarModule ℝ B := ⟨fun r a=>by change star ((r:ℂ) • a)=(↑(star r):ℂ) • star a; simp⟩
  intro x
  obtain ⟨b,rfl⟩ := Witt.exists_form x
  obtain ⟨p,hp,hpJ,⟨hi⟩⟩ := b.data.exists_freeProjection
  let J : Matrix (Fin b.size⊕Fin b.size) (Fin b.size⊕Fin b.size) A := freeHyperbolicPairing
  let g := spectralStarMap f hstar
  have hmapJ : J.map f=freeHyperbolicPairing := map_freeHyperbolicPairing g (map_one f)
  have hpJ' : pᴴ*(J.map f)=(J.map f)*p := by rwa [hmapJ]
  obtain ⟨q,hq,hqJ,hn⟩ := exists_spectral_projection_approx f hcont hDense hUnit hInjective hstar p J hp
    freeHyperbolicPairing_star freeHyperbolicPairing_sq hpJ'
  let a := projectionForm q J hq freeHyperbolicPairing_star freeHyperbolicPairing_sq hqJ
  refine ⟨Witt.ofData a,?_⟩
  rw [Witt.map_ofData]
  have hmapJg : J.map g=freeHyperbolicPairing := hmapJ
  have hq' : q.map g*q.map g=q.map g := by rw [← Matrix.map_mul,hq]
  have HQ : (q.map g)ᴴ*freeHyperbolicPairing=freeHyperbolicPairing*q.map g := by
    rw [← hmapJg,← HermitianFormData.map_conjTranspose,← Matrix.map_mul,← Matrix.map_mul,hqJ]
  have he : a.map g=projectionForm (q.map g) freeHyperbolicPairing hq' freeHyperbolicPairing_star freeHyperbolicPairing_sq HQ := by
    apply HermitianFormData.ext'
    · rfl
    · change (J*q).map g=_
      rw [Matrix.map_mul,hmapJg]
      rfl
    · change (q*J).map g=_
      rw [Matrix.map_mul,hmapJg]
      rfl
  rw [he,← projectionForm_eq_of_close p (q.map g) freeHyperbolicPairing hp hq' freeHyperbolicPairing_star
    freeHyperbolicPairing_sq hpJ HQ hn,← Witt.ofData_fin b]
  exact (Witt.ofData_isometry _ _ hi).symm

include hcont hDense hUnit hInjective in
theorem spectralWitt_injective : Function.Injective (Witt.map (spectralStarMap f hstar)) := by
  let : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B
  let : StarModule ℝ B := ⟨fun r a=>by change star ((r:ℂ) • a)=(↑(star r):ℂ) • star a; simp⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let g := spectralStarMap f hstar
  obtain ⟨a,rfl⟩ := Witt.exists_form x
  have ha0 : Witt.of (a.map g)=0 := by rwa [← Witt.map_of]
  obtain ⟨H,K,⟨iso⟩⟩ := Witt.exists_hyperbolic_stabilization (a.map g) ha0
  obtain ⟨p,hp,hnp⟩ := exists_spectral_idempotent_approx f hcont hDense hUnit hInjective H.projection H.projection_sq
  obtain ⟨q,hq,hnq⟩ := exists_spectral_idempotent_approx f hcont hDense hUnit hInjective K.projection K.projection_sq
  have hp' : p.map g*p.map g=p.map g := by rw [← Matrix.map_mul,hp]
  have hq' : q.map g*q.map g=q.map g := by rw [← Matrix.map_mul,hq]
  obtain ⟨u,v,hu,hv,hvu,huv⟩ := close_idempotents_projective_equiv H.projection_sq hp' hnp
  obtain ⟨u',v',hu',hv',hvu',huv'⟩ := close_idempotents_projective_equiv K.projection_sq hq' hnq
  let P : HyperbolicWitness A := ⟨H.size,p,hp⟩
  let Q : HyperbolicWitness A := ⟨K.size,q,hq⟩
  have hHP : H.data.Isometry (P.data.map g) := by
    unfold HyperbolicWitness.data
    rw [map_hyperbolic]
    exact hyperbolicOfProjectiveEquiv H.projection (p.map g) H.projection_sq hp' u v hu hv hvu huv
  have hKQ : K.data.Isometry (Q.data.map g) := by
    unfold HyperbolicWitness.data
    rw [map_hyperbolic]
    exact hyperbolicOfProjectiveEquiv K.projection (q.map g) K.projection_sq hq' u' v' hu' hv' hvu' huv'
  have hi : ((a.data.orthogonalSum P.data).map g).Isometry (Q.data.map g) := by
    rw [map_orthogonalSum]
    exact (((HermitianFormData.Isometry.refl _).orthogonalSum hHP.symm).trans iso).trans hKQ
  obtain ⟨isom⟩ := exists_spectral_form_isometry f hDense hUnit hstar (a.data.orthogonalSum P.data) Q.data hi
  have hzero := Witt.ofData_isometry _ _ isom
  rw [Witt.ofData_sum,HyperbolicWitness.data,HyperbolicWitness.data,Witt.ofData_hyperbolic,Witt.ofData_hyperbolic,add_zero] at hzero
  rwa [Witt.ofData_fin] at hzero

def spectralWittEquiv : Witt A ≃+ Witt B :=
  AddEquiv.ofBijective (Witt.map (spectralStarMap f hstar))
    ⟨spectralWitt_injective f hcont hDense hUnit hInjective hstar,
      spectralWitt_surjective f hcont hDense hUnit hInjective hstar⟩

def spectralRationalWittEquiv : RationalWitt A ≃+ RationalWitt B :=
  (TensorProduct.congr (LinearEquiv.refl ℤ ℚ)
    (spectralWittEquiv f hcont hDense hUnit hInjective hstar).toIntLinearEquiv).toAddEquiv

theorem spectralRationalWittEquiv_apply (x : RationalWitt A) :
    spectralRationalWittEquiv f hcont hDense hUnit hInjective hstar x=
      RationalWitt.map (spectralStarMap f hstar) x := by
  rfl

end Novikov
