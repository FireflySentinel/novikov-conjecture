module

public import Novikov.BottClutchTransport

@[expose] public section

noncomputable section

open scoped Classical unitInterval
open Matrix

namespace Novikov.BottIndex

section Algebra

variable {D : Type*} [NormedRing D]

theorem projectedUnitary_mul (u v p : D) (hp : p*p=p)
    (_hu : Commute u p) (hv : Commute v p) :
    projectedUnitary u p*projectedUnitary v p=projectedUnitary (u*v) p := by
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have hq : (1-p)*(1-p)=1-p := by simp [sub_mul,mul_sub,hp]
  have hvq : Commute v (1-p) := (Commute.one_right v).sub_right hv
  have h₁ : (u*p)*(v*p)=(u*v)*p := by
    rw [mul_assoc,← mul_assoc p v p,← hv.eq,mul_assoc v,hp,← mul_assoc]
  have h₂ : (u*p)*(1-p)=0 := by rw [mul_assoc,hpq,mul_zero]
  have h₃ : (1-p)*(v*p)=0 := by rw [← mul_assoc,← hvq.eq,mul_assoc,hqp,mul_zero]
  unfold projectedUnitary
  rw [add_sub_assoc,add_sub_assoc,add_sub_assoc]
  rw [mul_add,add_mul,add_mul,h₁,h₂,h₃,hq,add_zero,zero_add]

end Algebra

section Compare

variable {Z D : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [StarRing D] [StarModule ℝ D] [ContinuousStar D]

theorem projectedUnitary_path_compare (P : D) (hP : P*P=P)
    (J : D) (hJ : star J=J) (hJJ : J*J=1) (hPJ : star P*J=J*P)
    (f : C(I × (I × Z),D)) (hf : ∀ w,f w*f w=f w)
    (hfJ : ∀ w,star (f w)*J=J*f w)
    (hbottom : ∀ s z,f (s,0,z)=P) (htop : ∀ s z,f (s,1,z)=P)
    (U₀ V₀ U₁ V₁ : C(I × Z,D))
    (hUV₀ : ∀ w,U₀ w*V₀ w=1 ∧ V₀ w*U₀ w=1)
    (hUV₁ : ∀ w,U₁ w*V₁ w=1 ∧ V₁ w*U₁ w=1)
    (hU₀ : ∀ w,U₀ w*P=f (0,w)*U₀ w)
    (hU₁ : ∀ w,U₁ w*P=f (1,w)*U₁ w)
    (hUJ₀ : ∀ w,star (U₀ w)*J*U₀ w=J)
    (hUJ₁ : ∀ w,star (U₁ w)*J*U₁ w=J)
    (hU₀₀ : ∀ z,U₀ (0,z)=1) (hU₁₀ : ∀ z,U₁ (0,z)=1) :
    ∃ T S : C(I × Z,D),
      (∀ w,T w*S w=1 ∧ S w*T w=1) ∧
      (∀ w,star (T w)*J=J*S w) ∧
      (∀ z,T (0,z)=projectedUnitary (U₁ (1,z)) P) ∧
      (∀ z,T (1,z)=projectedUnitary (U₀ (1,z)) P) := by
  obtain ⟨W,W',hWW',hW,hWJ,hW₀,hWconst⟩ := exists_hermitian_projection_transport f hf J hfJ
  let u : C(I × Z,D) :=
    ⟨fun w => V₁ w*W (1,w)*U₀ w,
      (V₁.continuous.mul (W.continuous.comp (continuous_const.prodMk continuous_id))).mul U₀.continuous⟩
  let v : C(I × Z,D) :=
    ⟨fun w => V₀ w*W' (1,w)*U₁ w,
      (V₀.continuous.mul (W'.continuous.comp (continuous_const.prodMk continuous_id))).mul U₁.continuous⟩
  have huv (w : I × Z) : u w*v w=1 ∧ v w*u w=1 := by
    constructor
    · change (V₁ w*W (1,w)*U₀ w)*(V₀ w*W' (1,w)*U₁ w)=1
      calc
        _ = V₁ w*(W (1,w)*(U₀ w*V₀ w)*W' (1,w))*U₁ w := by noncomm_ring
        _ = 1 := by rw [(hUV₀ w).1,mul_one,(hWW' (1,w)).1,mul_one,(hUV₁ w).2]
    · change (V₀ w*W' (1,w)*U₁ w)*(V₁ w*W (1,w)*U₀ w)=1
      calc
        _ = V₀ w*(W' (1,w)*(U₁ w*V₁ w)*W (1,w))*U₀ w := by noncomm_ring
        _ = 1 := by rw [(hUV₁ w).1,mul_one,(hWW' (1,w)).2,mul_one,(hUV₀ w).2]
  have hVJ (w : I × Z) : star (V₁ w)*J*V₁ w=J := by
    calc
      _ = star (V₁ w)*(star (U₁ w)*J*U₁ w)*V₁ w := by rw [hUJ₁]
      _ = star (U₁ w*V₁ w)*J*(U₁ w*V₁ w) := by rw [star_mul]; noncomm_ring
      _ = J := by rw [(hUV₁ w).1,star_one,one_mul,mul_one]
  have huJ (w : I × Z) : star (u w)*J*u w=J := by
    change star (V₁ w*W (1,w)*U₀ w)*J*(V₁ w*W (1,w)*U₀ w)=J
    rw [star_mul,star_mul]
    calc
      _ = star (U₀ w)*(star (W (1,w))*(star (V₁ w)*J*V₁ w)*W (1,w))*U₀ w := by noncomm_ring
      _ = J := by rw [hVJ,hWJ,hUJ₀]
  have huP (w : I × Z) : Commute (u w) P := by
    change V₁ w*W (1,w)*U₀ w*P=P*(V₁ w*W (1,w)*U₀ w)
    have hv₁ : V₁ w*f (1,w)=P*V₁ w := by
      calc
        _ = V₁ w*f (1,w)*(U₁ w*V₁ w) := by rw [(hUV₁ w).1,mul_one]
        _ = V₁ w*(f (1,w)*U₁ w)*V₁ w := by noncomm_ring
        _ = V₁ w*(U₁ w*P)*V₁ w := by rw [hU₁]
        _ = (V₁ w*U₁ w)*P*V₁ w := by noncomm_ring
        _ = _ := by rw [(hUV₁ w).2,one_mul]
    rw [mul_assoc (V₁ w*W (1,w)),hU₀,← mul_assoc, mul_assoc (V₁ w),hW,← mul_assoc,hv₁]
    noncomm_ring
  let C₁ : C(Z,D) := ⟨fun z => projectedUnitary (U₁ (1,z)) P,
    ((((U₁.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const).add
      continuous_const).sub continuous_const)⟩
  let D₁ : C(Z,D) := ⟨fun z => projectedUnitary (V₁ (1,z)) P,
    ((((V₁.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const).add
      continuous_const).sub continuous_const)⟩
  have hcP (z : Z) : Commute (U₁ (1,z)) P := by
    change U₁ (1,z)*P=P*U₁ (1,z)
    rw [hU₁,htop]
  have hCD (z : Z) : C₁ z*D₁ z=1 ∧ D₁ z*C₁ z=1 :=
    projectedUnitary_inverse _ _ _ hP (hUV₁ (1,z)).1 (hUV₁ (1,z)).2 (hcP z)
  have hCJ (z : Z) : star (C₁ z)*J=J*D₁ z :=
    projectedUnitary_orthogonal _ _ _ _ hP hJ hJJ hPJ
      (hUV₁ (1,z)).1 (hUV₁ (1,z)).2 (hcP z) (hUJ₁ (1,z))
  let U : C(I × Z,D) := ⟨fun w => projectedUnitary (u w) P,
    ((u.continuous.mul continuous_const).add continuous_const).sub continuous_const⟩
  let V : C(I × Z,D) := ⟨fun w => projectedUnitary (v w) P,
    ((v.continuous.mul continuous_const).add continuous_const).sub continuous_const⟩
  have hUV (w : I × Z) : U w*V w=1 ∧ V w*U w=1 :=
    projectedUnitary_inverse _ _ _ hP (huv w).1 (huv w).2 (huP w)
  have hUJ (w : I × Z) : star (U w)*J=J*V w :=
    projectedUnitary_orthogonal _ _ _ _ hP hJ hJJ hPJ (huv w).1 (huv w).2 (huP w) (huJ w)
  let T : C(I × Z,D) := ⟨fun w => C₁ w.2*U w,(C₁.continuous.comp continuous_snd).mul U.continuous⟩
  let S : C(I × Z,D) := ⟨fun w => V w*D₁ w.2,V.continuous.mul (D₁.continuous.comp continuous_snd)⟩
  refine ⟨T,S,?_,?_,?_,?_⟩
  · intro w
    constructor
    · change C₁ w.2*U w*(V w*D₁ w.2)=1
      rw [show C₁ w.2*U w*(V w*D₁ w.2)=C₁ w.2*(U w*V w)*D₁ w.2 by noncomm_ring,
        (hUV w).1,mul_one,(hCD w.2).1]
    · change V w*D₁ w.2*(C₁ w.2*U w)=1
      rw [show V w*D₁ w.2*(C₁ w.2*U w)=V w*(D₁ w.2*C₁ w.2)*U w by noncomm_ring,
        (hCD w.2).2,mul_one,(hUV w).2]
  · intro w
    change star (C₁ w.2*U w)*J=J*(V w*D₁ w.2)
    rw [star_mul,mul_assoc,hCJ,← mul_assoc,hUJ,mul_assoc]
  · intro z
    have hw : W (1,0,z)=1 := hWconst (0,z) (fun t => (hbottom t z).trans (hbottom 0 z).symm) 1
    have hv₀ : V₁ (0,z)=1 := by
      have h := (hUV₁ (0,z)).2
      rwa [hU₁₀,mul_one] at h
    change C₁ z*projectedUnitary (V₁ (0,z)*W (1,0,z)*U₀ (0,z)) P=_
    rw [hv₀,hw,hU₀₀,one_mul,one_mul]
    simp [projectedUnitary,C₁]
  · intro z
    have hw : W (1,1,z)=1 := hWconst (1,z) (fun t => (htop t z).trans (htop 0 z).symm) 1
    have hcomm := huP (1,z)
    change Commute (V₁ (1,z)*W (1,1,z)*U₀ (1,z)) P at hcomm
    rw [hw,mul_one] at hcomm
    change projectedUnitary (U₁ (1,z)) P*projectedUnitary (V₁ (1,z)*W (1,1,z)*U₀ (1,z)) P=_
    rw [hw,mul_one,projectedUnitary_mul _ _ _ hP (hcP z) hcomm,← mul_assoc,(hUV₁ (1,z)).1,one_mul]

end Compare

end Novikov.BottIndex
