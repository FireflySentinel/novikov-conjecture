module

public import Novikov.SpectralCorrection
public import Novikov.WittPolar

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.Operator

namespace Novikov

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  (f : A →ₐ[ℂ] B) (hf : ∀ a,IsUnit (f a) → IsUnit a)

def spectralInverseSqrt (d : A) : A := 1+2 • hT ((1/4:ℂ) • d)

omit [CompleteSpace A] [StarRing A] [StarModule ℂ A] [ContinuousStar A] in
theorem spectralInverseSqrt_commute {d x : A} (h : Commute x d) :
    Commute x (spectralInverseSqrt d) :=
  (Commute.one_right x).add_right ((commute_hT (h.smul_right (1/4:ℂ))).smul_right (2:ℕ))

omit [CompleteSpace A] in
theorem spectralInverseSqrt_intertwine (d J : A) (h : star d*J=J*d) :
    star (spectralInverseSqrt d)*J=J*spectralInverseSqrt d := by
  let y := (1/4:ℂ)•d
  have hy : star y*J=J*y := by
    simp only [y,star_smul,star_div₀,star_one,star_ofNat,smul_mul_assoc,mul_smul_comm,h]
  have ht : star (hT y)*J=J*hT y := by
    by_cases hs : Summable (fun n => tc n • y^n)
    · have hclosed : IsClosed {b : A | star b*J=J*b} :=
        isClosed_eq (continuous_star.mul continuous_const) (continuous_const.mul continuous_id)
      apply hclosed.mem_of_tendsto hs.hasSum
      exact Eventually.of_forall (fun s => by
        change star (∑ n∈s,tc n • y^n)*J=J*∑ n∈s,tc n • y^n
        rw [star_sum,Finset.sum_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun n _=>by rw [star_nsmul,smul_mul_assoc,star_pow_intertwine hy,mul_smul_comm]))
    · rw [hT,tsum_eq_zero_of_not_summable hs]
      simp
  change star (1+2 • hT y)*J=J*(1+2 • hT y)
  simp only [star_add,star_nsmul,star_one,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,ht]

include hf in
omit [StarRing A] [StarModule ℂ A] [ContinuousStar A] in
theorem spectralInverseSqrt_sq (d : A) (hd : ‖f d‖<1) :
    spectralInverseSqrt d*spectralInverseSqrt d*(1-d)=1 := by
  let y := (1/4:ℂ) • d
  have h4 : 4 • y=d := by
    rw [← Nat.cast_smul_eq_nsmul ℂ,show y=(1/4:ℂ)•d from rfl,smul_smul]
    norm_num
  have hsmall : 4*‖f y‖<1 := by
    rw [show f y=(1/4:ℂ) • f d by simp [y],norm_smul,Complex.norm_div,norm_one,Complex.norm_ofNat]
    nlinarith
  have hs := summable_tc_of_map_norm_lt f hf y hsmall
  have hgeo : Summable (fun n : ℕ=>(4 • y)^n) := by
    rw [h4]
    exact (summable_norm_powers_of_map_norm_lt_one f hf d hd).of_norm
  have hkey := hT_mul_self_of_summable hs hgeo
  rw [h4] at hkey
  let T := hT y
  have hcomm : Commute d T := commute_hT ((Commute.refl d).smul_right (1/4:ℂ))
  have he : (1+2 • T)*(1+2 • T)*(1-d)=(1-d)+4 • ((1-d)*(T*T+T)) := by
    simp only [two_nsmul,show (4:ℕ) • ((1-d)*(T*T+T)) =
      ((1-d)*(T*T+T))+((1-d)*(T*T+T))+((1-d)*(T*T+T))+((1-d)*(T*T+T)) from by abel]
    have ht2 : d*(T*T)=T*(T*d) := by
      calc
        d*(T*T)=(d*T)*T := by rw [mul_assoc]
        _=(T*d)*T := by rw [hcomm.eq]
        _=T*(T*d) := by rw [mul_assoc,hcomm.eq]
    simp only [mul_add,add_mul,mul_sub,sub_mul,mul_one,one_mul,mul_assoc,ht2,hcomm.eq]
    noncomm_ring
  change (1+2 • T)*(1+2 • T)*(1-d)=1
  rw [he,show (1-d)*(T*T+T)=y from hkey,h4]
  abel

include hf in
theorem spectralPolar_corner_isometry (J p q w : A) (hJ : star J = J) (hJJ : J * J = 1)
    (hp : p * p = p) (hq : q * q = q) (hpJ : star p * J = J * p) (hqJ : star q * J = J * q)
    (hw : q * w * p = w) (hnp : ‖f (p - relativeAdjoint J w * w)‖ < 1)
    (hnq : ‖f (q - w * relativeAdjoint J w)‖ < 1) :
    ∃ u v : A, q * u * p = u ∧ p * v * q = v ∧ v * u = p ∧ u * v = q ∧ star u * J = J * v := by
  let r := relativeAdjoint J w
  have hwq : q * w = w := by
    calc
      q * w = q * (q * w * p) := by rw [hw]
      _ = q * w * p := by rw [← mul_assoc, ← mul_assoc, hq]
      _ = w := hw
  have hwp : w * p = w := by
    calc
      w * p = q * w * p * p := by rw [hw]
      _ = q * w * p := by rw [mul_assoc, hp]
      _ = w := hw
  have hpr : p * r = r := by
    have h := congrArg (relativeAdjoint J) hwp
    rw [relativeAdjoint_mul J w p hJJ, relativeAdjoint_eq_self_of_intertwine J p hJJ hpJ] at h
    exact h
  have hrq : r * q = r := by
    have h := congrArg (relativeAdjoint J) hwq
    rw [relativeAdjoint_mul J q w hJJ, relativeAdjoint_eq_self_of_intertwine J q hJJ hqJ] at h
    exact h
  let d := p - r * w
  have hd : ‖f d‖ < 1 := hnp
  have hpd : p * d = d := by dsimp [d]; rw [mul_sub, hp, ← mul_assoc, hpr]
  have hdp : d * p = d := by dsimp [d]; rw [sub_mul, hp, mul_assoc, hwp]
  have hcd : Commute p d := hpd.trans hdp.symm
  have hdJ : star d * J = J * d := by
    have hrw : relativeAdjoint J (r*w) = r*w := by
      dsimp [r]
      rw [relativeAdjoint_mul J _ _ hJJ, relativeAdjoint_involutive J w hJ hJJ]
    have h := relativeAdjoint_intertwine J (r*w) hJJ
    rw [hrw] at h
    dsimp [d]
    rw [star_sub, sub_mul, hpJ, h, ← mul_sub]
  let s := spectralInverseSqrt d
  have hsp : Commute p s := spectralInverseSqrt_commute hcd
  have hsd : Commute d s := spectralInverseSqrt_commute (Commute.refl d)
  have hsJ : star s * J = J * s := spectralInverseSqrt_intertwine d J hdJ
  have hs2 : s*s*(1-d) = 1 := spectralInverseSqrt_sq f hf d hd
  have hrw : r*w = p * (1-d) := by rw [mul_sub, mul_one, hpd]; dsimp [d]; abel
  have hsrw : Commute (r*w) s := by rw [hrw]; exact hsp.mul_left ((Commute.one_left s).sub_left hsd)
  have hs2rw : s*s*(r*w) = p := by
    rw [hrw, ← mul_assoc, mul_assoc s s p, hsp.symm.eq, ← mul_assoc, hsp.symm.eq,
      mul_assoc, mul_assoc p]
    rw [← mul_assoc s s, hs2, mul_one]
  let u := w*s
  let v := s*r
  have hvu : v*u = p := by
    dsimp [u,v]
    calc
      s * r * (w * s) = s * (r * w) * s := by simp only [mul_assoc]
      _ = s * s * (r * w) := by rw [mul_assoc, hsrw.eq, ← mul_assoc]
      _ = p := hs2rw
  have hqu : q*u = u := by dsimp [u]; rw [← mul_assoc, hwq]
  have hup : u*p = u := by dsimp [u]; rw [mul_assoc, hsp.symm.eq, ← mul_assoc, hwp]
  have hpv : p*v = v := by dsimp [v]; rw [← mul_assoc, hsp.eq, mul_assoc, hpr]
  have hvq : v*q = v := by dsimp [v]; rw [mul_assoc, hrq]
  have huv : u*v = q := by
    let e := q-w*r
    have hunit : IsUnit (1-e) := hf _ (by rw [map_sub,map_one]; exact isUnit_one_sub_of_norm_lt_one hnq)
    have he : 1-e = w*r + (1-q) := by dsimp [e]; abel
    have h₁ : (u*v)*(w*r) = w*r := by
      dsimp [u,v]
      calc
        w*s*(s*r)*(w*r) = w*(s*s*(r*w))*r := by simp only [mul_assoc]
        _ = w*r := by rw [hs2rw, hwp]
    have h₂ : (u*v)*(1-q) = 0 := by rw [mul_sub, mul_one, mul_assoc u v q, hvq, sub_self]
    have h₃ : q*(w*r)=w*r := by rw [← mul_assoc, hwq]
    have h₄ : q*(1-q)=0 := by rw [mul_sub, mul_one, hq, sub_self]
    have h : (u*v)*(1-e) = q*(1-e) := by simp only [he, mul_add, h₁, h₂, h₃, h₄, add_zero]
    have h' := congrArg (fun a => a*Ring.inverse (1-e)) h
    simpa only [mul_assoc, Ring.mul_inverse_cancel _ hunit, mul_one] using h'
  have huvJ : star u * J = J * v := by
    dsimp [u,v]
    rw [star_mul, mul_assoc, relativeAdjoint_intertwine J w hJJ, ← mul_assoc, hsJ, mul_assoc]
  exact ⟨u, v, by rw [hqu, hup], by rw [hpv,hvq], hvu, huv, huvJ⟩

end Novikov
