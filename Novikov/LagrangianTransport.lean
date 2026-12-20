module

public import Novikov.WittHomotopy

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Novikov

open Bost.KK.RealCStar

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  [StarRing D] [StarModule ℝ D] [ContinuousStar D]

def lagrangianTransport (p q : D) : D :=
  (q*p+(1-q)*(1-p))*inverseSqrtOneSub ((p-q)*(p-q))

theorem lagrangianTransport_isometry {p q J : D} (hp : p*p=p) (hq : q*q=q)
    (hpJ : star p*J=J*(1-p)) (hqJ : star q*J=J*(1-q)) (hn : ‖p-q‖<1) :
    lagrangianTransport p q * lagrangianTransport q p=1 ∧
    lagrangianTransport q p * lagrangianTransport p q=1 ∧
    lagrangianTransport p q*p=q*lagrangianTransport p q ∧
    star (lagrangianTransport p q)*J*lagrangianTransport p q=J := by
  have hd' : (q-p)*(q-p)=(p-q)*(p-q) := by noncomm_ring
  unfold lagrangianTransport
  rw [hd']
  let w := q * p + (1 - q) * (1 - p)
  let z := p * q + (1 - p) * (1 - q)
  let d := (p - q) * (p - q)
  have hd : ‖d‖ < 1 := by
    apply (norm_mul_le _ _).trans_lt
    nlinarith [norm_nonneg (p - q)]
  have hpl (a : D) : p * (p * a) = p * a := by rw [← mul_assoc, hp]
  have hql (a : D) : q * (q * a) = q * a := by rw [← mul_assoc, hq]
  have hdp : Commute p d := by
    change p * ((p - q) * (p - q)) = (p - q) * (p - q) * p
    noncomm_ring; simp only [hpl, hql, hp, hq]; abel
  have hdq : Commute q d := by
    change q * ((p - q) * (p - q)) = (p - q) * (p - q) * q
    noncomm_ring; simp only [hpl, hql, hp, hq]; abel
  have hwz : w * z = 1 - d := by
    dsimp [w, z, d]
    noncomm_ring; simp only [hpl, hp, hq]; abel
  have hzw : z * w = 1 - d := by
    dsimp [w, z, d]
    noncomm_ring; simp only [hql, hp, hq]; abel
  have hwd : Commute w d :=
    ((hdq.mul_left hdp).add_left (((Commute.one_left d).sub_left hdq).mul_left
      ((Commute.one_left d).sub_left hdp)))
  have hzd : Commute z d :=
    ((hdp.mul_left hdq).add_left (((Commute.one_left d).sub_left hdp).mul_left
      ((Commute.one_left d).sub_left hdq)))
  have hwp : w * p = q * w := by
    dsimp [w]
    noncomm_ring; simp only [hql, hp, hq]; abel
  have hdJ : star d * J = J * d := by
    have he : star (p - q) * J = -(J * (p - q)) := by
      rw [star_sub,sub_mul,hpJ,hqJ,mul_sub,mul_sub,mul_sub,mul_one]
      abel
    dsimp [d]
    calc
      star ((p-q)*(p-q))*J = star (p-q)*(star (p-q)*J) := by rw [star_mul,mul_assoc]
      _ = -(star (p-q)*J)*(p-q) := by rw [he, mul_neg, ← mul_assoc, neg_mul, he]
      _ = J*((p-q)*(p-q)) := by rw [he,neg_neg,mul_assoc]
  have hwJ : star w * J = J * z := by
    have hp' : star (1-p)*J=J*p := by rw [star_sub,star_one,sub_mul,one_mul,hpJ,mul_sub,mul_one]; abel
    have hq' : star (1-q)*J=J*q := by rw [star_sub,star_one,sub_mul,one_mul,hqJ,mul_sub,mul_one]; abel
    dsimp [w,z]
    simp only [star_add,star_mul,add_mul,mul_add]
    rw [mul_assoc,hqJ,← mul_assoc,hpJ,mul_assoc]
    rw [mul_assoc (star (1-p)),hq',← mul_assoc (star (1-p)),hp',mul_assoc]
    abel
  let t := inverseSqrtOneSub d
  have htp : Commute p t := commute_inverseSqrtOneSub hd hdp
  have htw : Commute w t := commute_inverseSqrtOneSub hd hwd
  have htz : Commute z t := commute_inverseSqrtOneSub hd hzd
  have htJ : star t * J = J * t := star_inverseSqrt_intertwines hd hdJ
  have htt : t * t * (1 - d) = 1 := inverseSqrtOneSub_mul_self d hd
  change (w*t)*(z*t)=1 ∧ (z*t)*(w*t)=1 ∧
    (w*t)*p=q*(w*t) ∧ star (w*t)*J*(w*t)=J
  refine ⟨?_,?_,?_,?_⟩
  · calc
      w * t * (z * t) = t * w * (t * z) := by rw [htw.eq, htz.eq]
      _ = t * (w * t) * z := by noncomm_ring
      _ = t * (t * w) * z := by rw [htw.eq]
      _ = t * t * (w * z) := by noncomm_ring
      _ = 1 := by rw [hwz, htt]
  · calc
      z * t * (w * t) = t * z * (t * w) := by rw [htz.eq, htw.eq]
      _ = t * (z * t) * w := by noncomm_ring
      _ = t * (t * z) * w := by rw [htz.eq]
      _ = t * t * (z * w) := by noncomm_ring
      _ = 1 := by rw [hzw, htt]
  · rw [mul_assoc, htp.symm.eq, ← mul_assoc, hwp, mul_assoc]
  · calc
      star (w * t) * J * (w * t) = star t * (star w * J) * (w * t) := by rw [star_mul, mul_assoc (star t) (star w) J]
      _ = star t * (J * z) * (w * t) := by rw [hwJ]
      _ = (star t * J) * z * (w * t) := by rw [mul_assoc (star t) J z]
      _ = J * t * z * (w * t) := by rw [htJ]
      _ = J * t * z * (t * w) := by rw [htw.eq]
      _ = J * t * (z * t) * w := by noncomm_ring
      _ = J * t * (t * z) * w := by rw [htz.eq]
      _ = J * (t * t * (z * w)) := by noncomm_ring
      _ = J := by rw [hzw, htt, mul_one]


omit [StarRing D] [StarModule ℝ D] [ContinuousStar D] in
theorem lagrangianTransport_self {p : D} (hp : p*p=p) : lagrangianTransport p p=1 := by
  unfold lagrangianTransport
  rw [sub_self,zero_mul,inverseSqrtOneSub_zero,mul_one]
  have h : (1-p)*(1-p)=1-p := by
    noncomm_ring
    rw [hp]
    abel
  rw [hp,h,add_sub_cancel]

omit [StarRing D] [StarModule ℝ D] [ContinuousStar D] in
theorem lagrangianTransport_continuousAt (p : D) : ContinuousAt (lagrangianTransport p) p := by
  have h := (continuousOn_inverseSqrtOneSub (D := D)).continuousAt
    (isOpen_lt continuous_norm continuous_const |>.mem_nhds (by simp : ‖(0 : D)‖ < 1))
  have h₀ : ContinuousAt (fun q : D => (p-q)*(p-q)) p := by fun_prop
  have h₁ : (fun q : D => (p-q)*(p-q)) p=0 := by simp
  rw [← h₁] at h
  unfold lagrangianTransport
  have hc : ContinuousAt (fun q : D => inverseSqrtOneSub ((p-q)*(p-q))) p :=
    ContinuousAt.comp (f := fun q : D => (p-q)*(p-q)) h h₀
  exact ((by fun_prop : ContinuousAt (fun q : D => q*p+(1-q)*(1-p)) p)).mul hc

omit [StarRing D] [StarModule ℝ D] [ContinuousStar D] in
theorem lagrangianTransport_tendsto_one {p : D} (hp : p*p=p) :
    Tendsto (lagrangianTransport p) (𝓝 p) (𝓝 1) := by
  rw [← lagrangianTransport_self hp]
  exact (lagrangianTransport_continuousAt p).tendsto

end Novikov
