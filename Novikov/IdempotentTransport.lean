module

public import Novikov.WittStableContinuity

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Novikov

open Bost.KK.RealCStar

variable {D : Type*} [NormedRing D] [CompleteSpace D]

omit [CompleteSpace D] in
theorem idempotentTransport_commute_inverse {x y : D} (h : Commute x y) (hu : IsUnit y) :
    Commute x (Ring.inverse y) := by
  have h' : Commute x (hu.unit : D) := by rw [hu.unit_spec]; exact h
  have he : Ring.inverse y = ↑hu.unit⁻¹ :=
    (congrArg Ring.inverse hu.unit_spec).symm.trans (Ring.inverse_unit hu.unit)
  rw [he]
  exact h'.units_inv_right

def idempotentTransport (p q : D) : D := (q*p+(1-q)*(1-p))*p

def idempotentTransportInv (p q : D) : D :=
  p*((p*q+(1-p)*(1-q))*Ring.inverse (1-(p-q)*(p-q)))

theorem idempotentTransport_spec {p q : D} (hp : p*p=p) (hq : q*q=q) (hn : ‖p-q‖<1) :
    let u := idempotentTransport p q
    let v := idempotentTransportInv p q
    q*u*p=u ∧ p*v*q=v ∧ v*u=p ∧ u*v=q := by
  let w := q*p + (1-q)*(1-p)
  let z := p*q + (1-p)*(1-q)
  let d := (p-q)*(p-q)
  have hd : ‖d‖ < 1 := by apply (norm_mul_le _ _).trans_lt; nlinarith [norm_nonneg (p-q)]
  have hpl (a : D) : p*(p*a)=p*a := by rw [← mul_assoc,hp]
  have hql (a : D) : q*(q*a)=q*a := by rw [← mul_assoc,hq]
  have hwz : w*z=1-d := by dsimp [w,z,d]; noncomm_ring; simp only [hpl,hp,hq]; abel
  have hzw : z*w=1-d := by dsimp [w,z,d]; noncomm_ring; simp only [hql,hp,hq]; abel
  have hwp : w*p=q*w := by dsimp [w]; noncomm_ring; simp only [hql,hp,hq]; abel
  have hu : IsUnit (1-d) := isUnit_one_sub_of_norm_lt_one hd
  let b := z*Ring.inverse (1-d)
  have hwb : w*b=1 := by dsimp [b]; rw [← mul_assoc,hwz,Ring.mul_inverse_cancel _ hu]
  have hbw : b*w=1 := by
    have h : Commute w (1-d) := by rw [← hwz]; exact (Commute.refl w).mul_right (hwz.trans hzw.symm)
    have hh := idempotentTransport_commute_inverse h hu
    dsimp [b]
    rw [mul_assoc, hh.symm.eq, ← mul_assoc, hzw, Ring.mul_inverse_cancel _ hu]
  have hpb : p*b=b*q := by
    calc
      p*b = b*w*p*b := by rw [hbw,one_mul]
      _ = b*(w*p)*b := by simp only [mul_assoc]
      _ = b*(q*w)*b := by rw [hwp]
      _ = b*q*(w*b) := by simp only [mul_assoc]
      _ = b*q := by rw [hwb,mul_one]
  change q*(w*p)*p=w*p ∧ p*(p*b)*q=p*b ∧ (p*b)*(w*p)=p ∧ (w*p)*(p*b)=q
  refine ⟨?_,?_,?_,?_⟩
  · rw [← mul_assoc,← hwp,mul_assoc,hp,mul_assoc,hp]
  · rw [← mul_assoc,hp,mul_assoc,← hpb,← mul_assoc,hp]
  · calc
      p*b*(w*p) = p*(b*w)*p := by simp only [mul_assoc]
      _ = p := by rw [hbw,mul_one,hp]
  · calc
      w*p*(p*b) = w*p*b := by rw [mul_assoc,← mul_assoc p p b,hp,← mul_assoc]
      _ = q := by rw [hwp,mul_assoc,hwb,mul_one]


omit [CompleteSpace D] in
theorem idempotentTransport_self {p : D} (hp : p*p=p) : idempotentTransport p p=p := by
  unfold idempotentTransport
  have h : (1-p)*(1-p)=1-p := by noncomm_ring; rw [hp]; abel
  rw [hp,h,add_sub_cancel,one_mul]

omit [CompleteSpace D] in
theorem idempotentTransportInv_self {p : D} (hp : p*p=p) : idempotentTransportInv p p=p := by
  unfold idempotentTransportInv
  have h : (1-p)*(1-p)=1-p := by noncomm_ring; rw [hp]; abel
  rw [hp,h,add_sub_cancel,sub_self,zero_mul,sub_zero,Ring.inverse_one,mul_one,mul_one]

omit [CompleteSpace D] in
theorem idempotentTransport_continuous (p : D) : Continuous (idempotentTransport p) := by
  unfold idempotentTransport
  fun_prop

theorem idempotentTransportInv_continuousAt (p : D) :
    ContinuousAt (idempotentTransportInv p) p := by
  let d := fun q : D => 1-(p-q)*(p-q)
  have h₀ : d p=1 := by simp [d]
  have h : ContinuousAt (Ring.inverse : D → D) (d p) := by
    rw [h₀]
    exact NormedRing.inverse_continuousAt (1 : Dˣ)
  have hd : ContinuousAt d p := by unfold d; fun_prop
  unfold idempotentTransportInv
  change ContinuousAt (fun q : D => p*((p*q+(1-p)*(1-q))*Ring.inverse (d q))) p
  exact continuousAt_const.mul (((by fun_prop : ContinuousAt (fun q : D => p*q+(1-p)*(1-q)) p)).mul
    (ContinuousAt.comp (f := d) h hd))

theorem cornerInverse_core {p a : D} (hp : p*p=p) (ha : p*a*p=a) (hn : ‖a-p‖<1) :
    let b := p*Ring.inverse (a+1-p)
    p*b*p=b ∧ a*b=p ∧ b*a=p := by
  let t := a+1-p
  have hpa : p*a=a := by
    calc
      p*a=p*(p*a*p) := congrArg (p*·) ha.symm
      _ = p*a*p := by rw [← mul_assoc p (p*a),← mul_assoc p p,hp]
      _ = a := ha
  have hap : a*p=a := by
    calc
      a*p=(p*a*p)*p := congrArg (·*p) ha.symm
      _=p*a*p := by rw [mul_assoc (p*a),hp]
      _=a := ha
  have hu : IsUnit t := by
    have he : t=1-(p-a) := by unfold t; abel
    rw [he]
    exact isUnit_one_sub_of_norm_lt_one (by rwa [norm_sub_rev])
  have ht₀ : t*p=a := by unfold t; rw [sub_mul,add_mul,one_mul,hap,hp,add_sub_cancel_right]
  have ht₁ : p*t=a := by unfold t; rw [mul_sub,mul_add,mul_one,hpa,hp,add_sub_cancel_right]
  have hpt : Commute p t := ht₁.trans ht₀.symm
  have h := idempotentTransport_commute_inverse hpt hu
  let b := p*Ring.inverse t
  refine ⟨?_,?_,?_⟩
  · change p*(p*Ring.inverse t)*p=p*Ring.inverse t
    rw [← mul_assoc p p,hp,mul_assoc,h.symm.eq,← mul_assoc,hp]
  · change a*(p*Ring.inverse t)=p
    rw [← mul_assoc,hap,← ht₁,mul_assoc,Ring.mul_inverse_cancel _ hu,mul_one]
  · change (p*Ring.inverse t)*a=p
    rw [← ht₀,mul_assoc p,← mul_assoc (Ring.inverse t),Ring.inverse_mul_cancel _ hu,one_mul,hp]

theorem cornerInvertibleNear {p a : D} (hp : p*p=p) (ha : p*a*p=a) (hn : ‖a-p‖<1) :
    ∃ b : D, p*b*p=b ∧ a*b=p ∧ b*a=p :=
  ⟨p*Ring.inverse (a+1-p),cornerInverse_core hp ha hn⟩

theorem cornerInverse_sandwich {p a : D} (hp : p*p=p) (ha : p*a*p=a) (hn : ‖a-p‖<1) :
    let b := p*Ring.inverse (a+1-p)*p
    a*b=p ∧ b*a=p := by
  let b := p*Ring.inverse (a+1-p)
  have h := cornerInverse_core hp ha hn
  have hb : p*b*p=b := h.1
  have hb' : b*p=b := by
    calc
      b*p=(p*b*p)*p := congrArg (·*p) hb.symm
      _=p*b*p := by rw [mul_assoc (p*b),hp]
      _=b := hb
  change a*(b*p)=p ∧ (b*p)*a=p
  rw [hb']
  exact ⟨h.2.1,h.2.2⟩

end Novikov
