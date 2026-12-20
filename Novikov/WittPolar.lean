module

public import Novikov.WittHomotopy

@[expose] public section

noncomputable section

open Bost.KK.RealCStar
open scoped Topology

namespace Novikov

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    [StarRing D] [StarModule ℝ D] [ContinuousStar D]

def relativeAdjoint (J a : D) : D := J * star a * J

omit [NormedAlgebra ℝ D] [CompleteSpace D] [StarModule ℝ D] [ContinuousStar D] in
theorem relativeAdjoint_mul (J a b : D) (hJJ : J * J = 1) :
    relativeAdjoint J (a * b) = relativeAdjoint J b * relativeAdjoint J a := by
  simp only [relativeAdjoint, star_mul]
  calc
    J * (star b * star a) * J = J * star b * (J * J) * star a * J := by rw [hJJ, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

omit [NormedAlgebra ℝ D] [CompleteSpace D] [StarModule ℝ D] [ContinuousStar D] in
theorem relativeAdjoint_involutive (J a : D) (hJ : star J = J) (hJJ : J * J = 1) :
    relativeAdjoint J (relativeAdjoint J a) = a := by
  simp only [relativeAdjoint, star_mul, hJ, star_star]
  calc
    J * (J * (a * J)) * J = (J * J) * a * (J * J) := by simp only [mul_assoc]
    _ = a := by rw [hJJ, one_mul, mul_one]

omit [NormedAlgebra ℝ D] [CompleteSpace D] [StarModule ℝ D] [ContinuousStar D] in
theorem relativeAdjoint_eq_self_of_intertwine (J a : D) (hJJ : J * J = 1)
    (h : star a * J = J * a) : relativeAdjoint J a = a := by
  rw [relativeAdjoint, mul_assoc, h, ← mul_assoc, hJJ, one_mul]

omit [NormedAlgebra ℝ D] [CompleteSpace D] [StarModule ℝ D] [ContinuousStar D] in
theorem relativeAdjoint_intertwine (J a : D) (hJJ : J * J = 1) :
    star a * J = J * relativeAdjoint J a := by
  rw [relativeAdjoint, ← mul_assoc, ← mul_assoc, hJJ, one_mul]

def polarCornerForward (J p w : D) : D :=
  w*inverseSqrtOneSub (p-relativeAdjoint J w*w)

def polarCornerBackward (J p w : D) : D :=
  inverseSqrtOneSub (p-relativeAdjoint J w*w)*relativeAdjoint J w

theorem polar_corner_isometry_explicit (J p q w : D) (hJ : star J = J) (hJJ : J * J = 1)
    (hp : p * p = p) (hq : q * q = q) (hpJ : star p * J = J * p) (hqJ : star q * J = J * q)
    (hw : q * w * p = w) (hnp : ‖p - relativeAdjoint J w * w‖ < 1)
    (hnq : ‖q - w * relativeAdjoint J w‖ < 1) :
    let u := polarCornerForward J p w
    let v := polarCornerBackward J p w
    q * u * p = u ∧ p * v * q = v ∧ v * u = p ∧ u * v = q ∧ star u * J = J * v := by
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
  have hd : ‖d‖ < 1 := hnp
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
  let s := inverseSqrtOneSub d
  have hsp : Commute p s := commute_inverseSqrtOneSub hd hcd
  have hsd : Commute d s := commute_inverseSqrtOneSub hd (Commute.refl d)
  have hsJ : star s * J = J * s := star_inverseSqrt_intertwines hd hdJ
  have hs2 : s*s*(1-d) = 1 := inverseSqrtOneSub_mul_self d hd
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
    have hunit : IsUnit (1-e) := isUnit_one_sub_of_norm_lt_one hnq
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
  exact ⟨by change q*u*p=u; rw [hqu,hup], by change p*v*q=v; rw [hpv,hvq], hvu, huv, huvJ⟩

theorem polar_corner_isometry (J p q w : D) (hJ : star J = J) (hJJ : J * J = 1)
    (hp : p * p = p) (hq : q * q = q) (hpJ : star p * J = J * p) (hqJ : star q * J = J * q)
    (hw : q * w * p = w) (hnp : ‖p - relativeAdjoint J w * w‖ < 1)
    (hnq : ‖q - w * relativeAdjoint J w‖ < 1) :
    ∃ u v : D, q * u * p = u ∧ p * v * q = v ∧ v * u = p ∧ u * v = q ∧ star u * J = J * v :=
  ⟨polarCornerForward J p w, polarCornerBackward J p w,
    polar_corner_isometry_explicit J p q w hJ hJJ hp hq hpJ hqJ hw hnp hnq⟩

omit [StarModule ℝ D] in
theorem polarCornerForward_tendsto {J p w : D} (hw : relativeAdjoint J w*w=p) :
    Filter.Tendsto (polarCornerForward J p) (𝓝 w) (𝓝 w) := by
  let d := fun a : D => p-relativeAdjoint J a*a
  have hd : Continuous d := by unfold d relativeAdjoint; fun_prop
  have h₀ : d w=0 := by rw [show d w=p-relativeAdjoint J w*w from rfl,hw,sub_self]
  have h := (continuousOn_inverseSqrtOneSub (D := D)).continuousAt
    (isOpen_lt continuous_norm continuous_const |>.mem_nhds (by simp : ‖(0 : D)‖ < 1))
  rw [← h₀] at h
  have hC : ContinuousAt (fun a => inverseSqrtOneSub (d a)) w :=
    ContinuousAt.comp (f := d) h hd.continuousAt
  have H : Filter.Tendsto (polarCornerForward J p) (𝓝 w) (𝓝 (polarCornerForward J p w)) :=
    (continuousAt_id.mul hC).tendsto
  have he : polarCornerForward J p w=w := by
    unfold polarCornerForward
    rw [hw,sub_self,inverseSqrtOneSub_zero,mul_one]
  rw [he] at H
  exact H

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E] [StarRing E]

omit [StarModule ℝ D] [ContinuousStar D] in
theorem map_polarCornerForward (f : D →ₐ[ℝ] E) (hf : Continuous f)
    (hstar : ∀ a, f (star a)=star (f a)) (J p w : D)
    (h : ‖p-relativeAdjoint J w*w‖<1)
    (h' : ‖f p-relativeAdjoint (f J) (f w)*f w‖<1) :
    f (polarCornerForward J p w)=polarCornerForward (f J) (f p) (f w) := by
  have he : f (p-relativeAdjoint J w*w)=f p-relativeAdjoint (f J) (f w)*f w := by
    simp only [relativeAdjoint,map_sub,map_mul,hstar]
  unfold polarCornerForward
  rw [map_mul,map_inverseSqrtOneSub f hf h (by rw [he]; exact h'),he]

omit [ContinuousStar D] in
theorem polarCornerForward_subtype (T : StarSubalgebra ℝ D) [CompleteSpace T]
    (J p w : T) (h : ‖p-relativeAdjoint J w*w‖<1) :
    ((polarCornerForward J p w : T) : D)=polarCornerForward (J:D) (p:D) (w:D) := by
  have h' : ‖(p:D)-relativeAdjoint (J:D) (w:D)*(w:D)‖<1 := h
  exact map_polarCornerForward (T.subtype : T →ₐ[ℝ] D) continuous_subtype_val (fun _=>rfl) J p w h h'

end Novikov
