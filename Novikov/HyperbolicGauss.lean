module

public import Mathlib

@[expose] public section

noncomputable section

namespace Novikov

variable {R : Type*} [Ring R] [StarRing R]

theorem hyperbolicGauss_lowerSkew (a : Rˣ) (c : R) (h : star (a : R)*c+star c*(a : R)=0) :
    star (c*(↑a⁻¹ : R)) = -(c*(↑a⁻¹ : R)) := by
  have hab : (a : R)*(↑a⁻¹ : R)=1 := a.mul_inv
  have ha' : star (↑a⁻¹ : R)*star (a : R)=1 := by
    rw [← star_mul,hab,star_one]
  have H := congrArg (fun x => star (↑a⁻¹ : R)*x*(↑a⁻¹ : R)) h
  rw [mul_add,add_mul,mul_zero,zero_mul] at H
  have h₂ : star (↑a⁻¹ : R)*(star (a : R)*c)*(↑a⁻¹ : R)=c*(↑a⁻¹ : R) := by
    rw [← mul_assoc,ha',one_mul]
  have h₃ : star (↑a⁻¹ : R)*(star c*(a : R))*(↑a⁻¹ : R)=star (↑a⁻¹ : R)*star c := by
    calc
      _ = (star (↑a⁻¹ : R)*star c)*((a : R)*(↑a⁻¹ : R)) := by simp only [mul_assoc]
      _ = _ := by rw [hab,mul_one]
  rw [h₂,h₃] at H
  rw [star_mul]
  exact eq_neg_of_add_eq_zero_right H

theorem hyperbolicGauss_upperSkew (a : Rˣ) (b : R) (h : (a : R)*star b+b*star (a : R)=0) :
    star ((↑a⁻¹ : R)*b) = -((↑a⁻¹ : R)*b) := by
  have ha : (↑a⁻¹ : R)*(a : R)=1 := a.inv_mul
  have ha' : star (a : R)*star (↑a⁻¹ : R)=1 := by
    rw [← star_mul,ha,star_one]
  have H := congrArg (fun x => (↑a⁻¹ : R)*x*star (↑a⁻¹ : R)) h
  rw [mul_add,add_mul,mul_zero,zero_mul] at H
  have h₂ : (↑a⁻¹ : R)*((a : R)*star b)*star (↑a⁻¹ : R)=star b*star (↑a⁻¹ : R) := by
    rw [← mul_assoc,ha,one_mul]
  have h₃ : (↑a⁻¹ : R)*(b*star (a : R))*star (↑a⁻¹ : R)=(↑a⁻¹ : R)*b := by
    calc
      _ = ((↑a⁻¹ : R)*b)*(star (a : R)*star (↑a⁻¹ : R)) := by simp only [mul_assoc]
      _ = _ := by rw [ha',mul_one]
  rw [h₂,h₃] at H
  rw [star_mul]
  exact eq_neg_of_add_eq_zero_left H

theorem hyperbolicGauss_schur (a : Rˣ) (b c d : R)
    (h : star (a : R)*d+star c*b=1)
    (hx : star (c*(↑a⁻¹ : R))=-(c*(↑a⁻¹ : R))) :
    d=(c*(↑a⁻¹ : R))*b+star (↑a⁻¹ : R) := by
  have ha : star (↑a⁻¹ : R)*star (a : R)=1 := by
    rw [← star_mul,a.mul_inv,star_one]
  have H := congrArg (star (↑a⁻¹ : R)*·) h
  rw [mul_add,← mul_assoc,ha,one_mul,← mul_assoc,mul_one,← star_mul,hx,neg_mul] at H
  calc
    d = (d+ -((c*(↑a⁻¹ : R))*b))+((c*(↑a⁻¹ : R))*b) := by abel
    _ = _ := by rw [H,add_comm]

end Novikov
