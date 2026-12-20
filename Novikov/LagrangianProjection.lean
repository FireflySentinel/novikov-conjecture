module

public import Mathlib

@[expose] public section

noncomputable section

namespace Novikov

variable {R : Type*} [Ring R] [Algebra ℝ R] [StarRing R] [StarModule ℝ R]

def lagrangianProjection (J e : R) : R :=
  (1/2 : ℝ) • (e+(1-J*star e*J))

theorem lagrangianProjection_complementary {J e : R} (hJ : J*J=1) (hJ' : star J=J)
    (he : e*e=e) (hiso : star e*J*e=0)
    (hmax : (1-e)*J*(1-star e)=0) :
    let p := lagrangianProjection J e
    p*p=p ∧ star p*J=J*(1-p) ∧ e*p=p ∧ p*e=e := by
  dsimp only
  let q := 1-J*star e*J
  let p := lagrangianProjection J e
  have hqe : q*e=e := by
    change (1-J*star e*J)*e=e
    rw [sub_mul,one_mul,mul_assoc,mul_assoc,← mul_assoc (star e),hiso,mul_zero,sub_zero]
  have heq : e*q=q := by
    have h : (1-e)*q=0 := by
      calc
        (1-e)*q = (1-e)*(J*(1-star e)*J) := by
          have hq : q=J*(1-star e)*J := by unfold q; rw [mul_sub,mul_one,sub_mul,hJ]
          rw [← hq]
        _ = ((1-e)*J*(1-star e))*J := by noncomm_ring
        _ = 0 := by rw [hmax,zero_mul]
    rw [sub_mul,one_mul,sub_eq_zero] at h
    exact h.symm
  have hqe' : q*q=q := by
    calc
      q*q=q*(e*q) := by rw [heq]
      _ = (q*e)*q := (mul_assoc _ _ _).symm
      _ = q := by rw [hqe,heq]
  have heJ : star e*J=J*(1-q) := by
    unfold q
    rw [sub_sub_cancel]
    calc
      star e*J = (J*J)*star e*J := by rw [hJ,one_mul]
      _ = J*(J*star e*J) := by noncomm_ring
  have hqJ : star q*J=J*(1-e) := by
    unfold q
    rw [star_sub,star_one,star_mul,star_mul,hJ',star_star,sub_mul,one_mul,mul_sub,mul_one]
    have h : (J*(e*J))*J=J*e := by
      rw [mul_assoc, mul_assoc e J J,hJ,mul_one]
    rw [h]
  have hhalf : (1/2 : ℝ)+(1/2 : ℝ)=1 := by norm_num
  have hp : p=(1/2 : ℝ) • (e+q) := rfl
  have hpe : p*e=e := by
    rw [hp,smul_mul_assoc,add_mul,he,hqe,← two_smul ℝ,smul_smul]
    norm_num
  have hep : e*p=p := by rw [hp,mul_smul_comm,mul_add,he,heq]
  change p*p=p ∧ star p*J=J*(1-p) ∧ e*p=p ∧ p*e=e
  refine ⟨?_,?_,hep,hpe⟩
  · have h : q*p=p := by rw [hp,mul_smul_comm,mul_add,hqe,hqe']
    calc
      p*p=(1/2 : ℝ) • (e*p+q*p) := by rw [hp,smul_mul_assoc,add_mul]
      _ = p := by rw [hep,h,← two_smul ℝ,smul_smul]; norm_num
  · have h : (1/2 : ℝ) • ((1-q)+(1-e))=1-p := by
      rw [hp]
      have hgeneric (x y : R) : (1/2 : ℝ) • ((1-y)+(1-x)) = 1-(1/2 : ℝ) • (x+y) := by
        calc
          _ = (1/2 : ℝ) • (1 : R)+(1/2 : ℝ) • (1 : R)-(1/2 : ℝ) • (x+y) := by
            rw [smul_add,smul_sub,smul_sub,smul_add]
            abel
          _ = _ := by rw [← add_smul,hhalf,one_smul]
      exact hgeneric e q
    calc
      star p*J=(1/2 : ℝ) • (J*(1-q)+J*(1-e)) := by
        rw [hp,star_smul,star_trivial,smul_mul_assoc,star_add,add_mul,heJ,hqJ]
      _=J*((1/2 : ℝ) • ((1-q)+(1-e))) := by rw [mul_smul_comm,mul_add]
      _=J*(1-p) := by rw [h]

end Novikov
