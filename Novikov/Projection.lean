module

public import NovikovDefinitions.Projection

public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Star
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Novikov

open Matrix

variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]

local notation "½" => (1 / 2 : ℝ)

omit [StarRing A] [StarModule ℝ A] in
private theorem ideal_smul (I : Ideal A) (t : ℝ) {x : A} (hx : x ∈ I) :
    t • x ∈ I := by
  rw [Algebra.smul_def]
  exact I.mul_mem_left _ hx

omit [StarRing A] [StarModule ℝ A] in
private theorem shear_identities (p q g : A)
    (_hpq : p * q = q) (hqp : q * p = q)
    (hg : g * g = 1) (hq_g : g * q = -(q * g)) :
    let e := projectionEven g
    let o := projectionOdd g
    (e*q)*(e*q) = 0 ∧ (o*q)*(o*q) = 0 ∧
    (1+e*q)*(1-o*q)*(1+e*q) = (1-p+g*q)+(1+e*q)*(p-q*q) := by
  let e := projectionEven g
  let o := projectionOdd g
  change (e*q)*(e*q) = 0 ∧ (o*q)*(o*q) = 0 ∧ _
  have hqe : q*e=o*q := by
    unfold e o projectionEven projectionOdd
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, sub_mul, one_mul, mul_one, hq_g]
    module
  have hqo : q*o=e*q := by
    unfold e o projectionEven projectionOdd
    simp only [mul_smul_comm, smul_mul_assoc, add_mul, mul_sub, one_mul, mul_one, hq_g]
    module
  have heo : e*o=0 := by
    unfold e o projectionEven projectionOdd
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, add_mul, mul_one, one_mul,
      hg]
    module
  have hoe : o*e=0 := by
    unfold e o projectionEven projectionOdd
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, sub_mul, mul_one, one_mul,
      hg]
    module
  let u := e*q
  let v := o*q
  have hu : u*u=0 := by
    change (e*q)*(e*q)=0
    rw [mul_assoc, ← mul_assoc q, hqe, ← mul_assoc e, ← mul_assoc e, heo]
    simp
  have hv : v*v=0 := by
    change (o*q)*(o*q)=0
    rw [mul_assoc, ← mul_assoc q, hqo, ← mul_assoc o, ← mul_assoc o, hoe]
    simp
  have huv : u+v=q := by
    unfold u v e o projectionEven projectionOdd
    simp only [smul_mul_assoc,add_mul,sub_mul,one_mul]
    module
  have huv' : u-v=g*q := by
    unfold u v e o projectionEven projectionOdd
    simp only [smul_mul_assoc,add_mul,sub_mul,one_mul]
    module
  have hup : u*p=u := by simp [u, mul_assoc, hqp]
  have hqq : q*q=u*v+v*u := by rw [← huv]; noncomm_ring [hu,hv]
  have huqq : u*(q*q)=u*(v*u) := by
    rw [hqq, mul_add, ← mul_assoc u u, hu, zero_mul, zero_add]
  refine ⟨hu,hv,?_⟩
  change (1+u)*(1-v)*(1+u)= (1-p+g*q)+(1+u)*(p-q*q)
  rw [← huv']
  calc
    _ = 1+u+u-v-u*v-v*u-u*(v*u) := by noncomm_ring [hu]
    _ = 1+u+u-v-q*q-u*(q*q) := by rw [huqq,hqq]; noncomm_ring
    _ = _ := by
      rw [mul_sub, add_mul, one_mul, add_mul, one_mul, hup]
      noncomm_ring

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem projection_B (p g : A) (hp : p*p=p) (hg : g*g=1)
    (hps : star p=p) (hgs : star g=g) (hgp : g*p=p*g) :
    star (projectionB p g) = projectionB p g ∧
    projectionB p g * projectionB p g = 1 := by
  have hp' : (p+p-1)*(p+p-1)=1 := by noncomm_ring [hp]
  have hcomm : (p+p-1)*g=g*(p+p-1) := by noncomm_ring [hgp]
  constructor
  · simp only [projectionB, star_mul, star_sub, star_add, hps, hgs, star_one]
    exact hcomm
  · unfold projectionB
    rw [mul_assoc, ← mul_assoc (p+p-1), hcomm, mul_assoc g, ← mul_assoc g g, hg, one_mul, hp']

omit [StarRing A] [StarModule ℝ A] in
theorem projection_shear_inverse (p q g : A)
    (hpq : p*q=q) (hqp : q*p=q) (hg : g*g=1) (hqg : g*q= -(q*g)) :
    projectionS q g * projectionSinv q g=1 ∧
      projectionSinv q g * projectionS q g=1 := by
  obtain ⟨hu,hv,_⟩ := shear_identities p q g hpq hqp hg hqg
  let u := projectionEven g*q
  let v := projectionOdd g*q
  change (1+u)*(1-v)*(1+u)*((1-u)*(1+v)*(1-u))=1 ∧
    (1-u)*(1+v)*(1-u)*((1+u)*(1-v)*(1+u))=1
  change u*u=0 at hu
  change v*v=0 at hv
  have hu₁ : (1+u)*(1-u)=1 := by noncomm_ring [hu]
  have hu₂ : (1-u)*(1+u)=1 := by noncomm_ring [hu]
  have hv₁ : (1-v)*(1+v)=1 := by noncomm_ring [hv]
  have hv₂ : (1+v)*(1-v)=1 := by noncomm_ring [hv]
  constructor
  · rw [← mul_assoc ((1+u)*(1-v)*(1+u)), ← mul_assoc,
      mul_assoc ((1+u)*(1-v)), hu₁, mul_one,
      mul_assoc (1+u), hv₁, mul_one, hu₁]
  · rw [← mul_assoc ((1-u)*(1+v)*(1-u)), ← mul_assoc,
      mul_assoc ((1-u)*(1+v)), hu₂, mul_one,
      mul_assoc (1-u), hv₂, mul_one, hu₂]

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem projection_Cinv (S T g : A) (hst : S*T=1) (hts : T*S=1)
    (hg : g*g=1) (hgs : star g=g) :
    let C := star S*(-g)*S
    let Ci := T*(-g)*star T
    star C=C ∧ star Ci=Ci ∧ C*Ci=1 ∧ Ci*C=1 := by
  dsimp only
  have hst' : star T*star S=1 := by simpa only [star_mul, star_one] using congrArg star hst
  have hts' : star S*star T=1 := by simpa only [star_mul, star_one] using congrArg star hts
  have hgg : (-g)*(-g)=1 := by simpa using hg
  refine ⟨?_,?_,?_,?_⟩
  · simp [star_mul, hgs, mul_assoc]
  · simp [star_mul, hgs, mul_assoc]
  · rw [← mul_assoc (star S*(-g)*S), ← mul_assoc, mul_assoc (star S*(-g)), hst,
      mul_one, mul_assoc (star S), hgg, mul_one, hts']
  · rw [← mul_assoc (T*(-g)*star T), ← mul_assoc, mul_assoc (T*(-g)), hst',
      mul_one, mul_assoc T, hgg, mul_one, hts]

omit [Algebra ℝ A] [StarModule ℝ A] in
private theorem projection_szero (p q g : A) (hp : p*p=p)
    (hpq : p*q=q) (hqp : q*p=q)
    (hg : g*g=1) (hqs : star q=q) (hps : star p=p) (hgs : star g=g)
    (hgp : g*p=p*g) (hgq : g*q= -(q*g)) :
    star (projectionSzero p q g)*g*projectionSzero p q g=g*(1-p-q*q) := by
  have hx : (1-p)*g = g*(1-p) := by noncomm_ring [hgp]
  have hp' : (1-p)*(1-p)=1-p := by noncomm_ring [hp]
  have hpq' : (1-p)*q=0 := by noncomm_ring [hpq]
  have hqp' : q*(1-p)=0 := by noncomm_ring [hqp]
  unfold projectionSzero
  simp only [star_add, star_sub, star_one, hps, star_mul, hqs, hgs]
  rw [add_mul, hx, mul_assoc q g, hg, mul_one, add_mul, mul_assoc g,
    mul_add, hp', ← mul_assoc (1-p) g, hx, mul_assoc g, hpq', mul_zero,
    add_zero, mul_add, hqp', zero_add]
  have hqg : q*g = -(g*q) := by rw [hgq,neg_neg]
  rw [← mul_assoc q g q, hqg, neg_mul, mul_assoc]
  noncomm_ring

private theorem projectionHalfRoot_sq : projectionHalfRoot * projectionHalfRoot = ½ := by
  unfold projectionHalfRoot
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem projection_isometry_scalar (B a : A) (hB : B*B=1) (hBs : star B=B) :
    let r := projectionR B a
    star (projectionHalfRoot • r) * (projectionHalfRoot • (B*r)) +
    star (projectionHalfRoot • (B*r)) * (projectionHalfRoot • r) +
    star (½ • (a*r))*(½ • (a*r)) -
    star (a*(1+½ • r))*(a*(1+½ • r))=B := by
  dsimp only
  let r := projectionR B a
  change star (projectionHalfRoot • r) * (projectionHalfRoot • (B*r)) +
    star (projectionHalfRoot • (B*r)) * (projectionHalfRoot • r) +
    star (½ • (a*r))*(½ • (a*r)) -
    star (a*(1+½ • r))*(a*(1+½ • r))=B
  have hr : star r * B = B*r := by
    unfold r projectionR
    simp only [star_add, star_one, star_mul, star_star, hBs]
    have hB' (x : A) : B*(B*x)=x := by rw [← mul_assoc,hB,one_mul]
    noncomm_ring [hB',hB]
  have ha : star a*a = B*(r-1) := by
    unfold r projectionR
    have hB' (x : A) : B*(B*x)=x := by rw [← mul_assoc,hB,one_mul]
    noncomm_ring [hB',hB]
  simp only [star_smul, star_trivial, star_mul, star_one, star_add, hBs,
    mul_smul_comm, smul_mul_assoc, smul_smul, projectionHalfRoot_sq]
  have ha' (x : A) : star a*(a*x) = B*((r-1)*x) := by rw [← mul_assoc, ha, mul_assoc]
  have hr' (x : A) : star r*(B*x)=B*(r*x) := by rw [← mul_assoc, hr, mul_assoc]
  simp only [mul_add, add_mul, sub_eq_add_neg, mul_neg, neg_mul, mul_assoc,
    mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, smul_neg,
    one_mul, mul_one, ha', ha, hr', hr]
  module

private theorem projection_row_column (B a : A) (hB : B*B=1) (hBs : star B=B) :
    projectionRow B a * projectionColumn B a = 1 := by
  unfold projectionRow
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  have h : (projectionColumn B a)ᴴ * (projectionForm * projectionColumn B a) =
      (!![B] : Matrix (Fin 1) (Fin 1) A) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [projectionColumn, projectionForm, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.conjTranspose_apply]
    simpa [sub_eq_add_neg, mul_neg] using projection_isometry_scalar B a hB hBs
  rw [h]
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, hB]

omit [Algebra ℝ A] [StarModule ℝ A] in
private theorem projection_form_star : (projectionForm : Matrix (Fin 4) (Fin 4) A)ᴴ =
    projectionForm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projectionForm, Matrix.conjTranspose_apply]

private theorem projection_fromA (B a : A) (hB : B*B=1) (hBs : star B=B) :
    isProjection (projectionFromA B a) := by
  constructor
  · unfold projectionFromA
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (projectionRow B a),
      projection_row_column B a hB hBs, Matrix.one_mul]
  · unfold projectionFromA projectionRow
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      projection_form_star]
    have h : (!![B] : Matrix (Fin 1) (Fin 1) A)ᴴ = !![B] := by
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.conjTranspose_apply, hBs]
    rw [h]
    simp only [Matrix.mul_assoc]

omit [Algebra ℝ A] [StarModule ℝ A] in
private theorem projection_rstar (B a : A) (hB : B*B=1) (hBs : star B=B) :
    star (projectionR B a) = B * projectionR B a * B := by
  unfold projectionR
  simp only [star_add, star_mul, star_star, star_one, hBs]
  have hBB (z : A) : B*(B*z)=z := by rw [← mul_assoc, hB, one_mul]
  noncomm_ring [hBB,hB]

private theorem projection_fromA_congruent (J : Ideal A) [J.IsTwoSided] (B a : A)
    (hB : B*B=1) (hBs : star B=B)
    (hr : projectionR B a ∈ J) (hs : projectionT B a ∈ J) :
    projectionCongruent J (projectionFromA B a) := by
  have hrs : star (projectionR B a) ∈ J := by
    rw [projection_rstar B a hB hBs]
    exact J.mul_mem_right _ (J.mul_mem_left _ hr)
  let f := Ideal.Quotient.mk J
  have hr' : f (projectionR B a)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
  have hrs' : f (star (projectionR B a))=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hrs
  have hs' : f (1+a*B*star a)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hs
  have hs'' : f a*f B*f (star a) = -1 := by
    simp only [map_add,map_mul,map_one] at hs'
    apply eq_neg_of_add_eq_zero_left
    simpa [add_comm] using hs'
  intro i j
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f ((projectionFromA B a-(projectionZero : Matrix (Fin 4) (Fin 4) A)) i j)=0
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, projectionFromA, projectionRow, projectionColumn,
      projectionForm, projectionZero, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, Fin.sum_univ_one] <;>
    simp [Algebra.smul_def, ← algebraMap_star_comm, star_trivial, hBs, hr', hrs', hs'', ← mul_assoc]

instance (Ix Iy : Ideal A) [Ix.IsTwoSided] [Iy.IsTwoSided] :
    (projectionIdeal Ix Iy).IsTwoSided := by
  constructor
  intro x b hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨y*b, Ideal.mul_mem_right _ _ hy, z*b,
    Ideal.mul_mem_right _ _ hz, (add_mul _ _ _).symm⟩

omit [StarModule ℝ A] in
private theorem projection_X_mem (Ix Iy : Ideal A) [Ix.IsTwoSided] [Iy.IsTwoSided]
    (hstar : ∀ x : A, star x ∈ Ix ↔ x ∈ Iy)
    (p q g zx zy : A) (hzx : zx∈Ix) (hzy : zy∈Iy) :
    projectionX p q g zx zy ∈ Ix := by
  have hswap (x : A) : star x ∈ Iy ↔ x ∈ Ix := by
    simpa only [star_star] using (hstar (star x)).symm
  unfold projectionX projectionApart
  apply ideal_smul
  exact Ix.add_mem
    (Ix.add_mem (Ix.add_mem (Ix.mul_mem_left _ hzx)
      (Ix.mul_mem_right _ (Ix.mul_mem_right _ ((hstar _).mpr (Iy.mul_mem_left _ hzy)))))
      (Ix.mul_mem_left _ (Ix.mul_mem_left _ hzx)))
    ((hstar _).mpr (Iy.add_mem
      (Iy.add_mem (Iy.mul_mem_left _ hzy)
        (Iy.mul_mem_right _ (Iy.mul_mem_right _ ((hswap _).mpr (Ix.mul_mem_left _ hzx)))))
      (Iy.mul_mem_left _ (Iy.mul_mem_left _ hzy))))

theorem projection_X_eq (p q g zx zy : A)
    (hp : p*p=p) (hpq : p*q=q) (hqp : q*p=q)
    (hg : g*g=1) (hqs : star q=q) (hps : star p=p) (hgs : star g=g)
    (hgp : g*p=p*g) (hgq : g*q= -(q*g)) (hz : p-q*q=zx+zy) :
    projectionX p q g zx zy + star (projectionX p q g zx zy) =
      projectionB p g-projectionC q g := by
  let S := projectionS q g
  let S0 := projectionSzero p q g
  let U := 1+projectionEven g*q
  let S1 := U*(zx+zy)
  have hS : S=S0+S1 := by
    obtain ⟨_,_,h⟩ := shear_identities p q g hpq hqp hg hgq
    simpa only [S,S0,S1,U,projectionS,projectionSzero,hz] using h
  have hS0 : star S0*g*S0=g*(1-p-q*q) :=
    projection_szero p q g hp hpq hqp hg hqs hps hgs hgp hgq
  have hBC : projectionB p g-projectionC q g =
      g*(zx+zy)+star S1*g*S+star S0*g*S1 := by
    unfold projectionB projectionC
    change g*(p+p-1)-star S*(-g)*S=_
    rw [mul_neg, neg_mul, sub_neg_eq_add]
    calc
      _ = g*(p+p-1)+star S0*g*S0+star S1*g*S+star S0*g*S1 := by
        rw [hS,star_add]
        noncomm_ring
      _ = _ := by rw [hS0, ← hz]; noncomm_ring
  have hap : projectionApart p q g zx zy + projectionApart p q g zy zx =
      projectionB p g-projectionC q g := by
    rw [hBC]
    unfold projectionApart
    change (g*zx+star (U*zy)*g*S+star S0*g*(U*zx))+
      (g*zy+star (U*zx)*g*S+star S0*g*(U*zy)) =
      g*(zx+zy)+star (U*(zx+zy))*g*S+star S0*g*(U*(zx+zy))
    simp only [mul_add, star_add]
    noncomm_ring
  have hbs : star (projectionB p g)=projectionB p g :=
    (projection_B p g hp hg hps hgs hgp).1
  have hcs : star (projectionC q g)=projectionC q g := by
    simp [projectionC,star_mul,hgs,mul_assoc]
  have hap' := congrArg star hap
  simp only [star_add,star_sub,hbs,hcs] at hap'
  unfold projectionX
  simp only [star_smul,star_trivial,star_add,star_star]
  calc
    _ = ½ • ((projectionApart p q g zx zy + projectionApart p q g zy zx) +
           (star (projectionApart p q g zx zy) + star (projectionApart p q g zy zx))) := by module
    _ = _ := by rw [hap,hap']; module

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem projectionDefectEquations (B C Ci S T u X g : A) (hB : B*B=1)
    (hcs : star Ci=Ci) (hCi : Ci*C=1) (hCi' : C*Ci=1)
    (hst : S*T=1) (hu : u*u=1) (hus : star u*u=g)
    (hC : C=star S*(-g)*S) (hBC : B-C=X+star X) :
    let a := u*S*(1+Ci*X)
    let c := (1+Ci*star X)*B*C*T*u
    projectionR B a = -(B*star X*Ci*X) ∧
      a*c-1 = u*S*Ci*X*Ci*star X*B*C*T*u ∧
      projectionT B a = projectionT B a*(1-a*c)+a*projectionR B a*c := by
  let a := u*S*(1+Ci*X)
  let c := (1+Ci*star X)*B*C*T*u
  have hsum : C+X+star X=B := by rw [add_assoc, ← hBC]; noncomm_ring
  have ha : star a*a= -(B+star X*Ci*X) := by
    have hf : star (u*S)*(u*S)= -C := by
      rw [star_mul, mul_assoc, ← mul_assoc (star u),hus,hC,mul_neg,neg_mul,neg_neg,mul_assoc]
    unfold a
    rw [star_mul,star_add,star_one,star_mul,hcs, mul_assoc, ← mul_assoc (star (u*S)), hf]
    simp only [← mul_assoc, mul_add, add_mul, mul_one, one_mul, mul_neg, neg_mul]
    have hleft : star X*Ci*C=star X := by rw [mul_assoc,hCi,mul_one]
    have hright : C*Ci*X=X := by rw [hCi',one_mul]
    rw [hleft,hright]
    noncomm_ring [← hsum]
  have hr : projectionR B a= -(B*star X*Ci*X) := by
    unfold projectionR
    rw [mul_assoc,ha]
    noncomm_ring [hB]
  have hc : a*c-1=u*S*Ci*X*Ci*star X*B*C*T*u := by
    have hh : (1+Ci*X)*(1+Ci*star X)=Ci*B+Ci*X*Ci*star X := by
      rw [← hsum]
      simp only [mul_add,add_mul,one_mul,mul_one,hCi]
      noncomm_ring
    have hh' : Ci*B*B*C=1 := by rw [mul_assoc Ci B B,hB,mul_one,hCi]
    unfold a c
    calc
      _ = u*S*((1+Ci*X)*(1+Ci*star X))*B*C*T*u-1 := by noncomm_ring
      _ = _ := by
        rw [hh]
        have hunit : u*S*(Ci*B)*B*C*T*u=1 := by
          calc
            _ = u*S*(Ci*B*B*C)*T*u := by noncomm_ring
            _ = 1 := by rw [hh',mul_one,mul_assoc u S T,hst,mul_one,hu]
        calc
          _ = u*S*(Ci*B)*B*C*T*u+u*S*Ci*X*Ci*star X*B*C*T*u-1 := by noncomm_ring
          _ = _ := by rw [hunit]; noncomm_ring
  have hs : projectionT B a=projectionT B a*(1-a*c)+a*projectionR B a*c := by
    unfold projectionT projectionR
    noncomm_ring
  exact ⟨hr,hc,hs⟩

omit [Algebra ℝ A] [StarModule ℝ A] in
private theorem projection_defects (Ix Iy : Ideal A) [Ix.IsTwoSided] [Iy.IsTwoSided]
    (hstar : ∀ x : A, star x ∈ Ix ↔ x ∈ Iy)
    (B C Ci S T u X g : A) (hB : B*B=1)
    (hcs : star Ci=Ci) (hCi : Ci*C=1) (hCi' : C*Ci=1)
    (hst : S*T=1) (hu : u*u=1) (hus : star u*u=g)
    (hC : C=star S*(-g)*S) (hBC : B-C=X+star X) (hX : X∈Ix) :
    let a := u*S*(1+Ci*X)
    projectionR B a ∈ projectionIdeal Ix Iy ∧ projectionT B a ∈ projectionIdeal Ix Iy := by
  let a := u*S*(1+Ci*X)
  let c := (1+Ci*star X)*B*C*T*u
  let J := projectionIdeal Ix Iy
  have hXs : star X ∈ Iy := by
    simpa only [star_star] using (hstar (star X)).mp (by simpa only [star_star] using hX)
  obtain ⟨hr,hc,hs⟩ := projectionDefectEquations B C Ci S T u X g hB hcs hCi hCi' hst hu hus hC hBC
  have hrmem : projectionR B a ∈ J := by
    rw [hr]
    apply Submodule.neg_mem
    exact Submodule.mem_sup_right (Ideal.mul_mem_mul
      (Iy.mul_mem_right _ (Iy.mul_mem_left _ hXs)) hX)
  have hcmem : 1-a*c ∈ J := by
    have hc' : a*c-1 ∈ J := by
      rw [hc]
      apply J.mul_mem_right
      apply J.mul_mem_right
      apply J.mul_mem_right
      apply J.mul_mem_right
      exact Submodule.mem_sup_left (Ideal.mul_mem_mul
        (Ix.mul_mem_right _ (Ix.mul_mem_left _ hX)) hXs)
    simpa [neg_sub] using J.neg_mem hc'
  exact ⟨hrmem,hs ▸ J.add_mem (J.mul_mem_left _ hcmem)
    (J.mul_mem_right _ (J.mul_mem_left _ hrmem))⟩

private theorem projection_for_X (Ix Iy : Ideal A) [Ix.IsTwoSided] [Iy.IsTwoSided]
    (hstar : ∀ x : A, star x ∈ Ix ↔ x ∈ Iy)
    (p q g u X : A)
    (hp : p*p=p) (hpq : p*q=q) (hqp : q*p=q)
    (hg : g*g=1) (hps : star p=p) (hgs : star g=g)
    (hgp : g*p=p*g) (hgq : g*q= -(q*g))
    (hu : u*u=1) (hus : star u*u=g)
    (hX : X∈Ix) (hBC : projectionB p g-projectionC q g=X+star X) :
    isProjection (projectionFromA (projectionB p g) (projectionA q g u X)) ∧
    projectionCongruent (projectionIdeal Ix Iy)
      (projectionFromA (projectionB p g) (projectionA q g u X)) := by
  obtain ⟨hBs,hB⟩ := projection_B p g hp hg hps hgs hgp
  obtain ⟨hST,hTS⟩ := projection_shear_inverse p q g hpq hqp hg hgq
  obtain ⟨_,hCiS,hCCi,hCiC⟩ := projection_Cinv (projectionS q g) (projectionSinv q g)
    g hST hTS hg hgs
  obtain ⟨hr,hs⟩ := projection_defects Ix Iy hstar (projectionB p g)
    (projectionC q g) (projectionCinv q g) (projectionS q g) (projectionSinv q g)
    u X g hB hCiS hCiC hCCi hST hu hus rfl hBC hX
  exact ⟨projection_fromA _ _ hB hBs, projection_fromA_congruent _ _ _ hB hBs hr hs⟩

theorem projectionConstruct_valid (Ix Iy : Ideal A) [Ix.IsTwoSided] [Iy.IsTwoSided]
    (hstar : ∀ x : A, star x ∈ Ix ↔ x ∈ Iy)
    (p q g u zx zy : A)
    (hp : p*p=p) (hqcorner : q=p*q*p)
    (hg : g*g=1) (hps : star p=p) (hqs : star q=q) (hgs : star g=g)
    (hgp : g*p=p*g) (hgq : g*q= -(q*g))
    (hu : u*u=1) (hus : star u*u=g)
    (hzx : zx∈Ix) (hzy : zy∈Iy) (hz : p-q*q=zx+zy) :
    isProjection (projectionConstruct p q g u zx zy) ∧
    projectionCongruent (projectionIdeal Ix Iy) (projectionConstruct p q g u zx zy) := by
  have hpq : p*q=q := by
    calc
      _ = p*(p*q*p) := congrArg (p*·) hqcorner
      _ = q := by rw [← mul_assoc,← mul_assoc, hp,← hqcorner]
  have hqp : q*p=q := by
    calc
      _ = (p*q*p)*p := congrArg (·*p) hqcorner
      _ = q := by rw [mul_assoc (p*q),hp,← hqcorner]
  exact projection_for_X Ix Iy hstar p q g u _ hp hpq hqp hg hps hgs hgp hgq hu hus
    (projection_X_mem Ix Iy hstar p q g zx zy hzx hzy)
    (projection_X_eq p q g zx zy hp hpq hqp hg hqs hps hgs hgp hgq hz).symm

def projectionPairIndex (j : Fin 4) : Fin 4 := ![1,0,2,3] j

def projectionPairSign (j : Fin 4) : ℝ := if j=3 then -1 else 1

def projectionBaseCoefficient (a : A) (i : Fin 4) : A := if i=3 then a else 0

noncomputable def projectionCorrectionCoefficient (B a r : A) (i : Fin 4) : A :=
  ![projectionHalfRoot • r,projectionHalfRoot • (B*r),½ • (a*r),½ • (a*r)] i

omit [StarModule ℝ A] in
theorem projectionColumn_coefficient (B a : A) (i : Fin 4) :
    projectionColumn B a i 0 = projectionBaseCoefficient a i +
      projectionCorrectionCoefficient B a (projectionR B a) i := by
  fin_cases i <;> simp [projectionColumn,projectionBaseCoefficient,projectionCorrectionCoefficient,mul_add]

omit [StarModule ℝ A] in
theorem projectionFromA_entry (B a : A) (i j : Fin 4) :
    projectionFromA B a i j=projectionPairSign j •
      (projectionColumn B a i 0 * B * star (projectionColumn B a (projectionPairIndex j) 0)) := by
  unfold projectionFromA projectionRow
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_one,Fin.sum_univ_four,projectionForm]
  fin_cases j <;> simp [projectionPairIndex,projectionPairSign,mul_assoc]

omit [StarModule ℝ A] in
theorem projectionFromA_difference_entry (B a : A) (i j : Fin 4) :
    (projectionFromA B a-(projectionZero : Matrix (Fin 4) (Fin 4) A)) i j =
      let v := projectionBaseCoefficient a
      let w := projectionCorrectionCoefficient B a (projectionR B a)
      let k := projectionPairIndex j
      projectionPairSign j • (w i*B*star (v k+w k) + v i*B*star (w k)) -
        (if i=3 ∧ j=3 then projectionT B a else 0) := by
  rw [Matrix.sub_apply,projectionFromA_entry,projectionColumn_coefficient,projectionColumn_coefficient]
  have hbase : projectionPairSign j •
      (projectionBaseCoefficient a i*B*star (projectionBaseCoefficient a (projectionPairIndex j)))-
        (projectionZero : Matrix (Fin 4) (Fin 4) A) i j= -(if i=3 ∧ j=3 then projectionT B a else 0) := by
    fin_cases i <;> fin_cases j <;> simp [projectionPairSign,projectionBaseCoefficient,projectionPairIndex,
      projectionZero,projectionT,sub_eq_add_neg,add_comm]
  dsimp only
  rw [show (projectionBaseCoefficient a i+projectionCorrectionCoefficient B a (projectionR B a) i)*B*
      star (projectionBaseCoefficient a (projectionPairIndex j)+
        projectionCorrectionCoefficient B a (projectionR B a) (projectionPairIndex j)) =
      projectionCorrectionCoefficient B a (projectionR B a) i*B*
        star (projectionBaseCoefficient a (projectionPairIndex j)+
          projectionCorrectionCoefficient B a (projectionR B a) (projectionPairIndex j))+
      projectionBaseCoefficient a i*B*star (projectionCorrectionCoefficient B a (projectionR B a) (projectionPairIndex j))+
      projectionBaseCoefficient a i*B*star (projectionBaseCoefficient a (projectionPairIndex j)) from by
    rw [star_add]; noncomm_ring]
  rw [smul_add,add_sub_assoc,hbase,sub_eq_add_neg]

noncomputable def projectionFlatParity (g R : A) : Matrix (Fin 4) (Fin 4) A :=
  !![½ • R, ½ • (g*R), 0, 0; ½ • (g*R), ½ • R, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1-R]

theorem projection_flat_parity_algebra (p q g u R : A)
    (hp : p*p=p) (hpq : p*q=q) (hqp : q*p=q)
    (hg : g*g=1) (hps : star p=p) (hqs : star q=q) (hgs : star g=g)
    (hgp : g*p=p*g) (hgq : g*q= -(q*g))
    (hu : u*u=1) (hus : star u*u=g)
    (hR : R=p-q*q) (hqR : q*R=0) (hRu : R*u=u*R) :
    projectionB p g-projectionC q g=g*R+g*R ∧
      projectionFromA (projectionB p g) (projectionA q g u (g*R))=projectionFlatParity g R := by
  let B := projectionB p g
  let S := projectionS q g
  let T := projectionSinv q g
  let C := projectionC q g
  let Ci := projectionCinv q g
  let S0 := projectionSzero p q g
  have hRs : star R=R := by rw [hR,star_sub,star_mul,hps,hqs]
  have hRq : R*q=0 := by simpa only [star_mul, hRs,hqs,star_zero] using congrArg star hqR
  have hpR : p*R=R := by
    rw [hR,mul_sub,hp,← mul_assoc,hpq]
  have hRp : R*p=R := by simpa only [star_mul,hRs,hps] using congrArg star hpR
  have hRR : R*R=R := by
    conv_lhs => lhs; rw [hR]
    rw [sub_mul,hpR,mul_assoc,hqR,mul_zero,sub_zero]
  let Z := g*R
  have hgR : R*g=g*R := by
    rw [hR,sub_mul,mul_sub,hgp]
    have he : g*(q*q)=(q*q)*g := by
      rw [← mul_assoc g q q,hgq,neg_mul,mul_assoc q g q,hgq,mul_neg,neg_neg,← mul_assoc]
    rw [he]
  have hZs : star Z=Z := by unfold Z; rw [star_mul,hRs,hgs,hgR]
  have hRZ : R*Z=Z := by unfold Z; rw [← mul_assoc,hgR,mul_assoc,hRR]
  have hZR : Z*R=Z := by unfold Z; rw [mul_assoc,hRR]
  have hZg : Z*g=R := by unfold Z; rw [mul_assoc g R g,hgR,← mul_assoc,hg,one_mul]
  have hgZ : g*Z=R := by unfold Z; rw [← mul_assoc,hg,one_mul]
  have hZZ : Z*Z=R := by unfold Z; rw [← mul_assoc,hZg,hRR]
  have hBR : B*R=Z := by
    unfold B projectionB Z
    rw [mul_assoc,sub_mul,add_mul,hpR,one_mul,add_sub_cancel_right]
  obtain ⟨hBs,hB⟩ := projection_B p g hp hg hps hgs hgp
  change star B=B at hBs
  change B*B=1 at hB
  have hRB : R*B=Z := by simpa only [star_mul,hRs,hBs,hZs] using congrArg star hBR
  have hBZ : B*Z=R := by rw [← hBR,← mul_assoc,hB,one_mul]
  have hZB : Z*B=R := by simpa only [star_mul,hZs,hBs,hRs] using congrArg star hBZ
  obtain ⟨_,_,hS'⟩ := shear_identities p q g hpq hqp hg hgq
  have hS : S=S0+R := by
    change S = S0 + (1+projectionEven g*q)*(p-q*q) at hS'
    rw [hS',← hR,add_mul,one_mul,mul_assoc,hqR,mul_zero,add_zero]
  have hS0R : S0*R=0 := by
    unfold S0 projectionSzero
    rw [add_mul,sub_mul,one_mul,hpR,sub_self,mul_assoc,hqR,mul_zero,add_zero]
  have hRS0 : R*S0=0 := by
    unfold S0 projectionSzero
    rw [mul_add,mul_sub,mul_one,hRp,sub_self,← mul_assoc,hgR,mul_assoc,hRq,mul_zero,zero_add]
  have hSR : S*R=R := by rw [hS,add_mul,hS0R,hRR,zero_add]
  have hRS : R*S=R := by rw [hS,mul_add,hRS0,hRR,zero_add]
  have hC : C=B-Z-Z := by
    have h0 := projection_szero p q g hp hpq hqp hg hqs hps hgs hgp hgq
    change star S0*g*S0=g*(1-p-q*q) at h0
    have hz : star S0*g*R=0 := by
      have hz' : star S0*R=0 := by simpa only [star_mul,hRs,star_zero] using congrArg star hRS0
      rw [mul_assoc,← hgR,← mul_assoc,hz',zero_mul]
    have hz' : R*g*S0=0 := by rw [hgR,mul_assoc,hRS0,mul_zero]
    unfold C projectionC
    change star S*(-g)*S=B-Z-Z
    rw [hS,star_add,hRs]
    calc
      _ = -(star S0*g*S0+star S0*g*R+R*g*S0+R*g*R) := by noncomm_ring
      _ = _ := by
        rw [h0,hz,hz',hgR,mul_assoc,hRR]
        unfold B projectionB Z
        rw [hR]
        noncomm_ring
  have hBC : B-C=Z+Z := by rw [hC]; noncomm_ring
  obtain ⟨hST,hTS⟩ := projection_shear_inverse p q g hpq hqp hg hgq
  change S*T=1 at hST
  change T*S=1 at hTS
  obtain ⟨_,_,_,hCiC⟩ := projection_Cinv S T g hST hTS hg hgs
  change Ci*C=1 at hCiC
  have hCR : C*R= -Z := by rw [hC,sub_mul,sub_mul,hBR,hZR,sub_self,zero_sub]
  have hCiZ : Ci*Z= -R := by
    have he := congrArg (Ci*·) hCR
    rw [← mul_assoc,hCiC,one_mul,mul_neg] at he
    simpa only [neg_neg] using congrArg Neg.neg he.symm
  let a := projectionA q g u Z
  have ha : a=u*S*(1-R) := by
    change u*S*(1+Ci*Z)=_
    rw [hCiZ,sub_eq_add_neg]
  have haR : a*R=0 := by
    rw [ha,mul_assoc,sub_mul,one_mul,hRR,sub_self,mul_zero]
  have hRa : R*a=0 := by
    rw [ha,← mul_assoc,← mul_assoc,hRu,mul_assoc u R S,hRS,mul_assoc u R (1-R),
      mul_sub,mul_one,hRR,sub_self,mul_zero]
  have hRas : R*star a=0 := by simpa only [star_mul,hRs,star_zero] using congrArg star haR
  have hasR : star a*R=0 := by simpa only [star_mul,hRs,star_zero] using congrArg star hRa
  have haa : star a*a= -(B-Z) := by
    have hf : star (u*S)*(u*S)= -C := by
      change _ = -(star S*(-g)*S)
      rw [star_mul,mul_assoc,← mul_assoc (star u),hus,mul_neg,neg_mul,neg_neg,mul_assoc]
    rw [ha,star_mul,star_sub,star_one,hRs,mul_assoc,← mul_assoc (star (u*S)),hf,
      hC]
    simp only [mul_neg,neg_mul]
    calc
      _ = -((1-R)*(B-Z-Z)*(1-R)) := by noncomm_ring
      _ = _ := by
        have hleft : (1-R)*(B-Z-Z)=B-Z := by
          simp only [sub_mul,mul_sub,one_mul,hRB,hRZ]
          noncomm_ring
        rw [hleft, mul_sub, mul_one, sub_mul,hBR,hZR,sub_self,sub_zero]
  have hr : projectionR B a=R := by
    unfold projectionR
    rw [mul_assoc,haa,mul_neg,mul_sub,hB,hBZ]
    noncomm_ring
  let c := T*u
  have hac : a*c=1-R := by
    unfold c
    rw [ha]
    calc
      _ = u*S*((1-R)*T)*u := by noncomm_ring
      _ = _ := by
        have hRT : R*T=R := by
          calc
            _ = (R*S)*T := by rw [hRS]
            _ = R := by rw [mul_assoc,hST,mul_one]
        rw [sub_mul,one_mul,hRT,mul_sub,mul_assoc u S T,hST,mul_one,
          mul_assoc u S R,hSR,sub_mul,hu,mul_assoc u R u,hRu,← mul_assoc u u R,hu,one_mul]
  have hs : projectionT B a=R := by
    have hsA : projectionT B a*a=a*projectionR B a := by unfold projectionT projectionR; noncomm_ring
    have hsAR : projectionT B a*a=0 := by rw [hsA,hr,haR]
    have hsR : projectionT B a*R=R := by
      unfold projectionT
      rw [add_mul,one_mul,mul_assoc,mul_assoc,hasR,mul_zero,mul_zero,add_zero]
    calc
      _ = projectionT B a*(a*c+R) := by rw [hac,sub_add_cancel,mul_one]
      _ = _ := by rw [mul_add,← mul_assoc,hsAR,zero_mul,hsR,zero_add]
  refine ⟨hBC,?_⟩
  change projectionFromA B a=projectionFlatParity g R
  have hVa : projectionColumn B a =
      (!![projectionHalfRoot • R;projectionHalfRoot • Z;0;a] : Matrix (Fin 4) (Fin 1) A) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projectionColumn,hr,hBR,haR,mul_add]
  have hlast : -(a*B*star a)=1-R := by
    change 1+a*B*star a=R at hs
    calc
      _ = 1-(1+a*B*star a) := by noncomm_ring
      _ = _ := by rw [hs]
  have hZa : a*Z=0 := by
    rw [show Z=R*g from hgR.symm,← mul_assoc,haR,zero_mul]
  have hZas : Z*star a=0 := by unfold Z; rw [mul_assoc,hRas,mul_zero]
  have hFlat : projectionFlatParity g R =
      !![½ • R, ½ • Z, 0, 0; ½ • Z, ½ • R, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1-R] := rfl
  unfold projectionFromA projectionRow
  rw [hVa,hFlat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [projectionForm, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four,Fin.sum_univ_one] <;>
    simp [hBR,hRB,hBZ,hZB,hRs,hZs,haR,hRas,hZa,hZas,hRR,hRZ,hZR,hZZ,star_smul,star_trivial,
      smul_smul,projectionHalfRoot_sq, ← mul_assoc,hlast]
  
omit [StarRing A] [StarModule ℝ A] in
private theorem projectionPoly_const (a : A) : ProjectionPolynomial (fun _ => a) :=
  ⟨Polynomial.C a, fun _ => Polynomial.eval_C⟩

omit [StarRing A] [StarModule ℝ A] in
private theorem projectionPoly_var : ProjectionPolynomial (fun t => algebraMap ℝ A t) :=
  ⟨Polynomial.X, fun _ => Polynomial.eval_X⟩

omit [StarRing A] [StarModule ℝ A] in
private theorem projectionPoly_add {f h : ℝ → A} (hf : ProjectionPolynomial f)
    (hh : ProjectionPolynomial h) : ProjectionPolynomial (fun t => f t+h t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hh
  exact ⟨p+q, fun t => by rw [Polynomial.eval_add,hp,hq]⟩

private def projectionPoly_eval (t : ℝ) : Polynomial A →+* A :=
  Polynomial.eval₂RingHom' (RingHom.id A) (algebraMap ℝ A t)
    (fun b => (Algebra.commutes t b).symm)

omit [StarRing A] [StarModule ℝ A] in
private theorem projectionPoly_sub {f h : ℝ → A} (hf : ProjectionPolynomial f)
    (hh : ProjectionPolynomial h) : ProjectionPolynomial (fun t => f t-h t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hh
  refine ⟨p-q, fun t => ?_⟩
  change projectionPoly_eval t (p-q)=f t-h t
  rw [map_sub]
  exact congrArg₂ (·-·) (hp t) (hq t)

omit [StarRing A] [StarModule ℝ A] in
private theorem projectionPoly_mul {f h : ℝ → A} (hf : ProjectionPolynomial f)
    (hh : ProjectionPolynomial h) : ProjectionPolynomial (fun t => f t*h t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hh
  refine ⟨p*q, fun t => ?_⟩
  change projectionPoly_eval t (p*q)=f t*h t
  rw [map_mul]
  exact congrArg₂ (·*·) (hp t) (hq t)

private theorem projectionPoly_star {f : ℝ → A} (hf : ProjectionPolynomial f) :
    ProjectionPolynomial (fun t => star (f t)) := by
  obtain ⟨p,hp⟩ := hf
  simp_rw [← hp]
  clear hp f
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,star_add]
    exact projectionPoly_add hp hq
  | monomial n a =>
    refine ⟨Polynomial.monomial n (star a), ?_⟩
    intro t
    simp only [Polynomial.eval_monomial,star_mul,star_pow,← algebraMap_star_comm,star_trivial]
    have hc : Commute (algebraMap ℝ A t) (star a) := Algebra.commutes t (star a)
    exact (hc.pow_left n).eq.symm

omit [StarRing A] [StarModule ℝ A] in
private theorem projectionPoly_smul (c : ℝ) {f : ℝ → A} (hf : ProjectionPolynomial f) :
    ProjectionPolynomial (fun t => c • f t) := by
  simp only [Algebra.smul_def]
  exact projectionPoly_mul (projectionPoly_const _) hf

theorem projectionPath_polynomial (p q g u zx zy R : A) (i j : Fin 4) :
    ProjectionPolynomial (fun t => projectionPath p q g u zx zy R t i j) := by
  have hx : ProjectionPolynomial (fun t => (1-t) • projectionX p q g zx zy + t • R) := by
    simp only [Algebra.smul_def,map_sub,map_one]
    exact projectionPoly_add (projectionPoly_mul
      (projectionPoly_sub (projectionPoly_const _) projectionPoly_var) (projectionPoly_const _))
      (projectionPoly_mul projectionPoly_var (projectionPoly_const _))
  have ha : ProjectionPolynomial (fun t => projectionA q g u ((1-t) •
      projectionX p q g zx zy+t • R)) := by
    unfold projectionA
    exact projectionPoly_mul (projectionPoly_const _) (projectionPoly_add (projectionPoly_const _)
      (projectionPoly_mul (projectionPoly_const _) hx))
  have hr : ProjectionPolynomial (fun t => projectionR (projectionB p g)
      (projectionA q g u ((1-t) • projectionX p q g zx zy+t • R))) := by
    unfold projectionR
    exact projectionPoly_add (projectionPoly_const _) (projectionPoly_mul
      (projectionPoly_mul (projectionPoly_const _) (projectionPoly_star ha)) ha)
  unfold projectionPath projectionFromA projectionRow projectionColumn
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,Fin.sum_univ_one,
      projectionForm, Matrix.cons_val_zero, Matrix.of_apply] <;>
    repeat first | exact hr | exact ha | apply projectionPoly_const | apply projectionPoly_add |
      apply projectionPoly_mul |
      apply projectionPoly_star | apply projectionPoly_smul

theorem projectionPath_parity_valid (Ix Iy : Ideal A) [Ix.IsTwoSided] [Iy.IsTwoSided]
    (hstar : ∀ x : A, star x ∈ Ix ↔ x ∈ Iy)
    (p q g u zx zy R : A)
    (hp : p*p=p) (hqcorner : q=p*q*p)
    (hg : g*g=1) (hps : star p=p) (hqs : star q=q) (hgs : star g=g)
    (hgp : g*p=p*g) (hgq : g*q= -(q*g))
    (hu : u*u=1) (hus : star u*u=g)
    (hzx : zx∈Ix) (hzy : zy∈Iy) (hz : p-q*q=zx+zy)
    (hR : R=p-q*q) (hRJ : R∈projectionIdeal Ix Iy)
    (hqR : q*R=0) (hRu : R*u=u*R) :
    projectionPath p q g u zx zy (g*R) 0=projectionConstruct p q g u zx zy ∧
    projectionPath p q g u zx zy (g*R) 1=projectionFlatParity g R ∧
    (∀ t : ℝ, isProjection (projectionPath p q g u zx zy (g*R) t) ∧
      projectionCongruent (projectionIdeal Ix Iy) (projectionPath p q g u zx zy (g*R) t)) ∧
    (∀ i j, ProjectionPolynomial (fun t => projectionPath p q g u zx zy (g*R) t i j)) := by
  have hpq : p*q=q := by
    calc
      _ = p*(p*q*p) := congrArg (p*·) hqcorner
      _ = q := by rw [← mul_assoc,← mul_assoc,hp,← hqcorner]
  have hqp : q*p=q := by
    calc
      _ = (p*q*p)*p := congrArg (·*p) hqcorner
      _ = q := by rw [mul_assoc (p*q),hp,← hqcorner]
  obtain ⟨hBC,hflat⟩ := projection_flat_parity_algebra p q g u R hp hpq hqp hg hps hqs hgs hgp hgq hu hus hR hqR hRu
  let X := projectionX p q g zx zy
  have hXi : X∈Ix := projection_X_mem Ix Iy hstar p q g zx zy hzx hzy
  have hRi : R∈Ix := by
    have hle : projectionIdeal Ix Iy ≤ Ix := sup_le Ideal.mul_le_left Ideal.mul_le_right
    exact hle hRJ
  have hX : X+star X=projectionB p g-projectionC q g :=
    projection_X_eq p q g zx zy hp hpq hqp hg hqs hps hgs hgp hgq hz
  have hRs : star (g*R)=g*R := by
    have hRstar : star R=R := by rw [hR,star_sub,star_mul,hps,hqs]
    rw [star_mul,hRstar,hgs,hR,sub_mul,mul_sub,hgp]
    have he : g*(q*q)=(q*q)*g := by
      rw [← mul_assoc g q q,hgq,neg_mul,mul_assoc q g q,hgq,mul_neg,neg_neg,← mul_assoc]
    rw [he]
  refine ⟨?_,?_,?_,projectionPath_polynomial p q g u zx zy (g*R)⟩
  · simp [projectionPath,projectionConstruct]
  · simpa [projectionPath] using hflat
  · intro t
    have htI : (1-t) • X+t • (g*R)∈Ix :=
      Ix.add_mem (ideal_smul Ix _ hXi) (ideal_smul Ix _ (Ix.mul_mem_left g hRi))
    have htBC : projectionB p g-projectionC q g =
        ((1-t) • X+t • (g*R))+star ((1-t) • X+t • (g*R)) := by
      simp only [star_add,star_smul,star_trivial,hRs]
      calc
        _ = (1-t) • (X+star X)+t • (g*R+g*R) := by rw [hX,← hBC]; module
        _ = _ := by module
    exact projection_for_X Ix Iy hstar p q g u _ hp hpq hqp hg hps hgs hgp hgq hu hus htI htBC

end Novikov
