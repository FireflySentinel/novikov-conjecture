module

public import Novikov.BottPolarSampling
public import Novikov.BottProduct

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator
open Matrix Bost

namespace Novikov.BottIndex

set_option backward.isDefEq.respectTransparency false

section Coefficient

variable {K A d e f : Type*} [CommRing K] [Ring A] [Algebra K A]

def scalarCoefficient (p : Matrix d e K) (a : A) : Matrix d e A := fun i j=>p i j • a

theorem scalarCoefficient_mul [Fintype e] (p : Matrix d e K) (q : Matrix e f K) (a b : A) :
    scalarCoefficient (p*q) (a*b)=scalarCoefficient p a*scalarCoefficient q b := by
  ext i j
  change (∑ k,p i k*q k j) • (a*b)=∑ k,(p i k • a)*(q k j • b)
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => (smul_mul_smul_comm _ _ _ _).symm

theorem scalarCoefficient_add (p : Matrix d e K) (a b : A) :
    scalarCoefficient p (a+b)=scalarCoefficient p a+scalarCoefficient p b := by ext; simp [scalarCoefficient,smul_add]

theorem scalarCoefficient_add_left (p q : Matrix d e K) (a : A) :
    scalarCoefficient (p+q) a=scalarCoefficient p a+scalarCoefficient q a := by ext; simp [scalarCoefficient,add_smul]

@[simp] theorem scalarCoefficient_zero (p : Matrix d e K) : scalarCoefficient p (0:A)=0 := by ext; simp [scalarCoefficient]
@[simp] theorem scalarCoefficient_zero_left (a : A) : scalarCoefficient (0:Matrix d e K) a=0 := by ext; simp [scalarCoefficient]
@[simp] theorem scalarCoefficient_one [DecidableEq d] : scalarCoefficient (1:Matrix d d K) (1:A)=1 := by
  ext i j; by_cases hij : i=j <;> simp [scalarCoefficient,Matrix.one_apply,hij]

theorem scalarCoefficient_star [StarRing K] [StarRing A] [StarModule K A] (p : Matrix d e K) (a : A) :
    (scalarCoefficient p a)ᴴ=scalarCoefficient pᴴ (star a) := by ext i j; simp [scalarCoefficient,Matrix.conjTranspose_apply,star_smul]

variable [Fintype d] [DecidableEq d]

def scalarSupportHom (p : Matrix d d K) (hp : p*p=p) : A×A →+* Matrix d d A where
  toFun a := scalarCoefficient p a.1+scalarCoefficient (1-p) a.2
  map_zero' := by simp
  map_one' := by
    change scalarCoefficient p (1:A)+scalarCoefficient (1-p) (1:A)=1
    rw [← scalarCoefficient_add_left,add_comm p,sub_add_cancel,scalarCoefficient_one]
  map_add' a b := by
    change scalarCoefficient p (a.1+b.1)+scalarCoefficient (1-p) (a.2+b.2)=_
    rw [scalarCoefficient_add,scalarCoefficient_add]; abel
  map_mul' a b := by
    have hq : (1-p)*(1-p)=1-p := by simp [mul_sub,sub_mul,hp]
    have hpq : p*(1-p)=0 := by rw [mul_sub,Matrix.mul_one,hp,sub_self]
    have hqp : (1-p)*p=0 := by rw [sub_mul,Matrix.one_mul,hp,sub_self]
    change scalarCoefficient p (a.1*b.1)+scalarCoefficient (1-p) (a.2*b.2)=
      (scalarCoefficient p a.1+scalarCoefficient (1-p) a.2)*(scalarCoefficient p b.1+scalarCoefficient (1-p) b.2)
    simp [Matrix.add_mul,Matrix.mul_add,← scalarCoefficient_mul,hp,hq,hpq,hqp]

theorem scalarSupportHom_sharp [StarRing K] [StarRing A] [StarModule K A]
    (p L : Matrix d d K) (hp : p*p=p) (hL : L*L=1) (hpL : pᴴ*L=L*p)
    (J : A) (a : A×A) :
    scalarSupportHom p hp (J*star a.1*J,J*star a.2*J)=
      scalarCoefficient L J*(scalarSupportHom p hp a)ᴴ*scalarCoefficient L J := by
  have h₁ : L*pᴴ*L=p := by rw [Matrix.mul_assoc,hpL,← Matrix.mul_assoc,hL,Matrix.one_mul]
  have h₂ : L*(1-p)ᴴ*L=1-p := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hL,h₁]
  change scalarCoefficient p (J*star a.1*J)+scalarCoefficient (1-p) (J*star a.2*J)=
    scalarCoefficient L J*(scalarCoefficient p a.1+scalarCoefficient (1-p) a.2)ᴴ*scalarCoefficient L J
  rw [Matrix.conjTranspose_add,scalarCoefficient_star,scalarCoefficient_star,Matrix.mul_add,Matrix.add_mul]
  simp only [← scalarCoefficient_mul,h₁,h₂]

end Coefficient

section Continuous

variable {Y R d : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [SMulCommClass ℝ ℂ R] [Fintype d] [DecidableEq d]

local notation "CA" => C(Y,R)
local notation "CK" => C(Y,ℂ)
local notation "D" => Matrix d d CA

local instance : ContinuousStar CA := ⟨by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_star.comp continuous_eval⟩

local instance scalarSupportedNormTopology : TopologicalSpace D :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing D)))))

local instance : ContinuousStar D := inferInstanceAs (@ContinuousStar D instTopologicalSpaceMatrix inferInstance)

omit [CompactSpace Y] [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] [SMulCommClass ℝ ℂ R] in
theorem scalarSupportHom_smul_complex (p : Matrix d d CK) (hp : p*p=p) (r : ℂ) (a : CA×CA) :
    scalarSupportHom p hp (r • a)=r • scalarSupportHom p hp a := by
  ext i j y
  change p i j y • (r • a.1 y)+(1-p) i j y • (r • a.2 y)=
    r • (p i j y • a.1 y+(1-p) i j y • a.2 y)
  calc
    _ = r • (p i j y • a.1 y)+r • ((1-p) i j y • a.2 y) := by
      rw [smul_comm (p i j y) r,smul_comm ((1-p) i j y) r]
    _ = _ := (smul_add _ _ _).symm

omit [CompactSpace Y] [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] in
theorem scalarSupportHom_smul_real (p : Matrix d d CK) (hp : p*p=p) (r : ℝ) (a : CA×CA) :
    scalarSupportHom p hp (r • a)=r • scalarSupportHom p hp a := by
  ext i j y
  change p i j y • (r • a.1 y)+(1-p) i j y • (r • a.2 y)=
    r • (p i j y • a.1 y+(1-p) i j y • a.2 y)
  calc
    _ = r • (p i j y • a.1 y)+r • ((1-p) i j y • a.2 y) := by
      rw [← smul_comm r (p i j y),← smul_comm r ((1-p) i j y)]
    _ = _ := by simp only [Algebra.smul_def]; rw [mul_add]

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] [SMulCommClass ℝ ℂ R] in
theorem scalarSupportHom_continuous (p : Matrix d d CK) (hp : p*p=p) :
    Continuous (scalarSupportHom (A:=CA) p hp) := by
  apply continuous_matrix
  intro i j
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun w : (CA×CA)×Y => p i j w.2 • w.1.1 w.2+(1-p) i j w.2 • w.1.2 w.2
  exact (((p i j).continuous.comp continuous_snd).smul (continuous_eval.comp ((continuous_fst.fst).prodMk continuous_snd))).add
    ((((1-p) i j).continuous.comp continuous_snd).smul (continuous_eval.comp ((continuous_fst.snd).prodMk continuous_snd)))

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] [SMulCommClass ℝ ℂ R] in
theorem scalarSupportHom_bound (p : Matrix d d CK) (hp : p*p=p) :
    ∃ C : ℝ,∀ a : CA×CA, ‖scalarSupportHom p hp a‖≤C*‖a‖ := by
  let f : CA×CA →ₗ[ℂ] D :=
    { toFun := scalarSupportHom p hp
      map_add' := map_add (scalarSupportHom p hp)
      map_smul' := scalarSupportHom_smul_complex p hp }
  obtain ⟨C,_,hC⟩ := SemilinearMapClass.bound_of_continuous f (scalarSupportHom_continuous p hp)
  exact ⟨C,hC⟩

def scalarSupportLaurent (p : Matrix d d CK) (hp : p*p=p) (a : Laurent CA) (b : Laurent CA) : Laurent D :=
  ringLaurentMap (scalarSupportHom p hp) (scalarSupportHom_bound p hp) (pairLaurent a b)

omit [NormedAlgebra ℝ R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem scalarSupportLaurent_sharp (p L : Matrix d d CK) (hp : p*p=p) (hL : L*L=1) (hpL : pᴴ*L=L*p)
    (J : CA) (a b : Laurent CA) :
    scalarSupportLaurent p hp (sharpLaurent J a) (sharpLaurent J b)=
      sharpLaurent (scalarCoefficient L J) (scalarSupportLaurent p hp a b) := by
  apply Ell1.ext
  intro g
  change scalarSupportHom p hp (sharpLaurent J a g,sharpLaurent J b g)=
    sharpLaurent (scalarCoefficient L J) (scalarSupportLaurent p hp a b) g
  rw [sharpLaurent_apply,sharpLaurent_apply,sharpLaurent_apply]
  exact scalarSupportHom_sharp p L hp hL hpL J (a g⁻¹,b g⁻¹)

end Continuous

end Novikov.BottIndex
