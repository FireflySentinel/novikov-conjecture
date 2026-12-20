module

public import Novikov.BottSamplingLaurent
public import Novikov.BottIndexNaturality

@[expose] public section

noncomputable section

open scoped Classical unitInterval
open Set Filter MeasureTheory Bost

namespace Novikov.BottIndex

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

variable (f : A →+* B) (hf : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C*‖x‖)
    (hlin : ∀ (r : ℂ) (x : A), f (r • x)=r • f x)

def ringCLM : A →L[ℂ] B :=
  ({ toFun := f, map_add' := map_add f, map_smul' := hlin } : A →ₗ[ℂ] B).mkContinuous
    (Classical.choose hf) (Classical.choose_spec hf)

omit [CompleteSpace A] [CompleteSpace B] in
@[simp] theorem ringCLM_apply (a : A) : ringCLM f hf hlin a=f a := rfl

def ringLaurentMap : Laurent A →+* Laurent B := Ell1.map (Multiplicative ℤ) f hf

omit [NormedAlgebra ℂ A] [NormedAlgebra ℂ B] in
@[simp] theorem ringLaurentMap_apply (a : Laurent A) (g : Multiplicative ℤ) : ringLaurentMap f hf a g=f (a g) := rfl

theorem ringLaurentMap_eq : (ringLaurentMap f hf).toAddMonoidHom=laurentMap (ringCLM f hf hlin) := by
  ext a g
  rfl

omit [NormedAlgebra ℂ A] [NormedAlgebra ℂ B] in
theorem ringLaurentMap_continuous : Continuous (ringLaurentMap f hf) := Ell1.continuous_map f hf

include hlin in
theorem ringLaurentMap_smul (r : ℂ) (a : Laurent A) :
    ringLaurentMap f hf (r • a)=r • ringLaurentMap f hf a := by
  ext g
  exact hlin _ _

omit [NormedAlgebra ℂ A] [NormedAlgebra ℂ B] in
theorem ringLaurentMap_trunc (r : ℕ) (a : Laurent A) :
    ringLaurentMap f hf (Ell1.trunc (radiusFinset r) a)=Ell1.trunc (radiusFinset r) (ringLaurentMap f hf a) := by
  ext g
  simp only [ringLaurentMap_apply,Ell1.trunc_apply]
  split_ifs <;> simp

theorem fixedSamplingLaurent_ringMap (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (a : C(LoopCircle,A)) :
    fixedSamplingLaurent F c (loopMap (ringCLM f hf hlin) a)=ringLaurentMap f hf (fixedSamplingLaurent F c a) := by
  rw [fixedSamplingLaurent_map,← ringLaurentMap_eq f hf hlin]
  rfl

section Adjoint

variable [StarRing A] [StarModule ℂ A] [ContinuousStar A]
    [StarRing B] [StarModule ℂ B] [ContinuousStar B]
variable (hs : ∀ x : A, f (star x)=star (f x))

include hs in
theorem ringLaurentMap_sharp (J : A) (a : Laurent A) :
    ringLaurentMap f hf (sharpLaurent J a)=sharpLaurent (f J) (ringLaurentMap f hf a) := by
  ext g
  change f (sharpLaurent J a g)=sharpLaurent (f J) (ringLaurentMap f hf a) g
  rw [sharpLaurent_apply,sharpLaurent_apply,map_mul,map_mul,hs,ringLaurentMap_apply]

omit [NormedAlgebra ℂ A] [NormedAlgebra ℂ B] [StarRing A] [StarModule ℂ A] [ContinuousStar A] [StarRing B] [StarModule ℂ B] [ContinuousStar B] in
theorem ringLaurentMap_hT (a : Laurent A) (ha : Summable fun k => tc k • a^k) :
    ringLaurentMap f hf (hT a)=hT (ringLaurentMap f hf a) := by
  unfold hT
  rw [ha.map_tsum (ringLaurentMap f hf) (ringLaurentMap_continuous f hf)]
  apply tsum_congr
  intro n
  rw [map_nsmul,map_pow]

include hlin in
omit [StarRing A] [StarModule ℂ A] [ContinuousStar A] [StarRing B] [StarModule ℂ B] [ContinuousStar B] in
theorem ringLaurentMap_quarterDefect (a b : Laurent A) :
    ringLaurentMap f hf (quarterDefect a b)=quarterDefect (ringLaurentMap f hf a) (ringLaurentMap f hf b) := by
  rw [quarterDefect,ringLaurentMap_smul f hf hlin,map_sub,map_one,map_mul]
  rfl

include hlin hs in
theorem ringLaurentMap_polar (J : A) (a : Laurent A)
    (ha : Summable fun k => tc k • quarterDefect a (sharpLaurent J a)^k) :
    ringLaurentMap f hf (polarLaurent J a)=polarLaurent (f J) (ringLaurentMap f hf a) := by
  unfold polarLaurent polarFactor
  rw [map_mul,map_add,map_one,map_nsmul,ringLaurentMap_hT f hf _ ha,
    ringLaurentMap_quarterDefect f hf hlin,ringLaurentMap_sharp f hf hs]

end Adjoint

end Novikov.BottIndex
