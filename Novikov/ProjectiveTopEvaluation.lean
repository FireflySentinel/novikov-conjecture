module

public import Novikov.ProjectiveBinaryDegree
public import Novikov.ProjectiveBinaryChernEvaluation

@[expose] public section

noncomputable section

open CategoryTheory

namespace Novikov

theorem complexProjectiveTopChern_fundamental_abs (n : ℕ) (M : ClosedOrientedManifold.{0} (2*(n+1)))
    (e : M.space ≃ₜ complexProjectiveTop (n+1)) :
    |rationalEvenPower (complexProjectiveTop (n+1)) (complexProjectiveFirstChernClass (n+1)) (n+1)
      (rationalHomologyMap (TopCat.ofHom (e : ContinuousMap M.space (complexProjectiveTop (n+1)))) (2*(n+1))
        M.rationalFundamentalClass)| = 1 := by
  let X := complexProjectiveTop (n+1)
  let F := rationalEvenPower X (complexProjectiveFirstChernClass (n+1)) (n+1)
  let g : M.space ⟶ X := TopCat.ofHom (e : ContinuousMap M.space X)
  let a : integralHomology (complexProjectiveTop 1) 2 := (orientedComplexProjectiveSpace 0).fundamentalClass
  have ha : complexProjectiveFirstChernClass 1
      (integralToRationalHomology (complexProjectiveTop 1) 2 a) ≠ 0 := by
    intro hz
    have h : |complexProjectiveFirstChernClass 1
        (integralToRationalHomology (complexProjectiveTop 1) 2 a)| = 1 :=
      complexProjectiveFirstChern_fundamentalClass_abs
    rw [hz,abs_zero] at h
    exact zero_ne_one h
  have h₀ := projectiveFactorIntegralTopClass_rationalize a n
  obtain ⟨m,hm⟩ := projectiveBinaryProduct_fundamental_multiple n M e _ ha _ h₀
  have hb : rationalHomologyMap (projectiveBinaryProductMap (n+1)) (2*(n+1))
      (projectiveFactorTopClass (integralToRationalHomology (complexProjectiveTop 1) 2 a) n) =
        (((n+1).factorial : ℚ) * (m : ℚ)) • rationalHomologyMap g (2*(n+1)) M.rationalFundamentalClass := by
    have hc : (projectiveBinaryProductMap (n+1) ≫
        TopCat.ofHom (e.symm : ContinuousMap X M.space)) ≫ g = projectiveBinaryProductMap (n+1) := by
      apply ConcreteCategory.hom_ext
      intro p
      exact e.apply_symm_apply _
    have h := congrArg (rationalHomologyMap g (2*(n+1))) hm
    rw [map_smul,← LinearMap.comp_apply,← rationalHomologyMap_comp,hc] at h
    exact h
  have hN : |F (rationalHomologyMap (projectiveBinaryProductMap (n+1)) (2*(n+1))
      (projectiveFactorTopClass (integralToRationalHomology (complexProjectiveTop 1) 2 a) n))| =
        ((n+1).factorial : ℚ) :=
    projectiveBinaryProduct_topChern_eval_abs n
  have hi : rationalHomologyMap g (2*(n+1)) M.rationalFundamentalClass =
      integralToRationalHomology X (2*(n+1)) (integralHomologyMap g (2*(n+1)) M.fundamentalClass) :=
    ConcreteCategory.congr_hom (integralToRationalHomology_natural g (2*(n+1))) M.fundamentalClass
  obtain ⟨j,hj⟩ := complexProjectiveChernPower_integralHomology (n+1) n
    (integralHomologyMap g (2*(n+1)) M.fundamentalClass)
  have hj' : (j : ℚ) = F (rationalHomologyMap g (2*(n+1)) M.rationalFundamentalClass) :=
    hj.trans (congrArg F hi.symm)
  have hF : (0 : ℚ) < ((n+1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (n+1)
  rw [hb,map_smul,smul_eq_mul,← hj',abs_mul,abs_mul,abs_of_pos hF,mul_assoc] at hN
  have hq : |(m : ℚ)| * |(j : ℚ)| = 1 :=
    mul_left_cancel₀ (ne_of_gt hF) (hN.trans (mul_one _).symm)
  have hz : |m| * |j| = 1 :=
    Int.cast_injective (α := ℚ) (by simpa only [Int.cast_mul,Int.cast_abs,Int.cast_one] using hq)
  have hj1 : |j| = 1 := Int.eq_one_of_mul_eq_one_left (abs_nonneg j) hz
  change |F (rationalHomologyMap g (2*(n+1)) M.rationalFundamentalClass)| = 1
  rw [← hj',← Int.cast_abs,hj1,Int.cast_one]

theorem positivelyOrientedComplexProjective_topChern_eq_one (k : ℕ) :
    let M := positivelyOrientedComplexProjective k
    let X := complexProjectiveTop (2*(k+1))
    let f : M.space ⟶ X := TopCat.ofHom (positivelyOrientedComplexProjectiveHomeomorph k : ContinuousMap M.space X)
    let d : 4*(k+1)=2*(2*(k+1)) := by omega
    rationalEvenPower X (complexProjectiveFirstChernClass (2*(k+1))) (2*(k+1))
      (rationalHomologyMap f (2*(2*(k+1))) (d ▸ M.rationalFundamentalClass)) = 1 := by
  intro M X f d
  have key : ∀ (q : ℕ) (N : ClosedOrientedManifold.{0} q) (h : q = 2*(2*(k+1)))
      (e : N.space ≃ₜ complexProjectiveTop (2*(k+1))),
      |rationalEvenPower (complexProjectiveTop (2*(k+1))) (complexProjectiveFirstChernClass (2*(k+1))) (2*(k+1))
        (rationalHomologyMap (TopCat.ofHom (e : ContinuousMap N.space (complexProjectiveTop (2*(k+1)))))
          (2*(2*(k+1))) (h ▸ N.rationalFundamentalClass))| = 1 := by
    intro q N h e
    subst h
    exact complexProjectiveTopChern_fundamental_abs (2*k+1) N e
  have h := key _ M d (positivelyOrientedComplexProjectiveHomeomorph k)
  have hp := positivelyOrientedComplexProjective_topChern_positive k
  exact (abs_of_pos hp).symm.trans h

end Novikov
