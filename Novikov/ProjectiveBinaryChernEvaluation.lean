module

public import Novikov.ProjectiveBinaryChern
public import Novikov.ComplexProjectiveChernSignature

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace Novikov

def projectiveFactorChernSum (n : ℕ) : rationalCohomology (TopCat.of (Fin n → ComplexProjectiveSpace 2)) 2 :=
  ∑ i : Fin n, rationalCohomologyMap (projectiveFactorEvaluation i) 2 (complexProjectiveFirstChernClass 1)

def projectiveFactorTailCons (n : ℕ) :
    topologicalProduct (TopCat.of (Fin n → ComplexProjectiveSpace 2)) (complexProjectiveTop 1) ⟶
      TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2) :=
  TopCat.ofHom ⟨fun p => Fin.cons (α:=fun _ : Fin (n+1) => ComplexProjectiveSpace 2) p.2 p.1,
    (projectiveFactorSplit n).symm.continuous.comp continuous_swap⟩

def projectiveSingleFactor : complexProjectiveTop 1 ⟶ TopCat.of (Fin 1 → ComplexProjectiveSpace 2) :=
  TopCat.ofHom ⟨fun z _ => z, continuous_pi fun _ => continuous_id⟩

def projectiveFactorTopClass (a : rationalHomology (complexProjectiveTop 1) 2) :
    (n : ℕ) → rationalHomology (TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)) (2*(n+1))
  | 0 => rationalHomologyMap projectiveSingleFactor 2 a
  | n+1 => rationalHomologyMap (projectiveFactorTailCons (n+1)) (2*(n+1+1))
      (rationalHomologyCrossProductAt (TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)) (complexProjectiveTop 1)
        (2*(n+1)) 2 (2*(n+1+1)) (by omega) (projectiveFactorTopClass a n) a)

lemma projectiveFactorChernSquare_zero {X : TopCat.{0}} (f : X ⟶ complexProjectiveTop 1) :
    rationalCupProduct X 2 2 4 rfl
      (rationalCohomologyMap f 2 (complexProjectiveFirstChernClass 1))
      (rationalCohomologyMap f 2 (complexProjectiveFirstChernClass 1)) = 0 := by
  rw [← rationalCupProduct_pullback]
  exact (congrArg (rationalCohomologyMap f 4) complexProjectiveLineChern_sq_zero).trans (map_zero _)

theorem projectiveFactorChern_above_top (n : ℕ) :
    rationalEvenPower (TopCat.of (Fin n → ComplexProjectiveSpace 2)) (projectiveFactorChernSum n) (n+1) = 0 := by
  let X := TopCat.of (Fin n → ComplexProjectiveSpace 2)
  let a (i : Fin n) := rationalCohomologyMap (projectiveFactorEvaluation i) 2 (complexProjectiveFirstChernClass 1)
  let b (i : Fin n) := rationalEvenClass X 1 (a i)
  have hs (s : Finset (Fin n)) : rationalEvenClass X 1 (∑ i ∈ s,a i) = ∑ i ∈ s,b i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        simp only [Finset.sum_insert hi,rationalEvenClass_add,ih,b]
  have hz (i : Fin n) (_ : i ∈ Finset.univ) : b i * b i = 0 := by
    unfold b a
    rw [← rationalEvenClass_mul X 1 1,projectiveFactorChernSquare_zero,rationalEvenClass_zero]
  have hp := (sum_sq_zero_power_top Finset.univ b hz).1
  rw [Finset.card_univ,Fintype.card_fin] at hp
  apply rationalEvenClass_injective X (n+1)
  rw [rationalEvenClass_power,rationalEvenClass_zero]
  change (rationalEvenClass X 1 (∑ i ∈ Finset.univ,a i))^(n+1) = 0
  exact (congrArg (fun x => x^(n+1)) (hs Finset.univ)).trans hp

theorem projectiveFactorChernSum_tailCons (n : ℕ) :
    rationalCohomologyMap (projectiveFactorTailCons n) 2 (projectiveFactorChernSum (n+1)) =
      rationalCohomologyMap (topologicalProductFst (TopCat.of (Fin n → ComplexProjectiveSpace 2)) (complexProjectiveTop 1))
        2 (projectiveFactorChernSum n) +
        rationalCohomologyMap (topologicalProductSnd (TopCat.of (Fin n → ComplexProjectiveSpace 2)) (complexProjectiveTop 1))
          2 (complexProjectiveFirstChernClass 1) := by
  let X := TopCat.of (Fin n → ComplexProjectiveSpace 2)
  let Y := complexProjectiveTop 1
  let f := projectiveFactorTailCons n
  let c := complexProjectiveFirstChernClass 1
  have h₀ : f ≫ projectiveFactorEvaluation 0 = topologicalProductSnd X Y := by
    apply ConcreteCategory.hom_ext
    intro z
    change Fin.cons (α:=fun _ : Fin (n+1) => ComplexProjectiveSpace 2) z.2 z.1 0 = z.2
    exact Fin.cons_zero _ _
  have hs (i : Fin n) : f ≫ projectiveFactorEvaluation i.succ =
      topologicalProductFst X Y ≫ projectiveFactorEvaluation i := by
    apply ConcreteCategory.hom_ext
    intro z
    change Fin.cons (α:=fun _ : Fin (n+1) => ComplexProjectiveSpace 2) z.2 z.1 i.succ = z.1 i
    exact Fin.cons_succ _ _ _
  have hc₀ : rationalCohomologyMap f 2 (rationalCohomologyMap (projectiveFactorEvaluation 0) 2 c) =
      rationalCohomologyMap (topologicalProductSnd X Y) 2 c := by
    rw [rationalPullback_comp,h₀]
  have hcs (i : Fin n) : rationalCohomologyMap f 2 (rationalCohomologyMap (projectiveFactorEvaluation i.succ) 2 c) =
      rationalCohomologyMap (topologicalProductFst X Y) 2 (rationalCohomologyMap (projectiveFactorEvaluation i) 2 c) := by
    rw [rationalPullback_comp,rationalPullback_comp,hs i]
  unfold projectiveFactorChernSum
  rw [Fin.sum_univ_succ,map_add,map_sum,map_sum,add_comm]
  exact congrArg₂ (·+·) (Finset.sum_congr rfl (fun i _ => hcs i)) hc₀

theorem projectiveFactorChern_top_eval (a : rationalHomology (complexProjectiveTop 1) 2) (n : ℕ) :
    rationalEvenPower (TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)) (projectiveFactorChernSum (n+1)) (n+1)
      (projectiveFactorTopClass a n) = ((n+1).factorial : ℚ) * (complexProjectiveFirstChernClass 1 a)^(n+1) := by
  induction n with
  | zero =>
      rw [rationalEvenPower_one,projectiveFactorTopClass,projectiveFactorChernSum,Fin.sum_univ_one]
      have h : projectiveSingleFactor ≫ projectiveFactorEvaluation 0 = 𝟙 (complexProjectiveTop 1) := rfl
      have hm := congrArg (fun f : complexProjectiveTop 1 ⟶ complexProjectiveTop 1 => rationalHomologyMap f 2 a) h
      rw [rationalHomologyMap_comp,rationalHomologyMap_id,LinearMap.comp_apply,LinearMap.id_apply] at hm
      rw [rationalCohomologyMap_apply,hm]
      norm_num
  | succ n ih =>
      let X := TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)
      let Y := complexProjectiveTop 1
      let Z := topologicalProduct X Y
      let f := projectiveFactorTailCons (n+1)
      let c := complexProjectiveFirstChernClass 1
      let A := rationalCohomologyMap (topologicalProductFst X Y) 2 (projectiveFactorChernSum (n+1))
      let B := rationalCohomologyMap (topologicalProductSnd X Y) 2 c
      let z := rationalHomologyCrossProductAt X Y (2*(n+1)) 2 (2*(n+1+1)) (by omega)
        (projectiveFactorTopClass a n) a
      change rationalEvenPower _ (projectiveFactorChernSum (n+1+1)) (n+1+1)
          (rationalHomologyMap f (2*(n+1+1)) z) = _
      rw [← rationalCohomologyMap_apply,rationalEvenPower_pullback,projectiveFactorChernSum_tailCons]
      change rationalEvenPower Z (A+B) (n+1+1) z = _
      rw [rationalEvenPower_add_succ_of_right_sq_zero Z A B (projectiveFactorChernSquare_zero _) (n+1)]
      have hzero : rationalEvenPower Z A (n+1+1) = 0 := by
        unfold A
        rw [← rationalEvenPower_pullback (topologicalProductFst X Y),projectiveFactorChern_above_top,map_zero]
      have hval : rationalCupProduct Z (2*(n+1)) 2 (2*(n+1+1)) (by omega)
          (rationalEvenPower Z A (n+1)) B z =
        rationalEvenPower X (projectiveFactorChernSum (n+1)) (n+1) (projectiveFactorTopClass a n) * c a := by
        unfold A
        rw [← rationalEvenPower_pullback (topologicalProductFst X Y)]
        exact rationalCrossProduct_pairingAt X Y (2*(n+1)) 2 (2*(n+1+1)) (by omega) _ _ _ _
      rw [hzero,zero_add,LinearMap.smul_apply,hval,ih,nsmul_eq_mul,Nat.factorial_succ (n+1),Nat.cast_mul,
        pow_succ (complexProjectiveFirstChernClass 1 a) (n+1)]
      change ((n+1+1 : ℕ) : ℚ) * (((n+1).factorial : ℚ) * (c a)^(n+1) * c a) =
        (((n+1+1 : ℕ) : ℚ) * ((n+1).factorial : ℚ)) * ((c a)^(n+1)*c a)
      ring

theorem projectiveBinaryProduct_topChern_eval (a : rationalHomology (complexProjectiveTop 1) 2) (n : ℕ) :
    rationalEvenPower (complexProjectiveTop (n+1)) (complexProjectiveFirstChernClass (n+1)) (n+1)
      (rationalHomologyMap (projectiveBinaryProductMap (n+1)) (2*(n+1)) (projectiveFactorTopClass a n)) =
        ((n+1).factorial : ℚ) * (complexProjectiveFirstChernClass 1 a)^(n+1) := by
  rw [← rationalCohomologyMap_apply,rationalEvenPower_pullback]
  have h : rationalCohomologyMap (projectiveBinaryProductMap (n+1)) 2 (complexProjectiveFirstChernClass (n+1)) =
      projectiveFactorChernSum (n+1) := projectiveBinaryProduct_firstChern n
  rw [h]
  exact projectiveFactorChern_top_eval a n

theorem projectiveBinaryProduct_topChern_eval_abs (n : ℕ) :
    |rationalEvenPower (complexProjectiveTop (n+1)) (complexProjectiveFirstChernClass (n+1)) (n+1)
      (rationalHomologyMap (projectiveBinaryProductMap (n+1)) (2*(n+1))
        (projectiveFactorTopClass (orientedComplexProjectiveSpace 0).rationalFundamentalClass n))| =
      ((n+1).factorial : ℚ) := by
  let a : rationalHomology (complexProjectiveTop 1) 2 := (orientedComplexProjectiveSpace 0).rationalFundamentalClass
  have ha : |complexProjectiveFirstChernClass 1 a| = 1 := complexProjectiveFirstChern_fundamentalClass_abs
  change |rationalEvenPower (complexProjectiveTop (n+1)) (complexProjectiveFirstChernClass (n+1)) (n+1)
    (rationalHomologyMap (projectiveBinaryProductMap (n+1)) (2*(n+1)) (projectiveFactorTopClass a n))| = _
  rw [projectiveBinaryProduct_topChern_eval a n,abs_mul,abs_pow,ha,one_pow,mul_one,abs_of_nonneg (Nat.cast_nonneg _)]

end Novikov
