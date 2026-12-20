module

public import Novikov.EilenbergZilber

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open scoped Classical Simplicial

namespace Novikov

universe u

def simplicialCrossCochain {S T : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains T q) :
    simplicialCochains (simplicialProduct S T) (p+q) := fun x =>
  φ (simplexRestriction S 0 p (p+q) (by omega) x.1) * ψ (simplexRestriction T p q (p+q) (by omega) x.2)

lemma simplicialCrossCochain_eq_cup {S T : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains T q) :
    simplicialCrossCochain φ ψ = simplicialCup (S := simplicialProduct S T) (fun x => φ x.1) (fun y => ψ y.2) := rfl

lemma simplicialCrossCochain_cocycle {S T : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains T q)
    (hφ : simplicialCoboundary φ = 0) (hψ : simplicialCoboundary ψ = 0) : simplicialCoboundary (simplicialCrossCochain φ ψ) = 0 := by
  rw [simplicialCrossCochain_eq_cup]
  apply simplicialCup_cocycle
  · funext x
    exact congrFun hφ x.1
  · funext x
    exact congrFun hψ x.2

def simplicialFreeEval {S : SSet.{u}} {p : ℕ} (φ : simplicialCochains S p) : freeSimplicialChain S p →ₗ[ℚ] ℚ :=
  Finsupp.lsum (R := ℚ) ℚ (fun x => LinearMap.toSpanSingleton ℚ ℚ (φ x))

@[simp] lemma simplicialFreeEval_single {S : SSet.{u}} {p : ℕ} (φ : simplicialCochains S p) (x : S _⦋p⦌) (r : ℚ) : simplicialFreeEval φ (Finsupp.single x r) = r * φ x := by
  simp [simplicialFreeEval,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply]

def tensorPairEval {S T : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains T q) : tensorPairChains S T p q →ₗ[ℚ] ℚ :=
  Finsupp.lsum (R := ℚ) ℚ (fun z => LinearMap.toSpanSingleton ℚ ℚ (φ z.1 * ψ z.2))

@[simp] lemma tensorPairEval_single {S T : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains T q)
    (z : S _⦋p⦌ × T _⦋q⦌) (r : ℚ) : tensorPairEval φ ψ (Finsupp.single z r) = r * (φ z.1 * ψ z.2) := by
  simp [tensorPairEval,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply]

lemma tensorPairEval_leftBoundary {S T : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains T q)
    (hφ : simplicialCoboundary φ = 0) (z : tensorPairChains S T (p+1) q) : tensorPairEval φ ψ (tensorLeftBoundary S T p q z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    simp only [tensorLeftBoundary,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,tensorLeftFace,tensorPairEval_single,smul_eq_mul]
    calc
      _ = r * (∑ i : Fin (p+2), (-1 : ℚ)^i.val * φ (S.δ i z.1)) * ψ z.2 := by
        rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by change r * simplicialCoboundary φ z.1 * ψ z.2 = 0; rw [hφ]; simp

lemma tensorPairEval_rightBoundary {S T : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains T q)
    (hψ : simplicialCoboundary ψ = 0) (z : tensorPairChains S T p (q+1)) : tensorPairEval φ ψ (tensorRightBoundary S T p q z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    simp only [tensorRightBoundary,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,tensorRightFace,tensorPairEval_single,smul_eq_mul]
    calc
      _ = (r * φ z.1) * (∑ i : Fin (q+2), (-1 : ℚ)^i.val * ψ (T.δ i z.2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by change (r * φ z.1) * simplicialCoboundary ψ z.2 = 0; rw [hψ]; simp

lemma simplicialCrossCochain_eval_aw {S T : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains T q)
    (z : freeSimplicialChain (simplicialProduct S T) (p+q)) :
    simplicialFreeEval (simplicialCrossCochain φ ψ) z = tensorPairEval φ ψ (tensorAlexanderWhitney S T (p+q) z p q ⟨rfl⟩) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb,Pi.add_apply]
  | single x r =>
    rw [simplicialFreeEval_single (simplicialCrossCochain φ ψ),tensorAlexanderWhitney_single S T p q (p+q) rfl x.1 x.2 r,tensorPairEval_single]
    rfl

set_option backward.isDefEq.respectTransparency false in
lemma tensorPairEval_awCrossDifference_cycle {S T : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains T q)
    (hφ : simplicialCoboundary φ = 0) (hψ : simplicialCoboundary ψ = 0) (n : ℕ) (h : p+q=n)
    (z : tensorTotal S T n) (hz : z ∈ LinearMap.ker (chainDegreeShortComplex (tensorTotalComplex S T) n).g.hom) :
    tensorPairEval φ ψ (awCrossDifference S T n z p q ⟨h⟩) = 0 := by
  cases n with
  | zero => rw [awCrossDifference_zero]; exact map_zero _
  | succ n =>
    have hh := LinearMap.mem_ker.mp hz
    change (tensorTotalComplex S T).d (n+1) ((n+1)-1) z = 0 at hh
    rw [Nat.add_sub_cancel,tensorTotalComplex_d] at hh
    have hc : tensorTotalBoundary S T n z = 0 := hh
    have he := awCrossHomotopy_boundary n S T z
    rw [hc,map_zero,add_zero] at he
    have ht := congrArg (fun w : tensorTotal S T (n+1) => tensorPairEval φ ψ (w p q ⟨h⟩)) he
    change tensorPairEval φ ψ (tensorLeftBoundary S T p q (awCrossHomotopy S T (n+1) z (p+1) q ⟨by omega⟩) +
      (-1 : ℚ)^p • tensorRightBoundary S T p q (awCrossHomotopy S T (n+1) z p (q+1) ⟨by omega⟩)) = _ at ht
    rw [map_add,map_smul,tensorPairEval_leftBoundary φ ψ hφ,tensorPairEval_rightBoundary φ ψ hψ,smul_zero,add_zero] at ht
    exact ht.symm

set_option backward.isDefEq.respectTransparency false in
theorem simplicialCrossCochain_eval_cross {S T : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains T q)
    (hφ : simplicialCoboundary φ = 0) (hψ : simplicialCoboundary ψ = 0)
    (z : tensorTotal S T (p+q)) (hz : z ∈ LinearMap.ker (chainDegreeShortComplex (tensorTotalComplex S T) (p+q)).g.hom) :
    simplicialFreeEval (simplicialCrossCochain φ ψ) (simplicialCrossProduct S T (p+q) z) = tensorPairEval φ ψ (z p q ⟨rfl⟩) := by
  rw [simplicialCrossCochain_eval_aw]
  have hzero := tensorPairEval_awCrossDifference_cycle φ ψ hφ hψ (p+q) rfl z hz
  change tensorPairEval φ ψ (tensorAlexanderWhitney S T (p+q) (simplicialCrossProduct S T (p+q) z) p q ⟨rfl⟩ - z p q ⟨rfl⟩) = 0 at hzero
  rw [map_sub,sub_eq_zero] at hzero
  exact hzero

end Novikov
