module

public import Novikov.SimplicialCrossCochain
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct
open scoped Classical Simplicial TensorProduct

namespace Novikov

universe u

def tensorPairTensorEquiv (S T : SSet.{u}) (p q : ℕ) : (freeSimplicialChain S p) ⊗[ℚ] (freeSimplicialChain T q) ≃ₗ[ℚ] tensorPairChains S T p q :=
  finsuppTensorFinsupp' ℚ (S _⦋p⦌) (T _⦋q⦌)

def tensorPureChain (S T : SSet.{u}) (p q : ℕ) (a : freeSimplicialChain S p) (b : freeSimplicialChain T q) : tensorPairChains S T p q := tensorPairTensorEquiv S T p q (a ⊗ₜ[ℚ] b)

lemma tensorPureChain_single (S T : SSet.{u}) (p q : ℕ) (x : S _⦋p⦌) (y : T _⦋q⦌) (r s : ℚ) :
    tensorPureChain S T p q (Finsupp.single x r) (Finsupp.single y s) = Finsupp.single (x,y) (r*s) := finsuppTensorFinsupp'_single_tmul_single ℚ _ _ x y r s

lemma tensorPureChain_leftBoundary (S T : SSet.{u}) (p q : ℕ) (a : freeSimplicialChain S (p+1)) (b : freeSimplicialChain T q) :
    tensorLeftBoundary S T p q (tensorPureChain S T (p+1) q a b) = tensorPureChain S T p q (freeSimplicialBoundary S p a) b := by
  induction a using Finsupp.induction_linear with
  | zero => simp [tensorPureChain]
  | add a c ha hc => simp [tensorPureChain,add_tmul,ha,hc] at *
  | single x r =>
    induction b using Finsupp.induction_linear with
    | zero => simp [tensorPureChain]
    | add b c hb hc => simp only [tensorPureChain,tmul_add,map_add] at *; rw [hb,hc]
    | single y s =>
      rw [tensorPureChain_single,freeSimplicialBoundary_single]
      unfold tensorPureChain
      rw [sum_tmul,map_sum]
      simp only [tensorLeftBoundary,LinearMap.sum_apply,LinearMap.smul_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,tensorLeftFace]
      apply Finset.sum_congr rfl
      intro i hi
      rw [←smul_tmul',map_smul]
      exact congrArg ((-1 : ℚ)^i.val • ·) (tensorPureChain_single S T p q (S.δ i x) y r s).symm

lemma tensorPureChain_rightBoundary (S T : SSet.{u}) (p q : ℕ) (a : freeSimplicialChain S p) (b : freeSimplicialChain T (q+1)) :
    tensorRightBoundary S T p q (tensorPureChain S T p (q+1) a b) = tensorPureChain S T p q a (freeSimplicialBoundary T q b) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [tensorPureChain]
  | add a c ha hc => simp [tensorPureChain,add_tmul,ha,hc] at *
  | single x r =>
    induction b using Finsupp.induction_linear with
    | zero => simp [tensorPureChain]
    | add b c hb hc => simp only [tensorPureChain,tmul_add,map_add] at *; rw [hb,hc]
    | single y s =>
      rw [tensorPureChain_single,freeSimplicialBoundary_single]
      unfold tensorPureChain
      rw [tmul_sum,map_sum]
      simp only [tensorRightBoundary,LinearMap.sum_apply,LinearMap.smul_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,tensorRightFace,tmul_smul,map_smul,tensorPairTensorEquiv,finsuppTensorFinsupp'_single_tmul_single]

lemma tensorPureChain_eval {S T : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains T q)
    (a : freeSimplicialChain S p) (b : freeSimplicialChain T q) : tensorPairEval φ ψ (tensorPureChain S T p q a b) = simplicialFreeEval φ a * simplicialFreeEval ψ b := by
  induction a using Finsupp.induction_linear with
  | zero => simp [tensorPureChain]
  | add a c ha hc => simp [tensorPureChain,add_tmul,ha,hc,add_mul] at *
  | single x r =>
    induction b using Finsupp.induction_linear with
    | zero => simp [tensorPureChain]
    | add b c hb hc => simp only [tensorPureChain,tmul_add,map_add,mul_add] at *; rw [hb,hc]
    | single y s => rw [tensorPureChain_single,tensorPairEval_single,simplicialFreeEval_single,simplicialFreeEval_single]; ring

set_option backward.isDefEq.respectTransparency false in
lemma tensorPureCycle_boundary {S T : SSet.{u}} {p q : ℕ}
    (a : freeSimplicialChain S p) (b : freeSimplicialChain T q)
    (ha : a ∈ LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) p).g.hom)
    (hb : b ∈ LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex T) q).g.hom)
    (n : ℕ) (h : p+q=n+1) : tensorTotalBoundary S T n (tensorTotalInsert S T p q (n+1) h (tensorPureChain S T p q a b)) = 0 := by
  funext i j hij
  have hl : tensorLeftBoundary S T i j (tensorTotalInsert S T p q (n+1) h (tensorPureChain S T p q a b) (i+1) j ⟨by have := hij.down; omega⟩) = 0 := by
    by_cases hp : p=i+1
    · have hq : q=j := by have := hij.down; omega
      subst p q
      rw [tensorTotalInsert_same,tensorPureChain_leftBoundary]
      have ha' := LinearMap.mem_ker.mp ha
      change (freeSimplicialComplex S).d (i+1) ((i+1)-1) a = 0 at ha'
      rw [Nat.add_sub_cancel,freeSimplicialComplex_d] at ha'
      change freeSimplicialBoundary S i a = 0 at ha'
      rw [ha']; simp [tensorPureChain]
    · rw [tensorTotalInsert_off S T p q (n+1) (i+1) j h (by have := hij.down; omega) _ hp,map_zero]
  have hr : tensorRightBoundary S T i j (tensorTotalInsert S T p q (n+1) h (tensorPureChain S T p q a b) i (j+1) ⟨by have := hij.down; omega⟩) = 0 := by
    by_cases hp : p=i
    · have hq : q=j+1 := by have := hij.down; omega
      subst p q
      rw [tensorTotalInsert_same,tensorPureChain_rightBoundary]
      have hb' := LinearMap.mem_ker.mp hb
      change (freeSimplicialComplex T).d (j+1) ((j+1)-1) b = 0 at hb'
      rw [Nat.add_sub_cancel,freeSimplicialComplex_d] at hb'
      change freeSimplicialBoundary T j b = 0 at hb'
      rw [hb']; simp [tensorPureChain]
    · rw [tensorTotalInsert_off S T p q (n+1) i (j+1) h (by have := hij.down; omega) _ hp,map_zero]
  change tensorLeftBoundary S T i j (tensorTotalInsert S T p q (n+1) h (tensorPureChain S T p q a b) (i+1) j ⟨by have := hij.down; omega⟩) +
    (-1 : ℚ)^i • tensorRightBoundary S T i j (tensorTotalInsert S T p q (n+1) h (tensorPureChain S T p q a b) i (j+1) ⟨by have := hij.down; omega⟩) = 0
  rw [hl,hr,smul_zero,add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem tensorPureCycle_closed {S T : SSet.{u}} {p q : ℕ}
    (a : freeSimplicialChain S p) (b : freeSimplicialChain T q)
    (ha : a ∈ LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) p).g.hom)
    (hb : b ∈ LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex T) q).g.hom) (n : ℕ) (h : p+q=n) :
    tensorTotalInsert S T p q n h (tensorPureChain S T p q a b) ∈ LinearMap.ker (chainDegreeShortComplex (tensorTotalComplex S T) n).g.hom := by
  apply LinearMap.mem_ker.mpr
  cases n with
  | zero =>
    change (tensorTotalComplex S T).d 0 0 _ = 0
    rw [(tensorTotalComplex S T).shape _ _ (by simp)]
    rfl
  | succ n =>
    change (tensorTotalComplex S T).d (n+1) ((n+1)-1) _ = 0
    rw [Nat.add_sub_cancel,tensorTotalComplex_d]
    exact tensorPureCycle_boundary a b ha hb n h

set_option backward.isDefEq.respectTransparency false in
theorem simplicialCrossCochain_eval_pure {S T : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains T q)
    (hφ : simplicialCoboundary φ = 0) (hψ : simplicialCoboundary ψ = 0)
    (a : freeSimplicialChain S p) (b : freeSimplicialChain T q)
    (ha : a ∈ LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) p).g.hom)
    (hb : b ∈ LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex T) q).g.hom) :
    simplicialFreeEval (simplicialCrossCochain φ ψ) (simplicialCrossProduct S T (p+q) (tensorTotalInsert S T p q (p+q) rfl (tensorPureChain S T p q a b))) =
      simplicialFreeEval φ a * simplicialFreeEval ψ b := by
  rw [simplicialCrossCochain_eval_cross φ ψ hφ hψ _ (tensorPureCycle_closed a b ha hb (p+q) rfl),tensorTotalInsert_same,tensorPureChain_eval]

end Novikov
