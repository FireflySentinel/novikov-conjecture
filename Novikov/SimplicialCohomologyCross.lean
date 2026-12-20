module

public import Novikov.SimplicialKunnethNaturality

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct
open scoped Classical Simplicial TensorProduct

namespace Novikov

universe u

variable {S T : SSet.{u}}

lemma simplicialFreeEval_boundary {p : ℕ} (φ : simplicialCochains S p)
    (hφ : simplicialCoboundary φ = 0) (x : freeSimplicialChain S (p+1)) :
    simplicialFreeEval φ (freeSimplicialBoundary S p x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single x r =>
    simp only [freeSimplicialBoundary_single,map_sum,map_smul,simplicialFreeEval_single,smul_eq_mul]
    calc
      _ = r * (∑ i : Fin (p+2), (-1 : ℚ)^i.val * φ (S.δ i x)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by change r * simplicialCoboundary φ x = 0; rw [hφ]; simp

def simplicialFreeCohomologyClass {p : ℕ} (φ : simplicialCochains S p) :
    simplicialFreeCohomology S p :=
  (simplicialFreeEval φ).comp (chainSplitInclusion (freeSimplicialComplex S) p)

set_option backward.isDefEq.respectTransparency false in
lemma simplicialFreeCohomologyClass_eval {p : ℕ} (φ : simplicialCochains S p)
    (hφ : simplicialCoboundary φ = 0) (z : simplicialCycles S p) :
    simplicialFreeCohomologyClass φ (chainClass (freeSimplicialComplex S) p z) = simplicialFreeEval φ z.1 := by
  let C := freeSimplicialComplex S
  let a := chainHomologySection C p (chainClass C p z)
  have hz : chainClass C p a = chainClass C p z := chainHomologySection_apply C p _
  obtain ⟨x,hx⟩ := (chainClass_eq_iff_boundary C p a z).mp hz
  let F : C.X p →ₗ[ℚ] ℚ := simplicialFreeEval φ
  have he := congrArg F hx
  have hh : F (C.d (p+1) p x) = 0 := by
    change simplicialFreeEval φ ((freeSimplicialComplex S).d (p+1) p x) = 0
    rw [freeSimplicialComplex_d]
    exact simplicialFreeEval_boundary φ hφ x
  rw [hh,map_sub] at he
  exact sub_eq_zero.mp he.symm

def simplicialCohomologyRepresentative {p : ℕ} (φ : simplicialFreeCohomology S p) : simplicialCochains S p :=
  fun x => φ (chainSplitProjection (freeSimplicialComplex S) p (Finsupp.single x 1))

set_option backward.isDefEq.respectTransparency false in
lemma simplicialCohomologyRepresentative_eval {p : ℕ} (φ : simplicialFreeCohomology S p) (z : freeSimplicialChain S p) :
    simplicialFreeEval (simplicialCohomologyRepresentative φ) z = φ (chainSplitProjection (freeSimplicialComplex S) p z) := by
  induction z using Finsupp.induction_linear with
  | zero => change 0 = φ ((chainSplitProjection (freeSimplicialComplex S) p) (0 : (freeSimplicialComplex S).X p)); simp
  | add a b ha hb =>
    simp only [map_add,ha,hb]
  | single x r =>
    rw [simplicialFreeEval_single]
    unfold simplicialCohomologyRepresentative
    have hr : Finsupp.single x r = r • Finsupp.single x (1 : ℚ) := by simp
    rw [hr, map_smul, map_smul]
    rfl

set_option backward.isDefEq.respectTransparency false in
lemma simplicialCohomologyRepresentative_cocycle {p : ℕ} (φ : simplicialFreeCohomology S p) :
    simplicialCoboundary (simplicialCohomologyRepresentative φ)=0 := by
  funext x
  have hz := chainSplitProjection_boundary (freeSimplicialComplex S) p (Finsupp.single x 1)
  rw [freeSimplicialComplex_d] at hz
  change chainSplitProjection (freeSimplicialComplex S) p (freeSimplicialBoundary S p (Finsupp.single x 1)) = 0 at hz
  rw [freeSimplicialBoundary_single,map_sum] at hz
  have he := congrArg φ hz
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
lemma simplicialFreeCohomologyClass_representative {p : ℕ} (φ : simplicialFreeCohomology S p) :
    simplicialFreeCohomologyClass (simplicialCohomologyRepresentative φ) = φ := by
  apply LinearMap.ext
  intro z
  change simplicialFreeEval (simplicialCohomologyRepresentative φ) (chainSplitInclusion (freeSimplicialComplex S) p z) = φ z
  rw [simplicialCohomologyRepresentative_eval,chainSplitProjection_inclusion]

set_option backward.isDefEq.respectTransparency false in
lemma simplicialFreeCohomologyClass_cross_eval {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains T q)
    (hφ : simplicialCoboundary φ=0) (hψ : simplicialCoboundary ψ=0)
    (a : simplicialCycles S p) (b : simplicialCycles T q) :
    simplicialFreeCohomologyClass (simplicialCrossCochain φ ψ) (simplicialPureCrossClass (p+q) p q rfl a b) =
      simplicialFreeCohomologyClass φ (chainClass (freeSimplicialComplex S) p a) *
        simplicialFreeCohomologyClass ψ (chainClass (freeSimplicialComplex T) q b) := by
  unfold simplicialPureCrossClass
  rw [simplicialFreeCohomologyClass_eval _ (simplicialCrossCochain_cocycle φ ψ hφ hψ),
    simplicialFreeCohomologyClass_eval _ hφ,simplicialFreeCohomologyClass_eval _ hψ]
  exact simplicialCrossCochain_eval_pure φ ψ hφ hψ a.1 b.1 a.2 b.2

set_option backward.isDefEq.respectTransparency false in
lemma simplicialFreeCohomologyClass_cross_eval_off {p q i j : ℕ} (h : i+j=p+q) (hi : i≠p)
    (φ : simplicialCochains S p) (ψ : simplicialCochains T q)
    (hφ : simplicialCoboundary φ=0) (hψ : simplicialCoboundary ψ=0)
    (a : simplicialCycles S i) (b : simplicialCycles T j) :
    simplicialFreeCohomologyClass (simplicialCrossCochain φ ψ) (simplicialPureCrossClass (p+q) i j h a b) = 0 := by
  unfold simplicialPureCrossClass
  rw [simplicialFreeCohomologyClass_eval _ (simplicialCrossCochain_cocycle φ ψ hφ hψ)]
  change simplicialFreeEval (simplicialCrossCochain φ ψ) (simplicialCrossProduct S T (p+q)
    (tensorTotalInsert S T i j (p+q) h (tensorPureChain S T i j a.1 b.1))) = 0
  rw [simplicialCrossCochain_eval_cross φ ψ hφ hψ _ (tensorPureCycle_closed a.1 b.1 a.2 b.2 (p+q) h),
    tensorTotalInsert_off S T i j (p+q) p q h rfl _ hi,map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem simplicialCohomologyKunnethEquiv_cross [∀ p, FiniteDimensional ℚ ((freeSimplicialComplex S).homology p)]
    [∀ q, FiniteDimensional ℚ ((freeSimplicialComplex T).homology q)] {p q : ℕ}
    (φ : simplicialCochains S p) (ψ : simplicialCochains T q)
    (hφ : simplicialCoboundary φ=0) (hψ : simplicialCoboundary ψ=0) :
    simplicialCohomologyKunnethEquiv S T (p+q)
      (gradedBidegreeInsert (fun i j => simplicialFreeCohomology S i ⊗[ℚ] simplicialFreeCohomology T j) (p+q) p q rfl
        (simplicialFreeCohomologyClass φ ⊗ₜ[ℚ] simplicialFreeCohomologyClass ψ)) =
      simplicialFreeCohomologyClass (simplicialCrossCochain φ ψ) := by
  let F := fun i j => simplicialFreeCohomology S i ⊗[ℚ] simplicialFreeCohomology T j
  let z := gradedBidegreeInsert F (p+q) p q rfl (simplicialFreeCohomologyClass φ ⊗ₜ[ℚ] simplicialFreeCohomologyClass ψ)
  let L := simplicialCohomologyKunnethEquiv S T (p+q) z
  let R := simplicialFreeCohomologyClass (simplicialCrossCochain φ ψ)
  apply LinearMap.ext
  intro x
  change L x = R x
  apply simplicialPureCrossClass_induction (S := S) (T := T) (p+q) (fun x => L x = R x)
  · simp
  · intro a b ha hb
    rw [map_add,map_add,ha,hb]
  · intro i j h a b
    change simplicialCohomologyKunnethEquiv S T (p+q) z (simplicialPureCrossClass (p+q) i j h a b) = R _
    unfold simplicialPureCrossClass
    rw [simplicialCohomologyKunnethEquiv_eval_pure]
    by_cases hi : p=i
    · have hj : q=j := by omega
      subst i j
      unfold z
      rw [gradedBidegreeInsert_same,TensorProduct.dualDistribEquiv_tmul_tmul]
      change _ = simplicialFreeCohomologyClass (simplicialCrossCochain φ ψ) (simplicialPureCrossClass (p+q) p q rfl a b)
      rw [simplicialFreeCohomologyClass_cross_eval φ ψ hφ hψ,mul_comm]
    · have hi' : i≠p := Ne.symm hi
      unfold z
      rw [gradedBidegreeInsert_off F _ _ _ _ _ rfl h hi,map_zero,LinearMap.zero_apply]
      change 0 = simplicialFreeCohomologyClass (simplicialCrossCochain φ ψ) (simplicialPureCrossClass (p+q) i j h a b)
      exact (simplicialFreeCohomologyClass_cross_eval_off h hi' φ ψ hφ hψ a b).symm

end Novikov
