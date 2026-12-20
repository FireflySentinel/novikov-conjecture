module

public import Novikov.AlexanderWhitneyHomotopy
public import Novikov.ManifoldPoincareDuality

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open scoped Classical Simplicial

namespace Novikov

universe u

def simplicialPairEval {S : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains S q) : simplicialPairChains S p q →ₗ[ℚ] ℚ :=
  Finsupp.lsum (R := ℚ) ℚ (fun (x,y) => LinearMap.toSpanSingleton ℚ ℚ (φ x * ψ y))

@[simp] lemma simplicialPairEval_single {S : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains S q)
    (z : S _⦋p⦌ × S _⦋q⦌) (r : ℚ) : simplicialPairEval φ ψ (Finsupp.single z r) = r * (φ z.1 * ψ z.2) := by
  rcases z with ⟨x,y⟩
  simp [simplicialPairEval,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply]

lemma simplicialPairEval_leftBoundary {S : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains S q)
    (hφ : simplicialCoboundary φ = 0) (z : simplicialPairChains S (p+1) q) : simplicialPairEval φ ψ (diagonalLeftBoundary S p q z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    simp only [diagonalLeftBoundary,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      diagonalLeftFace,simplicialPairEval_single,smul_eq_mul]
    have he := congrFun hφ z.1
    have hsum : (∑ i, (-1 : ℚ)^i.val * φ (S.δ i z.1)) = 0 := he
    calc
      _ = r * (∑ i, (-1 : ℚ)^i.val * φ (S.δ i z.1)) * ψ z.2 := by
        rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hsum]; ring

lemma simplicialPairEval_rightBoundary {S : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains S q)
    (hψ : simplicialCoboundary ψ = 0) (z : simplicialPairChains S p (q+1)) : simplicialPairEval φ ψ (diagonalRightBoundary S p q z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    simp only [diagonalRightBoundary,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      diagonalRightFace,simplicialPairEval_single,smul_eq_mul]
    have he := congrFun hψ z.2
    have hsum : (∑ i, (-1 : ℚ)^i.val * ψ (S.δ i z.2)) = 0 := he
    calc
      _ = r * φ z.1 * (∑ i, (-1 : ℚ)^i.val * ψ (S.δ i z.2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hsum]; ring

lemma simplicialPairEval_swap {S : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p) (ψ : simplicialCochains S q)
    (z : simplicialPairChains S q p) : simplicialPairEval φ ψ (simplicialPairSwap S q p z) = simplicialPairEval ψ φ z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r => simp only [simplicialPairSwap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,simplicialPairEval_single,Prod.fst_swap,Prod.snd_swap]; rw [mul_comm (φ z.2) (ψ z.1)]

lemma simplicialPairEval_gradedComm_succ {S : SSet.{u}} {p q r : ℕ} (h : p+q=r+1)
    (φ : simplicialCochains S p) (ψ : simplicialCochains S q) (hφ : simplicialCoboundary φ = 0) (hψ : simplicialCoboundary ψ = 0)
    (z : freeSimplicialChain S (r+1)) (hz : freeSimplicialBoundary S r z = 0) :
    simplicialPairEval φ ψ (alexanderWhitneyComponent S p q (r+1) h z) =
      (-1 : ℚ)^(p*q) * simplicialPairEval ψ φ (alexanderWhitneyComponent S q p (r+1) (by omega) z) := by
  have he := awExchangeHomotopy_boundary r S z
  rw [hz,map_zero,add_zero] at he
  have hf := congrArg (fun t : pairTotal S (r+1) => simplicialPairEval φ ψ (t p q ⟨h⟩)) he
  change simplicialPairEval φ ψ (diagonalLeftBoundary S p q (awExchangeHomotopy S (r+1) z (p+1) q ⟨by omega⟩) +
      (-1 : ℚ)^p • diagonalRightBoundary S p q (awExchangeHomotopy S (r+1) z p (q+1) ⟨by omega⟩)) =
    simplicialPairEval φ ψ (alexanderWhitneyComponent S p q (r+1) h z - (-1 : ℚ)^(p*q) •
      simplicialPairSwap S q p (alexanderWhitneyComponent S q p (r+1) (by omega) z)) at hf
  rw [map_add,map_smul,map_sub,map_smul,simplicialPairEval_leftBoundary φ ψ hφ,simplicialPairEval_rightBoundary φ ψ hψ,
    simplicialPairEval_swap,smul_zero,add_zero,smul_eq_mul] at hf
  exact sub_eq_zero.mp hf.symm

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCochain_pairEval (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (φ : (rationalCochainComplex X).X p) (ψ : (rationalCochainComplex X).X q) (z : freeSimplicialChain (TopCat.toSSet.obj X) r) :
    rationalCupCochainsAt X p q r h φ ψ (freeToSimpChain (TopCat.toSSet.obj X) r z) =
      simplicialPairEval (simplicialCochainValues (TopCat.toSSet.obj X) p φ) (simplicialCochainValues (TopCat.toSSet.obj X) q ψ)
        (alexanderWhitneyComponent (TopCat.toSSet.obj X) p q r h z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z t =>
    rw [←Finsupp.smul_single_one z t,map_smul,map_smul,map_smul,map_smul,freeToSimpChain_single]
    have he := congrFun (simplicialCochainValues_ofValues (TopCat.toSSet.obj X) r (fun x =>
      simplicialCochainValues (TopCat.toSSet.obj X) p φ (simplexRestriction (TopCat.toSSet.obj X) 0 p r (by omega) x) *
      simplicialCochainValues (TopCat.toSSet.obj X) q ψ (simplexRestriction (TopCat.toSSet.obj X) p q r (by omega) x))) z
    change t * _ = _
    simp only [alexanderWhitneyComponent,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,simplicialPairEval_single,one_mul,smul_eq_mul,alexanderWhitneyPair]
    exact congrArg (t * ·) he

set_option backward.isDefEq.respectTransparency false in
lemma rationalCocycle_values_closed (X : TopCat.{u}) (p : ℕ) (φ : rationalCocycle X p) :
    simplicialCoboundary (simplicialCochainValues (TopCat.toSSet.obj X) p φ.1) = 0 := by
  rw [←simplicialCochainValues_coboundary]
  change simplicialCochainValues (TopCat.toSSet.obj X) (p+1) ((rationalCochainComplex X).d p (p+1) φ.1) = 0
  have hc : (rationalCochainComplex X).d p (p+1) φ.1 = 0 := LinearMap.mem_ker.mp φ.2
  rw [hc]
  funext x
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem rationalCupProduct_gradedComm (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (a : rationalCohomology X p) (b : rationalCohomology X q) :
    rationalCupProduct X p q r h a b = (-1 : ℚ)^(p*q) • rationalCupProduct X q p r (by omega) b a := by
  obtain ⟨φ,rfl⟩ := rationalCohomologyClass_surjective X p a
  obtain ⟨ψ,rfl⟩ := rationalCohomologyClass_surjective X q b
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := rationalHomologyClass_surjective X r x
  rw [rationalCupProduct_classes,rationalCupProduct_classes,LinearMap.smul_apply,rationalCohomologyClass_eval_homologyClass,rationalCohomologyClass_eval_homologyClass]
  let S := TopCat.toSSet.obj X
  let c := simpChainToFree S r z.1
  have hc : freeToSimpChain S r c = z.1 := ConcreteCategory.congr_hom (simpChainFreeIso S r).hom_inv_id z.1
  change rationalCupCochainsAt X p q r h φ.1 ψ.1 z.1 = _
  change _ = (-1 : ℚ)^(p*q) * rationalCupCochainsAt X q p r (by omega) ψ.1 φ.1 z.1
  rw [←hc,rationalCupCochain_pairEval,rationalCupCochain_pairEval]
  cases r with
  | zero =>
    have hp : p=0 := by omega
    have hq : q=0 := by omega
    subst p q
    have he := awExchangeDifference_zero S c
    have hf := congrArg (fun t : pairTotal S 0 => simplicialPairEval (simplicialCochainValues S 0 φ.1) (simplicialCochainValues S 0 ψ.1) (t 0 0 ⟨rfl⟩)) he
    change simplicialPairEval _ _ (alexanderWhitneyComponent S 0 0 0 rfl c - (-1 : ℚ)^(0*0) • simplicialPairSwap S 0 0 (alexanderWhitneyComponent S 0 0 0 rfl c)) = 0 at hf
    rw [map_sub,map_smul,simplicialPairEval_swap,smul_eq_mul] at hf
    exact sub_eq_zero.mp hf
  | succ r =>
    have hclosed : freeSimplicialBoundary S r c = 0 := by
      apply (simpChainFreeIso S r).symm.toLinearEquiv.injective
      change freeToSimpChain S r (freeSimplicialBoundary S r c) = freeToSimpChain S r 0
      rw [freeToSimpChain_boundary,hc,map_zero]
      exact LinearMap.mem_ker.mp z.2
    exact simplicialPairEval_gradedComm_succ h _ _ (rationalCocycle_values_closed X p φ) (rationalCocycle_values_closed X q ψ) c hclosed

set_option backward.isDefEq.respectTransparency false in
theorem rationalIntersectionForm_symmetric {k : ℕ} (M : ClosedOrientedManifold.{0} (4*k)) : (rationalIntersectionForm M (2*k) (by omega)).IsSymm := by
  constructor
  intro a b
  have he := rationalCupProduct_gradedComm M.space (2*k) (2*k) (4*k) (by omega) a b
  have hsign : (-1 : ℚ)^((2*k)*(2*k)) = 1 := by
    rw [show (2*k)*(2*k) = 2*(k*(2*k)) by ring,pow_mul]
    norm_num
  rw [hsign,one_smul] at he
  exact congrArg (fun c => c M.rationalFundamentalClass) he

end Novikov
