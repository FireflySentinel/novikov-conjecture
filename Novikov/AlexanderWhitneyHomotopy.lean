module

public import Novikov.PairTotalContraction

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

def awExchangeDifference (S : SSet.{u}) (n : ℕ) : freeSimplicialChain S n →ₗ[ℚ] pairTotal S n :=
  alexanderWhitneyTotal S n - (pairTotalSwap S n).comp (alexanderWhitneyTotal S n)

lemma awExchangeDifference_boundary (S : SSet.{u}) (n : ℕ) (z : freeSimplicialChain S (n+1)) :
    pairTotalBoundary S n (awExchangeDifference S (n+1) z) = awExchangeDifference S n (freeSimplicialBoundary S n z) := by
  simp only [awExchangeDifference,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,←pairTotalSwap_boundary,←alexanderWhitneyTotal_boundary]

lemma awExchangeDifference_natural {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) (z : freeSimplicialChain S n) :
    pairTotalMap f n (awExchangeDifference S n z) = awExchangeDifference T n (freeSimplicialMap f n z) := by
  simp only [awExchangeDifference,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,pairTotalSwap_natural,alexanderWhitneyTotal_natural]

lemma awExchangeDifference_zero (S : SSet.{u}) (z : freeSimplicialChain S 0) : awExchangeDifference S 0 z = 0 := by
  funext p q h
  have he := h.down
  have hp : p=0 := by omega
  have hq : q=0 := by omega
  subst p q
  induction z using Finsupp.induction_linear with
  | zero => exact congrFun (congrFun (congrFun (map_zero (awExchangeDifference S 0)) 0) 0) h
  | add a b ha hb =>
    rw [map_add]
    change (awExchangeDifference S 0 a) 0 0 h + (awExchangeDifference S 0 b) 0 0 h = 0
    rw [ha,hb]
    change (0 : simplicialPairChains S 0 0) + 0 = 0
    exact add_zero _
  | single x a =>
    change alexanderWhitneyComponent S 0 0 0 rfl (Finsupp.single x a) -
      (-1 : ℚ)^(0*0) • simplicialPairSwap S 0 0 (alexanderWhitneyComponent S 0 0 0 rfl (Finsupp.single x a)) = 0
    simp only [alexanderWhitneyComponent,simplicialPairSwap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,alexanderWhitneyPair,zero_mul,pow_zero,one_smul]
    exact sub_self _

def standardTopSimplex (n : ℕ) : (Δ[n] _⦋n⦌ : Type u) := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))

def modelPairOperator (S : SSet.{u}) (n k : ℕ) (v : pairTotal (Δ[n] : SSet.{u}) k) : freeSimplicialChain S n →ₗ[ℚ] pairTotal S k :=
  Finsupp.lsum (R := ℚ) ℚ (fun x => LinearMap.toSpanSingleton ℚ _ (pairTotalMap (SSet.yonedaEquiv.symm x) k v))

lemma modelPairOperator_single (S : SSet.{u}) (n k : ℕ) (v : pairTotal (Δ[n] : SSet.{u}) k) (x : S _⦋n⦌) (r : ℚ) :
    modelPairOperator S n k v (Finsupp.single x r) = r • pairTotalMap (SSet.yonedaEquiv.symm x) k v := by
  simp [modelPairOperator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply]

lemma modelPairOperator_natural {S T : SSet.{u}} (f : S ⟶ T) (n k : ℕ) (v : pairTotal (Δ[n] : SSet.{u}) k) (z : freeSimplicialChain S n) :
    pairTotalMap f k (modelPairOperator S n k v z) = modelPairOperator T n k v (freeSimplicialMap f n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single x r =>
    rw [modelPairOperator_single,map_smul,freeSimplicialMap_single,modelPairOperator_single,←pairTotalMap_comp]
    have he : SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm (f.app _ x) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv.apply_symm_apply,SSet.yonedaEquiv.apply_symm_apply]
    rw [he]

lemma modelPairOperator_top (n k : ℕ) (v : pairTotal (Δ[n] : SSet.{u}) k) :
    modelPairOperator Δ[n] n k v (Finsupp.single (standardTopSimplex n) 1) = v := by
  rw [modelPairOperator_single,one_smul,standardTopSimplex,SSet.yonedaEquiv.symm_apply_apply,pairTotalMap_id]

def awExchangeModel (n : ℕ) : pairTotal (Δ[n] : SSet.{u}) (n+1) :=
  Nat.rec (motive := fun n => pairTotal (Δ[n] : SSet.{u}) (n+1)) 0
    (fun n v => pairTotalCone (n+1) (n+1) (awExchangeDifference Δ[n+1] (n+1) (Finsupp.single (standardTopSimplex (n+1)) 1) -
      modelPairOperator Δ[n+1] n (n+1) v (freeSimplicialBoundary Δ[n+1] n (Finsupp.single (standardTopSimplex (n+1)) 1)))) n

def awExchangeHomotopy (S : SSet.{u}) (n : ℕ) : freeSimplicialChain S n →ₗ[ℚ] pairTotal S (n+1) :=
  modelPairOperator S n (n+1) (awExchangeModel n)

lemma awExchangeHomotopy_natural {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) (z : freeSimplicialChain S n) :
    pairTotalMap f (n+1) (awExchangeHomotopy S n z) = awExchangeHomotopy T n (freeSimplicialMap f n z) := by
  exact modelPairOperator_natural f n (n+1) _ z

lemma awExchangeHomotopy_zero (S : SSet.{u}) (z : freeSimplicialChain S 0) : awExchangeHomotopy S 0 z = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add a b ha hb => simp [ha,hb]
  | single x r => simp [awExchangeHomotopy,awExchangeModel,modelPairOperator_single]

lemma awExchangeHomotopy_top (n : ℕ) : awExchangeHomotopy Δ[n] n (Finsupp.single (standardTopSimplex n) 1) = awExchangeModel n :=
  modelPairOperator_top n (n+1) _

lemma awExchangeHomotopy_top_implies (n : ℕ)
    (h : pairTotalBoundary (Δ[n+1] : SSet.{u}) (n+1) (awExchangeModel (n+1)) +
      awExchangeHomotopy Δ[n+1] n (freeSimplicialBoundary Δ[n+1] n (Finsupp.single (standardTopSimplex (n+1)) 1)) =
      awExchangeDifference Δ[n+1] (n+1) (Finsupp.single (standardTopSimplex (n+1)) 1))
    (S : SSet.{u}) (z : freeSimplicialChain S (n+1)) :
    pairTotalBoundary S (n+1) (awExchangeHomotopy S (n+1) z) + awExchangeHomotopy S n (freeSimplicialBoundary S n z) = awExchangeDifference S (n+1) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]
  | single x r =>
    let f : (Δ[n+1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm x
    have he : freeSimplicialMap f (n+1) (Finsupp.single (standardTopSimplex (n+1)) 1) = Finsupp.single x 1 := by
      rw [freeSimplicialMap_single,standardTopSimplex]
      exact congrArg (fun y => Finsupp.single y 1) (SSet.yonedaEquiv_symm_app_id x)
    have h' := congrArg (pairTotalMap f (n+1)) h
    rw [map_add,pairTotalMap_boundary,←awExchangeHomotopy_top,awExchangeHomotopy_natural,
      awExchangeHomotopy_natural,←freeSimplicialMap_boundary,awExchangeDifference_natural,he] at h'
    rw [←Finsupp.smul_single_one x r,map_smul,map_smul,map_smul,map_smul,←smul_add,h']
    rw [map_smul]

lemma awExchangeHomotopy_boundary (n : ℕ) (S : SSet.{u}) (z : freeSimplicialChain S (n+1)) :
    pairTotalBoundary S (n+1) (awExchangeHomotopy S (n+1) z) + awExchangeHomotopy S n (freeSimplicialBoundary S n z) = awExchangeDifference S (n+1) z := by
  induction n generalizing S with
  | zero =>
    apply awExchangeHomotopy_top_implies
    let c : freeSimplicialChain (Δ[1] : SSet.{u}) 1 := Finsupp.single (standardTopSimplex 1) 1
    let v := awExchangeDifference Δ[1] 1 c - awExchangeHomotopy Δ[1] 0 (freeSimplicialBoundary Δ[1] 0 c)
    have hv : pairTotalBoundary Δ[1] 0 v = 0 := by
      dsimp only [v]
      rw [map_sub,awExchangeDifference_boundary,awExchangeDifference_zero,awExchangeHomotopy_zero,map_zero,sub_zero]
    change pairTotalBoundary Δ[1] 1 (pairTotalCone 1 1 v) + awExchangeHomotopy Δ[1] 0 (freeSimplicialBoundary Δ[1] 0 c) = _
    rw [pairTotalCone_fills_cycle 1 0 v hv]
    exact sub_add_cancel _ _
  | succ n ih =>
    apply awExchangeHomotopy_top_implies
    let c : freeSimplicialChain (Δ[n+2] : SSet.{u}) (n+2) := Finsupp.single (standardTopSimplex (n+2)) 1
    let v := awExchangeDifference Δ[n+2] (n+2) c - awExchangeHomotopy Δ[n+2] (n+1) (freeSimplicialBoundary Δ[n+2] (n+1) c)
    have hv : pairTotalBoundary Δ[n+2] (n+1) v = 0 := by
      have he := ih Δ[n+2] (freeSimplicialBoundary Δ[n+2] (n+1) c)
      rw [freeSimplicialBoundary_sq_zero,map_zero,add_zero] at he
      dsimp only [v]
      rw [map_sub,awExchangeDifference_boundary,he,sub_self]
    change pairTotalBoundary Δ[n+2] (n+2) (pairTotalCone (n+2) (n+2) v) + awExchangeHomotopy Δ[n+2] (n+1) (freeSimplicialBoundary Δ[n+2] (n+1) c) = _
    rw [pairTotalCone_fills_cycle (n+2) (n+1) v hv]
    exact sub_add_cancel _ _

end Novikov
