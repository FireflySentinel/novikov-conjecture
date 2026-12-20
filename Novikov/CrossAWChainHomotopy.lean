module

public import Novikov.SimplicialCrossProduct

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

def productTopSimplex (n : ℕ) : simplicialProduct (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u}) _⦋n⦌ := (standardTopSimplex n,standardTopSimplex n)

def productModelOperator (S T : SSet.{u}) (n k : ℕ) (v : freeSimplicialChain (simplicialProduct (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u})) k) :
    freeSimplicialChain (simplicialProduct S T) n →ₗ[ℚ] freeSimplicialChain (simplicialProduct S T) k := tensorModelBidegree S T n n k v

lemma productModelOperator_single (S T : SSet.{u}) (n k : ℕ) (v : freeSimplicialChain (simplicialProduct (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u})) k)
    (x : S _⦋n⦌) (y : T _⦋n⦌) (r : ℚ) : productModelOperator S T n k v (Finsupp.single ((x,y) : simplicialProduct S T _⦋n⦌) r) =
      r • freeSimplicialMap (simplicialProductMap (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)) k v := tensorModelBidegree_single S T n n k v x y r

lemma productModelOperator_natural {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (n k : ℕ)
    (v : freeSimplicialChain (simplicialProduct (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u})) k) (z : freeSimplicialChain (simplicialProduct S T) n) :
    freeSimplicialMap (simplicialProductMap f g) k (productModelOperator S T n k v z) = productModelOperator S' T' n k v (freeSimplicialMap (simplicialProductMap f g) n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r =>
    rw [productModelOperator_single S T n k v a.1 a.2 r,map_smul,freeSimplicialMap_single]
    change _ = productModelOperator S' T' n k v (Finsupp.single (f.app _ a.1,g.app _ a.2) r)
    rw [productModelOperator_single,←freeSimplicialMap_comp,←simplicialProductMap_comp]
    have hf : SSet.yonedaEquiv.symm a.1 ≫ f = SSet.yonedaEquiv.symm (f.app _ a.1) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv.apply_symm_apply,SSet.yonedaEquiv.apply_symm_apply]
    have hg : SSet.yonedaEquiv.symm a.2 ≫ g = SSet.yonedaEquiv.symm (g.app _ a.2) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv.apply_symm_apply,SSet.yonedaEquiv.apply_symm_apply]
    rw [hf,hg]

lemma productModelOperator_top (n k : ℕ) (v : freeSimplicialChain (simplicialProduct (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u})) k) :
    productModelOperator Δ[n] Δ[n] n k v (Finsupp.single (productTopSimplex n) 1) = v := by
  rw [productTopSimplex,productModelOperator_single,one_smul]
  simp only [standardTopSimplex,SSet.yonedaEquiv.symm_apply_apply,simplicialProductMap_id,freeSimplicialMap_eq_mapDomain]
  exact Finsupp.mapDomain_id

lemma productTopSimplex_natural (S T : SSet.{u}) (n : ℕ) (x : S _⦋n⦌) (y : T _⦋n⦌) :
    freeSimplicialMap (simplicialProductMap (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)) n (Finsupp.single (productTopSimplex n) 1) =
      Finsupp.single ((x,y) : simplicialProduct S T _⦋n⦌) 1 := by
  rw [freeSimplicialMap_single]
  change Finsupp.single ((SSet.yonedaEquiv.symm x).app _ (standardTopSimplex n),(SSet.yonedaEquiv.symm y).app _ (standardTopSimplex n)) 1 = _
  simp only [standardTopSimplex,SSet.yonedaEquiv_symm_app_id]

def crossAWDifference (S T : SSet.{u}) (n : ℕ) : freeSimplicialChain (simplicialProduct S T) n →ₗ[ℚ] freeSimplicialChain (simplicialProduct S T) n :=
  (simplicialCrossProduct S T n).comp (tensorAlexanderWhitney S T n) - LinearMap.id

lemma crossAWDifference_boundary (S T : SSet.{u}) (n : ℕ) (z : freeSimplicialChain (simplicialProduct S T) (n+1)) :
    freeSimplicialBoundary (simplicialProduct S T) n (crossAWDifference S T (n+1) z) = crossAWDifference S T n (freeSimplicialBoundary (simplicialProduct S T) n z) := by
  simp only [crossAWDifference,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,map_sub,simplicialCrossProduct_boundary,tensorAlexanderWhitney_boundary]

lemma crossAWDifference_natural {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (n : ℕ) (z : freeSimplicialChain (simplicialProduct S T) n) :
    freeSimplicialMap (simplicialProductMap f g) n (crossAWDifference S T n z) = crossAWDifference S' T' n (freeSimplicialMap (simplicialProductMap f g) n z) := by
  simp only [crossAWDifference,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,map_sub,simplicialCrossProduct_natural,tensorAlexanderWhitney_natural]

lemma crossAWDifference_zero (S T : SSet.{u}) (z : freeSimplicialChain (simplicialProduct S T) 0) : crossAWDifference S T 0 z = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r =>
    change simplicialCrossProduct S T 0 (tensorAlexanderWhitney S T 0 (Finsupp.single a r)) - Finsupp.single a r = 0
    rw [simplicialCrossProduct_zero,tensorAlexanderWhitney_single S T 0 0 0 rfl a.1 a.2 r]
    simp [simplexRestriction,simplexInterval_id]

def crossAWHomotopyModel (n : ℕ) : freeSimplicialChain (simplicialProduct (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u})) (n+1) :=
  Nat.rec (motive := fun n => freeSimplicialChain (simplicialProduct (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u})) (n+1)) 0
    (fun n v => standardProductConeMap (n+1) (n+1) (n+1) (crossAWDifference Δ[n+1] Δ[n+1] (n+1) (Finsupp.single (productTopSimplex (n+1)) 1) -
      productModelOperator Δ[n+1] Δ[n+1] n (n+1) v (freeSimplicialBoundary (simplicialProduct Δ[n+1] Δ[n+1]) n (Finsupp.single (productTopSimplex (n+1)) 1)))) n

def crossAWHomotopy (S T : SSet.{u}) (n : ℕ) : freeSimplicialChain (simplicialProduct S T) n →ₗ[ℚ] freeSimplicialChain (simplicialProduct S T) (n+1) :=
  productModelOperator S T n (n+1) (crossAWHomotopyModel n)

lemma crossAWHomotopy_natural {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (n : ℕ) (z : freeSimplicialChain (simplicialProduct S T) n) :
    freeSimplicialMap (simplicialProductMap f g) (n+1) (crossAWHomotopy S T n z) = crossAWHomotopy S' T' n (freeSimplicialMap (simplicialProductMap f g) n z) :=
  productModelOperator_natural f g n (n+1) _ z

lemma crossAWHomotopy_zero (S T : SSet.{u}) (z : freeSimplicialChain (simplicialProduct S T) 0) : crossAWHomotopy S T 0 z = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => rw [crossAWHomotopy,productModelOperator_single S T 0 1 _ a.1 a.2 r]; simp [crossAWHomotopyModel]

lemma crossAWHomotopy_top (n : ℕ) : crossAWHomotopy Δ[n] Δ[n] n (Finsupp.single (productTopSimplex n) 1) = crossAWHomotopyModel n :=
  productModelOperator_top n (n+1) _

lemma crossAWHomotopy_top_implies (n : ℕ)
    (h : freeSimplicialBoundary (simplicialProduct (Δ[n+1] : SSet.{u}) Δ[n+1]) (n+1) (crossAWHomotopyModel (n+1)) +
      crossAWHomotopy Δ[n+1] Δ[n+1] n (freeSimplicialBoundary (simplicialProduct Δ[n+1] Δ[n+1]) n (Finsupp.single (productTopSimplex (n+1)) 1)) =
      crossAWDifference Δ[n+1] Δ[n+1] (n+1) (Finsupp.single (productTopSimplex (n+1)) 1))
    (S T : SSet.{u}) (z : freeSimplicialChain (simplicialProduct S T) (n+1)) :
    freeSimplicialBoundary (simplicialProduct S T) (n+1) (crossAWHomotopy S T (n+1) z) +
      crossAWHomotopy S T n (freeSimplicialBoundary (simplicialProduct S T) n z) = crossAWDifference S T (n+1) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]
  | single a r =>
    let f : (Δ[n+1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm a.1
    let g : (Δ[n+1] : SSet.{u}) ⟶ T := SSet.yonedaEquiv.symm a.2
    have he := productTopSimplex_natural S T (n+1) a.1 a.2
    have h' := congrArg (freeSimplicialMap (simplicialProductMap f g) (n+1)) h
    rw [map_add,←freeSimplicialMap_boundary,←crossAWHomotopy_top,crossAWHomotopy_natural,crossAWHomotopy_natural,←freeSimplicialMap_boundary,crossAWDifference_natural,he] at h'
    rw [←Finsupp.smul_single_one a r,map_smul,map_smul,map_smul,map_smul,←smul_add,h',map_smul]

lemma crossAWHomotopy_boundary (n : ℕ) (S T : SSet.{u}) (z : freeSimplicialChain (simplicialProduct S T) (n+1)) :
    freeSimplicialBoundary (simplicialProduct S T) (n+1) (crossAWHomotopy S T (n+1) z) +
      crossAWHomotopy S T n (freeSimplicialBoundary (simplicialProduct S T) n z) = crossAWDifference S T (n+1) z := by
  induction n generalizing S T with
  | zero =>
    apply crossAWHomotopy_top_implies
    let P := simplicialProduct (Δ[1] : SSet.{u}) Δ[1]
    let c : freeSimplicialChain P 1 := Finsupp.single (productTopSimplex 1) 1
    let v := crossAWDifference Δ[1] Δ[1] 1 c - crossAWHomotopy Δ[1] Δ[1] 0 (freeSimplicialBoundary P 0 c)
    have hv : freeSimplicialBoundary P 0 v = 0 := by
      dsimp only [v]
      rw [map_sub,crossAWDifference_boundary,crossAWDifference_zero,crossAWHomotopy_zero,map_zero,sub_zero]
    change freeSimplicialBoundary P 1 (standardProductConeMap 1 1 1 v) + crossAWHomotopy Δ[1] Δ[1] 0 (freeSimplicialBoundary P 0 c) = _
    have hh := standardProductConeMap_homotopy_succ 1 1 0 v
    rw [hv,map_zero,add_zero] at hh
    rw [hh]
    exact sub_add_cancel _ _
  | succ n ih =>
    apply crossAWHomotopy_top_implies
    let P := simplicialProduct (Δ[n+2] : SSet.{u}) Δ[n+2]
    let c : freeSimplicialChain P (n+2) := Finsupp.single (productTopSimplex (n+2)) 1
    let v := crossAWDifference Δ[n+2] Δ[n+2] (n+2) c - crossAWHomotopy Δ[n+2] Δ[n+2] (n+1) (freeSimplicialBoundary P (n+1) c)
    have hv : freeSimplicialBoundary P (n+1) v = 0 := by
      have he := ih Δ[n+2] Δ[n+2] (freeSimplicialBoundary P (n+1) c)
      rw [freeSimplicialBoundary_sq_zero,map_zero,add_zero] at he
      dsimp only [v]
      rw [map_sub,crossAWDifference_boundary,he,sub_self]
    change freeSimplicialBoundary P (n+2) (standardProductConeMap (n+2) (n+2) (n+2) v) + crossAWHomotopy Δ[n+2] Δ[n+2] (n+1) (freeSimplicialBoundary P (n+1) c) = _
    have hh := standardProductConeMap_homotopy_succ (n+2) (n+2) (n+1) v
    rw [hv,map_zero,add_zero] at hh
    rw [hh]
    exact sub_add_cancel _ _

end Novikov
