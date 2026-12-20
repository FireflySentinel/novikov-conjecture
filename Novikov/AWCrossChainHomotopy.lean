module

public import Novikov.SimplicialCrossProduct
public import Novikov.TensorModelContraction

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

def tensorModelToTensorBidegree (S T : SSet.{u}) (p q k : ℕ) (v : tensorTotal (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) k) :
    tensorPairChains S T p q →ₗ[ℚ] tensorTotal S T k :=
  Finsupp.lsum (R := ℚ) ℚ (fun x => LinearMap.toSpanSingleton ℚ _ (tensorTotalMap (SSet.yonedaEquiv.symm x.1) (SSet.yonedaEquiv.symm x.2) k v))

lemma tensorModelToTensorBidegree_single (S T : SSet.{u}) (p q k : ℕ) (v : tensorTotal (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) k)
    (x : S _⦋p⦌) (y : T _⦋q⦌) (r : ℚ) : tensorModelToTensorBidegree S T p q k v (Finsupp.single (x,y) r) =
      r • tensorTotalMap (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y) k v := by
  simp [tensorModelToTensorBidegree,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply]

def tensorModelToTensorOperator (S T : SSet.{u}) (n k : ℕ) (v : ∀ p q : ℕ, p+q=n → tensorTotal (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) k) :
    tensorTotal S T n →ₗ[ℚ] tensorTotal S T k := tensorTotalLift S T n (fun p q h => tensorModelToTensorBidegree S T p q k (v p q h))

lemma tensorModelToTensorOperator_single (S T : SSet.{u}) (n k p q : ℕ) (h : p+q=n)
    (v : ∀ p q : ℕ, p+q=n → tensorTotal (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) k) (x : S _⦋p⦌) (y : T _⦋q⦌) (r : ℚ) :
    tensorModelToTensorOperator S T n k v (tensorTotalInsert S T p q n h (Finsupp.single (x,y) r)) =
      r • tensorTotalMap (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y) k (v p q h) := by
  rw [tensorModelToTensorOperator,tensorTotalLift_insert,tensorModelToTensorBidegree_single]

lemma tensorModelToTensorOperator_natural {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (n k : ℕ)
    (v : ∀ p q : ℕ, p+q=n → tensorTotal (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) k) (z : tensorTotal S T n) :
    tensorTotalMap f g k (tensorModelToTensorOperator S T n k v z) = tensorModelToTensorOperator S' T' n k v (tensorTotalMap f g n z) := by
  apply tensorTotal_induction S T n (fun z => tensorTotalMap f g k (tensorModelToTensorOperator S T n k v z) = tensorModelToTensorOperator S' T' n k v (tensorTotalMap f g n z))
  · simp
  · intro a b ha hb; simp [ha,hb]
  · intro p q h x y r
    rw [tensorModelToTensorOperator_single,tensorTotalInsert_natural,tensorPairMap_single,tensorModelToTensorOperator_single,map_smul,←tensorTotalMap_comp]
    have hf : SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm (f.app _ x) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv.apply_symm_apply,SSet.yonedaEquiv.apply_symm_apply]
    have hg : SSet.yonedaEquiv.symm y ≫ g = SSet.yonedaEquiv.symm (g.app _ y) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv.apply_symm_apply,SSet.yonedaEquiv.apply_symm_apply]
    rw [hf,hg]

lemma tensorModelToTensorOperator_top (n k p q : ℕ) (h : p+q=n)
    (v : ∀ p q : ℕ, p+q=n → tensorTotal (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) k) :
    tensorModelToTensorOperator Δ[p] Δ[q] n k v (tensorModelTop p q n h) = v p q h := by
  rw [tensorModelTop,tensorModelToTensorOperator_single,one_smul]
  simp only [standardTopSimplex,SSet.yonedaEquiv.symm_apply_apply,tensorTotalMap_id]

def awCrossDifference (S T : SSet.{u}) (n : ℕ) : tensorTotal S T n →ₗ[ℚ] tensorTotal S T n :=
  (tensorAlexanderWhitney S T n).comp (simplicialCrossProduct S T n) - LinearMap.id

lemma awCrossDifference_boundary (S T : SSet.{u}) (n : ℕ) (z : tensorTotal S T (n+1)) :
    tensorTotalBoundary S T n (awCrossDifference S T (n+1) z) = awCrossDifference S T n (tensorTotalBoundary S T n z) := by
  simp only [awCrossDifference,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,map_sub,tensorAlexanderWhitney_boundary,simplicialCrossProduct_boundary]

lemma awCrossDifference_natural {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (n : ℕ) (z : tensorTotal S T n) :
    tensorTotalMap f g n (awCrossDifference S T n z) = awCrossDifference S' T' n (tensorTotalMap f g n z) := by
  simp only [awCrossDifference,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,map_sub,tensorAlexanderWhitney_natural,simplicialCrossProduct_natural]

lemma awCrossDifference_zero (S T : SSet.{u}) (z : tensorTotal S T 0) : awCrossDifference S T 0 z = 0 := by
  funext p q h
  have hp : p=0 := by have := h.down; omega
  have hq : q=0 := by have := h.down; omega
  subst p q
  change tensorAlexanderWhitney S T 0 (simplicialCrossProduct S T 0 z) 0 0 ⟨rfl⟩ - z 0 0 ⟨rfl⟩ = 0
  rw [simplicialCrossProduct_zero]
  induction z 0 0 (⟨rfl⟩ : PLift (0+0=0)) using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add,Pi.add_apply] at *
    rw [←sub_add_sub_comm,ha,hb,add_zero]
  | single a r => simp [tensorAlexanderWhitney_single S T 0 0 0 rfl a.1 a.2 r,simplexRestriction,simplexInterval_id]

def awCrossHomotopyModel (n : ℕ) : ∀ p q : ℕ, p+q=n → tensorTotal (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) (n+1) :=
  Nat.rec (motive := fun n => ∀ p q : ℕ, p+q=n → tensorTotal (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) (n+1))
    (fun _ _ _ => 0)
    (fun n v p q h => standardTensorCone p q (n+1) (awCrossDifference Δ[p] Δ[q] (n+1) (tensorModelTop p q (n+1) h) -
      tensorModelToTensorOperator Δ[p] Δ[q] n (n+1) v (tensorTotalBoundary Δ[p] Δ[q] n (tensorModelTop p q (n+1) h)))) n

def awCrossHomotopy (S T : SSet.{u}) (n : ℕ) : tensorTotal S T n →ₗ[ℚ] tensorTotal S T (n+1) :=
  tensorModelToTensorOperator S T n (n+1) (awCrossHomotopyModel n)

lemma awCrossHomotopy_natural {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (n : ℕ) (z : tensorTotal S T n) :
    tensorTotalMap f g (n+1) (awCrossHomotopy S T n z) = awCrossHomotopy S' T' n (tensorTotalMap f g n z) := tensorModelToTensorOperator_natural f g n (n+1) _ z

lemma awCrossHomotopy_zero (S T : SSet.{u}) (z : tensorTotal S T 0) : awCrossHomotopy S T 0 z = 0 := by
  apply tensorTotal_induction S T 0 (fun z => awCrossHomotopy S T 0 z = 0)
  · simp
  · intro a b ha hb; simp [ha,hb]
  · intro p q h x y r
    rw [awCrossHomotopy,tensorModelToTensorOperator_single]
    simp [awCrossHomotopyModel]

lemma awCrossHomotopy_top (n p q : ℕ) (h : p+q=n) : awCrossHomotopy Δ[p] Δ[q] n (tensorModelTop p q n h) = awCrossHomotopyModel n p q h :=
  tensorModelToTensorOperator_top n (n+1) p q h _

lemma awCrossHomotopy_top_implies (n : ℕ)
    (h : ∀ p q (hpq : p+q=n+1), tensorTotalBoundary (Δ[p] : SSet.{u}) Δ[q] (n+1) (awCrossHomotopyModel (n+1) p q hpq) +
      awCrossHomotopy Δ[p] Δ[q] n (tensorTotalBoundary Δ[p] Δ[q] n (tensorModelTop p q (n+1) hpq)) = awCrossDifference Δ[p] Δ[q] (n+1) (tensorModelTop p q (n+1) hpq))
    (S T : SSet.{u}) (z : tensorTotal S T (n+1)) :
    tensorTotalBoundary S T (n+1) (awCrossHomotopy S T (n+1) z) + awCrossHomotopy S T n (tensorTotalBoundary S T n z) = awCrossDifference S T (n+1) z := by
  apply tensorTotal_induction S T (n+1) (fun z => tensorTotalBoundary S T (n+1) (awCrossHomotopy S T (n+1) z) + awCrossHomotopy S T n (tensorTotalBoundary S T n z) = awCrossDifference S T (n+1) z)
  · simp
  · intro a b ha hb; simp only [map_add]; rw [add_add_add_comm,ha,hb]
  · intro p q hpq x y r
    let f : (Δ[p] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm x
    let g : (Δ[q] : SSet.{u}) ⟶ T := SSet.yonedaEquiv.symm y
    have he := tensorModelTop_natural S T p q (n+1) hpq x y
    have h' := congrArg (tensorTotalMap f g (n+1)) (h p q hpq)
    rw [map_add,tensorTotalMap_boundary,←awCrossHomotopy_top,awCrossHomotopy_natural,awCrossHomotopy_natural,tensorTotalMap_boundary,awCrossDifference_natural,he] at h'
    rw [←Finsupp.smul_single_one (x,y) r]
    simp only [map_smul]
    rw [←smul_add,h']

lemma awCrossHomotopy_boundary (n : ℕ) (S T : SSet.{u}) (z : tensorTotal S T (n+1)) :
    tensorTotalBoundary S T (n+1) (awCrossHomotopy S T (n+1) z) + awCrossHomotopy S T n (tensorTotalBoundary S T n z) = awCrossDifference S T (n+1) z := by
  induction n generalizing S T with
  | zero =>
    apply awCrossHomotopy_top_implies
    intro p q h
    let c := tensorModelTop p q 1 h
    let v := awCrossDifference Δ[p] Δ[q] 1 c - awCrossHomotopy Δ[p] Δ[q] 0 (tensorTotalBoundary Δ[p] Δ[q] 0 c)
    have hv : tensorTotalBoundary Δ[p] Δ[q] 0 v = 0 := by
      dsimp only [v]
      rw [map_sub,awCrossDifference_boundary,awCrossDifference_zero,awCrossHomotopy_zero,map_zero,sub_zero]
    change tensorTotalBoundary Δ[p] Δ[q] 1 (standardTensorCone p q 1 v) + awCrossHomotopy Δ[p] Δ[q] 0 (tensorTotalBoundary Δ[p] Δ[q] 0 c) = _
    rw [standardTensorCone_fills_cycle p q 0 v hv]
    exact sub_add_cancel _ _
  | succ n ih =>
    apply awCrossHomotopy_top_implies
    intro p q h
    let c := tensorModelTop p q (n+2) h
    let v := awCrossDifference Δ[p] Δ[q] (n+2) c - awCrossHomotopy Δ[p] Δ[q] (n+1) (tensorTotalBoundary Δ[p] Δ[q] (n+1) c)
    have hv : tensorTotalBoundary Δ[p] Δ[q] (n+1) v = 0 := by
      have he := ih Δ[p] Δ[q] (tensorTotalBoundary Δ[p] Δ[q] (n+1) c)
      rw [tensorTotalBoundary_sq_zero,map_zero,add_zero] at he
      dsimp only [v]
      rw [map_sub,awCrossDifference_boundary,he,sub_self]
    change tensorTotalBoundary Δ[p] Δ[q] (n+2) (standardTensorCone p q (n+2) v) + awCrossHomotopy Δ[p] Δ[q] (n+1) (tensorTotalBoundary Δ[p] Δ[q] (n+1) c) = _
    rw [standardTensorCone_fills_cycle p q (n+1) v hv]
    exact sub_add_cancel _ _

end Novikov
