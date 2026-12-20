module

public import Novikov.SimplicialProductChain
public import Novikov.AlexanderWhitneyHomotopy
public import Novikov.SmallSingularChains

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u v

def tensorTotalInsert (S T : SSet.{u}) (p q n : ℕ) (_h : p+q=n) : tensorPairChains S T p q →ₗ[ℚ] tensorTotal S T n where
  toFun a p' q' _ := if hp : p=p' then if hq : q=q' then cast (congrArg₂ (tensorPairChains S T) hp hq) a else 0 else 0
  map_add' a b := by
    funext p' q' hpq
    by_cases hp : p=p' <;> by_cases hq : q=q'
    · subst p' q'; simp
    · simp [hp,hq]
    · simp [hp]
    · simp [hp]
  map_smul' r a := by
    funext p' q' hpq
    by_cases hp : p=p' <;> by_cases hq : q=q'
    · subst p' q'; simp
    · simp [hp,hq]
    · simp [hp]
    · simp [hp]

@[simp] lemma tensorTotalInsert_same (S T : SSet.{u}) (p q n : ℕ) (h : p+q=n) (a : tensorPairChains S T p q) :
    tensorTotalInsert S T p q n h a p q ⟨h⟩ = a := by simp [tensorTotalInsert]

lemma tensorTotalInsert_off (S T : SSet.{u}) (p q n p' q' : ℕ) (h : p+q=n) (h' : p'+q'=n) (a : tensorPairChains S T p q)
    (hp : p ≠ p') : tensorTotalInsert S T p q n h a p' q' ⟨h'⟩ = 0 := by simp [tensorTotalInsert,hp]

lemma tensorTotalInsert_natural {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (p q n : ℕ) (h : p+q=n) (a : tensorPairChains S T p q) :
    tensorTotalMap f g n (tensorTotalInsert S T p q n h a) = tensorTotalInsert S' T' p q n h (tensorPairMap f g p q a) := by
  funext p' q' h'
  by_cases hp : p=p'
  · have hq : q=q' := by have := h'.down; omega
    subst p' q'
    change tensorPairMap f g p q (tensorTotalInsert S T p q n h a p q ⟨h⟩) = _
    rw [tensorTotalInsert_same,tensorTotalInsert_same]
  · change tensorPairMap f g p' q' (tensorTotalInsert S T p q n h a p' q' ⟨h'.down⟩) = _
    rw [tensorTotalInsert_off S T p q n p' q' h h'.down a hp,tensorTotalInsert_off S' T' p q n p' q' h h'.down _ hp,map_zero]

lemma tensorTotal_sum (S T : SSet.{u}) (n : ℕ) (z : tensorTotal S T n) :
    (∑ i : Fin (n+1), tensorTotalInsert S T i.val (n-i.val) n (by omega) (z i.val (n-i.val) ⟨by omega⟩)) = z := by
  funext p q h
  have h' := h.down
  let i : Fin (n+1) := ⟨p,by omega⟩
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · have hi : n-i.val=q := by dsimp [i]; omega
    simp only [i] at hi
    have hn : p+(n-p)=n := by omega
    have hq : q=n-p := hi.symm
    subst q
    exact tensorTotalInsert_same S T p (n-p) n hn (z p (n-p) ⟨hn⟩)
  · intro j hj hji
    apply tensorTotalInsert_off
    intro hjp
    exact hji (Fin.ext hjp)
  · simp

variable {W : Type v} [AddCommGroup W] [Module ℚ W]

def tensorTotalLift (S T : SSet.{u}) (n : ℕ)
    (f : ∀ p q : ℕ, p+q=n → tensorPairChains S T p q →ₗ[ℚ] W) : tensorTotal S T n →ₗ[ℚ] W where
  toFun a := ∑ i : Fin (n+1), f i.val (n-i.val) (by omega) (a i.val (n-i.val) ⟨by omega⟩)
  map_add' a b := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' r a := by
    change (∑ i : Fin (n+1), f i.val (n-i.val) _ (r • a i.val (n-i.val) _)) = r • ∑ i : Fin (n+1), f i.val (n-i.val) _ (a i.val (n-i.val) _)
    simp only [map_smul,Finset.smul_sum]

lemma tensorTotalLift_insert (S T : SSet.{u}) (n p q : ℕ) (h : p+q=n)
    (f : ∀ p q : ℕ, p+q=n → tensorPairChains S T p q →ₗ[ℚ] W) (a : tensorPairChains S T p q) :
    tensorTotalLift S T n f (tensorTotalInsert S T p q n h a) = f p q h a := by
  let i : Fin (n+1) := ⟨p,by omega⟩
  change (∑ j : Fin (n+1), f j.val (n-j.val) _ (tensorTotalInsert S T p q n h a j.val (n-j.val) _)) = f p q h a
  rw [Finset.sum_eq_single i]
  · have hq : q=n-p := by omega
    subst q
    rw [tensorTotalInsert_same]
  · intro j hj hji
    have hp : p ≠ j.val := by intro he; exact hji (Fin.ext he.symm)
    rw [tensorTotalInsert_off S T p q n j.val (n-j.val) h (by omega) a hp,map_zero]
  · simp

lemma tensorTotal_induction (S T : SSet.{u}) (n : ℕ) (P : tensorTotal S T n → Prop)
    (h0 : P 0) (ha : ∀ a b, P a → P b → P (a+b))
    (hs : ∀ p q (h : p+q=n) (x : S _⦋p⦌) (y : T _⦋q⦌) (r : ℚ), P (tensorTotalInsert S T p q n h (Finsupp.single (x,y) r))) (z : tensorTotal S T n) : P z := by
  have hterm (p q : ℕ) (h : p+q=n) (a : tensorPairChains S T p q) : P (tensorTotalInsert S T p q n h a) := by
    induction a using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact h0
    | add a b ha' hb' => rw [map_add]; exact ha _ _ ha' hb'
    | single x r => exact hs _ _ _ x.1 x.2 r
  let F : Fin (n+1) → tensorTotal S T n := fun i => tensorTotalInsert S T i.val (n-i.val) n (by omega) (z i.val (n-i.val) ⟨by omega⟩)
  have hall (s : Finset (Fin (n+1))) : P (∑ i ∈ s, F i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact h0
    | insert i s hi ih => rw [Finset.sum_insert hi]; exact ha _ _ (hterm _ _ _ _) ih
  change P z
  exact (tensorTotal_sum S T n z) ▸ hall Finset.univ

def tensorModelBidegree (S T : SSet.{u}) (p q k : ℕ) (v : freeSimplicialChain (simplicialProduct (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})) k) :
    tensorPairChains S T p q →ₗ[ℚ] freeSimplicialChain (simplicialProduct S T) k :=
  Finsupp.lsum (R := ℚ) ℚ (fun x => LinearMap.toSpanSingleton ℚ _ (freeSimplicialMap (simplicialProductMap (SSet.yonedaEquiv.symm x.1) (SSet.yonedaEquiv.symm x.2)) k v))

lemma tensorModelBidegree_single (S T : SSet.{u}) (p q k : ℕ) (v : freeSimplicialChain (simplicialProduct (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})) k)
    (x : S _⦋p⦌) (y : T _⦋q⦌) (r : ℚ) :
    tensorModelBidegree S T p q k v (Finsupp.single (x,y) r) = r • freeSimplicialMap (simplicialProductMap (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)) k v := by
  simp [tensorModelBidegree,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply]

def tensorModelOperator (S T : SSet.{u}) (n k : ℕ)
    (v : ∀ p q : ℕ, p+q=n → freeSimplicialChain (simplicialProduct (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})) k) :
    tensorTotal S T n →ₗ[ℚ] freeSimplicialChain (simplicialProduct S T) k :=
  tensorTotalLift S T n (fun p q h => tensorModelBidegree S T p q k (v p q h))

lemma tensorModelOperator_single (S T : SSet.{u}) (n k p q : ℕ) (h : p+q=n)
    (v : ∀ p q : ℕ, p+q=n → freeSimplicialChain (simplicialProduct (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})) k)
    (x : S _⦋p⦌) (y : T _⦋q⦌) (r : ℚ) :
    tensorModelOperator S T n k v (tensorTotalInsert S T p q n h (Finsupp.single (x,y) r)) =
      r • freeSimplicialMap (simplicialProductMap (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)) k (v p q h) := by
  rw [tensorModelOperator,tensorTotalLift_insert,tensorModelBidegree_single]

lemma tensorModelOperator_natural {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (n k : ℕ)
    (v : ∀ p q : ℕ, p+q=n → freeSimplicialChain (simplicialProduct (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})) k) (z : tensorTotal S T n) :
    freeSimplicialMap (simplicialProductMap f g) k (tensorModelOperator S T n k v z) = tensorModelOperator S' T' n k v (tensorTotalMap f g n z) := by
  apply tensorTotal_induction S T n (fun z => freeSimplicialMap (simplicialProductMap f g) k (tensorModelOperator S T n k v z) = tensorModelOperator S' T' n k v (tensorTotalMap f g n z))
  · simp
  · intro a b ha hb
    simp only [map_add,ha,hb]
  · intro p q h x y r
    rw [tensorModelOperator_single,tensorTotalInsert_natural]
    rw [tensorPairMap_single]
    rw [tensorModelOperator_single,map_smul,←freeSimplicialMap_comp,←simplicialProductMap_comp]
    have hf : SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm (f.app _ x) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv.apply_symm_apply,SSet.yonedaEquiv.apply_symm_apply]
    have hg : SSet.yonedaEquiv.symm y ≫ g = SSet.yonedaEquiv.symm (g.app _ y) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv.apply_symm_apply,SSet.yonedaEquiv.apply_symm_apply]
    rw [hf,hg]

def tensorModelTop (p q n : ℕ) (h : p+q=n) : tensorTotal (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) n :=
  tensorTotalInsert Δ[p] Δ[q] p q n h (Finsupp.single (standardTopSimplex p,standardTopSimplex q) 1)

lemma tensorModelOperator_top (n k p q : ℕ) (h : p+q=n)
    (v : ∀ p q : ℕ, p+q=n → freeSimplicialChain (simplicialProduct (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})) k) :
    tensorModelOperator Δ[p] Δ[q] n k v (tensorModelTop p q n h) = v p q h := by
  rw [tensorModelTop,tensorModelOperator_single,one_smul]
  simp only [standardTopSimplex,SSet.yonedaEquiv.symm_apply_apply,simplicialProductMap_id,freeSimplicialMap_eq_mapDomain]
  exact Finsupp.mapDomain_id

lemma tensorModelTop_natural (S T : SSet.{u}) (p q n : ℕ) (h : p+q=n) (x : S _⦋p⦌) (y : T _⦋q⦌) :
    tensorTotalMap (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y) n (tensorModelTop p q n h) = tensorTotalInsert S T p q n h (Finsupp.single (x,y) 1) := by
  rw [tensorModelTop,tensorTotalInsert_natural]
  rw [tensorPairMap_single]
  simp only [standardTopSimplex,SSet.yonedaEquiv_symm_app_id]

end Novikov
