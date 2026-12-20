module

public import Novikov.TensorTotalModels

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

def tensorCrossModel (n : ℕ) : ∀ p q : ℕ, p+q=n → freeSimplicialChain (simplicialProduct (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})) n :=
  Nat.rec (motive := fun n => ∀ p q : ℕ, p+q=n → freeSimplicialChain (simplicialProduct (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})) n)
    (fun p q _ => Finsupp.single (standardProductVertex p q) 1)
    (fun n v p q h => standardProductConeMap p q n
      (tensorModelOperator Δ[p] Δ[q] n n v (tensorTotalBoundary Δ[p] Δ[q] n (tensorModelTop p q (n+1) h)))) n

def simplicialCrossProduct (S T : SSet.{u}) (n : ℕ) : tensorTotal S T n →ₗ[ℚ] freeSimplicialChain (simplicialProduct S T) n :=
  tensorModelOperator S T n n (tensorCrossModel n)

lemma simplicialCrossProduct_natural {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (n : ℕ) (z : tensorTotal S T n) :
    freeSimplicialMap (simplicialProductMap f g) n (simplicialCrossProduct S T n z) = simplicialCrossProduct S' T' n (tensorTotalMap f g n z) :=
  tensorModelOperator_natural f g n n _ z

lemma simplicialCrossProduct_top (n p q : ℕ) (h : p+q=n) :
    simplicialCrossProduct Δ[p] Δ[q] n (tensorModelTop p q n h) = tensorCrossModel n p q h :=
  tensorModelOperator_top n n p q h _

lemma standardSimplexVertex_top_zero : standardSimplexVertex.{u} 0 = standardTopSimplex 0 := by
  apply SSet.stdSimplex.ext
  intro i
  apply Fin.ext
  have h₁ := (standardSimplexVertex.{u} 0 i).isLt
  have h₂ := (standardTopSimplex.{u} 0 i).isLt
  change (standardSimplexVertex.{u} 0 i).val = (standardTopSimplex.{u} 0 i).val
  omega

lemma simplicialCrossProduct_zero_single (S T : SSet.{u}) (x : S _⦋0⦌) (y : T _⦋0⦌) (r : ℚ) :
    simplicialCrossProduct S T 0 (tensorTotalInsert S T 0 0 0 rfl (Finsupp.single (x,y) r)) = Finsupp.single ((x,y) : simplicialProduct S T _⦋0⦌) r := by
  rw [simplicialCrossProduct,tensorModelOperator_single]
  change r • freeSimplicialMap (simplicialProductMap (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)) 0 (Finsupp.single (standardProductVertex 0 0) 1) = _
  rw [freeSimplicialMap_single]
  change r • Finsupp.single ((SSet.yonedaEquiv.symm x).app _ (standardSimplexVertex 0),(SSet.yonedaEquiv.symm y).app _ (standardSimplexVertex 0)) 1 = _
  simp only [standardSimplexVertex_top_zero,standardTopSimplex,SSet.yonedaEquiv_symm_app_id,Finsupp.smul_single,smul_eq_mul,mul_one]

lemma simplicialCrossProduct_zero (S T : SSet.{u}) (z : tensorTotal S T 0) : simplicialCrossProduct S T 0 z = z 0 0 ⟨rfl⟩ := by
  apply tensorTotal_induction S T 0 (fun z => simplicialCrossProduct S T 0 z = z 0 0 ⟨rfl⟩)
  · simp
  · intro a b ha hb; simp [ha,hb]
  · intro p q h x y r
    have hp : p=0 := by omega
    have hq : q=0 := by omega
    subst p q
    rw [simplicialCrossProduct_zero_single,tensorTotalInsert_same]

lemma standardProductVertexProject_tensorBoundary (m l : ℕ) (z : tensorTotal (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) 1) :
    standardProductVertexProject m l (simplicialCrossProduct Δ[m] Δ[l] 0 (tensorTotalBoundary Δ[m] Δ[l] 0 z)) = 0 := by
  rw [simplicialCrossProduct_zero]
  change standardProductVertexProject m l (tensorLeftBoundary Δ[m] Δ[l] 0 0 (z 1 0 ⟨rfl⟩) +
    (-1 : ℚ)^0 • tensorRightBoundary Δ[m] Δ[l] 0 0 (z 0 1 ⟨rfl⟩)) = 0
  rw [pow_zero,one_smul,map_add]
  have hl (a : tensorPairChains (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) 1 0) : standardProductVertexProject m l (tensorLeftBoundary Δ[m] Δ[l] 0 0 a) = 0 := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | single a r =>
      have hb : tensorLeftBoundary (Δ[m] : SSet.{u}) Δ[l] 0 0 (Finsupp.single a r) = Finsupp.single ((Δ[m] : SSet.{u}).δ 0 a.1,a.2) r - Finsupp.single ((Δ[m] : SSet.{u}).δ 1 a.1,a.2) r := by simp [tensorLeftBoundary,Fin.sum_univ_two,tensorLeftFace,sub_eq_add_neg]
      rw [hb,map_sub]
      simp [standardProductVertexProject]
  have hr (a : tensorPairChains (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) 0 1) : standardProductVertexProject m l (tensorRightBoundary Δ[m] Δ[l] 0 0 a) = 0 := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | single a r =>
      have hb : tensorRightBoundary (Δ[m] : SSet.{u}) Δ[l] 0 0 (Finsupp.single a r) = Finsupp.single (a.1,(Δ[l] : SSet.{u}).δ 0 a.2) r - Finsupp.single (a.1,(Δ[l] : SSet.{u}).δ 1 a.2) r := by simp [tensorRightBoundary,Fin.sum_univ_two,tensorRightFace,sub_eq_add_neg]
      rw [hb,map_sub]
      simp [standardProductVertexProject]
  rw [hl,hr,add_zero]

lemma simplicialCrossProduct_boundary_of_top (n : ℕ)
    (h : ∀ p q (hpq : p+q=n+1), freeSimplicialBoundary (simplicialProduct (Δ[p] : SSet.{u}) Δ[q]) n (tensorCrossModel (n+1) p q hpq) =
      simplicialCrossProduct Δ[p] Δ[q] n (tensorTotalBoundary Δ[p] Δ[q] n (tensorModelTop p q (n+1) hpq)))
    (S T : SSet.{u}) (z : tensorTotal S T (n+1)) :
    freeSimplicialBoundary (simplicialProduct S T) n (simplicialCrossProduct S T (n+1) z) = simplicialCrossProduct S T n (tensorTotalBoundary S T n z) := by
  apply tensorTotal_induction S T (n+1) (fun z => freeSimplicialBoundary (simplicialProduct S T) n (simplicialCrossProduct S T (n+1) z) = simplicialCrossProduct S T n (tensorTotalBoundary S T n z))
  · simp
  · intro a b ha hb; simp [ha,hb]
  · intro p q hpq x y r
    let f : (Δ[p] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm x
    let g : (Δ[q] : SSet.{u}) ⟶ T := SSet.yonedaEquiv.symm y
    have he := tensorModelTop_natural S T p q (n+1) hpq x y
    have h' := congrArg (freeSimplicialMap (simplicialProductMap f g) n) (h p q hpq)
    rw [←freeSimplicialMap_boundary,←simplicialCrossProduct_top (n+1) p q hpq,simplicialCrossProduct_natural,simplicialCrossProduct_natural,tensorTotalMap_boundary] at h'
    change freeSimplicialBoundary (simplicialProduct S T) n (simplicialCrossProduct S T (n+1) (tensorTotalMap f g (n+1) (tensorModelTop p q (n+1) hpq))) =
      simplicialCrossProduct S T n (tensorTotalBoundary S T n (tensorTotalMap f g (n+1) (tensorModelTop p q (n+1) hpq))) at h'
    rw [he] at h'
    rw [←Finsupp.smul_single_one (x,y) r,map_smul,map_smul,map_smul,map_smul,h',map_smul]

lemma simplicialCrossProduct_boundary (n : ℕ) (S T : SSet.{u}) (z : tensorTotal S T (n+1)) :
    freeSimplicialBoundary (simplicialProduct S T) n (simplicialCrossProduct S T (n+1) z) = simplicialCrossProduct S T n (tensorTotalBoundary S T n z) := by
  induction n generalizing S T with
  | zero =>
    apply simplicialCrossProduct_boundary_of_top
    intro p q h
    let v := tensorTotalBoundary (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) 0 (tensorModelTop p q 1 h)
    change freeSimplicialBoundary (simplicialProduct Δ[p] Δ[q]) 0 (standardProductConeMap p q 0 (simplicialCrossProduct Δ[p] Δ[q] 0 v)) = simplicialCrossProduct Δ[p] Δ[q] 0 v
    have he := standardProductConeMap_homotopy_zero p q (simplicialCrossProduct Δ[p] Δ[q] 0 v)
    rw [show standardProductVertexProject p q (simplicialCrossProduct Δ[p] Δ[q] 0 v) = 0 from standardProductVertexProject_tensorBoundary p q _ ,add_zero] at he
    exact he
  | succ n ih =>
    apply simplicialCrossProduct_boundary_of_top
    intro p q h
    let v := tensorTotalBoundary (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) (n+1) (tensorModelTop p q (n+2) h)
    change freeSimplicialBoundary (simplicialProduct Δ[p] Δ[q]) (n+1) (standardProductConeMap p q (n+1) (simplicialCrossProduct Δ[p] Δ[q] (n+1) v)) = simplicialCrossProduct Δ[p] Δ[q] (n+1) v
    have hv := ih Δ[p] Δ[q] v
    change _ = simplicialCrossProduct Δ[p] Δ[q] n (tensorTotalBoundary Δ[p] Δ[q] n (tensorTotalBoundary Δ[p] Δ[q] (n+1) (tensorModelTop p q (n+2) h))) at hv
    rw [tensorTotalBoundary_sq_zero,map_zero] at hv
    have he := standardProductConeMap_homotopy_succ p q n (simplicialCrossProduct Δ[p] Δ[q] (n+1) v)
    rw [hv,map_zero,add_zero] at he
    exact he

end Novikov
