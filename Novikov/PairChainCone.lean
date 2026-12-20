module

public import Novikov.PairChainBoundary

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

def standardSimplexVertex (n : ℕ) : (Δ[n] _⦋0⦌ : Type u) :=
  SSet.stdSimplex.objMk (n := ⦋n⦌) (m := op ⦋0⦌) (OrderHom.const _ 0)

def standardSimplexCone (n p : ℕ) (x : (Δ[n] _⦋p⦌ : Type u)) : Δ[n] _⦋p+1⦌ :=
  SSet.stdSimplex.objMk (n := ⦋n⦌) (m := op ⦋p+1⦌) ⟨Fin.cons 0 (fun i => x i),by
    intro i j hij
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact Fin.zero_le _
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim (not_lt_of_ge hij (Fin.succ_pos i))
      | succ j =>
        simp only [Fin.cons_succ]
        exact SSet.stdSimplex.monotone_apply x (Fin.succ_le_succ_iff.mp hij)⟩

@[simp] lemma standardSimplexCone_zero (n p : ℕ) (x : (Δ[n] _⦋p⦌ : Type u)) : standardSimplexCone n p x 0 = 0 := rfl

@[simp] lemma standardSimplexCone_succ (n p : ℕ) (x : (Δ[n] _⦋p⦌ : Type u)) (i : Fin (p+1)) : standardSimplexCone n p x i.succ = x i := by
  simp [standardSimplexCone,Fin.cons_succ]

lemma standardSimplexCone_face_zero (n p : ℕ) (x : (Δ[n] _⦋p⦌ : Type u)) : Δ[n].δ 0 (standardSimplexCone n p x) = x := by
  apply SSet.stdSimplex.ext
  intro i
  rw [SSet.stdSimplex.δ_apply,Fin.succAbove_zero,standardSimplexCone_succ]

lemma succAbove_succ_succ {p : ℕ} (i : Fin (p+2)) (j : Fin (p+1)) : i.succ.succAbove j.succ = (i.succAbove j).succ := by
  apply Fin.ext
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa only [Fin.castSucc_succ,Fin.succ_lt_succ_iff] using h),Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · have h' : i ≤ j.castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ (by simpa only [Fin.castSucc_succ,Fin.succ_le_succ_iff] using h'),Fin.succAbove_of_le_castSucc _ _ h']

lemma standardSimplexCone_face_succ (n p : ℕ) (x : (Δ[n] _⦋p+1⦌ : Type u)) (i : Fin (p+2)) :
    Δ[n].δ i.succ (standardSimplexCone n (p+1) x) = standardSimplexCone n p (Δ[n].δ i x) := by
  apply SSet.stdSimplex.ext
  intro j
  cases j using Fin.cases with
  | zero => rw [SSet.stdSimplex.δ_apply,Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i),standardSimplexCone_zero,standardSimplexCone_zero]
  | succ j => rw [SSet.stdSimplex.δ_apply,succAbove_succ_succ,standardSimplexCone_succ,standardSimplexCone_succ,SSet.stdSimplex.δ_apply]

lemma standardSimplexCone_face_one (n : ℕ) (x : (Δ[n] _⦋0⦌ : Type u)) :
    Δ[n].δ (1 : Fin 2) (standardSimplexCone n 0 x) = standardSimplexVertex n := by
  apply SSet.stdSimplex.ext
  intro i
  have hi : i=0 := Fin.ext (by omega)
  subst i
  rw [SSet.stdSimplex.δ_apply,Fin.succAbove_ne_zero_zero (by decide),standardSimplexCone_zero]
  rfl

def standardSimplexConeMap (n p : ℕ) : freeSimplicialChain (Δ[n] : SSet.{u}) p →ₗ[ℚ] freeSimplicialChain Δ[n] (p+1) :=
  Finsupp.lmapDomain ℚ ℚ (standardSimplexCone n p)

def standardSimplexVertexProject (n : ℕ) : freeSimplicialChain (Δ[n] : SSet.{u}) 0 →ₗ[ℚ] freeSimplicialChain Δ[n] 0 :=
  Finsupp.lmapDomain ℚ ℚ (fun _ => standardSimplexVertex n)

lemma standardSimplexConeMap_homotopy_succ (n p : ℕ) (z : freeSimplicialChain (Δ[n] : SSet.{u}) (p+1)) :
    freeSimplicialBoundary Δ[n] (p+1) (standardSimplexConeMap n (p+1) z) + standardSimplexConeMap n p (freeSimplicialBoundary Δ[n] p z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]
  | single a r =>
    simp only [standardSimplexConeMap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,freeSimplicialBoundary_single,map_sum,map_smul]
    rw [Fin.sum_univ_succ,standardSimplexCone_face_zero]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,standardSimplexCone_face_succ,pow_succ,mul_neg_one,neg_smul]
    rw [Finset.sum_neg_distrib]
    abel

lemma standardSimplexConeMap_homotopy_zero (n : ℕ) (z : freeSimplicialChain (Δ[n] : SSet.{u}) 0) :
    freeSimplicialBoundary Δ[n] 0 (standardSimplexConeMap n 0 z) + standardSimplexVertexProject n z = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]
  | single a r =>
    simp only [standardSimplexConeMap,standardSimplexVertexProject,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,freeSimplicialBoundary_single]
    rw [Fin.sum_univ_two,standardSimplexCone_face_zero,standardSimplexCone_face_one]
    norm_num

lemma standardSimplexVertexProject_boundary (n : ℕ) (z : freeSimplicialChain (Δ[n] : SSet.{u}) 1) :
    standardSimplexVertexProject n (freeSimplicialBoundary Δ[n] 0 z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r =>
    rw [freeSimplicialBoundary_single,Fin.sum_univ_two,map_add,map_smul,map_smul]
    simp [standardSimplexVertexProject]

def pairConeLeft (n p q : ℕ) : simplicialPairChains (Δ[n] : SSet.{u}) p q →ₗ[ℚ] simplicialPairChains Δ[n] (p+1) q :=
  Finsupp.lmapDomain ℚ ℚ (Prod.map (standardSimplexCone n p) id)

def pairConeRight (n p q : ℕ) : simplicialPairChains (Δ[n] : SSet.{u}) p q →ₗ[ℚ] simplicialPairChains Δ[n] p (q+1) :=
  Finsupp.lmapDomain ℚ ℚ (Prod.map id (standardSimplexCone n q))

def pairVertexLeft (n q : ℕ) : simplicialPairChains (Δ[n] : SSet.{u}) 0 q →ₗ[ℚ] simplicialPairChains Δ[n] 0 q :=
  Finsupp.lmapDomain ℚ ℚ (Prod.map (fun _ => standardSimplexVertex n) id)

def pairVertexRight (n p : ℕ) : simplicialPairChains (Δ[n] : SSet.{u}) p 0 →ₗ[ℚ] simplicialPairChains Δ[n] p 0 :=
  Finsupp.lmapDomain ℚ ℚ (Prod.map id (fun _ => standardSimplexVertex n))

lemma pairConeLeft_insert (n p q : ℕ) (y : (Δ[n] _⦋q⦌ : Type u)) (a : freeSimplicialChain Δ[n] p) :
    pairConeLeft n p q (pairLeftInsert Δ[n] p q y a) =
      pairLeftInsert Δ[n] (p+1) q y (standardSimplexConeMap n p a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp [pairConeLeft,pairLeftInsert,standardSimplexConeMap]

lemma pairConeRight_insert (n p q : ℕ) (x : (Δ[n] _⦋p⦌ : Type u)) (a : freeSimplicialChain Δ[n] q) :
    pairConeRight n p q (pairRightInsert Δ[n] p q x a) =
      pairRightInsert Δ[n] p (q+1) x (standardSimplexConeMap n q a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp [pairConeRight,pairRightInsert,standardSimplexConeMap]

lemma pairVertexLeft_insert (n q : ℕ) (y : (Δ[n] _⦋q⦌ : Type u)) (a : freeSimplicialChain Δ[n] 0) :
    pairVertexLeft n q (pairLeftInsert Δ[n] 0 q y a) = pairLeftInsert Δ[n] 0 q y (standardSimplexVertexProject n a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp [pairVertexLeft,pairLeftInsert,standardSimplexVertexProject]

lemma pairVertexRight_insert (n p : ℕ) (x : (Δ[n] _⦋p⦌ : Type u)) (a : freeSimplicialChain Δ[n] 0) :
    pairVertexRight n p (pairRightInsert Δ[n] p 0 x a) = pairRightInsert Δ[n] p 0 x (standardSimplexVertexProject n a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp [pairVertexRight,pairRightInsert,standardSimplexVertexProject]

lemma pairConeLeft_homotopy_succ (n p q : ℕ) (z : simplicialPairChains (Δ[n] : SSet.{u}) (p+1) q) :
    diagonalLeftBoundary Δ[n] (p+1) q (pairConeLeft n (p+1) q z) +
      pairConeLeft n p q (diagonalLeftBoundary Δ[n] p q z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]
  | single z r =>
    have he : Finsupp.single z r = pairLeftInsert Δ[n] (p+1) q z.2 (Finsupp.single z.1 r) := by simp [pairLeftInsert]
    rw [he,pairConeLeft_insert,diagonalLeftBoundary_insert,diagonalLeftBoundary_insert,pairConeLeft_insert,←map_add,standardSimplexConeMap_homotopy_succ]

lemma pairConeRight_homotopy_succ (n p q : ℕ) (z : simplicialPairChains (Δ[n] : SSet.{u}) p (q+1)) :
    diagonalRightBoundary Δ[n] p (q+1) (pairConeRight n p (q+1) z) +
      pairConeRight n p q (diagonalRightBoundary Δ[n] p q z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]
  | single z r =>
    have he : Finsupp.single z r = pairRightInsert Δ[n] p (q+1) z.1 (Finsupp.single z.2 r) := by simp [pairRightInsert]
    rw [he,pairConeRight_insert,diagonalRightBoundary_insert,diagonalRightBoundary_insert,pairConeRight_insert,←map_add,standardSimplexConeMap_homotopy_succ]

lemma pairConeLeft_homotopy_zero (n q : ℕ) (z : simplicialPairChains (Δ[n] : SSet.{u}) 0 q) :
    diagonalLeftBoundary Δ[n] 0 q (pairConeLeft n 0 q z) + pairVertexLeft n q z = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]
  | single z r =>
    have he : Finsupp.single z r = pairLeftInsert Δ[n] 0 q z.2 (Finsupp.single z.1 r) := by simp [pairLeftInsert]
    rw [he,pairConeLeft_insert,diagonalLeftBoundary_insert,pairVertexLeft_insert,←map_add,standardSimplexConeMap_homotopy_zero]

lemma pairConeRight_homotopy_zero (n p : ℕ) (z : simplicialPairChains (Δ[n] : SSet.{u}) p 0) :
    diagonalRightBoundary Δ[n] p 0 (pairConeRight n p 0 z) + pairVertexRight n p z = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]
  | single z r =>
    have he : Finsupp.single z r = pairRightInsert Δ[n] p 0 z.1 (Finsupp.single z.2 r) := by simp [pairRightInsert]
    rw [he,pairConeRight_insert,diagonalRightBoundary_insert,pairVertexRight_insert,←map_add,standardSimplexConeMap_homotopy_zero]

lemma pairConeLeft_rightBoundary (n p q : ℕ) (z : simplicialPairChains (Δ[n] : SSet.{u}) p (q+1)) :
    diagonalRightBoundary Δ[n] (p+1) q (pairConeLeft n p (q+1) z) =
      pairConeLeft n p q (diagonalRightBoundary Δ[n] p q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r => simp [pairConeLeft,diagonalRightBoundary,diagonalRightFace,LinearMap.sum_apply]

lemma pairVertexLeft_rightBoundary (n q : ℕ) (z : simplicialPairChains (Δ[n] : SSet.{u}) 0 (q+1)) :
    diagonalRightBoundary Δ[n] 0 q (pairVertexLeft n (q+1) z) =
      pairVertexLeft n q (diagonalRightBoundary Δ[n] 0 q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r => simp [pairVertexLeft,diagonalRightBoundary,diagonalRightFace,LinearMap.sum_apply]

lemma pairVertexLeft_boundary (n q : ℕ) (z : simplicialPairChains (Δ[n] : SSet.{u}) 1 q) :
    pairVertexLeft n q (diagonalLeftBoundary Δ[n] 0 q z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    have he : Finsupp.single z r = pairLeftInsert Δ[n] 1 q z.2 (Finsupp.single z.1 r) := by simp [pairLeftInsert]
    rw [he,diagonalLeftBoundary_insert,pairVertexLeft_insert,standardSimplexVertexProject_boundary,map_zero]

end Novikov
