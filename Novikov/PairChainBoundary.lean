module

public import Novikov.AlexanderWhitneyTotal

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

def pairLeftInsert (S : SSet.{u}) (p q : ℕ) (y : S _⦋q⦌) : freeSimplicialChain S p →ₗ[ℚ] simplicialPairChains S p q :=
  Finsupp.lmapDomain ℚ ℚ (fun x => (x,y))

def pairRightInsert (S : SSet.{u}) (p q : ℕ) (x : S _⦋p⦌) : freeSimplicialChain S q →ₗ[ℚ] simplicialPairChains S p q :=
  Finsupp.lmapDomain ℚ ℚ (fun y => (x,y))

lemma diagonalLeftBoundary_insert (S : SSet.{u}) (p q : ℕ) (y : S _⦋q⦌) (a : freeSimplicialChain S (p+1)) :
    diagonalLeftBoundary S p q (pairLeftInsert S (p+1) q y a) = pairLeftInsert S p q y (freeSimplicialBoundary S p a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp [diagonalLeftBoundary,diagonalLeftFace,pairLeftInsert,freeSimplicialBoundary_single,LinearMap.sum_apply]

lemma diagonalRightBoundary_insert (S : SSet.{u}) (p q : ℕ) (x : S _⦋p⦌) (a : freeSimplicialChain S (q+1)) :
    diagonalRightBoundary S p q (pairRightInsert S p (q+1) x a) = pairRightInsert S p q x (freeSimplicialBoundary S q a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp [diagonalRightBoundary,diagonalRightFace,pairRightInsert,freeSimplicialBoundary_single,LinearMap.sum_apply]

lemma diagonalLeftBoundary_sq_zero (S : SSet.{u}) (p q : ℕ) (z : simplicialPairChains S (p+2) q) :
    diagonalLeftBoundary S p q (diagonalLeftBoundary S (p+1) q z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    have he : Finsupp.single z r = pairLeftInsert S (p+2) q z.2 (Finsupp.single z.1 r) := by simp [pairLeftInsert]
    rw [he]
    rw [diagonalLeftBoundary_insert,diagonalLeftBoundary_insert,freeSimplicialBoundary_sq_zero,map_zero]

lemma diagonalRightBoundary_sq_zero (S : SSet.{u}) (p q : ℕ) (z : simplicialPairChains S p (q+2)) :
    diagonalRightBoundary S p q (diagonalRightBoundary S p (q+1) z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    have he : Finsupp.single z r = pairRightInsert S p (q+2) z.1 (Finsupp.single z.2 r) := by simp [pairRightInsert]
    rw [he]
    rw [diagonalRightBoundary_insert,diagonalRightBoundary_insert,freeSimplicialBoundary_sq_zero,map_zero]

lemma diagonalBoundary_comm (S : SSet.{u}) (p q : ℕ) (z : simplicialPairChains S (p+1) (q+1)) :
    diagonalLeftBoundary S p q (diagonalRightBoundary S (p+1) q z) =
      diagonalRightBoundary S p q (diagonalLeftBoundary S p (q+1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    simp only [diagonalLeftBoundary,diagonalRightBoundary,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
      Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,diagonalLeftFace,diagonalRightFace]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm]

lemma pairTotalBoundary_sq_zero (S : SSet.{u}) (n : ℕ) (z : pairTotal S (n+2)) :
    pairTotalBoundary S n (pairTotalBoundary S (n+1) z) = 0 := by
  funext p q h
  change diagonalLeftBoundary S p q (diagonalLeftBoundary S (p+1) q (z (p+2) q ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^(p+1) • diagonalRightBoundary S (p+1) q (z (p+1) (q+1) ⟨by have := h.down; omega⟩)) +
    (-1 : ℚ)^p • diagonalRightBoundary S p q (diagonalLeftBoundary S p (q+1) (z (p+1) (q+1) ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^p • diagonalRightBoundary S p (q+1) (z p (q+2) ⟨by have := h.down; omega⟩)) = 0
  rw [map_add,map_add,map_smul,map_smul,diagonalLeftBoundary_sq_zero,diagonalRightBoundary_sq_zero,smul_zero,add_zero,zero_add,
    diagonalBoundary_comm,pow_succ,mul_neg_one,neg_smul,neg_add_cancel]

def simplicialPairSwap (S : SSet.{u}) (p q : ℕ) : simplicialPairChains S p q →ₗ[ℚ] simplicialPairChains S q p :=
  Finsupp.lmapDomain ℚ ℚ Prod.swap

lemma simplicialPairSwap_leftBoundary (S : SSet.{u}) (p q : ℕ) (z : simplicialPairChains S (p+1) q) :
    simplicialPairSwap S p q (diagonalLeftBoundary S p q z) = diagonalRightBoundary S q p (simplicialPairSwap S (p+1) q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r => simp [diagonalLeftBoundary,diagonalRightBoundary,diagonalLeftFace,diagonalRightFace,simplicialPairSwap,LinearMap.sum_apply]

lemma simplicialPairSwap_rightBoundary (S : SSet.{u}) (p q : ℕ) (z : simplicialPairChains S p (q+1)) :
    simplicialPairSwap S p q (diagonalRightBoundary S p q z) = diagonalLeftBoundary S q p (simplicialPairSwap S p (q+1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r => simp [diagonalLeftBoundary,diagonalRightBoundary,diagonalLeftFace,diagonalRightFace,simplicialPairSwap,LinearMap.sum_apply]

def pairTotalSwap (S : SSet.{u}) (n : ℕ) : pairTotal S n →ₗ[ℚ] pairTotal S n where
  toFun z p q h := (-1 : ℚ)^(p*q) • simplicialPairSwap S q p (z q p ⟨by have := h.down; omega⟩)
  map_add' _ _ := by funext p q h; simp only [Pi.add_apply,map_add,smul_add]
  map_smul' r a := by
    funext p q h
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply]
    exact smul_comm ((-1 : ℚ)^(p*q)) r _

lemma pairTotalSwap_boundary (S : SSet.{u}) (n : ℕ) (z : pairTotal S (n+1)) :
    pairTotalSwap S n (pairTotalBoundary S n z) = pairTotalBoundary S n (pairTotalSwap S (n+1) z) := by
  funext p q h
  change (-1 : ℚ)^(p*q) • simplicialPairSwap S q p (diagonalLeftBoundary S q p (z (q+1) p ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^q • diagonalRightBoundary S q p (z q (p+1) ⟨by have := h.down; omega⟩)) =
    diagonalLeftBoundary S p q ((-1 : ℚ)^((p+1)*q) • simplicialPairSwap S q (p+1) (z q (p+1) ⟨by have := h.down; omega⟩)) +
      (-1 : ℚ)^p • diagonalRightBoundary S p q ((-1 : ℚ)^(p*(q+1)) • simplicialPairSwap S (q+1) p (z (q+1) p ⟨by have := h.down; omega⟩))
  rw [map_add,map_smul,smul_add,simplicialPairSwap_leftBoundary,simplicialPairSwap_rightBoundary,map_smul,map_smul,
    smul_smul,smul_smul,add_mul,mul_add,pow_add,pow_add]
  have he : (-1 : ℚ)^p * ((-1 : ℚ)^(p*q) * (-1 : ℚ)^p) = (-1 : ℚ)^(p*q) := by
    calc
      _ = (-1 : ℚ)^(p*q) * ((-1 : ℚ)^p * (-1 : ℚ)^p) := by ring
      _ = _ := by rw [←mul_pow]; norm_num
  rw [one_mul,mul_one,he]
  exact add_comm _ _

lemma pairTotalSwap_natural {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) (z : pairTotal S n) :
    pairTotalMap f n (pairTotalSwap S n z) = pairTotalSwap T n (pairTotalMap f n z) := by
  funext p q h
  change simplicialPairMap f p q ((-1 : ℚ)^(p*q) • simplicialPairSwap S q p (z q p ⟨by have := h.down; omega⟩)) =
    (-1 : ℚ)^(p*q) • simplicialPairSwap T q p (simplicialPairMap f q p (z q p ⟨by have := h.down; omega⟩))
  rw [map_smul]
  apply congrArg ((-1 : ℚ)^(p*q) • ·)
  induction z q p ⟨by have := h.down; omega⟩ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r => simp [simplicialPairMap,simplicialPairSwap]; rfl

end Novikov
