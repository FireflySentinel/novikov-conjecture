module

public import Novikov.OrbitAlexanderWhitney
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

abbrev pairTotal (S : SSet.{u}) (n : ℕ) := ∀ p q : ℕ, PLift (p+q=n) → simplicialPairChains S p q

def pairTotalBoundary (S : SSet.{u}) (n : ℕ) : pairTotal S (n+1) →ₗ[ℚ] pairTotal S n where
  toFun z p q h := diagonalLeftBoundary S p q (z (p+1) q ⟨by have := h.down; omega⟩) +
    (-1 : ℚ)^p • diagonalRightBoundary S p q (z p (q+1) ⟨by have := h.down; omega⟩)
  map_add' a b := by
    funext p q h
    simp only [Pi.add_apply,map_add,smul_add]
    abel
  map_smul' r a := by
    funext p q h
    change diagonalLeftBoundary S p q (r • a (p+1) q ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^p • diagonalRightBoundary S p q (r • a p (q+1) ⟨by have := h.down; omega⟩) =
      r • (diagonalLeftBoundary S p q (a (p+1) q ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^p • diagonalRightBoundary S p q (a p (q+1) ⟨by have := h.down; omega⟩))
    rw [map_smul,map_smul,smul_add,smul_comm ((-1 : ℚ)^p) r]

def simplicialPairMap {S T : SSet.{u}} (f : S ⟶ T) (p q : ℕ) : simplicialPairChains S p q →ₗ[ℚ] simplicialPairChains T p q :=
  Finsupp.lmapDomain ℚ ℚ (Prod.map (f.app _) (f.app _))

def pairTotalMap {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) : pairTotal S n →ₗ[ℚ] pairTotal T n where
  toFun z p q h := simplicialPairMap f p q (z p q h)
  map_add' _ _ := by funext p q h; exact map_add _ _ _
  map_smul' r a := by
    funext p q h
    exact map_smul (simplicialPairMap f p q) r (a p q h)

lemma pairTotalMap_comp {S T V : SSet.{u}} (f : S ⟶ T) (g : T ⟶ V) (n : ℕ) (z : pairTotal S n) :
    pairTotalMap (f ≫ g) n z = pairTotalMap g n (pairTotalMap f n z) := by
  funext p q h
  change simplicialPairMap (f ≫ g) p q (z p q h) = simplicialPairMap g p q (simplicialPairMap f p q (z p q h))
  induction z p q h using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp only [simplicialPairMap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]; rfl

lemma pairTotalMap_id (S : SSet.{u}) (n : ℕ) (z : pairTotal S n) : pairTotalMap (𝟙 S) n z = z := by
  funext p q h
  change simplicialPairMap (𝟙 S) p q (z p q h) = _
  induction z p q h using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp only [simplicialPairMap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]; rfl

lemma simplicialPairMap_leftBoundary {S T : SSet.{u}} (f : S ⟶ T) (p q : ℕ) (z : simplicialPairChains S (p+1) q) :
    simplicialPairMap f p q (diagonalLeftBoundary S p q z) = diagonalLeftBoundary T p q (simplicialPairMap f (p+1) q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    simp only [diagonalLeftBoundary,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,simplicialPairMap,
      Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) z.1
    · rfl

lemma simplicialPairMap_rightBoundary {S T : SSet.{u}} (f : S ⟶ T) (p q : ℕ) (z : simplicialPairChains S p (q+1)) :
    simplicialPairMap f p q (diagonalRightBoundary S p q z) = diagonalRightBoundary T p q (simplicialPairMap f p (q+1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    simp only [diagonalRightBoundary,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,simplicialPairMap,
      Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    apply Prod.ext
    · rfl
    · exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) z.2

lemma pairTotalMap_boundary {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) (z : pairTotal S (n+1)) :
    pairTotalMap f n (pairTotalBoundary S n z) = pairTotalBoundary T n (pairTotalMap f (n+1) z) := by
  funext p q h
  change simplicialPairMap f p q (diagonalLeftBoundary S p q (z (p+1) q ⟨by have := h.down; omega⟩) +
    (-1 : ℚ)^p • diagonalRightBoundary S p q (z p (q+1) ⟨by have := h.down; omega⟩)) = _
  rw [map_add,map_smul,simplicialPairMap_leftBoundary,simplicialPairMap_rightBoundary]
  rfl

def alexanderWhitneyTotal (S : SSet.{u}) (n : ℕ) : freeSimplicialChain S n →ₗ[ℚ] pairTotal S n where
  toFun z p q h := alexanderWhitneyComponent S p q n h.down z
  map_add' _ _ := by funext p q h; exact map_add _ _ _
  map_smul' r a := by
    funext p q h
    exact map_smul (alexanderWhitneyComponent S p q n h.down) r a

lemma alexanderWhitneyTotal_boundary (S : SSet.{u}) (n : ℕ) (z : freeSimplicialChain S (n+1)) :
    alexanderWhitneyTotal S n (freeSimplicialBoundary S n z) = pairTotalBoundary S n (alexanderWhitneyTotal S (n+1) z) := by
  funext p q h
  have hn := h.down
  subst n
  exact LinearMap.congr_fun (alexanderWhitney_boundary S p q) z

lemma alexanderWhitneyTotal_natural {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) (z : freeSimplicialChain S n) :
    pairTotalMap f n (alexanderWhitneyTotal S n z) = alexanderWhitneyTotal T n (freeSimplicialMap f n z) := by
  funext p q h
  change simplicialPairMap f p q (alexanderWhitneyComponent S p q n h.down z) =
    alexanderWhitneyComponent T p q n h.down (freeSimplicialMap f n z)
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r =>
    change simplicialPairMap f p q (alexanderWhitneyComponent S p q n h.down (Finsupp.single a r)) =
      alexanderWhitneyComponent T p q n h.down (freeSimplicialMap f n (Finsupp.single a r))
    simp only [simplicialPairMap,alexanderWhitneyComponent,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,freeSimplicialMap_single,
      alexanderWhitneyPair_natural]

end Novikov
