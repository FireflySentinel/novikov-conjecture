module

public import Novikov.PairChainBoundary

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

abbrev tensorPairChains (S T : SSet.{u}) (p q : ℕ) := (S _⦋p⦌ × T _⦋q⦌) →₀ ℚ

def tensorLeftFace (S T : SSet.{u}) (p q : ℕ) (i : Fin (p+2)) :
    S _⦋p+1⦌ × T _⦋q⦌ → S _⦋p⦌ × T _⦋q⦌ := fun (x,y) => (S.δ i x,y)

def tensorRightFace (S T : SSet.{u}) (p q : ℕ) (i : Fin (q+2)) :
    S _⦋p⦌ × T _⦋q+1⦌ → S _⦋p⦌ × T _⦋q⦌ := fun (x,y) => (x,T.δ i y)

def tensorLeftBoundary (S T : SSet.{u}) (p q : ℕ) :
    tensorPairChains S T (p+1) q →ₗ[ℚ] tensorPairChains S T p q :=
  ∑ i, (-1 : ℚ)^i.val • Finsupp.lmapDomain ℚ ℚ (tensorLeftFace S T p q i)

def tensorRightBoundary (S T : SSet.{u}) (p q : ℕ) :
    tensorPairChains S T p (q+1) →ₗ[ℚ] tensorPairChains S T p q :=
  ∑ i, (-1 : ℚ)^i.val • Finsupp.lmapDomain ℚ ℚ (tensorRightFace S T p q i)

abbrev tensorTotal (S T : SSet.{u}) (n : ℕ) := ∀ p q : ℕ, PLift (p+q=n) → tensorPairChains S T p q

def tensorTotalBoundary (S T : SSet.{u}) (n : ℕ) : tensorTotal S T (n+1) →ₗ[ℚ] tensorTotal S T n where
  toFun z p q h := tensorLeftBoundary S T p q (z (p+1) q ⟨by have := h.down; omega⟩) +
    (-1 : ℚ)^p • tensorRightBoundary S T p q (z p (q+1) ⟨by have := h.down; omega⟩)
  map_add' a b := by
    funext p q h
    simp only [Pi.add_apply,map_add,smul_add]
    abel
  map_smul' r a := by
    funext p q h
    change tensorLeftBoundary S T p q (r • a (p+1) q ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^p • tensorRightBoundary S T p q (r • a p (q+1) ⟨by have := h.down; omega⟩) =
      r • (tensorLeftBoundary S T p q (a (p+1) q ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^p • tensorRightBoundary S T p q (a p (q+1) ⟨by have := h.down; omega⟩))
    rw [map_smul,map_smul,smul_add,smul_comm ((-1 : ℚ)^p) r]

def tensorLeftInsert (S T : SSet.{u}) (p q : ℕ) (y : T _⦋q⦌) : freeSimplicialChain S p →ₗ[ℚ] tensorPairChains S T p q :=
  Finsupp.lmapDomain ℚ ℚ (fun x => (x,y))

def tensorRightInsert (S T : SSet.{u}) (p q : ℕ) (x : S _⦋p⦌) : freeSimplicialChain T q →ₗ[ℚ] tensorPairChains S T p q :=
  Finsupp.lmapDomain ℚ ℚ (fun y => (x,y))

lemma tensorLeftBoundary_insert (S T : SSet.{u}) (p q : ℕ) (y : T _⦋q⦌) (a : freeSimplicialChain S (p+1)) :
    tensorLeftBoundary S T p q (tensorLeftInsert S T (p+1) q y a) = tensorLeftInsert S T p q y (freeSimplicialBoundary S p a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp [tensorLeftBoundary,tensorLeftFace,tensorLeftInsert,freeSimplicialBoundary_single,LinearMap.sum_apply]

lemma tensorRightBoundary_insert (S T : SSet.{u}) (p q : ℕ) (x : S _⦋p⦌) (a : freeSimplicialChain T (q+1)) :
    tensorRightBoundary S T p q (tensorRightInsert S T p (q+1) x a) = tensorRightInsert S T p q x (freeSimplicialBoundary T q a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp [tensorRightBoundary,tensorRightFace,tensorRightInsert,freeSimplicialBoundary_single,LinearMap.sum_apply]

lemma tensorLeftBoundary_sq_zero (S T : SSet.{u}) (p q : ℕ) (z : tensorPairChains S T (p+2) q) :
    tensorLeftBoundary S T p q (tensorLeftBoundary S T (p+1) q z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    have he : Finsupp.single z r = tensorLeftInsert S T (p+2) q z.2 (Finsupp.single z.1 r) := by simp [tensorLeftInsert]
    rw [he]
    rw [tensorLeftBoundary_insert,tensorLeftBoundary_insert,freeSimplicialBoundary_sq_zero,map_zero]

lemma tensorRightBoundary_sq_zero (S T : SSet.{u}) (p q : ℕ) (z : tensorPairChains S T p (q+2)) :
    tensorRightBoundary S T p q (tensorRightBoundary S T p (q+1) z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    have he : Finsupp.single z r = tensorRightInsert S T p (q+2) z.1 (Finsupp.single z.2 r) := by simp [tensorRightInsert]
    rw [he]
    rw [tensorRightBoundary_insert,tensorRightBoundary_insert,freeSimplicialBoundary_sq_zero,map_zero]

lemma tensorBoundary_comm (S T : SSet.{u}) (p q : ℕ) (z : tensorPairChains S T (p+1) (q+1)) :
    tensorLeftBoundary S T p q (tensorRightBoundary S T (p+1) q z) =
      tensorRightBoundary S T p q (tensorLeftBoundary S T p (q+1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    simp only [tensorLeftBoundary,tensorRightBoundary,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
      Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,tensorLeftFace,tensorRightFace]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm]

lemma tensorTotalBoundary_sq_zero (S T : SSet.{u}) (n : ℕ) (z : tensorTotal S T (n+2)) :
    tensorTotalBoundary S T n (tensorTotalBoundary S T (n+1) z) = 0 := by
  funext p q h
  change tensorLeftBoundary S T p q (tensorLeftBoundary S T (p+1) q (z (p+2) q ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^(p+1) • tensorRightBoundary S T (p+1) q (z (p+1) (q+1) ⟨by have := h.down; omega⟩)) +
    (-1 : ℚ)^p • tensorRightBoundary S T p q (tensorLeftBoundary S T p (q+1) (z (p+1) (q+1) ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^p • tensorRightBoundary S T p (q+1) (z p (q+2) ⟨by have := h.down; omega⟩)) = 0
  rw [map_add,map_add,map_smul,map_smul,tensorLeftBoundary_sq_zero,tensorRightBoundary_sq_zero,smul_zero,add_zero,zero_add,
    tensorBoundary_comm,pow_succ,mul_neg_one,neg_smul,neg_add_cancel]

def tensorPairMap {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (p q : ℕ) : tensorPairChains S T p q →ₗ[ℚ] tensorPairChains S' T' p q :=
  Finsupp.lmapDomain ℚ ℚ (Prod.map (f.app _) (g.app _))

lemma tensorPairMap_single {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (p q : ℕ)
    (x : S _⦋p⦌) (y : T _⦋q⦌) (r : ℚ) : tensorPairMap f g p q (Finsupp.single (x,y) r) = Finsupp.single (f.app _ x,g.app _ y) r := by
  simp [tensorPairMap]

def tensorTotalMap {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (n : ℕ) : tensorTotal S T n →ₗ[ℚ] tensorTotal S' T' n where
  toFun z p q h := tensorPairMap f g p q (z p q h)
  map_add' _ _ := by funext p q h; exact map_add _ _ _
  map_smul' r a := by funext p q h; exact map_smul (tensorPairMap f g p q) r (a p q h)

lemma tensorTotalMap_comp {S T S' T' S'' T'' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (f' : S' ⟶ S'') (g' : T' ⟶ T'') (n : ℕ) (z : tensorTotal S T n) :
    tensorTotalMap (f ≫ f') (g ≫ g') n z = tensorTotalMap f' g' n (tensorTotalMap f g n z) := by
  funext p q h
  change tensorPairMap (f ≫ f') (g ≫ g') p q (z p q h) = tensorPairMap f' g' p q (tensorPairMap f g p q (z p q h))
  induction z p q h using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp only [tensorPairMap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]; rfl

lemma tensorTotalMap_id (S T : SSet.{u}) (n : ℕ) (z : tensorTotal S T n) : tensorTotalMap (𝟙 S) (𝟙 T) n z = z := by
  funext p q h
  change tensorPairMap (𝟙 S) (𝟙 T) p q (z p q h) = _
  induction z p q h using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp only [tensorPairMap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]; rfl

lemma tensorPairMap_leftBoundary {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (p q : ℕ) (z : tensorPairChains S T (p+1) q) :
    tensorPairMap f g p q (tensorLeftBoundary S T p q z) = tensorLeftBoundary S' T' p q (tensorPairMap f g (p+1) q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    simp only [tensorLeftBoundary,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,tensorPairMap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) z.1
    · rfl

lemma tensorPairMap_rightBoundary {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (p q : ℕ) (z : tensorPairChains S T p (q+1)) :
    tensorPairMap f g p q (tensorRightBoundary S T p q z) = tensorRightBoundary S' T' p q (tensorPairMap f g p (q+1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    simp only [tensorRightBoundary,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,tensorPairMap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    apply Prod.ext
    · rfl
    · exact ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ i).op) z.2

lemma tensorTotalMap_boundary {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (n : ℕ) (z : tensorTotal S T (n+1)) :
    tensorTotalMap f g n (tensorTotalBoundary S T n z) = tensorTotalBoundary S' T' n (tensorTotalMap f g (n+1) z) := by
  funext p q h
  change tensorPairMap f g p q (tensorLeftBoundary S T p q (z (p+1) q ⟨by have := h.down; omega⟩) +
    (-1 : ℚ)^p • tensorRightBoundary S T p q (z p (q+1) ⟨by have := h.down; omega⟩)) = _
  rw [map_add,map_smul,tensorPairMap_leftBoundary,tensorPairMap_rightBoundary]
  rfl

end Novikov
