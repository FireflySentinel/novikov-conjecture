module

public import Novikov.TensorPairTotal
public import Novikov.PairChainCone

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

abbrev simplicialProduct (S T : SSet.{u}) : SSet.{u} where
  obj n := S.obj n × T.obj n
  map f := TypeCat.ofHom fun p => (S.map f p.1,T.map f p.2)
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
    change (S.map (𝟙 n) p.1,T.map (𝟙 n) p.2) = p
    rw [S.map_id,T.map_id]
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
    exact Prod.ext (ConcreteCategory.congr_hom (S.map_comp f g) p.1) (ConcreteCategory.congr_hom (T.map_comp f g) p.2)

def simplicialProductMap {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') : simplicialProduct S T ⟶ simplicialProduct S' T' where
  app n := TypeCat.ofHom fun p => (f.app n p.1,g.app n p.2)
  naturality i j h := by
    refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
    apply Prod.ext
    · change f.app j (S.map h p.1) = S'.map h (f.app i p.1)
      exact ConcreteCategory.congr_hom (f.naturality h) p.1
    · change g.app j (T.map h p.2) = T'.map h (g.app i p.2)
      exact ConcreteCategory.congr_hom (g.naturality h) p.2

def simplicialProductFst (S T : SSet.{u}) : simplicialProduct S T ⟶ S where
  app _ := TypeCat.ofHom Prod.fst
  naturality _ _ _ := rfl

def simplicialProductSnd (S T : SSet.{u}) : simplicialProduct S T ⟶ T where
  app _ := TypeCat.ofHom Prod.snd
  naturality _ _ _ := rfl

@[simp] lemma simplicialProductMap_comp {S T S' T' S'' T'' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (f' : S' ⟶ S'') (g' : T' ⟶ T'') :
    simplicialProductMap (f ≫ f') (g ≫ g') = simplicialProductMap f g ≫ simplicialProductMap f' g' := rfl

@[simp] lemma simplicialProductMap_id (S T : SSet.{u}) : simplicialProductMap (𝟙 S) (𝟙 T) = 𝟙 (simplicialProduct S T) := rfl

lemma simplicialProductMap_fst {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') :
    simplicialProductMap f g ≫ simplicialProductFst S' T' = simplicialProductFst S T ≫ f := rfl

lemma simplicialProductMap_snd {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') :
    simplicialProductMap f g ≫ simplicialProductSnd S' T' = simplicialProductSnd S T ≫ g := rfl

@[simp] lemma tensorTotalBoundary_same (S : SSet.{u}) (n : ℕ) : tensorTotalBoundary S S n = pairTotalBoundary S n := rfl

theorem tensorTotalMap_same {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) : tensorTotalMap f f n = pairTotalMap f n := rfl

def tensorAlexanderWhitney (S T : SSet.{u}) (n : ℕ) : freeSimplicialChain (simplicialProduct S T) n →ₗ[ℚ] tensorTotal S T n :=
  (tensorTotalMap (simplicialProductFst S T) (simplicialProductSnd S T) n).comp (alexanderWhitneyTotal (simplicialProduct S T) n)

lemma tensorAlexanderWhitney_boundary (S T : SSet.{u}) (n : ℕ) (z : freeSimplicialChain (simplicialProduct S T) (n+1)) :
    tensorTotalBoundary S T n (tensorAlexanderWhitney S T (n+1) z) = tensorAlexanderWhitney S T n (freeSimplicialBoundary (simplicialProduct S T) n z) := by
  simp only [tensorAlexanderWhitney,LinearMap.comp_apply,←tensorTotalMap_boundary,tensorTotalBoundary_same,←alexanderWhitneyTotal_boundary]

lemma tensorAlexanderWhitney_natural {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') (n : ℕ) (z : freeSimplicialChain (simplicialProduct S T) n) :
    tensorTotalMap f g n (tensorAlexanderWhitney S T n z) = tensorAlexanderWhitney S' T' n (freeSimplicialMap (simplicialProductMap f g) n z) := by
  simp only [tensorAlexanderWhitney,LinearMap.comp_apply,←tensorTotalMap_comp,←alexanderWhitneyTotal_natural,←tensorTotalMap_same]
  rw [simplicialProductMap_fst,simplicialProductMap_snd]

lemma tensorAlexanderWhitney_single (S T : SSet.{u}) (p q n : ℕ) (h : p+q=n) (x : S _⦋n⦌) (y : T _⦋n⦌) (r : ℚ) :
    tensorAlexanderWhitney S T n (Finsupp.single ((x,y) : simplicialProduct S T _⦋n⦌) r) p q ⟨h⟩ =
      Finsupp.single (simplexRestriction S 0 p n (by omega) x, simplexRestriction T p q n h.le y) r := by
  change tensorPairMap (simplicialProductFst S T) (simplicialProductSnd S T) p q (alexanderWhitneyComponent (simplicialProduct S T) p q n h (Finsupp.single (x,y) r)) = _
  simp only [tensorPairMap,alexanderWhitneyComponent,Finsupp.lmapDomain_apply]
  rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single]
  rfl

def standardProductCone (m l p : ℕ) (x : simplicialProduct (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) _⦋p⦌) :
    simplicialProduct (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) _⦋p+1⦌ :=
  (standardSimplexCone m p x.1,standardSimplexCone l p x.2)

def standardProductVertex (m l : ℕ) : simplicialProduct (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) _⦋0⦌ :=
  (standardSimplexVertex m,standardSimplexVertex l)

lemma standardProductCone_face_zero (m l p : ℕ) (x : simplicialProduct (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) _⦋p⦌) :
    (simplicialProduct Δ[m] Δ[l]).δ 0 (standardProductCone m l p x) = x :=
  Prod.ext (standardSimplexCone_face_zero m p x.1) (standardSimplexCone_face_zero l p x.2)

lemma standardProductCone_face_succ (m l p : ℕ) (x : simplicialProduct (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) _⦋p+1⦌) (i : Fin (p+2)) :
    (simplicialProduct Δ[m] Δ[l]).δ i.succ (standardProductCone m l (p+1) x) = standardProductCone m l p ((simplicialProduct Δ[m] Δ[l]).δ i x) :=
  Prod.ext (standardSimplexCone_face_succ m p x.1 i) (standardSimplexCone_face_succ l p x.2 i)

lemma standardProductCone_face_one (m l : ℕ) (x : simplicialProduct (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) _⦋0⦌) :
    (simplicialProduct Δ[m] Δ[l]).δ (1 : Fin 2) (standardProductCone m l 0 x) = standardProductVertex m l :=
  Prod.ext (standardSimplexCone_face_one m x.1) (standardSimplexCone_face_one l x.2)

def standardProductConeMap (m l p : ℕ) : freeSimplicialChain (simplicialProduct (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u})) p →ₗ[ℚ]
    freeSimplicialChain (simplicialProduct (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u})) (p+1) := Finsupp.lmapDomain ℚ ℚ (standardProductCone m l p)

def standardProductVertexProject (m l : ℕ) : freeSimplicialChain (simplicialProduct (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u})) 0 →ₗ[ℚ]
    freeSimplicialChain (simplicialProduct (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u})) 0 := Finsupp.lmapDomain ℚ ℚ (fun _ => standardProductVertex m l)

lemma standardProductConeMap_single (m l p : ℕ) (x : simplicialProduct (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) _⦋p⦌) (r : ℚ) :
    standardProductConeMap m l p (Finsupp.single x r) = Finsupp.single (standardProductCone m l p x) r := Finsupp.mapDomain_single

lemma standardProductConeMap_homotopy_succ (m l p : ℕ) (z : freeSimplicialChain (simplicialProduct (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u})) (p+1)) :
    freeSimplicialBoundary (simplicialProduct Δ[m] Δ[l]) (p+1) (standardProductConeMap m l (p+1) z) +
      standardProductConeMap m l p (freeSimplicialBoundary (simplicialProduct Δ[m] Δ[l]) p z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]
  | single a r =>
    rw [standardProductConeMap_single,freeSimplicialBoundary_single (simplicialProduct Δ[m] Δ[l]) (p+1),freeSimplicialBoundary_single (simplicialProduct Δ[m] Δ[l]) p,map_sum]
    simp only [map_smul]
    rw [Fin.sum_univ_succ,standardProductCone_face_zero]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
    have he : (∑ i : Fin (p+2), (-1 : ℚ)^i.val • Finsupp.single ((simplicialProduct (Δ[m] : SSet.{u}) Δ[l]).δ i.succ (standardProductCone m l (p+1) a)) r) =
        ∑ i : Fin (p+2), (-1 : ℚ)^i.val • standardProductConeMap m l p (Finsupp.single ((simplicialProduct Δ[m] Δ[l]).δ i a) r) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [standardProductCone_face_succ m l p a i,standardProductConeMap_single m l p ((simplicialProduct Δ[m] Δ[l]).δ i a) r]
    rw [Finset.sum_neg_distrib,he]
    abel

lemma standardProductConeMap_homotopy_zero (m l : ℕ) (z : freeSimplicialChain (simplicialProduct (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u})) 0) :
    freeSimplicialBoundary (simplicialProduct Δ[m] Δ[l]) 0 (standardProductConeMap m l 0 z) + standardProductVertexProject m l z = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]
  | single a r =>
    rw [standardProductConeMap_single,freeSimplicialBoundary_single (simplicialProduct Δ[m] Δ[l]) 0]
    simp only [standardProductVertexProject,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    rw [Fin.sum_univ_two,standardProductCone_face_zero,standardProductCone_face_one]
    norm_num

end Novikov
