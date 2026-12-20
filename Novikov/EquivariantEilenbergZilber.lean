module

public import Novikov.ProductCoverChains
public import Novikov.EilenbergZilber

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex Opposite
open scoped Simplicial Classical

namespace Novikov

section Successors

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] {C D : ChainComplex V ℕ}

def homotopyOfSuccessors (f g : C ⟶ D) (h : ∀ n, C.X n ⟶ D.X (n+1))
    (h0 : h 0 ≫ D.d 1 0 = f.f 0 - g.f 0)
    (hs : ∀ n, h (n+1) ≫ D.d (n+2) (n+1) + C.d (n+1) n ≫ h n = f.f (n+1) - g.f (n+1)) : Homotopy f g where
  hom i j := if e : i+1=j then h i ≫ eqToHom (by rw [e]) else 0
  zero i j hij := dite_eq_right (fun e => hij e)
  comm i := by
    have hh (k : ℕ) : (if e : k+1=k+1 then h k ≫ eqToHom (by rw [e]) else 0) = h k := by
      rw [dite_eq_left rfl,eqToHom_refl,Category.comp_id]
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,zero_add,hh,h0,sub_add_cancel]
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,hh,hh,add_comm (C.d (n+1) n ≫ h n),
        hs,sub_add_cancel]

end Successors

variable {G : Type} [Group G] {S : SSet.{0}} (A : SimplicialGroupAction G S) (ρ : G → (S ⟶ S))
  (hρ : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌), (ρ g).app _ x = @SMul.smul G _ (A.action n).toSMul g x) (T : SSet.{0})

include hρ in
theorem simplicialAction_one : ρ 1 = 𝟙 S := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  exact (hρ n.unop.len 1 x).trans ((A.action n.unop.len).one_smul x)

include hρ in
theorem simplicialAction_mul (g h : G) : ρ (g*h) = ρ h ≫ ρ g := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  change (ρ (g*h)).app (op ⦋n.unop.len⦌) x = (ρ g).app (op ⦋n.unop.len⦌) ((ρ h).app (op ⦋n.unop.len⦌) x)
  rw [hρ,hρ,hρ]
  exact (A.action n.unop.len).mul_smul g h x

def equivariantTensorRep (n : ℕ) : Representation ℚ G (tensorTotal S T n) where
  toFun g := tensorTotalMap (ρ g) (𝟙 T) n
  map_one' := by
    rw [simplicialAction_one A ρ hρ]
    exact LinearMap.ext (tensorTotalMap_id S T n)
  map_mul' g h := by
    rw [simplicialAction_mul A ρ hρ]
    apply LinearMap.ext
    intro z
    change tensorTotalMap (ρ h ≫ ρ g) (𝟙 T) n z = tensorTotalMap (ρ g) (𝟙 T) n (tensorTotalMap (ρ h) (𝟙 T) n z)
    rw [←tensorTotalMap_comp,Category.comp_id]

def equivariantTensorBoundary (n : ℕ) :
    Rep.of (equivariantTensorRep A ρ hρ T (n+1)) ⟶ Rep.of (equivariantTensorRep A ρ hρ T n) :=
  Rep.ofHom ⟨tensorTotalBoundary S T n, fun g => by
    apply LinearMap.ext
    intro z
    exact (tensorTotalMap_boundary (ρ g) (𝟙 T) n z).symm⟩

def equivariantTensorComplex : ChainComplex (Rep.{0} ℚ G) ℕ :=
  ChainComplex.of (fun n => Rep.of (equivariantTensorRep A ρ hρ T n)) (equivariantTensorBoundary A ρ hρ T) (by
    intro n
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    exact tensorTotalBoundary_sq_zero S T n z)

theorem equivariantTensorComplex_d (n : ℕ) :
    (equivariantTensorComplex A ρ hρ T).d (n+1) n = equivariantTensorBoundary A ρ hρ T n := by
  simp [equivariantTensorComplex]

include hρ in
theorem productFirstAction_rep (n : ℕ) (g : G) (c : freeSimplicialChain (simplicialProduct S T) n) :
    equivariantChainRep (productFirstAction A T) n g c =
      freeSimplicialMap (simplicialProductMap (ρ g) (𝟙 T)) n c := by
  rw [freeSimplicialMap_eq_mapDomain]
  change Finsupp.mapDomain _ c = Finsupp.mapDomain _ c
  congr 1
  funext p
  exact Prod.ext (hρ n g p.1).symm rfl

def equivariantAlexanderWhitney :
    equivariantSimplicialComplex (productFirstAction A T) ⟶ equivariantTensorComplex A ρ hρ T :=
  ChainComplex.ofHom (fun n => Rep.ofHom ⟨tensorAlexanderWhitney S T n, fun g => by
    apply LinearMap.ext
    intro c
    change tensorAlexanderWhitney S T n (equivariantChainRep (productFirstAction A T) n g c) =
      tensorTotalMap (ρ g) (𝟙 T) n (tensorAlexanderWhitney S T n c)
    rw [productFirstAction_rep A ρ hρ T]
    exact (tensorAlexanderWhitney_natural (ρ g) (𝟙 T) n c).symm⟩) (by
    intro n
    simp only [equivariantSimplicialComplex,equivariantTensorComplex,ChainComplex.of_d]
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    exact tensorAlexanderWhitney_boundary S T n c)

def equivariantCrossProduct :
    equivariantTensorComplex A ρ hρ T ⟶ equivariantSimplicialComplex (productFirstAction A T) :=
  ChainComplex.ofHom (fun n => Rep.ofHom ⟨simplicialCrossProduct S T n, fun g => by
    apply LinearMap.ext
    intro z
    change simplicialCrossProduct S T n (tensorTotalMap (ρ g) (𝟙 T) n z) =
      equivariantChainRep (productFirstAction A T) n g (simplicialCrossProduct S T n z)
    rw [productFirstAction_rep A ρ hρ T]
    exact (simplicialCrossProduct_natural (ρ g) (𝟙 T) n z).symm⟩) (by
    intro n
    simp only [equivariantSimplicialComplex,equivariantTensorComplex,ChainComplex.of_d]
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    exact simplicialCrossProduct_boundary n S T z)

def equivariantCrossAWHomotopyComponent (n : ℕ) :
    (equivariantSimplicialComplex (productFirstAction A T)).X n ⟶
      (equivariantSimplicialComplex (productFirstAction A T)).X (n+1) :=
  Rep.ofHom ⟨crossAWHomotopy S T n, fun g => by
    apply LinearMap.ext
    intro c
    change crossAWHomotopy S T n (equivariantChainRep (productFirstAction A T) n g c) =
      equivariantChainRep (productFirstAction A T) (n+1) g (crossAWHomotopy S T n c)
    rw [productFirstAction_rep A ρ hρ T,productFirstAction_rep A ρ hρ T]
    exact (crossAWHomotopy_natural (ρ g) (𝟙 T) n c).symm⟩

def equivariantAWCrossHomotopyComponent (n : ℕ) :
    (equivariantTensorComplex A ρ hρ T).X n ⟶ (equivariantTensorComplex A ρ hρ T).X (n+1) :=
  Rep.ofHom ⟨awCrossHomotopy S T n, fun g => by
    apply LinearMap.ext
    intro z
    change awCrossHomotopy S T n (tensorTotalMap (ρ g) (𝟙 T) n z) =
      tensorTotalMap (ρ g) (𝟙 T) (n+1) (awCrossHomotopy S T n z)
    exact (awCrossHomotopy_natural (ρ g) (𝟙 T) n z).symm⟩

def equivariantEilenbergZilber :
    HomotopyEquiv (equivariantSimplicialComplex (productFirstAction A T)) (equivariantTensorComplex A ρ hρ T) where
  hom := equivariantAlexanderWhitney A ρ hρ T
  inv := equivariantCrossProduct A ρ hρ T
  homotopyHomInvId := homotopyOfSuccessors _ _ (equivariantCrossAWHomotopyComponent A ρ hρ T) (by
    rw [equivariantSimplicialComplex_d]
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    have h (c : freeSimplicialChain (simplicialProduct S T) 0) :
        freeSimplicialBoundary (simplicialProduct S T) 0 (crossAWHomotopy S T 0 c) =
          crossAWDifference S T 0 c := by
      rw [crossAWHomotopy_zero,map_zero,crossAWDifference_zero]
    exact h c) (by
    intro n
    rw [equivariantSimplicialComplex_d,equivariantSimplicialComplex_d]
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    change freeSimplicialBoundary (simplicialProduct S T) (n+1) (crossAWHomotopy S T (n+1) c) +
      crossAWHomotopy S T n (freeSimplicialBoundary (simplicialProduct S T) n c) = crossAWDifference S T (n+1) c
    exact crossAWHomotopy_boundary n S T c)
  homotopyInvHomId := homotopyOfSuccessors _ _ (equivariantAWCrossHomotopyComponent A ρ hρ T) (by
    rw [equivariantTensorComplex_d]
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    have h (z : tensorTotal S T 0) :
        tensorTotalBoundary S T 0 (awCrossHomotopy S T 0 z) = awCrossDifference S T 0 z := by
      rw [awCrossHomotopy_zero,map_zero,awCrossDifference_zero]
    exact h z) (by
    intro n
    rw [equivariantTensorComplex_d,equivariantTensorComplex_d]
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    change tensorTotalBoundary S T (n+1) (awCrossHomotopy S T (n+1) z) +
      awCrossHomotopy S T n (tensorTotalBoundary S T n z) = awCrossDifference S T (n+1) z
    exact awCrossHomotopy_boundary n S T z)

end Novikov
