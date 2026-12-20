module

public import Novikov.SingularProductKunneth
public import Novikov.SymmetricSignature

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace Novikov

variable {G : Type} [Group G]

def productFirstAction {S : SSet.{0}} (A : SimplicialGroupAction G S) (T : SSet.{0}) :
    SimplicialGroupAction G (simplicialProduct S T) where
  action n :=
    let := A.action n
    { smul := fun g p => (g • p.1,p.2)
      one_smul := fun p => Prod.ext (one_smul G p.1) rfl
      mul_smul := fun g h p => Prod.ext (mul_smul g h p.1) rfl }
  faceEquivariant n g i p := Prod.ext (A.faceEquivariant n g i p.1) rfl

theorem freeSimplicialMap_iso_hom_inv {S T : SSet.{0}} (e : S ≅ T) (n : ℕ) (c : freeSimplicialChain S n) :
    freeSimplicialMap e.inv n (freeSimplicialMap e.hom n c) = c := by
  rw [←freeSimplicialMap_comp,e.hom_inv_id,freeSimplicialMap_eq_mapDomain]
  exact Finsupp.mapDomain_id

theorem simplicialIso_inv_equivariant {S T : SSet.{0}} (A : SimplicialGroupAction G S)
    (B : SimplicialGroupAction G T) (e : S ≅ T)
    (h : ∀ (n : ℕ) (g : G) (s : S _⦋n⦌), e.hom.app _ (@SMul.smul G _ (A.action n).toSMul g s) =
      @SMul.smul G _ (B.action n).toSMul g (e.hom.app _ s))
    (n : ℕ) (g : G) (t : T _⦋n⦌) :
    e.inv.app _ (@SMul.smul G _ (B.action n).toSMul g t) =
      @SMul.smul G _ (A.action n).toSMul g (e.inv.app _ t) := by
  have h₁ (b : T _⦋n⦌) : e.hom.app (op ⦋n⦌) (e.inv.app (op ⦋n⦌) b) = b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋n⦌)) b
  have h₂ (a : S _⦋n⦌) : e.inv.app (op ⦋n⦌) (e.hom.app (op ⦋n⦌) a) = a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋n⦌)) a
  have he := h n g (e.inv.app (op ⦋n⦌) t)
  rw [h₁] at he
  rw [←he]
  exact h₂ _

def equivariantSimplicialComplexIso {S T : SSet.{0}} (A : SimplicialGroupAction G S)
    (B : SimplicialGroupAction G T) (e : S ≅ T)
    (h : ∀ (n : ℕ) (g : G) (s : S _⦋n⦌), e.hom.app _ (@SMul.smul G _ (A.action n).toSMul g s) =
      @SMul.smul G _ (B.action n).toSMul g (e.hom.app _ s)) :
    equivariantSimplicialComplex A ≅ equivariantSimplicialComplex B where
  hom := equivariantSimplicialMap A B e.hom h
  inv := equivariantSimplicialMap B A e.inv (simplicialIso_inv_equivariant A B e h)
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    exact freeSimplicialMap_iso_hom_inv e n c
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    exact freeSimplicialMap_iso_hom_inv e.symm n c

variable {X Y : TopCat.{0}} (f : X ⟶ classifyingSpace G)

def productCoverTopIso : classifyingCoverTop (topologicalProductFst X Y ≫ f) ≅
    topologicalProduct (classifyingCoverTop f) Y where
  hom := TopCat.ofHom ⟨fun z => (⟨(z.val.1.1,z.val.2),z.property⟩,z.val.1.2),
    (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))⟩
  inv := TopCat.ofHom ⟨fun w => ⟨((w.1.val.1,w.2),w.1.val.2),w.1.property⟩,
    (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _⟩
  hom_inv_id := by
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  inv_hom_id := by
    apply ConcreteCategory.hom_ext
    intro w
    rfl

def productCoverSingularIso : classifyingCoverSingular (topologicalProductFst X Y ≫ f) ≅
    simplicialProduct (classifyingCoverSingular f) (TopCat.toSSet.obj Y) :=
  TopCat.toSSet.mapIso (productCoverTopIso f) ≪≫ singularProductIso (classifyingCoverTop f) Y

theorem productCoverSingularIso_hom_equivariant (n : ℕ) (g : G)
    (s : classifyingCoverSingular (topologicalProductFst X Y ≫ f) _⦋n⦌) :
    (productCoverSingularIso f).hom.app _
        (@SMul.smul G _ ((classifyingCoverSingularAction (topologicalProductFst X Y ≫ f)).action n).toSMul g s) =
      @SMul.smul G _ ((productFirstAction (classifyingCoverSingularAction f) (TopCat.toSSet.obj Y)).action n).toSMul g
        ((productCoverSingularIso f).hom.app _ s) :=
  rfl

end Novikov
