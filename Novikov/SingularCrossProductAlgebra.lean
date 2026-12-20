module

public import Novikov.SingularCohomologyKunneth

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct
open scoped Classical Simplicial TensorProduct

namespace Novikov

universe u

variable (X Y : TopCat.{u})

def rationalHomologyCrossProduct (p q : ℕ) (a : rationalHomology X p) (b : rationalHomology Y q) :
    rationalHomology (topologicalProduct X Y) (p+q) :=
  (singularKunnethEquiv X Y (p+q)).symm
    (gradedBidegreeInsert (fun i j => rationalHomology X i ⊗[ℚ] rationalHomology Y j) (p+q) p q rfl (a ⊗ₜ[ℚ] b))

lemma rationalHomologyCrossProduct_pure (p q : ℕ)
    (a : simplicialCycles (TopCat.toSSet.obj X) p) (b : simplicialCycles (TopCat.toSSet.obj Y) q) :
    rationalHomologyCrossProduct X Y p q ((freeSingularHomologyIso X p).hom (chainClass _ p a))
      ((freeSingularHomologyIso Y q).hom (chainClass _ q b)) =
      singularPureCrossClass X Y (p+q) p q rfl a b :=
  (singularKunnethEquiv X Y (p+q)).symm_apply_eq.mpr
    (singularKunnethEquiv_pure X Y (p+q) p q rfl a b).symm

theorem rationalCrossProduct_pairing (p q : ℕ)
    (α : rationalCohomology X p) (β : rationalCohomology Y q)
    (a : rationalHomology X p) (b : rationalHomology Y q) :
    rationalCrossProduct X Y p q α β (rationalHomologyCrossProduct X Y p q a b) = α a * β b := by
  obtain ⟨a,rfl⟩ := (freeSingularHomologyIso X p).toLinearEquiv.surjective a
  obtain ⟨b,rfl⟩ := (freeSingularHomologyIso Y q).toLinearEquiv.surjective b
  obtain ⟨a,rfl⟩ := chainClass_surjective (freeSimplicialComplex (TopCat.toSSet.obj X)) p a
  obtain ⟨b,rfl⟩ := chainClass_surjective (freeSimplicialComplex (TopCat.toSSet.obj Y)) q b
  exact (congrArg (rationalCrossProduct X Y p q α β) (rationalHomologyCrossProduct_pure X Y p q a b)).trans
    (rationalCrossProduct_eval_pure X Y p q α β a b)

def rationalCrossProductAt (p q n : ℕ) (h : p+q=n) (a : rationalCohomology X p) (b : rationalCohomology Y q) :
    rationalCohomology (topologicalProduct X Y) n :=
  rationalCupProduct (topologicalProduct X Y) p q n h
    (rationalCohomologyMap (topologicalProductFst X Y) p a)
    (rationalCohomologyMap (topologicalProductSnd X Y) q b)

def rationalHomologyCrossProductAt (p q n : ℕ) (h : p+q=n) (a : rationalHomology X p) (b : rationalHomology Y q) :
    rationalHomology (topologicalProduct X Y) n :=
  (singularKunnethEquiv X Y n).symm
    (gradedBidegreeInsert (fun i j => rationalHomology X i ⊗[ℚ] rationalHomology Y j) n p q h (a ⊗ₜ[ℚ] b))

theorem rationalCrossProduct_pairingAt (p q n : ℕ) (h : p+q=n)
    (α : rationalCohomology X p) (β : rationalCohomology Y q)
    (a : rationalHomology X p) (b : rationalHomology Y q) :
    rationalCrossProductAt X Y p q n h α β (rationalHomologyCrossProductAt X Y p q n h a b) = α a * β b := by
  subst n
  exact rationalCrossProduct_pairing X Y p q α β a b

theorem rationalCrossProduct_pairingAt_off (p q i j n : ℕ) (h : p+q=n) (h' : i+j=n) (hi : i≠p)
    (α : rationalCohomology X p) (β : rationalCohomology Y q)
    (a : rationalHomology X i) (b : rationalHomology Y j) :
    rationalCrossProductAt X Y p q n h α β (rationalHomologyCrossProductAt X Y i j n h' a b) = 0 := by
  subst n
  obtain ⟨a,rfl⟩ := (freeSingularHomologyIso X i).toLinearEquiv.surjective a
  obtain ⟨b,rfl⟩ := (freeSingularHomologyIso Y j).toLinearEquiv.surjective b
  obtain ⟨a,rfl⟩ := chainClass_surjective (freeSimplicialComplex (TopCat.toSSet.obj X)) i a
  obtain ⟨b,rfl⟩ := chainClass_surjective (freeSimplicialComplex (TopCat.toSSet.obj Y)) j b
  have he : rationalHomologyCrossProductAt X Y i j (p+q) h'
      ((freeSingularHomologyIso X i).hom (chainClass _ i a)) ((freeSingularHomologyIso Y j).hom (chainClass _ j b)) =
      singularPureCrossClass X Y (p+q) i j h' a b :=
    (singularKunnethEquiv X Y (p+q)).symm_apply_eq.mpr (singularKunnethEquiv_pure X Y (p+q) i j h' a b).symm
  change rationalCrossProduct X Y p q α β (rationalHomologyCrossProductAt _ _ _ _ _ _ _ _) = 0
  exact (congrArg (rationalCrossProduct X Y p q α β) he).trans
    (rationalCrossProduct_eval_pure_off X Y p q i j h' hi α β a b)

theorem rationalCupProduct_assocAt (Z : TopCat.{u}) (p q r s t n : ℕ) (hs : p+q=s) (ht : q+r=t)
    (hn : s+r=n) (hn' : p+t=n)
    (a : rationalCohomology Z p) (b : rationalCohomology Z q) (c : rationalCohomology Z r) :
    rationalCupProduct Z s r n hn (rationalCupProduct Z p q s hs a b) c =
      rationalCupProduct Z p t n hn' a (rationalCupProduct Z q r t ht b c) := by
  subst s t n
  exact rationalCupProduct_assoc Z p q r a b c

theorem rationalCrossProduct_cup (p q i j n : ℕ) (h : (p+q)+(i+j)=n)
    (a : rationalCohomology X p) (b : rationalCohomology Y q)
    (c : rationalCohomology X i) (d : rationalCohomology Y j) :
    rationalCupProduct (topologicalProduct X Y) (p+q) (i+j) n h
      (rationalCrossProduct X Y p q a b) (rationalCrossProduct X Y i j c d) =
      (-1 : ℚ)^(q*i) • rationalCrossProductAt X Y (p+i) (q+j) n (by omega)
        (rationalCupProduct X p i (p+i) rfl a c) (rationalCupProduct Y q j (q+j) rfl b d) := by
  let Z := topologicalProduct X Y
  let A := rationalCohomologyMap (topologicalProductFst X Y) p a
  let B := rationalCohomologyMap (topologicalProductSnd X Y) q b
  let C := rationalCohomologyMap (topologicalProductFst X Y) i c
  let D := rationalCohomologyMap (topologicalProductSnd X Y) j d
  unfold rationalCrossProduct rationalCrossProductAt
  rw [rationalCupProduct_pullback,rationalCupProduct_pullback]
  change rationalCupProduct Z (p+q) (i+j) n h
    (rationalCupProduct Z p q (p+q) rfl A B) (rationalCupProduct Z i j (i+j) rfl C D) =
      (-1 : ℚ)^(q*i) • rationalCupProduct Z (p+i) (q+j) n (by omega)
        (rationalCupProduct Z p i (p+i) rfl A C) (rationalCupProduct Z q j (q+j) rfl B D)
  rw [rationalCupProduct_assocAt Z p q (i+j) (p+q) (q+i+j) n rfl (by omega) h (by omega)]
  rw [←rationalCupProduct_assocAt Z q i j (q+i) (i+j) (q+i+j) rfl rfl rfl (by omega)]
  rw [rationalCupProduct_gradedComm Z q i (q+i) rfl B C,rationalCupProduct_smul_left,rationalCupProduct_smul_right]
  rw [rationalCupProduct_assocAt Z i q j (q+i) (q+j) (q+i+j) (by omega) rfl rfl (by omega)]
  rw [←rationalCupProduct_assocAt Z p i (q+j) (p+i) (q+i+j) n rfl (by omega) (by omega) (by omega)]

end Novikov
