module

public import Novikov.SurgeryOrthogonal

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) {n : ℤ}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def orthogonalSymmetricStructure {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X n) (q : SymmetricStructure d Y n) :
    SymmetricStructure d (binaryChain X Y) n :=
  addSymmetricStructures d (pushSymmetricStructure d (binaryChainInl X Y) p)
    (pushSymmetricStructure d (binaryChainInr X Y) q)

theorem orthogonalSymmetricStructure_higher {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X n) (q : SymmetricStructure d Y n)
    (hp : ∀ s, p.higher s=0) (hq : ∀ s, q.higher s=0) (s : ℕ) :
    (orthogonalSymmetricStructure d p q).higher s = 0 := by
  change pushPairing d (binaryChainInl X Y) _ (p.higher s) +
    pushPairing d (binaryChainInr X Y) _ (q.higher s) = 0
  rw [hp,hq,map_zero,map_zero,add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem orthogonalSymmetricStructure_chainMap {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X n) (q : SymmetricStructure d Y n) :
    (orthogonalSymmetricStructure d p q).chainMap d =
      (projectiveDualChainMap d n (binaryChainInl X Y) ≫ p.chainMap d ≫ binaryChainInl X Y) +
      (projectiveDualChainMap d n (binaryChainInr X Y) ≫ q.chainMap d ≫ binaryChainInr X Y) := by
  apply HomologicalComplex.Hom.ext
  funext i
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem orthogonalSymmetricStructure_snd {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X n) (q : SymmetricStructure d Y n) :
    (orthogonalSymmetricStructure d p q).chainMap d ≫ binaryChainSnd X Y =
      projectiveDualChainMap d n (binaryChainInr X Y) ≫ q.chainMap d := by
  rw [orthogonalSymmetricStructure_chainMap,add_comp]
  simp only [Category.assoc,binaryChainInl_snd,binaryChainInr_snd,comp_zero,zero_add,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem orthogonalSymmetricStructure_dual_snd {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X n) (q : SymmetricStructure d Y n) :
    projectiveDualChainMap d n (binaryChainSnd X Y) ≫ (orthogonalSymmetricStructure d p q).chainMap d =
      q.chainMap d ≫ binaryChainInr X Y := by
  rw [orthogonalSymmetricStructure_chainMap,comp_add]
  simp only [← Category.assoc,← projectiveDualChainMap_comp,binaryChainInl_snd,binaryChainInr_snd,
    projectiveDualChainMap_zero,projectiveDualChainMap_id,zero_comp,zero_add,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
def orthogonalSymmetricStructure_rightEquiv {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X n) (q : SymmetricStructure d Y n)
    (e : HomotopyEquiv (projectiveDualChain d n (binaryChain X Y)) (binaryChain X Y))
    (he : e.hom = (orthogonalSymmetricStructure d p q).chainMap d) :
    HomotopyEquiv (projectiveDualChain d n Y) Y where
  hom := q.chainMap d
  inv := binaryChainInr X Y ≫ e.inv ≫ projectiveDualChainMap d n (binaryChainInr X Y)
  homotopyHomInvId := by
    rw [← Category.assoc,← orthogonalSymmetricStructure_dual_snd d p q,← he]
    let H := (e.homotopyHomInvId.compLeft (projectiveDualChainMap d n (binaryChainSnd X Y))).compRight
      (projectiveDualChainMap d n (binaryChainInr X Y))
    simpa only [Category.assoc,Category.comp_id,← projectiveDualChainMap_comp,binaryChainInr_snd,
      projectiveDualChainMap_id] using H
  homotopyInvHomId := by
    rw [Category.assoc,Category.assoc,← orthogonalSymmetricStructure_snd d p q,← he]
    let H := (e.homotopyInvHomId.compLeft (binaryChainInr X Y)).compRight (binaryChainSnd X Y)
    simpa only [Category.assoc,Category.comp_id,binaryChainInr_snd] using H

set_option backward.isDefEq.respectTransparency false in
def orthogonalSymmetricStructure_equiv {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X n) (q : SymmetricStructure d Y n)
    (e : HomotopyEquiv (projectiveDualChain d n X) X)
    (f : HomotopyEquiv (projectiveDualChain d n Y) Y)
    (he : e.hom=p.chainMap d) (hf : f.hom=q.chainMap d) :
    HomotopyEquiv (projectiveDualChain d n (binaryChain X Y)) (binaryChain X Y) where
  hom := (orthogonalSymmetricStructure d p q).chainMap d
  inv := binaryChainFst X Y ≫ e.inv ≫ projectiveDualChainMap d n (binaryChainFst X Y) +
    binaryChainSnd X Y ≫ f.inv ≫ projectiveDualChainMap d n (binaryChainSnd X Y)
  homotopyHomInvId := by
    let P := projectiveDualChainMap d n (binaryChainInl X Y)
    let Q := projectiveDualChainMap d n (binaryChainInr X Y)
    let I := projectiveDualChainMap d n (binaryChainFst X Y)
    let J := projectiveDualChainMap d n (binaryChainSnd X Y)
    have ht : P ≫ I + Q ≫ J = 𝟙 _ := by
      dsimp [P,Q,I,J]
      rw [← projectiveDualChainMap_comp,← projectiveDualChainMap_comp,← projectiveDualChainMap_add,
        binaryChain_total,projectiveDualChainMap_id]
    rw [orthogonalSymmetricStructure_chainMap,← he,← hf,add_comp,comp_add,comp_add]
    simp only [Category.assoc,binaryChainInl_fst_assoc,binaryChainInr_snd_assoc,
      binaryChainInl_snd_assoc,binaryChainInr_fst_assoc,zero_comp,comp_zero,zero_add,add_zero]
    rw [← ht]
    simpa only [Category.assoc,Category.comp_id] using
      ((e.homotopyHomInvId.compLeft P).compRight I).add ((f.homotopyHomInvId.compLeft Q).compRight J)
  homotopyInvHomId := by
    let P := projectiveDualChainMap d n (binaryChainInl X Y)
    let Q := projectiveDualChainMap d n (binaryChainInr X Y)
    let I := projectiveDualChainMap d n (binaryChainFst X Y)
    let J := projectiveDualChainMap d n (binaryChainSnd X Y)
    have hPI : I ≫ P = 𝟙 _ := by
      dsimp [I,P]
      rw [← projectiveDualChainMap_comp,binaryChainInl_fst,projectiveDualChainMap_id]
    have hQJ : J ≫ Q = 𝟙 _ := by
      dsimp [J,Q]
      rw [← projectiveDualChainMap_comp,binaryChainInr_snd,projectiveDualChainMap_id]
    have hQI : I ≫ Q = 0 := by
      dsimp [I,Q]
      rw [← projectiveDualChainMap_comp,binaryChainInr_fst,projectiveDualChainMap_zero]
    have hPJ : J ≫ P = 0 := by
      dsimp [J,P]
      rw [← projectiveDualChainMap_comp,binaryChainInl_snd,projectiveDualChainMap_zero]
    rw [orthogonalSymmetricStructure_chainMap,← he,← hf,add_comp,comp_add,comp_add]
    simp only [Category.assoc]
    change Homotopy
      ((binaryChainFst X Y ≫ e.inv ≫ I ≫ P ≫ e.hom ≫ binaryChainInl X Y) +
       (binaryChainFst X Y ≫ e.inv ≫ I ≫ Q ≫ f.hom ≫ binaryChainInr X Y) +
       ((binaryChainSnd X Y ≫ f.inv ≫ J ≫ P ≫ e.hom ≫ binaryChainInl X Y) +
        (binaryChainSnd X Y ≫ f.inv ≫ J ≫ Q ≫ f.hom ≫ binaryChainInr X Y))) _
    rw [← Category.assoc I P,← Category.assoc I Q,← Category.assoc J P,← Category.assoc J Q,
      hPI,hQI,hPJ,hQJ]
    simp only [Category.id_comp,zero_comp,comp_zero,add_zero,zero_add]
    rw [← binaryChain_total X Y]
    simpa only [Category.assoc,Category.comp_id] using
      ((e.homotopyInvHomId.compLeft (binaryChainFst X Y)).compRight (binaryChainInl X Y)).add
        ((f.homotopyInvHomId.compLeft (binaryChainSnd X Y)).compRight (binaryChainInr X Y))

theorem orthogonalSymmetricStructure_orthogonalSum (p q r : SymmetricPoincareComplex d n)
    (h : ∃ (e : r.chain = binaryChain p.chain q.chain),
      (e ▸ r.structureData) = orthogonalSymmetricStructure d p.structureData q.structureData) :
    p.orthogonalSum d q r := by
  obtain ⟨hX,hs⟩ := h
  obtain ⟨X,hB,t,u,hu,ht⟩ := r
  change X=binaryChain p.chain q.chain at hX
  subst X
  change t=orthogonalSymmetricStructure d p.structureData q.structureData at hs
  refine ⟨binaryChainInl _ _,binaryChainInr _ _,binaryChainFst _ _,binaryChainSnd _ _,
    binaryChainInl_fst _ _,binaryChainInr_snd _ _,binaryChainInl_snd _ _,binaryChainInr_fst _ _,
    binaryChain_total _ _,?_⟩
  change structureHomotopic d (orthogonalSymmetricStructure d p.structureData q.structureData) t
  rw [hs]
  exact structureHomotopic_refl d _

theorem symmetricLClass_oddPoincarePair_zero (p : SymmetricPoincarePair d 2) :
    symmetricLClass d (p.boundary d) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (.boundary (p.boundary d) ⟨p,rfl⟩))

end Novikov.AdditiveAdjoint
