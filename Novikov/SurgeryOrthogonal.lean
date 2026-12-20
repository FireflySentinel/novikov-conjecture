module

public import Novikov.SurgeryQuotient
public import Novikov.SurgeryDualHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov

universe u v

section Binary

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

@[simp, reassoc]
theorem binaryChainInl_fst (X Y : ChainComplex V ℤ) : binaryChainInl X Y ≫ binaryChainFst X Y = 𝟙 X := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact biprod.inl_fst

@[simp, reassoc]
theorem binaryChainInr_snd (X Y : ChainComplex V ℤ) : binaryChainInr X Y ≫ binaryChainSnd X Y = 𝟙 Y := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact biprod.inr_snd

@[simp, reassoc]
theorem binaryChainInl_snd (X Y : ChainComplex V ℤ) : binaryChainInl X Y ≫ binaryChainSnd X Y = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact biprod.inl_snd

@[simp, reassoc]
theorem binaryChainInr_fst (X Y : ChainComplex V ℤ) : binaryChainInr X Y ≫ binaryChainFst X Y = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact biprod.inr_fst

theorem binaryChain_total (X Y : ChainComplex V ℤ) :
    binaryChainFst X Y ≫ binaryChainInl X Y + binaryChainSnd X Y ≫ binaryChainInr X Y = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  change (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : (X.X i ⊞ Y.X i) ⟶ _) = 𝟙 _
  rw [add_comm]
  exact (binarySecondSplitting X Y).split_identity i

def negChainHomotopyEquiv {X Y : ChainComplex V ℤ} (e : HomotopyEquiv X Y) : HomotopyEquiv X Y where
  hom := -e.hom
  inv := -e.inv
  homotopyHomInvId := by rw [CategoryTheory.Preadditive.neg_comp_neg]; exact e.homotopyHomInvId
  homotopyInvHomId := by rw [CategoryTheory.Preadditive.neg_comp_neg]; exact e.homotopyInvHomId

end Binary

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem binaryProjectiveChain_bounded {X Y : ProjectiveChain (C := C)} (hX : boundedProjectiveChain X)
    (hY : boundedProjectiveChain Y) : boundedProjectiveChain (binaryChain X Y) := by
  obtain ⟨a,b,hX⟩ := hX
  obtain ⟨c,e,hY⟩ := hY
  refine ⟨min a c,max b e,?_⟩
  intro i hi
  exact (biprod_isZero_iff _ _).mpr ⟨hX i (by omega),hY i (by omega)⟩

omit [HasFiniteBiproducts C] in
theorem projectiveDualChainMap_add (n : ℤ) {X Y : ProjectiveChain (C := C)} (f g : X ⟶ Y) :
    projectiveDualChainMap d n (f+g) = projectiveDualChainMap d n f + projectiveDualChainMap d n g := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact projectiveAdjoint_add d (f.f (n-i)) (g.f (n-i))

def zeroOrthogonalStructure {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X 0) (q : SymmetricStructure d Y 0) :
    SymmetricStructure d (binaryChain X Y) 0 :=
  addSymmetricStructures d (pushSymmetricStructure d (binaryChainInl X Y) p)
    (pushSymmetricStructure d (binaryChainInr X Y) q)

omit [HasFiniteBiproducts C] in
theorem symmetricStructure_eq_of_components {X : ProjectiveChain (C := C)} {n : ℤ}
    {p q : SymmetricStructure d X n} (hl : p.leading=q.leading) (hh : ∀ s, p.higher s=q.higher s) : p=q := by
  cases p
  cases q
  cases hl
  cases funext hh
  rfl

theorem zeroOrthogonalStructure_higher {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X 0) (q : SymmetricStructure d Y 0)
    (hp : ∀ s, p.higher s=0) (hq : ∀ s, q.higher s=0) (s : ℕ) :
    (zeroOrthogonalStructure d p q).higher s = 0 := by
  change pushPairing d (binaryChainInl X Y) _ (p.higher s) +
    pushPairing d (binaryChainInr X Y) _ (q.higher s) = 0
  rw [hp,hq,map_zero,map_zero,add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem zeroOrthogonalStructure_chainMap {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X 0) (q : SymmetricStructure d Y 0) :
    (zeroOrthogonalStructure d p q).chainMap d =
      (projectiveDualChainMap d 0 (binaryChainInl X Y) ≫ p.chainMap d ≫ binaryChainInl X Y) +
      (projectiveDualChainMap d 0 (binaryChainInr X Y) ≫ q.chainMap d ≫ binaryChainInr X Y) := by
  apply HomologicalComplex.Hom.ext
  funext i
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem zeroOrthogonalStructure_snd {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X 0) (q : SymmetricStructure d Y 0) :
    (zeroOrthogonalStructure d p q).chainMap d ≫ binaryChainSnd X Y =
      projectiveDualChainMap d 0 (binaryChainInr X Y) ≫ q.chainMap d := by
  rw [zeroOrthogonalStructure_chainMap,add_comp]
  simp only [Category.assoc,binaryChainInl_snd,binaryChainInr_snd,comp_zero,zero_add,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem zeroOrthogonalStructure_dual_snd {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X 0) (q : SymmetricStructure d Y 0) :
    projectiveDualChainMap d 0 (binaryChainSnd X Y) ≫ (zeroOrthogonalStructure d p q).chainMap d =
      q.chainMap d ≫ binaryChainInr X Y := by
  rw [zeroOrthogonalStructure_chainMap,comp_add]
  simp only [← Category.assoc,← projectiveDualChainMap_comp,binaryChainInl_snd,binaryChainInr_snd,
    projectiveDualChainMap_zero,projectiveDualChainMap_id,zero_comp,zero_add,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
def zeroOrthogonalStructure_rightEquiv {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X 0) (q : SymmetricStructure d Y 0)
    (e : HomotopyEquiv (projectiveDualChain d 0 (binaryChain X Y)) (binaryChain X Y))
    (he : e.hom = (zeroOrthogonalStructure d p q).chainMap d) :
    HomotopyEquiv (projectiveDualChain d 0 Y) Y where
  hom := q.chainMap d
  inv := binaryChainInr X Y ≫ e.inv ≫ projectiveDualChainMap d 0 (binaryChainInr X Y)
  homotopyHomInvId := by
    rw [← Category.assoc,← zeroOrthogonalStructure_dual_snd d p q,← he]
    let H := (e.homotopyHomInvId.compLeft (projectiveDualChainMap d 0 (binaryChainSnd X Y))).compRight
      (projectiveDualChainMap d 0 (binaryChainInr X Y))
    simpa only [Category.assoc,Category.comp_id,← projectiveDualChainMap_comp,binaryChainInr_snd,
      projectiveDualChainMap_id] using H
  homotopyInvHomId := by
    rw [Category.assoc,Category.assoc,← zeroOrthogonalStructure_snd d p q,← he]
    let H := (e.homotopyInvHomId.compLeft (binaryChainInr X Y)).compRight (binaryChainSnd X Y)
    simpa only [Category.assoc,Category.comp_id,binaryChainInr_snd] using H

set_option backward.isDefEq.respectTransparency false in
def zeroOrthogonalStructure_equiv {X Y : ProjectiveChain (C := C)}
    (p : SymmetricStructure d X 0) (q : SymmetricStructure d Y 0)
    (e : HomotopyEquiv (projectiveDualChain d 0 X) X)
    (f : HomotopyEquiv (projectiveDualChain d 0 Y) Y)
    (he : e.hom=p.chainMap d) (hf : f.hom=q.chainMap d) :
    HomotopyEquiv (projectiveDualChain d 0 (binaryChain X Y)) (binaryChain X Y) where
  hom := (zeroOrthogonalStructure d p q).chainMap d
  inv := binaryChainFst X Y ≫ e.inv ≫ projectiveDualChainMap d 0 (binaryChainFst X Y) +
    binaryChainSnd X Y ≫ f.inv ≫ projectiveDualChainMap d 0 (binaryChainSnd X Y)
  homotopyHomInvId := by
    let P := projectiveDualChainMap d 0 (binaryChainInl X Y)
    let Q := projectiveDualChainMap d 0 (binaryChainInr X Y)
    let I := projectiveDualChainMap d 0 (binaryChainFst X Y)
    let J := projectiveDualChainMap d 0 (binaryChainSnd X Y)
    have ht : P ≫ I + Q ≫ J = 𝟙 _ := by
      dsimp [P,Q,I,J]
      rw [← projectiveDualChainMap_comp,← projectiveDualChainMap_comp,← projectiveDualChainMap_add,
        binaryChain_total,projectiveDualChainMap_id]
    rw [zeroOrthogonalStructure_chainMap,← he,← hf,add_comp,comp_add,comp_add]
    simp only [Category.assoc,binaryChainInl_fst_assoc,binaryChainInr_snd_assoc,
      binaryChainInl_snd_assoc,binaryChainInr_fst_assoc,zero_comp,comp_zero,zero_add,add_zero]
    rw [← ht]
    simpa only [Category.assoc,Category.comp_id] using
      ((e.homotopyHomInvId.compLeft P).compRight I).add ((f.homotopyHomInvId.compLeft Q).compRight J)
  homotopyInvHomId := by
    let P := projectiveDualChainMap d 0 (binaryChainInl X Y)
    let Q := projectiveDualChainMap d 0 (binaryChainInr X Y)
    let I := projectiveDualChainMap d 0 (binaryChainFst X Y)
    let J := projectiveDualChainMap d 0 (binaryChainSnd X Y)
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
    rw [zeroOrthogonalStructure_chainMap,← he,← hf,add_comp,comp_add,comp_add]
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

theorem zeroOrthogonalStructure_orthogonalSum (p q r : SymmetricPoincareComplex d 0)
    (h : ∃ (e : r.chain = binaryChain p.chain q.chain),
      (e ▸ r.structureData) = zeroOrthogonalStructure d p.structureData q.structureData) :
    p.orthogonalSum d q r := by
  obtain ⟨hX,hs⟩ := h
  obtain ⟨X,hB,t,u,hu,ht⟩ := r
  change X=binaryChain p.chain q.chain at hX
  subst X
  change t=zeroOrthogonalStructure d p.structureData q.structureData at hs
  refine ⟨binaryChainInl _ _,binaryChainInr _ _,binaryChainFst _ _,binaryChainSnd _ _,
    binaryChainInl_fst _ _,binaryChainInr_snd _ _,binaryChainInl_snd _ _,binaryChainInr_fst _ _,
    binaryChain_total _ _,?_⟩
  change structureHomotopic d (zeroOrthogonalStructure d p.structureData q.structureData) t
  rw [hs]
  exact structureHomotopic_refl d _

theorem symmetricLClass_poincarePair_zero (p : SymmetricPoincarePair d 1) :
    symmetricLClass d (p.boundary d) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (.boundary (p.boundary d) ⟨p,rfl⟩))

end AdditiveAdjoint

end Novikov
