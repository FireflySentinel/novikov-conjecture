module

public import Novikov.ProjectiveLComplexShift

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

variable {C : Type*} [Category C] [Preadditive C] (d : AdditiveAdjoint C) (J : ProjectiveImaginary d)

abbrev oddShiftPoincare {n : ℤ} (p : SymmetricPoincareComplex d n) (k : ℤ) (hk : Odd k) :
    SymmetricPoincareComplex d (n+2*k) := oddShiftPoincareTo d J p k hk rfl

theorem oddShiftStructure_push {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) {n : ℤ}
    (p : SymmetricStructure d X n) (k : ℤ) (hk : Odd k) :
    oddShiftStructure d J (pushSymmetricStructure d f p) k hk =
      pushSymmetricStructure d (evenShiftMap f k) (oddShiftStructure d J p k hk) := by
  apply symmetricStructure_ext'
  · exact oddShiftPairingTo_push d J f n _ k rfl p.leading
  · funext s
    exact oddShiftPairingTo_push d J f _ _ k (by omega) (p.higher s)

theorem oddShiftStructure_add {X : ProjectiveChain (C := C)} {n : ℤ}
    (p q : SymmetricStructure d X n) (k : ℤ) (hk : Odd k) :
    oddShiftStructure d J (addSymmetricStructures d p q) k hk =
      addSymmetricStructures d (oddShiftStructure d J p k hk) (oddShiftStructure d J q k hk) := by
  apply symmetricStructure_ext'
  · exact map_add (oddShiftPairingTo d J X n _ k rfl) p.leading q.leading
  · funext s
    exact map_add (oddShiftPairingTo d J X _ _ k (by omega)) (p.higher s) (q.higher s)

theorem oddShiftStructure_homotopic {X : ProjectiveChain (C := C)} {n : ℤ}
    {p q : SymmetricStructure d X n} (h : structureHomotopic d p q) (k : ℤ) (hk : Odd k) :
    structureHomotopic d (oddShiftStructure d J p k hk) (oddShiftStructure d J q k hk) := by
  obtain ⟨η,ξ,h₀,h₁,hs⟩ := h
  refine ⟨oddShiftPairingTo d J X (n+1) (n+2*k+1) k (by omega) η,
    fun s => oddShiftPairingTo d J X (n+(s+2:ℕ)) (n+2*k+(s+2:ℕ)) k (by omega) (ξ s),?_,?_,?_⟩
  · intro t
    let a : GradingIndex n := ⟨(t.val.1-k,t.val.2-k),by have h:=t.property; dsimp at h ⊢; omega⟩
    have hb := oddShiftPairingTo_boundary d J X (n+1) (n+2*k+1) k (by omega) hk η
      ⟨t.val,by have h:=t.property; omega⟩
    refine hb.trans ?_
    change orientationSign (t.val.2-k) • J.mulI _ _ (pairingBoundary d X (n+1) η
        ⟨a.val,by have h:=a.property; omega⟩) =
      orientationSign (t.val.2-k) • J.mulI _ _ (q.leading a) -
        orientationSign (t.val.2-k) • J.mulI _ _ (p.leading a)
    rw [h₀ a,map_sub,smul_sub]
  · intro t
    let a : GradingIndex (n+1) := ⟨(t.val.1-k,t.val.2-k),by have h:=t.property; dsimp at h ⊢; omega⟩
    have hb := oddShiftPairingTo_boundary d J X (n+2) (n+2*k+2) k (by omega) hk (ξ 0)
      ⟨t.val,by have h:=t.property; omega⟩
    rw [oddShiftPairingTo_transpose d J X _ _ _ _ hk]
    refine hb.trans ?_
    change orientationSign (t.val.2-k) • J.mulI _ _ (pairingBoundary d X (n+2) (ξ 0)
        ⟨a.val,by have h:=a.property; omega⟩) =
      orientationSign (t.val.2-k) • J.mulI _ _ (q.higher 0 a) -
        orientationSign (t.val.2-k) • J.mulI _ _ (p.higher 0 a) -
        (orientationSign (t.val.2-k) • J.mulI _ _ (η a) -
          orientationSign (t.val.2-k) • J.mulI _ _ (gradedTranspose d X (n+1) η a))
    rw [h₁ a,map_sub,map_sub,map_sub,smul_sub,smul_sub,smul_sub]
  · intro s t
    let a : GradingIndex (n+(s+2:ℕ)) := ⟨(t.val.1-k,t.val.2-k),by have h:=t.property; dsimp at h ⊢; omega⟩
    have hb := oddShiftPairingTo_boundary d J X (n+(s+3:ℕ)) (n+2*k+(s+3:ℕ)) k (by omega) hk (ξ (s+1))
      ⟨t.val,by have h:=t.property; omega⟩
    rw [oddShiftPairingTo_transpose d J X _ _ _ _ hk]
    refine hb.trans ?_
    change orientationSign (t.val.2-k) • J.mulI _ _ (pairingBoundary d X (n+(s+3:ℕ)) (ξ (s+1))
        ⟨a.val,by have h:=a.property; omega⟩) =
      orientationSign (t.val.2-k) • J.mulI _ _ (q.higher (s+1) a) -
        orientationSign (t.val.2-k) • J.mulI _ _ (p.higher (s+1) a) -
        (orientationSign (t.val.2-k) • J.mulI _ _ (ξ s a) +
          orientationSign ((s+2:ℕ):ℤ) • (orientationSign (t.val.2-k) •
            J.mulI _ _ (gradedTranspose d X _ (ξ s) a)))
    rw [hs s a,map_sub,map_sub,map_add,map_zsmul,smul_sub,smul_sub,smul_add,
      smul_comm (orientationSign (t.val.2-k))]

theorem oddShiftPoincare_equivalent {n : ℤ} {p q : SymmetricPoincareComplex d n}
    (h : p.equivalent d q) (k : ℤ) (hk : Odd k) :
    (oddShiftPoincare d J p k hk).equivalent d (oddShiftPoincare d J q k hk) := by
  obtain ⟨e,he⟩ := h
  refine ⟨evenShiftHomotopyEquiv e k,?_⟩
  exact (oddShiftStructure_push d J e.hom p.structureData k hk) ▸ oddShiftStructure_homotopic d J he k hk

set_option backward.isDefEq.respectTransparency false in
theorem oddShiftPoincare_sum {n : ℤ} {p q r : SymmetricPoincareComplex d n}
    (h : p.orthogonalSum d q r) (k : ℤ) (hk : Odd k) :
    (oddShiftPoincare d J p k hk).orthogonalSum d (oddShiftPoincare d J q k hk) (oddShiftPoincare d J r k hk) := by
  obtain ⟨i,j,π,ρ,hi,hj,hij,hji,hs,he⟩ := h
  refine ⟨evenShiftMap i k,evenShiftMap j k,evenShiftMap π k,evenShiftMap ρ k,?_,?_,?_,?_,?_,?_⟩
  · rw [← evenShiftMap_comp,hi,evenShiftMap_id]
    rfl
  · rw [← evenShiftMap_comp,hj,evenShiftMap_id]
    rfl
  · rw [← evenShiftMap_comp,hij,evenShiftMap_zero]
  · rw [← evenShiftMap_comp,hji,evenShiftMap_zero]
  · rw [← evenShiftMap_comp,← evenShiftMap_comp,← evenShiftMap_add,hs,evenShiftMap_id]
    rfl
  · have hh := oddShiftStructure_homotopic d J he k hk
    rw [oddShiftStructure_add,oddShiftStructure_push,oddShiftStructure_push] at hh
    exact hh

theorem cast_oddShiftPoincareTo {n m m' : ℤ} (p : SymmetricPoincareComplex d n)
    (k : ℤ) (hk : Odd k) (hm : m=n+2*k) (h : m=m') :
    cast (congrArg (SymmetricPoincareComplex d) h) (oddShiftPoincareTo d J p k hk hm) =
      oddShiftPoincareTo d J p k hk (h.symm.trans hm) := by
  subst m'
  rfl

theorem oddShiftPoincareTo_cast {n n' m : ℤ} (p : SymmetricPoincareComplex d n)
    (k : ℤ) (hk : Odd k) (hm : m=n+2*k) (h : n=n') :
    oddShiftPoincareTo d J (cast (congrArg (SymmetricPoincareComplex d) h) p) k hk
      (hm.trans (congrArg (fun n=>n+2*k) h)) = oddShiftPoincareTo d J p k hk hm := by
  subst n'
  rfl

theorem oddShiftPoincare_nullCobordant [HasFiniteBiproducts C] {n : ℤ}
    (p : SymmetricPoincareComplex d n) (k : ℤ) (hk : Odd k)
    (h : nullCobordant d (cast (congrArg (SymmetricPoincareComplex d) (by omega : n=n+1-1)) p)) :
    nullCobordant d (cast (congrArg (SymmetricPoincareComplex d)
      (by omega : n+2*k=n+2*k+1-1)) (oddShiftPoincare d J p k hk)) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨cast (congrArg (SymmetricPoincarePair d) (by omega : n+1+2*k=n+2*k+1))
    (oddShiftPair d J q k hk),?_⟩
  rw [cast_symmetricPair_boundary,oddShiftPair_boundary,hq]
  rw [oddShiftPoincareTo_cast,cast_oddShiftPoincareTo]
  exact (cast_oddShiftPoincareTo d J p k hk rfl (by omega : n+2*k=n+2*k+1-1)).symm
  all_goals omega

def oddShiftLMap [HasFiniteBiproducts C] (n k : ℤ) (hk : Odd k) :
    ProjectiveSymmetricL d n →+ ProjectiveSymmetricL d (n+2*k) :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun p =>
    symmetricLClass d (oddShiftPoincare d J p k hk)) (by
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      cases hx with
      | equivalence p q e =>
        change (FreeAbelianGroup.lift _ : FreeAbelianGroup _ →+ _) _=0
        simp only [map_sub,FreeAbelianGroup.lift_apply_of]
        rw [symmetricLClass_equivalent d _ _ (oddShiftPoincare_equivalent d J e k hk),sub_self]
      | sum p q r h =>
        change (FreeAbelianGroup.lift _ : FreeAbelianGroup _ →+ _) _=0
        simp only [map_sub,FreeAbelianGroup.lift_apply_of]
        rw [symmetricLClass_sum d _ _ _ (oddShiftPoincare_sum d J h k hk)]
        abel
      | boundary p hp =>
        change (FreeAbelianGroup.lift _ : FreeAbelianGroup _ →+ _) _=0
        simp only [FreeAbelianGroup.lift_apply_of]
        unfold symmetricLClass
        apply (QuotientAddGroup.eq_zero_iff _).mpr
        exact AddSubgroup.subset_closure (.boundary _ (oddShiftPoincare_nullCobordant d J p k hk hp)))

@[simp] theorem oddShiftLMap_class [HasFiniteBiproducts C] {n : ℤ} (k : ℤ) (hk : Odd k)
    (p : SymmetricPoincareComplex d n) :
    oddShiftLMap d J n k hk (symmetricLClass d p) = symmetricLClass d (oddShiftPoincare d J p k hk) :=
  FreeAbelianGroup.lift_apply_of _ _

theorem oddShiftPairing_cancel_scalar (k j : ℤ) (hk : Odd k) {P Q : Karoubi C} (f : P ⟶ Q) :
    orientationSign (j-(-k)) • J.mulI _ _ (orientationSign (j-(-k)-k) • J.mulI _ _ f) = f := by
  rw [map_zsmul,J.square,smul_smul,show j-(-k)-k=j by omega,show j-(-k)=j+k by omega,
    orientationSign_add,orientationSign_odd k hk,mul_neg,mul_one,neg_mul,orientationSign_sq,neg_one_zsmul,neg_neg]

set_option backward.isDefEq.respectTransparency false in
theorem oddShiftStructure_cancel {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : SymmetricStructure d X n) (k : ℤ) (hk : Odd k) :
    pushSymmetricStructure d (eqToHom (evenShiftChainCancelEq X k))
      (oddShiftStructureTo d J (oddShiftStructure d J p k hk) (-k) (Odd.neg hk) (by omega))=p := by
  apply symmetricStructure_ext'
  · funext t
    let i := t.val.1
    let j := t.val.2
    let φ := p.leading ⟨(i-(-k)-k,j-(-k)-k),by have ht:=t.property; dsimp [i,j] at ht ⊢; omega⟩
    change projectiveAdjoint d ((eqToHom (evenShiftChainCancelEq X k)).f i) ≫
      (orientationSign (j-(-k)) • J.mulI _ _ (orientationSign (j-(-k)-k) • J.mulI _ _ φ)) ≫
      (eqToHom (evenShiftChainCancelEq X k)).f j = p.leading t
    rw [oddShiftPairing_cancel_scalar d J k j hk,HomologicalComplex.eqToHom_f,HomologicalComplex.eqToHom_f]
    exact pairing_transport_indices d p.leading (by dsimp [i]; omega) (by dsimp [j]; omega)
      (by have ht:=t.property; dsimp [i,j] at ht ⊢; omega)
  · funext s t
    let i := t.val.1
    let j := t.val.2
    let φ := p.higher s ⟨(i-(-k)-k,j-(-k)-k),by have ht:=t.property; dsimp [i,j] at ht ⊢; omega⟩
    change projectiveAdjoint d ((eqToHom (evenShiftChainCancelEq X k)).f i) ≫
      (orientationSign (j-(-k)) • J.mulI _ _ (orientationSign (j-(-k)-k) • J.mulI _ _ φ)) ≫
      (eqToHom (evenShiftChainCancelEq X k)).f j = p.higher s t
    rw [oddShiftPairing_cancel_scalar d J k j hk,HomologicalComplex.eqToHom_f,HomologicalComplex.eqToHom_f]
    exact pairing_transport_indices d (p.higher s) (by dsimp [i]; omega) (by dsimp [j]; omega)
      (by have ht:=t.property; dsimp [i,j] at ht ⊢; omega)

set_option backward.isDefEq.respectTransparency false in
theorem oddShiftPoincare_cancel {n : ℤ} (p : SymmetricPoincareComplex d n) (k : ℤ) (hk : Odd k) :
    (oddShiftPoincareTo d J (oddShiftPoincare d J p k hk) (-k) (Odd.neg hk) (by omega)).equivalent d p := by
  refine ⟨HomotopyEquiv.ofIso (eqToIso (evenShiftChainCancelEq p.chain k)),?_⟩
  change structureHomotopic d (pushSymmetricStructure d (eqToHom (evenShiftChainCancelEq p.chain k))
    (oddShiftStructureTo d J (oddShiftStructure d J p.structureData k hk) (-k) (Odd.neg hk) (by omega))) p.structureData
  rw [oddShiftStructure_cancel]
  exact structureHomotopic_refl d _

def oddShiftLMapTo [HasFiniteBiproducts C] (n m k : ℤ) (hk : Odd k) (hm : m=n+2*k) :
    ProjectiveSymmetricL d n →+ ProjectiveSymmetricL d m := by
  subst m
  exact oddShiftLMap d J n k hk

@[simp] theorem oddShiftLMapTo_class [HasFiniteBiproducts C] {n m : ℤ}
    (p : SymmetricPoincareComplex d n) (k : ℤ) (hk : Odd k) (hm : m=n+2*k) :
    oddShiftLMapTo d J n m k hk hm (symmetricLClass d p) =
      symmetricLClass d (oddShiftPoincareTo d J p k hk hm) := by
  subst m
  exact oddShiftLMap_class d J k hk p

theorem oddShiftLMapTo_inverse [HasFiniteBiproducts C] (n m k : ℤ) (hk : Odd k) (hm : m=n+2*k) :
    (oddShiftLMapTo d J m n (-k) (Odd.neg hk) (by omega)).comp (oddShiftLMapTo d J n m k hk hm) =
      AddMonoidHom.id (ProjectiveSymmetricL d n) := by
  subst m
  apply symmetricLClass_hom_ext d
  intro p
  rw [AddMonoidHom.comp_apply,oddShiftLMapTo_class,oddShiftLMapTo_class,AddMonoidHom.id_apply]
  exact symmetricLClass_equivalent d _ _ (oddShiftPoincare_cancel d J p k hk)

def projectiveLPeriodicityTwo [HasFiniteBiproducts C] (n : ℤ) :
    ProjectiveSymmetricL d n ≃+ ProjectiveSymmetricL d (n+2) where
  __ := oddShiftLMapTo d J n (n+2) 1 (by decide) (by omega)
  invFun := oddShiftLMapTo d J (n+2) n (-1) (by decide) (by omega)
  left_inv x := DFunLike.congr_fun (oddShiftLMapTo_inverse d J n (n+2) 1 (by decide) (by omega)) x
  right_inv x := by
    have h := DFunLike.congr_fun (oddShiftLMapTo_inverse d J (n+2) n (-1) (by decide) (by omega)) x
    simp only [AddMonoidHom.comp_apply,AddMonoidHom.id_apply,neg_neg] at h
    exact h

end Novikov.AdditiveAdjoint
