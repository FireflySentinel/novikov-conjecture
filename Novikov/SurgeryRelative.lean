module

public import Novikov.ProjectiveLSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
variable [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
theorem relativeComponent_fst {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (i : ℤ) :
    s.relativeComponent d i ≫ fstX f i (i-1) (by change i-1+1=i; omega) =
      orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i)) ≫
        s.boundaryStructure.leading ⟨(n-i,i-1),by dsimp; omega⟩) := by
  unfold RelativeSymmetricStructure.relativeComponent
  simp only [add_comp,Category.assoc,inlX_fstX,Category.comp_id,inrX_fstX,comp_zero,add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem relativeComponent_snd {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (i : ℤ) :
    s.relativeComponent d i ≫ sndX f i =
      s.leading ⟨(n-i,i),by dsimp; omega⟩ := by
  unfold RelativeSymmetricStructure.relativeComponent
  simp only [add_comp,Category.assoc,inlX_sndX,comp_zero,inrX_sndX,Category.comp_id,zero_add]

omit [HasFiniteBiproducts C] in
theorem relativeRightComponent_comm {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (a b : ℤ) (hab : a+b+1=n) :
    (orientationSign (a+1) • (projectiveAdjoint d (f.f a) ≫
      s.boundaryStructure.leading ⟨(a,b),by dsimp; omega⟩)) ≫ f.f b +
      s.leading ⟨(a,b+1),by dsimp; omega⟩ ≫ Y.d (b+1) b =
      (orientationSign (a+1) • projectiveAdjoint d (Y.d (a+1) a)) ≫
        s.leading ⟨(a+1,b),by dsimp; omega⟩ := by
  have h := congrFun s.leadingBoundary ⟨(a,b),by dsimp; omega⟩
  change projectiveAdjoint d (Y.d (a+1) a) ≫ s.leading ⟨(a+1,b),by dsimp; omega⟩ +
    orientationSign a • (s.leading ⟨(a,b+1),by dsimp; omega⟩ ≫ Y.d (b+1) b) =
    projectiveAdjoint d (f.f a) ≫ s.boundaryStructure.leading ⟨(a,b),by dsimp; omega⟩ ≫ f.f b at h
  rw [zsmul_comp, Category.assoc, ← h, zsmul_add,zsmul_comp,smul_smul,orientationSign_succ,
    neg_mul,orientationSign_sq,neg_one_zsmul]
  abel

omit [HasFiniteBiproducts C] in
theorem relativeLeftComponent_comm {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (a b : ℤ) (hab : a+b+1=n) :
    (orientationSign (a+1) • (projectiveAdjoint d (f.f a) ≫
      s.boundaryStructure.leading ⟨(a,b),by dsimp; omega⟩)) ≫ (-X.d b (b-1)) =
      (orientationSign (a+1) • projectiveAdjoint d (Y.d (a+1) a)) ≫
        (orientationSign (a+1+1) • (projectiveAdjoint d (f.f (a+1)) ≫
          s.boundaryStructure.leading ⟨(a+1,b-1),by dsimp; omega⟩)) := by
  let q : GradingIndex (n-1-1) := ⟨(a,b-1),by dsimp; omega⟩
  have h := congrFun s.boundaryStructure.leadingCycle q
  have hb : b-1+1=b := by omega
  change projectiveAdjoint d (X.d (a+1) a) ≫
    s.boundaryStructure.leading ⟨(a+1,b-1),by dsimp; omega⟩ +
      orientationSign a • (s.boundaryStructure.leading ⟨(a,b-1+1),by dsimp; omega⟩ ≫
        X.d (b-1+1) (b-1)) = 0 at h
  have hh : ∀ (k : ℤ) (e : a+k=n-1) (hk : k=b),
      s.boundaryStructure.leading ⟨(a,k),e⟩ ≫ X.d k (b-1) =
        s.boundaryStructure.leading ⟨(a,b),by dsimp; omega⟩ ≫ X.d b (b-1) := by
    intro k e hk
    subst k
    rfl
  rw [hh _ _ hb] at h
  have hsign : orientationSign (a+1+1)=orientationSign a := by
    rw [orientationSign_succ,orientationSign_succ,neg_neg]
  have hcomm : projectiveAdjoint d (Y.d (a+1) a) ≫ projectiveAdjoint d (f.f (a+1)) =
      projectiveAdjoint d (f.f a) ≫ projectiveAdjoint d (X.d (a+1) a) := by
    rw [← projectiveAdjoint_comp,← projectiveAdjoint_comp,f.comm]
  have hz : s.boundaryStructure.leading ⟨(a,b),by dsimp; omega⟩ ≫ X.d b (b-1) =
      -(orientationSign a • (projectiveAdjoint d (X.d (a+1) a) ≫
        s.boundaryStructure.leading ⟨(a+1,b-1),by dsimp; omega⟩)) := by
    have he := congrArg (fun z => orientationSign a • z) h
    rw [smul_add,smul_smul,orientationSign_sq,one_smul,smul_zero] at he
    exact eq_neg_of_add_eq_zero_right he
  rw [comp_neg,zsmul_comp,zsmul_comp,comp_zsmul,smul_smul,hsign]
  simp only [← Category.assoc] at hcomm ⊢
  rw [hcomm,Category.assoc (projectiveAdjoint d (f.f a)),Category.assoc (projectiveAdjoint d (f.f a)),
    hz,comp_neg,smul_neg,neg_neg,comp_zsmul,smul_smul]

omit [HasFiniteBiproducts C] in
theorem relativeRightComponent_comm_transport {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (a b a' b' : ℤ) (hab : a+b+1=n)
    (ha : a'=a+1) (hb : b'=b+1) :
    (orientationSign (a+1) • (projectiveAdjoint d (f.f a) ≫
      s.boundaryStructure.leading ⟨(a,b),by dsimp; omega⟩)) ≫ f.f b +
      s.leading ⟨(a,b'),by dsimp; omega⟩ ≫ Y.d b' b =
      (orientationSign (a+1) • projectiveAdjoint d (Y.d a' a)) ≫
        s.leading ⟨(a',b),by dsimp; omega⟩ := by
  subst a'
  subst b'
  exact relativeRightComponent_comm d s a b hab

omit [HasFiniteBiproducts C] in
theorem relativeLeftComponent_comm_transport {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (a b a' k : ℤ) (hab : a+b+1=n)
    (ha : a'=a+1) (hk : k=b-1) :
    (orientationSign (a+1) • (projectiveAdjoint d (f.f a) ≫
      s.boundaryStructure.leading ⟨(a,b),by dsimp; omega⟩)) ≫ (-X.d b k) =
      (orientationSign (a+1) • projectiveAdjoint d (Y.d a' a)) ≫
        (orientationSign (a'+1) • (projectiveAdjoint d (f.f a') ≫
          s.boundaryStructure.leading ⟨(a',k),by dsimp; omega⟩)) := by
  subst a'
  subst k
  exact relativeLeftComponent_comm d s a b hab

theorem relativeComponent_fst_rel {X Y : ProjectiveChain (C := C)}
    {f : X ⟶ Y} {n : ℤ} (s : RelativeSymmetricStructure d f n) (i j : ℤ)
    (h : (ComplexShape.down ℤ).Rel i j) :
    s.relativeComponent d i ≫ fstX f i j h =
      orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i)) ≫
        s.boundaryStructure.leading ⟨(n-i,j),by
          have hh : j+1=i := h
          dsimp
          omega⟩) := by
  have hj : j = i-1 := by have hh : j+1=i := h; omega
  subst j
  exact relativeComponent_fst d s i

set_option backward.isDefEq.respectTransparency false in
theorem relativeComponent_comm {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (i j : ℤ) (h : (ComplexShape.down ℤ).Rel i j) :
    s.relativeComponent d i ≫ (HomologicalComplex.homotopyCofiber f).d i j =
      (projectiveDualChain d n Y).d i j ≫ s.relativeComponent d j := by
  let k := j-1
  have hjk : (ComplexShape.down ℤ).Rel j k := by change j-1+1=j; omega
  have hij : j+1=i := h
  apply ext_to_X f j k hjk
  · change (s.relativeComponent d i ≫ HomologicalComplex.homotopyCofiber.d f i j) ≫ fstX f j k hjk =
      ((projectiveDualChain d n Y).d i j ≫ s.relativeComponent d j) ≫ fstX f j k hjk
    rw [Category.assoc,d_fstX f i j k h hjk,comp_neg,← Category.assoc,relativeComponent_fst_rel d s i j h,
      Category.assoc,relativeComponent_fst_rel d s j k hjk]
    have hh := relativeLeftComponent_comm_transport d s (n-i) j (n-j) k (by omega) (by omega) rfl
    rw [comp_neg] at hh
    exact hh
  · change (s.relativeComponent d i ≫ HomologicalComplex.homotopyCofiber.d f i j) ≫ sndX f j =
      ((projectiveDualChain d n Y).d i j ≫ s.relativeComponent d j) ≫ sndX f j
    rw [Category.assoc,d_sndX f i j h,comp_add,← Category.assoc,relativeComponent_fst_rel d s i j h,
      ← Category.assoc,relativeComponent_snd,Category.assoc,relativeComponent_snd]
    exact relativeRightComponent_comm_transport d s (n-i) j (n-j) i (by omega) (by omega) hij.symm

def relativeStructureChainMap {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) :
    projectiveDualChain d n Y ⟶ HomologicalComplex.homotopyCofiber f where
  f := s.relativeComponent d
  comm' i j h := relativeComponent_comm d s i j h

end Novikov.AdditiveAdjoint
