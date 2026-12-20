module

public import Novikov.LZeroBoundary
public import Novikov.SurgeryCone
public import Novikov.SymmetricStrictification

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped ZeroObject

namespace Novikov

universe u v

variable {D : Type u} [Category.{v} D] [Preadditive D]

theorem split_middle_of_contractible (X : ChainComplex D ℤ)
    (h : Homotopy (𝟙 X) 0) (hneg : IsZero (X.X (-1))) (hpos : IsZero (X.X 3)) :
    ∃ (s : X.X 0 ⟶ X.X 1) (k : X.X 1 ⟶ X.X 2),
      s≫X.d 1 0=𝟙 (X.X 0) ∧ X.d 2 1≫k=𝟙 (X.X 2) ∧
      X.d 1 0≫s+k≫X.d 2 1=𝟙 (X.X 1) := by
  refine ⟨h.hom 0 1,h.hom 1 2,?_,?_,?_⟩
  · have h0 := h.comm 0
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by decide),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide)] at h0
    change 𝟙 _ = X.d 0 (-1)≫h.hom (-1) 0+h.hom 0 1≫X.d 1 0+0 at h0
    rw [hneg.eq_of_tgt (X.d 0 (-1)) 0,zero_comp,zero_add,add_zero] at h0
    exact h0.symm
  · have h2 := h.comm 2
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 2 1 by decide),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel 3 2 by decide)] at h2
    change 𝟙 _ = X.d 2 1≫h.hom 1 2+h.hom 2 3≫X.d 3 2+0 at h2
    rw [hpos.eq_of_src (X.d 3 2) 0,comp_zero,add_zero,add_zero] at h2
    exact h2.symm
  · have h1 := h.comm 1
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel 2 1 by decide)] at h1
    change 𝟙 _ = X.d 1 0≫h.hom 0 1+h.hom 1 2≫X.d 2 1+0 at h1
    rw [add_zero] at h1
    exact h1.symm

namespace AdditiveAdjoint

variable (d : AdditiveAdjoint D) [HasZeroObject (Karoubi D)]

set_option backward.isDefEq.respectTransparency false in
theorem relativeMiddleLeading_transpose {P : Karoubi D}
    {Y : ProjectiveChain (C:=D)} (f : zeroDegreeChain P ⟶ Y)
    (B : RelativeSymmetricStructure d f 1) (hY₂ : IsZero (Y.X 2)) :
    let η := B.leading ⟨(1,0),rfl⟩
    let θ := B.leading ⟨(0,1),rfl⟩
    let H := B.higher 0 ⟨(1,1),rfl⟩
    θ-pairingTranspose d η=-(projectiveAdjoint d (Y.d 1 0)≫H) ∧
      η-pairingTranspose d θ=H≫Y.d 1 0 := by
  let η : projectiveDualObj d (Y.X 1) ⟶ Y.X 0 := B.leading ⟨(1,0),rfl⟩
  let θ : projectiveDualObj d (Y.X 0) ⟶ Y.X 1 := B.leading ⟨(0,1),rfl⟩
  let H : projectiveDualObj d (Y.X 1) ⟶ Y.X 1 := B.higher 0 ⟨(1,1),rfl⟩
  have h0 := B.firstBoundary ⟨(0,1),rfl⟩
  have h1 := B.firstBoundary ⟨(1,0),rfl⟩
  have hY : Y.d 2 1=0 := hY₂.eq_of_src _ _
  have ha : orientationSign 0=1 := by norm_num [orientationSign]
  have hb : orientationSign 1=-1 := by norm_num [orientationSign]
  have hx : IsZero ((zeroDegreeChain P).X 1) := zeroDegreeChain_isZero P (by decide)
  let z₀ := B.boundaryStructure.higher 0 ⟨(0,1),rfl⟩
  let z₁ := B.boundaryStructure.higher 0 ⟨(1,0),rfl⟩
  have hz₀ : z₀=0 := hx.eq_of_tgt _ _
  have hz₁ : z₁=0 := (projectiveDualObj_isZero d hx).eq_of_src _ _
  let h02 : projectiveDualObj d (Y.X 0) ⟶ Y.X 2 := B.higher 0 ⟨(0,2),rfl⟩
  let h20 : projectiveDualObj d (Y.X 2) ⟶ Y.X 0 := B.higher 0 ⟨(2,0),rfl⟩
  have h0' : projectiveAdjoint d (Y.d 1 0)≫H+orientationSign 0 • (h02≫Y.d 2 1)=
      projectiveAdjoint d (f.f 0)≫z₀≫f.f 1 + -(θ-orientationSign 0 • pairingTranspose d η) := h0
  have h1' : projectiveAdjoint d (Y.d 2 1)≫h20+orientationSign 1 • (H≫Y.d 1 0)=
      projectiveAdjoint d (f.f 1)≫z₁≫f.f 0 + -(η-orientationSign 0 • pairingTranspose d θ) := h1
  simp only [hY,ha,hz₀,zero_comp,comp_zero,smul_zero,add_zero,zero_add,one_smul] at h0'
  simp only [hY,ha,hb,hz₁,projectiveAdjoint_zero,zero_comp,comp_zero,zero_add,
    one_smul,neg_one_zsmul] at h1'
  refine ⟨?_,neg_injective h1'.symm⟩
  simpa only [neg_neg] using (congrArg Neg.neg h0').symm

set_option backward.isDefEq.respectTransparency false in
theorem relativeMiddleLeading_corrected {P : Karoubi D}
    {Y : ProjectiveChain (C:=D)} (f : zeroDegreeChain P ⟶ Y)
    (B : RelativeSymmetricStructure d f 1) (hY₂ : IsZero (Y.X 2))
    (half : ProjectiveHomUniqueHalf (C:=D)) :
    let η := B.leading ⟨(1,0),rfl⟩
    let θ := B.leading ⟨(0,1),rfl⟩
    let H := halfAddEquiv (half _ _) (B.higher 0 ⟨(1,1),rfl⟩)
    θ+projectiveAdjoint d (Y.d 1 0)≫H=
      pairingTranspose d (η-H≫Y.d 1 0) := by
  let η : projectiveDualObj d (Y.X 1) ⟶ Y.X 0 := B.leading ⟨(1,0),rfl⟩
  let θ : projectiveDualObj d (Y.X 0) ⟶ Y.X 1 := B.leading ⟨(0,1),rfl⟩
  let H₀ : projectiveDualObj d (Y.X 1) ⟶ Y.X 1 := B.higher 0 ⟨(1,1),rfl⟩
  let H := halfAddEquiv (half _ _) H₀
  let dy := Y.d 1 0
  let dyAdj := projectiveAdjoint d dy
  have hH : H+H=H₀ := halfAddEquiv_double _ _
  obtain ⟨h₀,h₁⟩ := relativeMiddleLeading_transpose d f B hY₂
  change θ-pairingTranspose d η=-(dyAdj≫H₀) at h₀
  change η-pairingTranspose d θ=H₀≫dy at h₁
  have h₀' : dyAdj≫H₀=pairingTranspose d η-θ := by
    rw [← neg_neg (dyAdj≫H₀),← h₀,neg_sub]
  change θ+(dyAdj≫H)=pairingTranspose d (η-(H≫dy))
  apply (half _ _).injective
  calc
    _ = θ+θ+(dyAdj≫(H+H)) := by rw [comp_add]; abel
    _ = θ+pairingTranspose d η := by
      rw [hH,h₀',sub_eq_add_neg,add_add_add_comm,add_neg_cancel,add_zero]
    _ = pairingTranspose d (η+pairingTranspose d θ) := by
      rw [pairingTranspose_add,pairingTranspose_transpose,add_comm]
    _ = pairingTranspose d ((η-(H≫dy))+(η-(H≫dy))) := by
      congr 1
      calc
        _ = η+η-(H₀≫dy) := by rw [← h₁]; abel
        _ = _ := by rw [← hH,add_comp]; abel
    _ = _ := by rw [pairingTranspose_add]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable [HasFiniteBiproducts D]

theorem middle_relative_cone_split (p : SymmetricPoincarePair d 1)
    (hX : ∀ j : ℤ, j≠0 → IsZero (p.boundaryChain.X j))
    (hY : ∀ j : ℤ, j≠0 → j≠1 → IsZero (p.chain.X j)) :
    let K := homotopyCofiber p.relativeForm
    ∃ (s : K.X 0 ⟶ K.X 1) (k : K.X 1 ⟶ K.X 2),
      s≫K.d 1 0=𝟙 (K.X 0) ∧ K.d 2 1≫k=𝟙 (K.X 2) ∧
      K.d 1 0≫s+k≫K.d 2 1=𝟙 (K.X 1) := by
  let K := homotopyCofiber p.relativeForm
  have hZ (j : ℤ) (h₀ : j≠0) (h₁ : j≠1) (h₂ : j≠2) : IsZero (K.X j) := by
    apply isZero_X p.relativeForm j
    · apply isZero_X p.inclusion j (hY j h₀ h₁)
      intro k hk
      have hk' : k+1=j := hk
      exact hX k (by omega)
    · intro k hk
      have hk' : k+1=j := hk
      exact projectiveDualObj_isZero d (hY (1-k) (by omega) (by omega))
  let e : HomotopyEquiv (projectiveDualChain d 1 p.chain) (homotopyCofiber p.inclusion) :=
    ⟨p.relativeForm,p.relativeInverse,p.relativeFormInv,p.relativeInvForm⟩
  obtain ⟨h⟩ := (chainCone_contractible_iff p.relativeForm).mpr ⟨e,rfl⟩
  exact split_middle_of_contractible K h (hZ (-1) (by decide) (by decide) (by decide))
    (hZ 3 (by decide) (by decide) (by decide))

set_option backward.isDefEq.respectTransparency false in
def cofiberRightComponentIso {X Y : ProjectiveChain (C:=D)} (f : X ⟶ Y)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) (hX : IsZero (X.X j)) :
    (homotopyCofiber f).X i ≅ Y.X i where
  hom := sndX f i
  inv := inrX f i
  hom_inv_id := by
    apply ext_to_X f i j hij
    · exact hX.eq_of_tgt _ _
    · simp only [Category.assoc,inrX_sndX,Category.comp_id,Category.id_comp]
  inv_hom_id := inrX_sndX f i

set_option backward.isDefEq.respectTransparency false in
def cofiberLeftComponentIso {X Y : ProjectiveChain (C:=D)} (f : X ⟶ Y)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) (hY : IsZero (Y.X i)) :
    (homotopyCofiber f).X i ≅ X.X j where
  hom := fstX f i j hij
  inv := inlX f j i hij
  hom_inv_id := by
    apply ext_to_X f i j hij
    · simp only [Category.assoc,inlX_fstX,Category.comp_id,Category.id_comp]
    · exact hY.eq_of_tgt _ _
  inv_hom_id := inlX_fstX f j i hij

def middleRelativeConeLowerIso (p : SymmetricPoincarePair d 1)
    (hX : IsZero (p.boundaryChain.X (-1))) (hY : IsZero (p.chain.X 2)) :
    (homotopyCofiber p.relativeForm).X 0 ≅ p.chain.X 0 :=
  (cofiberRightComponentIso p.relativeForm 0 (-1) (by decide)
    (projectiveDualObj_isZero d (show IsZero (p.chain.X (1-(-1))) by simpa using hY))).trans (cofiberRightComponentIso p.inclusion 0 (-1) (by decide) hX)

def middleRelativeConeUpperIso (p : SymmetricPoincarePair d 1)
    (hX : IsZero (p.boundaryChain.X 1)) (hY : IsZero (p.chain.X 2)) :
    (homotopyCofiber p.relativeForm).X 2 ≅ projectiveDualObj d (p.chain.X 0) :=
  cofiberLeftComponentIso p.relativeForm 2 1 (by decide) (by
    apply isZero_X p.inclusion 2 hY
    intro j hj
    have hj' : j+1=2 := hj
    have hj₁ : j=1 := by omega
    simpa only [hj₁] using hX)

set_option backward.isDefEq.respectTransparency false in
theorem middleRelativeCone_split_differentials (p : SymmetricPoincarePair d 1)
    (hX : ∀ j : ℤ, j≠0 → IsZero (p.boundaryChain.X j))
    (hY : ∀ j : ℤ, j≠0 → j≠1 → IsZero (p.chain.X j)) :
    let h₀ := middleRelativeConeLowerIso d p (hX (-1) (by decide)) (hY 2 (by decide) (by decide))
    let h₂ := middleRelativeConeUpperIso d p (hX 1 (by decide)) (hY 2 (by decide) (by decide))
    let K := homotopyCofiber p.relativeForm
    let F := K.d 1 0≫h₀.hom
    let I := h₂.inv≫K.d 2 1
    ∃ (S : p.chain.X 0 ⟶ K.X 1) (J : K.X 1 ⟶ projectiveDualObj d (p.chain.X 0)),
      S≫F=𝟙 _ ∧ I≫J=𝟙 _ ∧ I≫F=0 ∧ F≫S+J≫I=𝟙 (K.X 1) := by
  dsimp only
  let h₀ := middleRelativeConeLowerIso d p (hX (-1) (by decide)) (hY 2 (by decide) (by decide))
  let h₂ := middleRelativeConeUpperIso d p (hX 1 (by decide)) (hY 2 (by decide) (by decide))
  let K := homotopyCofiber p.relativeForm
  obtain ⟨S,J,hS,hJ,hSJ⟩ := middle_relative_cone_split d p hX hY
  refine ⟨h₀.inv≫S,J≫h₂.hom,?_,?_,?_,?_⟩
  · change (h₀.inv≫S)≫K.d 1 0≫h₀.hom=_
    rw [Category.assoc,← Category.assoc S (K.d 1 0) h₀.hom,hS,Category.id_comp,h₀.inv_hom_id]
  · change (h₂.inv≫K.d 2 1)≫J≫h₂.hom=_
    rw [Category.assoc,← Category.assoc (K.d 2 1) J h₂.hom,hJ,Category.id_comp,h₂.inv_hom_id]
  · change (h₂.inv≫K.d 2 1)≫K.d 1 0≫h₀.hom=0
    rw [Category.assoc,← Category.assoc (K.d 2 1) (K.d 1 0) h₀.hom,K.d_comp_d,zero_comp,comp_zero]
  · change (K.d 1 0≫h₀.hom)≫(h₀.inv≫S)+(J≫h₂.hom)≫(h₂.inv≫K.d 2 1)=_
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
    exact hSJ

end AdditiveAdjoint

end Novikov
