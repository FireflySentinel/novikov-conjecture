module

public import Novikov.SurgeryRelativePush
public import Novikov.LZeroMiddleFinish
public import Mathlib.CategoryTheory.Idempotents.HomologicalComplex

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (p : SymmetricPoincarePair d 1)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def lowerInteriorHomotopyComponent (i j : ℤ) : p.chain.X i ⟶ p.chain.X j :=
  if i < 0 then inrX p.inclusion i≫p.relativeInvForm.hom i j≫sndX p.inclusion j else 0

def lowerInteriorProjection : p.chain ⟶ p.chain :=
  𝟙 _ + Homotopy.nullHomotopicMap (lowerInteriorHomotopyComponent d p)

theorem lowerInteriorProjection_component (i : ℤ) :
    (lowerInteriorProjection d p).f i =
      𝟙 _ + (p.chain.d i (i-1)≫lowerInteriorHomotopyComponent d p (i-1) i+
        lowerInteriorHomotopyComponent d p i (i+1)≫p.chain.d (i+1) i) := by
  change 𝟙 _+(dNext i (lowerInteriorHomotopyComponent d p)+prevD i (lowerInteriorHomotopyComponent d p))=_
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i-1) by change i-1+1=i; omega),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+1) i by rfl)]

theorem lowerInteriorProjection_pos {i : ℤ} (hi : 0 < i) :
    (lowerInteriorProjection d p).f i=𝟙 _ := by
  rw [lowerInteriorProjection_component]
  simp only [lowerInteriorHomotopyComponent,ite_eq_right (show ¬(i-1 < 0) by omega),
    ite_eq_right (show ¬(i < 0) by omega),comp_zero,zero_comp,add_zero]

theorem lowerInteriorProjection_zero :
    (lowerInteriorProjection d p).f 0 =
      𝟙 _ + p.chain.d 0 (-1)≫lowerInteriorHomotopyComponent d p (-1) 0 := by
  rw [lowerInteriorProjection_component]
  simp only [lowerInteriorHomotopyComponent,show ¬((0 : ℤ) < 0) by decide,ite_false,zero_comp,add_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem lowerInteriorProjection_neg
    (hX : ∀ i : ℤ, i≠0 → IsZero (p.boundaryChain.X i))
    (hY : ∀ i : ℤ, 1 < i → IsZero (p.chain.X i)) {i : ℤ} (hi : i < 0) :
    (lowerInteriorProjection d p).f i=0 := by
  let A := projectiveDualChain d 1 p.chain
  let K := homotopyCofiber p.inclusion
  let f := p.inclusion
  let H := p.relativeInvForm
  have hz : IsZero (A.X i) := projectiveDualObj_isZero d (hY (1-i) (by omega))
  have hV : p.relativeInverse.f i=0 := hz.eq_of_tgt _ _
  have h := H.comm i
  have hn : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  have hp : (ComplexShape.down ℤ).Rel (i+1) i := rfl
  rw [dNext_eq _ hn,prevD_eq _ hp] at h
  change p.relativeInverse.f i≫p.relativeForm.f i=
      K.d i (i-1)≫H.hom (i-1) i+H.hom i (i+1)≫K.d (i+1) i+𝟙 _ at h
  rw [hV,zero_comp] at h
  have hc := congrArg (fun z : K.X i ⟶ K.X i => inrX f i≫z≫sndX f i) h
  have hd : homotopyCofiber.d f (i+1) i≫sndX f i = sndX f (i+1)≫p.chain.d (i+1) i := by
    rw [d_sndX f (i+1) i hp,(hX i (by omega)).eq_of_src (f.f i) 0,comp_zero,zero_add]
  have h₁ : inrX f i≫K.d i (i-1)=p.chain.d i (i-1)≫inrX f (i-1) :=
    inrX_d f i (i-1)
  have h₂ : K.d (i+1) i≫sndX f i=sndX f (i+1)≫p.chain.d (i+1) i := hd
  have hc' : 0 = p.chain.d i (i-1)≫lowerInteriorHomotopyComponent d p (i-1) i+
      lowerInteriorHomotopyComponent d p i (i+1)≫p.chain.d (i+1) i+𝟙 _ := by
    have hleft : inrX f i≫(0 : K.X i ⟶ K.X i)≫sndX f i=0 := by rw [zero_comp,comp_zero]
    have hid : inrX f i≫𝟙 (K.X i)≫sndX f i=𝟙 (p.chain.X i) := by
      let q : K.X i ⟶ p.chain.X i := sndX f i
      calc
        _ = inrX f i≫q := congrArg (inrX f i≫·) (Category.id_comp q)
        _ = _ := inrX_sndX f i
    have hright : inrX f i≫(K.d i (i-1)≫H.hom (i-1) i+H.hom i (i+1)≫K.d (i+1) i+𝟙 _)≫sndX f i =
      p.chain.d i (i-1)≫lowerInteriorHomotopyComponent d p (i-1) i+
      lowerInteriorHomotopyComponent d p i (i+1)≫p.chain.d (i+1) i+𝟙 _ := by
      simp only [add_comp,comp_add,Category.assoc,lowerInteriorHomotopyComponent,
        ite_eq_left (show i-1 < 0 by omega),ite_eq_left hi,hid]
      rw [← Category.assoc (inrX f i) (K.d i (i-1)),h₁,h₂]
      simp only [Category.assoc]
      rfl
    exact hleft.symm.trans (hc.trans hright)
  rw [lowerInteriorProjection_component,add_comm]
  exact hc'.symm

theorem lowerInteriorProjection_idem
    (hX : ∀ i : ℤ, i≠0 → IsZero (p.boundaryChain.X i))
    (hY : ∀ i : ℤ, 1 < i → IsZero (p.chain.X i)) :
    lowerInteriorProjection d p≫lowerInteriorProjection d p=lowerInteriorProjection d p := by
  let E := lowerInteriorProjection d p
  apply HomologicalComplex.Hom.ext
  funext i
  change E.f i≫E.f i=E.f i
  rcases lt_trichotomy i 0 with hi|rfl|hi
  · rw [lowerInteriorProjection_neg d p hX hY hi,zero_comp]
  · have he := E.comm' 0 (-1) (show (ComplexShape.down ℤ).Rel 0 (-1) by decide)
    rw [lowerInteriorProjection_neg d p hX hY (by decide : (-1 : ℤ) < 0),comp_zero] at he
    have hcomp := lowerInteriorProjection_zero d p
    calc
      E.f 0≫E.f 0=E.f 0≫(𝟙 _+p.chain.d 0 (-1)≫lowerInteriorHomotopyComponent d p (-1) 0) :=
        congrArg (E.f 0≫·) hcomp
      _=E.f 0 := by rw [comp_add,Category.comp_id,← Category.assoc,he,zero_comp,add_zero]
  · rw [lowerInteriorProjection_pos d p hi,Category.id_comp]

theorem lowerInterior_homotopyEquiv
    (hX : ∀ i : ℤ, i≠0 → IsZero (p.boundaryChain.X i))
    (hY : ∀ i : ℤ, 1 < i → IsZero (p.chain.X i)) :
    ∃ (Z : ProjectiveChain (C:=C)) (_ : HomotopyEquiv p.chain Z),
      (∀ i : ℤ, i≠0 → i≠1 → IsZero (Z.X i)) := by
  let E := lowerInteriorProjection d p
  obtain ⟨Z,t,r,htr,hrt⟩ := IsIdempotentComplete.idempotents_split p.chain E
    (lowerInteriorProjection_idem d p hX hY)
  have hZ (i : ℤ) (hi₀ : i≠0) (hi₁ : i≠1) : IsZero (Z.X i) := by
    have he : E.f i=0 := by
      by_cases hneg : i < 0
      · exact lowerInteriorProjection_neg d p hX hY hneg
      · exact (hY i (by omega)).eq_of_src _ _
    have hh : t.f i≫r.f i=𝟙 (Z.X i) :=
      congrArg (fun f : Z ⟶ Z => f.f i) htr
    have hh' : r.f i≫t.f i=E.f i :=
      congrArg (fun f : p.chain ⟶ p.chain => f.f i) hrt
    apply (IsZero.iff_id_eq_zero _).mpr
    calc
      𝟙 (Z.X i)=t.f i≫(r.f i≫t.f i)≫r.f i := by
        simp only [← Category.assoc,hh,Category.id_comp]
      _=0 := by rw [hh',he,zero_comp,comp_zero]
  have hh : Homotopy E (𝟙 p.chain) := by
    rw [show E=𝟙 _+Homotopy.nullHomotopicMap (lowerInteriorHomotopyComponent d p) from rfl]
    let hn := Homotopy.nullHomotopy (lowerInteriorHomotopyComponent d p) (by
      intro i j h
      change (if i < 0 then inrX p.inclusion i≫p.relativeInvForm.hom i j≫sndX p.inclusion j else 0)=0
      split_ifs
      · rw [p.relativeInvForm.zero i j h,zero_comp,comp_zero]
      · rfl)
    exact ((Homotopy.ofEq (rfl : (𝟙 p.chain)=𝟙 p.chain)).add hn).trans (Homotopy.ofEq (add_zero _))
  exact ⟨Z,⟨r,t,by rw [hrt]; exact hh,Homotopy.ofEq htr⟩,hZ⟩

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]

set_option backward.isDefEq.respectTransparency false in
theorem witt_zero_of_pair_above_one {ι : Type} [Fintype ι] (a : HermitianFormData R ι)
    (p : (singleObjAdjointData R).matrixAdjointData.SymmetricPoincarePair 1)
    (hp : p.boundary (singleObjAdjointData R).matrixAdjointData=hermitianPoincareComplex a)
    (hY : ∀ j : ℤ, 1 < j → IsZero (p.chain.X j)) : Witt.ofData a=0 := by
  let t := (singleObjAdjointData R).matrixAdjointData
  let P := hermitianProjective a
  have hX : p.boundaryChain=zeroDegreeChain P :=
    congrArg (fun x : t.SymmetricPoincareComplex 0 => x.chain) hp
  obtain ⟨Z,e,hZ⟩ := lowerInterior_homotopyEquiv t p (by
    intro i hi
    rw [hX]
    exact zeroDegreeChain_isZero P hi) hY
  let hB : boundedProjectiveChain Z := ⟨0,1,by
    intro i hi
    exact hZ i (by omega) (by omega)⟩
  let q := pushPoincarePairRight t p e hB
  have hq : q.boundary t=hermitianPoincareComplex a :=
    (pushPoincarePairRight_boundary t p e hB).trans hp
  exact witt_zero_of_twoTerm_pair a q hq hZ

end Novikov.AdditiveAdjoint
