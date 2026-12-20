module

public import Novikov.WittLComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
  [HasZeroObject (Karoubi C)]

def nonpositiveProjection (p : SymmetricPoincareComplex d 0) : p.chain ⟶ p.chain :=
  p.homotopyInverse ≫ p.structureData.chainMap d

omit [HasZeroObject (Karoubi C)] in
theorem nonpositiveProjection_off_zero (p : SymmetricPoincareComplex d 0)
    (hpos : ∀ i : ℤ,(0 : ℤ) < i → IsZero (p.chain.X i)) {i : ℤ} (hi : i≠0) :
    (nonpositiveProjection d p).f i=0 := by
  by_cases h : (0 : ℤ) < i
  · exact (hpos i h).eq_of_src _ _
  · have hz : IsZero ((projectiveDualChain d 0 p.chain).X i) :=
      projectiveDualObj_isZero d (hpos (0-i) (by omega))
    change p.homotopyInverse.f i ≫ (p.structureData.chainMap d).f i=0
    rw [hz.eq_of_tgt (p.homotopyInverse.f i) 0,zero_comp]

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem nonpositiveProjection_zero_idem (p : SymmetricPoincareComplex d 0)
    (hpos : ∀ i : ℤ,(0 : ℤ) < i → IsZero (p.chain.X i)) :
    (nonpositiveProjection d p).f 0 ≫ (nonpositiveProjection d p).f 0=(nonpositiveProjection d p).f 0 := by
  let E := nonpositiveProjection d p
  have he := p.invForm.comm 0
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by decide),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide)] at he
  change E.f 0=p.chain.d 0 (-1) ≫ p.invForm.hom (-1) 0+
    p.invForm.hom 0 1 ≫ p.chain.d 1 0+𝟙 (p.chain.X 0) at he
  have hz : p.chain.d 1 0=0 := (hpos 1 (by decide)).eq_of_src _ _
  rw [hz,comp_zero,add_zero] at he
  have hcomm := E.comm' 0 (-1) (show (ComplexShape.down ℤ).Rel 0 (-1) by decide)
  rw [nonpositiveProjection_off_zero d p hpos (by decide : (-1:ℤ)≠0),comp_zero] at hcomm
  calc
    E.f 0 ≫ E.f 0=E.f 0 ≫ (p.chain.d 0 (-1) ≫ p.invForm.hom (-1) 0+𝟙 (p.chain.X 0)) := by rw [← he]
    _=E.f 0 := by rw [comp_add,← Category.assoc,hcomm,zero_comp,zero_add,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem nonpositiveProjection_idem (p : SymmetricPoincareComplex d 0)
    (hpos : ∀ i : ℤ,(0 : ℤ) < i → IsZero (p.chain.X i)) :
    nonpositiveProjection d p ≫ nonpositiveProjection d p=nonpositiveProjection d p := by
  apply HomologicalComplex.Hom.ext
  funext i
  change (nonpositiveProjection d p).f i ≫ (nonpositiveProjection d p).f i=(nonpositiveProjection d p).f i
  by_cases hi : i=0
  · subst i
    exact nonpositiveProjection_zero_idem d p hpos
  · rw [nonpositiveProjection_off_zero d p hpos hi,zero_comp]

end Novikov.AdditiveAdjoint

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
  [HasZeroObject (Karoubi C)]

section Retract

variable (X : ProjectiveChain (C:=C)) (hpos : ∀ i : ℤ,(0 : ℤ) < i →IsZero (X.X i))
  {P : Karoubi C} (i : P ⟶ X.X 0) (r : X.X 0 ⟶ P)
  (hir : i ≫ r=𝟙 P) (E : X ⟶ X) (hre : r ≫ i=E.f 0)
  (hE : ∀ k : ℤ,k ≠ 0 →E.f k=0)

set_option backward.isDefEq.respectTransparency false in
def nonpositiveRetract : X ⟶ zeroDegreeChain P where
  f k := if hk : k=0 then eqToHom (congrArg X.X hk) ≫ r ≫ eqToHom (by subst k; rfl) else 0
  comm' k l hkl := by
    change _ ≫ (0 : _ ⟶ _) = _
    rw [comp_zero]
    by_cases hl : l=0
    · subst l
      have hk : k=1 := by change 0+1=k at hkl; omega
      rw [(hpos k (by omega)).eq_of_src (X.d k 0) 0,zero_comp]
    · rw [dite_eq_right hl,comp_zero]

include hir hre hE in
set_option backward.isDefEq.respectTransparency false in
def nonpositiveSection : zeroDegreeChain P ⟶ X where
  f k := if hk : k=0 then eqToHom (by subst k; rfl) ≫ i ≫ eqToHom (congrArg X.X hk.symm) else 0
  comm' k l hkl := by
    change _ = (0 : _ ⟶ _) ≫ _
    rw [zero_comp]
    by_cases hk : k=0
    · have hkl' : (ComplexShape.down ℤ).Rel 0 l := hk ▸ hkl
      clear hkl
      subst k
      have hl : l≠0 := by change l+1=0 at hkl'; omega
      rw [dite_eq_left rfl,eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
      have hIE : i ≫ E.f 0=i := by rw [← hre,← Category.assoc,hir,Category.id_comp]
      have hc := E.comm' 0 l hkl'
      rw [hE l hl,comp_zero] at hc
      calc i ≫ X.d 0 l = (i ≫ E.f 0) ≫ X.d 0 l := by rw [hIE]
           _=0 := by rw [Category.assoc,hc,comp_zero]
    · rw [dite_eq_right hk,zero_comp]

set_option backward.isDefEq.respectTransparency false in
theorem nonpositiveRetract_zero : (nonpositiveRetract X hpos r).f 0=r := by
  change 𝟙 _ ≫ r ≫ 𝟙 _=r
  simp

set_option backward.isDefEq.respectTransparency false in
theorem nonpositiveSection_zero : (nonpositiveSection X i r hir E hre hE).f 0=i := by
  change 𝟙 _ ≫ i ≫ 𝟙 _=i
  simp

set_option backward.isDefEq.respectTransparency false in
theorem nonpositiveRetract_comp_section : nonpositiveRetract X hpos r ≫ nonpositiveSection X i r hir E hre hE=E := by
  apply HomologicalComplex.Hom.ext
  funext k
  change (nonpositiveRetract X hpos r).f k ≫ (nonpositiveSection X i r hir E hre hE).f k=E.f k
  by_cases hk : k=0
  · subst k
    rw [nonpositiveRetract_zero,nonpositiveSection_zero,hre]
  · have he := hE k hk
    rw [he]
    rw [(zeroDegreeChain_isZero P hk).eq_of_tgt ((nonpositiveRetract X hpos r).f k) 0,zero_comp]

set_option backward.isDefEq.respectTransparency false in
theorem nonpositiveSection_comp_retract : nonpositiveSection X i r hir E hre hE ≫ nonpositiveRetract X hpos r=
    𝟙 (zeroDegreeChain P) := by
  apply HomologicalComplex.Hom.ext
  funext k
  by_cases hk : k=0
  · subst k
    change (nonpositiveSection X i r hir E hre hE).f 0 ≫ (nonpositiveRetract X hpos r).f 0=𝟙 P
    rw [nonpositiveSection_zero,nonpositiveRetract_zero,hir]
  · exact (zeroDegreeChain_isZero P hk).eq_of_tgt _ _

end Retract

set_option backward.isDefEq.respectTransparency false in
theorem nonpositivePoincare_homotopyEquiv (p : SymmetricPoincareComplex d 0)
    (hpos : ∀ i : ℤ,(0 : ℤ) < i →IsZero (p.chain.X i)) :
    ∃ P : Karoubi C, ∃ e : HomotopyEquiv p.chain (zeroDegreeChain P),
      e.hom ≫ e.inv=nonpositiveProjection d p ∧ e.inv ≫ e.hom=𝟙 (zeroDegreeChain P) := by
  let E := nonpositiveProjection d p
  obtain ⟨P,i,r,hir,hre⟩ := IsIdempotentComplete.idempotents_split (p.chain.X 0) (E.f 0)
    (nonpositiveProjection_zero_idem d p hpos)
  have hE (k : ℤ) (hk : k≠0) : E.f k=0 := nonpositiveProjection_off_zero d p hpos hk
  let R := nonpositiveRetract p.chain hpos r
  let I := nonpositiveSection p.chain i r hir E hre hE
  have hRI : R≫I=E := nonpositiveRetract_comp_section p.chain hpos i r hir E hre hE
  have hIR : I≫R=𝟙 (zeroDegreeChain P) := nonpositiveSection_comp_retract p.chain hpos i r hir E hre hE
  let equiv : HomotopyEquiv p.chain (zeroDegreeChain P) :=
    { hom := R, inv := I
      homotopyHomInvId := by rw [hRI]; exact p.invForm
      homotopyInvHomId := Homotopy.ofEq hIR }
  exact ⟨P,equiv,hRI,hIR⟩

end Novikov.AdditiveAdjoint

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
  [HasZeroObject (Karoubi C)]

omit [HasZeroObject (Karoubi C)] in
def symmetricFormIsoOfRightInverse {P : Karoubi C}
    (b : projectiveDualObj d P ⟶ P) (c : P ⟶ projectiveDualObj d P)
    (hb : pairingTranspose d b=b) (hbc : b≫c=𝟙 (projectiveDualObj d P)) :
    projectiveDualObj d P ≅ P where
  hom := b
  inv := c
  hom_inv_id := hbc
  inv_hom_id := by
    let b₀ : P.X ⟶ P.X := b.f
    let c₀ : P.X ⟶ P.X := c.f
    let cstar := d.adj P.X P.X c₀
    let pstar := d.adj P.X P.X P.p
    have hb₀ : d.adj P.X P.X b₀=b₀ := congrArg Karoubi.Hom.f hb
    have hbc₀ : b₀≫c₀=pstar := congrArg Karoubi.Hom.f hbc
    have hcb₀ : cstar≫b₀=P.p := by
      have h := congrArg (d.adj P.X P.X) hbc₀
      change d.adj P.X P.X (b₀≫c₀)=d.adj P.X P.X (d.adj P.X P.X P.p) at h
      rw [d.adj_comp b₀ c₀,hb₀,d.adj_adj] at h
      exact h
    have hcp : cstar≫pstar=cstar := by
      have hc : P.p≫c₀=c₀ := Karoubi.p_comp c
      have h := congrArg (d.adj P.X P.X) hc
      rw [d.adj_comp P.p c₀] at h
      exact h
    have he : cstar=c₀ := by
      calc
        cstar = cstar≫pstar := hcp.symm
        _ = (cstar≫b₀)≫c₀ := by rw [Category.assoc,hbc₀]
        _ = c₀ := by rw [hcb₀]; exact Karoubi.p_comp c
    apply Karoubi.hom_ext
    change c₀≫b₀=P.p
    rw [← he,hcb₀]

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem nonpositiveLeadingZero_symmetric (p : SymmetricPoincareComplex d 0)
    (hpos : ∀ i : ℤ, (0 : ℤ) < i → IsZero (p.chain.X i)) :
    pairingTranspose d (p.structureData.leading ⟨(0,0),rfl⟩)=p.structureData.leading ⟨(0,0),rfl⟩ := by
  have h := p.structureData.firstBoundary ⟨(0,0),rfl⟩
  change projectiveAdjoint d (p.chain.d 1 0) ≫
      p.structureData.higher 0 ⟨(1,0),rfl⟩ +
      orientationSign 0 • (p.structureData.higher 0 ⟨(0,1),rfl⟩ ≫ p.chain.d 1 0) =
      p.structureData.leading ⟨(0,0),rfl⟩ -
      orientationSign 0 • pairingTranspose d (p.structureData.leading ⟨(0,0),rfl⟩) at h
  have hz : p.chain.d 1 0=0 := (hpos 1 (by decide)).eq_of_src _ _
  have hs : orientationSign 0=1 := by norm_num [orientationSign]
  simp only [hz,projectiveAdjoint_zero,zero_comp,comp_zero,smul_zero,add_zero,hs,one_smul] at h
  exact (sub_eq_zero.mp h.symm).symm

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem nonpositiveFormInv_comp_adjoint (p : SymmetricPoincareComplex d 0)
    (hpos : ∀ i : ℤ, (0 : ℤ) < i → IsZero (p.chain.X i))
    {P : Karoubi C} (i : P ⟶ p.chain.X 0) (hi : i ≫ p.chain.d 0 (-1)=0) :
    (p.structureData.chainMap d).f 0 ≫ p.homotopyInverse.f 0 ≫ projectiveAdjoint d i =
      projectiveAdjoint d i := by
  let D := projectiveDualChain d 0 p.chain
  have h := p.formInv.comm 0
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by decide),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide)] at h
  change (p.structureData.chainMap d).f 0 ≫ p.homotopyInverse.f 0 =
    D.d 0 (-1) ≫ p.formInv.hom (-1) 0 + p.formInv.hom 0 1 ≫ D.d 1 0 + 𝟙 (D.X 0) at h
  have hz : D.d 0 (-1)=0 := by
    have hz' : IsZero (D.X (-1)) := projectiveDualObj_isZero d (hpos 1 (by decide))
    exact hz'.eq_of_tgt _ _
  have hdi : D.d 1 0 ≫ projectiveAdjoint d i=0 := by
    change (orientationSign 0 • projectiveAdjoint d (p.chain.d 0 (-1))) ≫ projectiveAdjoint d i=0
    have hs : orientationSign 0=1 := by norm_num [orientationSign]
    rw [hs,one_smul,← projectiveAdjoint_comp,hi,projectiveAdjoint_zero]
  rw [← Category.assoc,h,hz,zero_comp,zero_add,add_comp,Category.id_comp,Category.assoc,hdi,comp_zero,zero_add]

end Novikov.AdditiveAdjoint

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
  [HasZeroObject (Karoubi C)]

set_option backward.isDefEq.respectTransparency false in
theorem nonpositivePoincare_equivalent_form (p : SymmetricPoincareComplex d 0)
    (hpos : ∀ i : ℤ, (0 : ℤ) < i → IsZero (p.chain.X i)) :
    ∃ (P : Karoubi C) (b : projectiveDualObj d P ≅ P) (hb : pairingTranspose d b.hom=b.hom),
      p.equivalent d (degreeZeroPoincareComplex d P b hb) := by
  obtain ⟨P,e,hE,he⟩ := nonpositivePoincare_homotopyEquiv d p hpos
  let r : p.chain.X 0 ⟶ P := e.hom.f 0
  let i : P ⟶ p.chain.X 0 := e.inv.f 0
  let φ : projectiveDualObj d (p.chain.X 0) ⟶ p.chain.X 0 := (p.structureData.chainMap d).f 0
  let ψ : p.chain.X 0 ⟶ projectiveDualObj d (p.chain.X 0) := p.homotopyInverse.f 0
  have hφ : φ=p.structureData.leading ⟨(0,0),rfl⟩ := rfl
  have hφs : pairingTranspose d φ=φ := by rw [hφ]; exact nonpositiveLeadingZero_symmetric d p hpos
  have hir : i≫r=𝟙 P := congrArg (fun f => (f : zeroDegreeChain P ⟶ zeroDegreeChain P).f 0) he
  have hri : r≫i=ψ≫φ := congrArg (fun f => (f : p.chain ⟶ p.chain).f 0) hE
  have hi : i≫p.chain.d 0 (-1)=0 := by
    have h := e.inv.comm' 0 (-1) (show (ComplexShape.down ℤ).Rel 0 (-1) by decide)
    change i≫p.chain.d 0 (-1)=(0 : (zeroDegreeChain P).X 0 ⟶ (zeroDegreeChain P).X (-1)) ≫ e.inv.f (-1) at h
    rwa [zero_comp] at h
  have hfix : φ≫ψ≫projectiveAdjoint d i=projectiveAdjoint d i := nonpositiveFormInv_comp_adjoint d p hpos i hi
  let b : projectiveDualObj d P ⟶ P := projectiveAdjoint d r ≫ φ ≫ r
  let c : P ⟶ projectiveDualObj d P := i ≫ ψ ≫ projectiveAdjoint d i
  have hb : pairingTranspose d b=b := by
    change pairingTranspose d (projectiveAdjoint d r ≫ φ ≫ r)=_
    rw [pairingTranspose_adjoint_comp,pairingTranspose_comp,hφs,Category.assoc]
  have hbc : b≫c=𝟙 (projectiveDualObj d P) := by
    calc
      b≫c = projectiveAdjoint d r ≫ φ ≫ (r≫i) ≫ ψ ≫ projectiveAdjoint d i := by
        simp only [b,c,Category.assoc]
      _ = projectiveAdjoint d r ≫ φ ≫ ψ ≫ φ ≫ ψ ≫ projectiveAdjoint d i := by
        rw [hri,Category.assoc]
      _ = projectiveAdjoint d r ≫ projectiveAdjoint d i := by rw [hfix,hfix]
      _ = 𝟙 (projectiveDualObj d P) := by rw [← projectiveAdjoint_comp,hir,projectiveAdjoint_id]
  let bIso := symmetricFormIsoOfRightInverse d b c hb hbc
  have hbIso : pairingTranspose d bIso.hom=bIso.hom := hb
  have hstruct : pushSymmetricStructure d e.hom p.structureData =
      degreeZeroSymmetricStructure d P bIso.hom hbIso := by
    apply symmetricStructure_eq d
    · funext q
      obtain ⟨⟨j,k⟩,hjk⟩ := q
      dsimp at hjk
      by_cases hj : j=0
      · subst j
        have hk : k=0 := by omega
        subst k
        change projectiveAdjoint d r ≫ p.structureData.leading ⟨(0,0),rfl⟩ ≫ r =
          degreeZeroPairing d P bIso.hom ⟨(0,0),rfl⟩
        change projectiveAdjoint d r ≫ p.structureData.leading ⟨(0,0),rfl⟩ ≫ r = 𝟙 _ ≫ b ≫ 𝟙 _
        rw [Category.id_comp,Category.comp_id,← hφ]
      · exact (zeroDegreeChain_isZero P (show k≠0 by omega)).eq_of_tgt _ _
    · funext s q
      obtain ⟨⟨j,k⟩,hjk⟩ := q
      dsimp at hjk
      by_cases hk : k=0
      · exact (projectiveDualObj_isZero d (zeroDegreeChain_isZero P (show j≠0 by omega))).eq_of_src _ _
      · exact (zeroDegreeChain_isZero P hk).eq_of_tgt _ _
  refine ⟨P,bIso,hbIso,e,?_⟩
  change structureHomotopic d (pushSymmetricStructure d e.hom p.structureData)
    (degreeZeroSymmetricStructure d P bIso.hom hbIso)
  rw [hstruct]
  exact structureHomotopic_refl d _

end Novikov.AdditiveAdjoint
