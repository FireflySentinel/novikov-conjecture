module

public import Novikov.LZeroMatrix
public import Novikov.WittLagrangian

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped ZeroObject Matrix

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
  [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
theorem nonpositiveRelativeLagrangian {P : Karoubi C}
    {Y : ProjectiveChain (C := C)} (f : zeroDegreeChain P ⟶ Y)
    (B : RelativeSymmetricStructure d f 1) (b : projectiveDualObj d P ⟶ P)
    (hB : B.boundaryStructure.leading ⟨(0,0),rfl⟩ = b)
    (U : projectiveDualChain d 1 Y ⟶ homotopyCofiber f)
    (hU : U.f 1 = B.relativeComponent d 1)
    (V : homotopyCofiber f ⟶ projectiveDualChain d 1 Y)
    (hVU : Homotopy (V≫U) (𝟙 (homotopyCofiber f)))
    (hY₁ : IsZero (Y.X 1)) (hY₂ : IsZero (Y.X 2)) :
    ∃ (Q : Karoubi C) (g : P ⟶ Q) (s : Q ⟶ P) (k : P ⟶ projectiveDualObj d Q),
      s≫g=𝟙 Q ∧ (projectiveAdjoint d g≫b)≫g=0 ∧
      k≫(projectiveAdjoint d g≫b)+g≫s=𝟙 P := by
  let K := homotopyCofiber f
  let A := projectiveDualChain d 1 Y
  let c : P ⟶ Y.X 0 := f.f 0
  let l : P ⟶ K.X 1 := inlX f 0 1 (by decide)
  let r : K.X 1 ⟶ P := fstX f 1 0 (by decide)
  let m : Y.X 0 ⟶ K.X 0 := inrX f 0
  let n : K.X 0 ⟶ Y.X 0 := sndX f 0
  let a : projectiveDualObj d (Y.X 0) ⟶ P := projectiveAdjoint d c≫b
  have hlr : l≫r=𝟙 P := inlX_fstX f 0 1 (by decide)
  have hmn : m≫n=𝟙 (Y.X 0) := inrX_sndX f 0
  have hA : IsZero (A.X 0) := projectiveDualObj_isZero d hY₁
  have hK₂ : IsZero (K.X 2) := by
    apply isZero_X f 2 hY₂
    intro j hj
    have hj' : j+1=2 := hj
    exact zeroDegreeChain_isZero P (by omega)
  have hUd : U.f 1≫K.d 1 0=0 := by
    rw [U.comm' 1 0 (by decide),hA.eq_of_tgt (A.d 1 0) 0,zero_comp]
  have hd : K.d 1 0 ≫ n=r≫c := by
    change homotopyCofiber.d f 1 0 ≫ sndX f 0=_
    rw [d_sndX f 1 0 (by decide),hY₁.eq_of_src (Y.d 1 0) 0,comp_zero,add_zero]
  have hld : l≫K.d 1 0=c≫m := by
    apply ext_to_X f 0 (-1) (by decide)
    · exact (zeroDegreeChain_isZero P (show (-1:ℤ)≠0 by decide)).eq_of_tgt _ _
    · change (l≫K.d 1 0)≫n=(c≫m)≫n
      rw [Category.assoc,hd,← Category.assoc l r c,hlr,Category.id_comp,Category.assoc,hmn,Category.comp_id]
  have hc : c≫Y.d 0 (-1)=0 := by
    have h := f.comm' 0 (-1) (by decide)
    change c≫Y.d 0 (-1)=(0 : P ⟶ (zeroDegreeChain P).X (-1))≫f.f (-1) at h
    rwa [zero_comp] at h
  have hcmd : (c≫m)≫K.d 0 (-1)=0 := by
    change (c≫inrX f 0)≫homotopyCofiber.d f 0 (-1)=0
    rw [Category.assoc,inrX_d,← Category.assoc,hc,zero_comp]
  have hUa : U.f 1=(-a)≫l := by
    rw [hU]
    have hs : orientationSign (1:ℤ)=-1 := by norm_num [orientationSign]
    let z : projectiveDualObj d (Y.X 0) ⟶ Y.X 1 := B.leading ⟨(0,1),rfl⟩
    let zr : Y.X 1 ⟶ K.X 1 := inrX f 1
    change (orientationSign 1 • (projectiveAdjoint d c≫
      B.boundaryStructure.leading ⟨(0,0),rfl⟩))≫l+(z≫zr)=(-a)≫l
    rw [hB,hs,neg_one_zsmul,hY₁.eq_of_src zr 0,comp_zero,add_zero]
  have hac : a≫c=0 := by
    have hz : ((-a)≫l)≫K.d 1 0=0 := hUa ▸ hUd
    rw [Category.assoc,hld,← Category.assoc,neg_comp] at hz
    have hz' := congrArg (fun z => z≫n) hz
    change ((-(a≫c))≫m)≫n=(0 : projectiveDualObj d (Y.X 0) ⟶ K.X 0)≫n at hz'
    rwa [Category.assoc,hmn,Category.comp_id,zero_comp,neg_eq_zero] at hz'
  let s₀ : Y.X 0 ⟶ P := -(m≫hVU.hom 0 1≫r)
  let k₀ : P ⟶ projectiveDualObj d (Y.X 0) := -(l≫V.f 1)
  have hzero : V.f 0=0 := hA.eq_of_tgt _ _
  have h0 := hVU.comm 0
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by decide),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide)] at h0
  change V.f 0≫U.f 0=K.d 0 (-1)≫hVU.hom (-1) 0+hVU.hom 0 1≫K.d 1 0+𝟙 (K.X 0) at h0
  rw [hzero,zero_comp] at h0
  have h0c := congrArg (fun z : K.X 0 ⟶ K.X 0 => (c≫m)≫z≫n) h0
  have hcsc : c≫s₀≫c=c := by
    have hzero' : 0 = (c≫m)≫
        (K.d 0 (-1)≫hVU.hom (-1) 0+hVU.hom 0 1≫K.d 1 0+𝟙 (K.X 0))≫n := by
      simpa only [Category.assoc,zero_comp,comp_zero] using h0c
    rw [add_comp,add_comp,comp_add,comp_add] at hzero'
    simp only [Category.assoc,hd,hmn,Category.id_comp,Category.comp_id] at hzero'
    have hm0 : c≫m≫K.d 0 (-1)≫hVU.hom (-1) 0≫n=0 := by
      simp only [← Category.assoc,hcmd,zero_comp]
    rw [hm0,zero_add] at hzero'
    have hs' : c≫m≫hVU.hom 0 1≫r≫c=-(c≫s₀≫c) := by
      simp only [s₀,neg_comp,comp_neg,neg_neg,Category.assoc]
    rw [hs'] at hzero'
    calc
      c≫s₀≫c = (c≫s₀≫c)+(-(c≫s₀≫c)+c) := by rw [← hzero',add_zero]
      _ = c := by rw [← add_assoc,add_neg_cancel,zero_add]
  have h1 := hVU.comm 1
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel 2 1 by decide)] at h1
  change V.f 1≫U.f 1=K.d 1 0≫hVU.hom 0 1+hVU.hom 1 2≫K.d 2 1+𝟙 (K.X 1) at h1
  rw [hK₂.eq_of_src (K.d 2 1) 0,comp_zero,add_zero] at h1
  have hsplit : k₀≫a+c≫s₀=𝟙 P := by
    have H := congrArg (fun z : K.X 1 ⟶ K.X 1 => l≫z≫r) h1
    change l≫(V.f 1≫U.f 1)≫r=l≫(K.d 1 0≫hVU.hom 0 1+𝟙 (K.X 1))≫r at H
    rw [hUa,add_comp,comp_add] at H
    simp only [Category.assoc,hlr,Category.comp_id,Category.id_comp,
      comp_neg,← Category.assoc l (K.d 1 0) _,hld] at H
    have hcs : c≫m≫hVU.hom 0 1≫r=-(c≫s₀) := by
      simp only [s₀,comp_neg,neg_neg]
    have H' : k₀≫a=-(c≫s₀)+𝟙 P := by
      rw [hcs] at H
      simpa only [k₀,neg_comp,Category.assoc] using H
    rw [H',add_comm (-(c≫s₀)),add_assoc,neg_add_cancel,add_zero]
  let e : Y.X 0 ⟶ Y.X 0 := s₀≫c
  have he : e≫e=e := by
    change (s₀≫c)≫(s₀≫c)=s₀≫c
    rw [Category.assoc,hcsc]
  obtain ⟨Q,j,t,hjt,hte⟩ := IsIdempotentComplete.idempotents_split (Y.X 0) e he
  let g : P ⟶ Q := c≫t
  let s : Q ⟶ P := j≫s₀
  let k : P ⟶ projectiveDualObj d Q := k₀≫projectiveAdjoint d j
  have hsg : s≫g=𝟙 Q := by
    change (j≫s₀)≫(c≫t)=_
    calc
      _ = j≫e≫t := by simp only [e,Category.assoc]
      _ = j≫t≫j≫t := by rw [← hte,Category.assoc]
      _ = 𝟙 Q := by rw [← Category.assoc j t (j≫t),hjt,Category.id_comp]
  have hgj : g≫j=c := by
    change (c≫t)≫j=c
    rw [Category.assoc,hte]
    exact hcsc
  have hga : projectiveAdjoint d j≫(projectiveAdjoint d g≫b)=a := by
    rw [← Category.assoc,← projectiveAdjoint_comp,hgj]
  have horth : (projectiveAdjoint d g≫b)≫g=0 := by
    have h := congrArg (fun z => projectiveAdjoint d t≫z≫t) hac
    change projectiveAdjoint d t≫((projectiveAdjoint d c≫b)≫c)≫t=
      projectiveAdjoint d t≫0≫t at h
    simp only [Category.assoc,zero_comp,comp_zero] at h
    simpa only [g,projectiveAdjoint_comp,Category.assoc] using h
  exact ⟨Q,g,s,k,hsg,horth,by
    change (k₀≫projectiveAdjoint d j)≫(projectiveAdjoint d g≫b)+g≫(j≫s₀)=𝟙 P
    rw [Category.assoc,hga,← Category.assoc g j s₀,hgj,hsplit]⟩

end Novikov.AdditiveAdjoint

namespace Novikov

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]

set_option backward.isDefEq.respectTransparency false in
theorem categoricalLagrangian_witt_zero {P Q : Karoubi (Mat_ (SingleObj R))}
    {ι : Type} [Fintype ι] (e : ι ≃ P.X.ι)
    (b : (singleObjAdjointData R).matrixAdjointData.projectiveDualObj P ≅ P)
    (hb : (singleObjAdjointData R).matrixAdjointData.pairingTranspose b.hom=b.hom)
    (f : P ⟶ Q) (s : Q ⟶ P)
    (k : P ⟶ (singleObjAdjointData R).matrixAdjointData.projectiveDualObj Q)
    (hfs : s≫f=𝟙 Q)
    (hiso : ((singleObjAdjointData R).matrixAdjointData.projectiveAdjoint f≫b.hom)≫f=0)
    (hspan : k≫((singleObjAdjointData R).matrixAdjointData.projectiveAdjoint f≫b.hom)+f≫s=𝟙 P) :
    Witt.ofData (matrixHermitianForm P e b hb)=0 := by
  let a := matrixHermitianForm P e b hb
  let d := (singleObjAdjointData R).matrixAdjointData
  let j : Fin (Fintype.card Q.X.ι) ≃ Q.X.ι := (Fintype.equivFin Q.X.ι).symm
  let p := a.projection
  let q := matrixOfMorphism j j Q.p
  let φ : P.X ⟶ Q.X := f.f
  let ψ : Q.X ⟶ P.X := s.f
  let κ : P.X ⟶ Q.X := k.f
  let i : P.X ⟶ P.X := b.hom.f
  let F := matrixOfMorphism e j φ
  let S := matrixOfMorphism j e ψ
  let K := matrixOfMorphism e j κ
  have hp : matrixOfMorphism e e P.p=p := rfl
  have hi : matrixOfMorphism e e i=a.inverse := rfl
  have hq : q*q=q := by rw [← matrixOfMorphism_comp j j j,Q.idem]
  have hF : q*F*p=F := by
    have h := congrArg (matrixOfMorphism e j) f.comm
    change matrixOfMorphism e j (P.p≫φ≫Q.p)=F at h
    rwa [matrixOfMorphism_comp e e j,matrixOfMorphism_comp e j j,hp] at h
  have hS : p*S*q=S := by
    have h := congrArg (matrixOfMorphism j e) s.comm
    change matrixOfMorphism j e (Q.p≫ψ≫P.p)=S at h
    rwa [matrixOfMorphism_comp j j e,matrixOfMorphism_comp j e e,hp] at h
  have hFS : F*S=q := by
    have h := congrArg (fun u : Q ⟶ Q => matrixOfMorphism j j u.f) hfs
    change matrixOfMorphism j j (ψ≫φ)=q at h
    rwa [matrixOfMorphism_comp j e j] at h
  have hI : F*a.inverse*Fᴴ=0 := by
    have h := congrArg (fun u : d.projectiveDualObj Q ⟶ Q =>
      matrixOfMorphism j j u.f) hiso
    change matrixOfMorphism j j (((singleObjAdjointData R).matrixAdjoint φ≫i)≫φ)=0 at h
    rwa [matrixOfMorphism_comp j e j,matrixOfMorphism_comp j e e,hi,matrixOfMorphism_adjoint,
      ← Matrix.mul_assoc] at h
  have hK : a.inverse*Fᴴ*K+S*F=p := by
    have h := congrArg (fun u : P ⟶ P => matrixOfMorphism e e u.f) hspan
    change matrixOfMorphism e e (κ≫(singleObjAdjointData R).matrixAdjoint φ≫i)+
      matrixOfMorphism e e (φ≫ψ)=p at h
    rwa [matrixOfMorphism_comp e j e,matrixOfMorphism_comp j e e,matrixOfMorphism_comp e j e,
      matrixOfMorphism_adjoint,hi] at h
  let H := a.splitLagrangianIsometry q hq F S K hF hS hFS hI hK
  exact (Witt.ofData_isometry _ _ H).symm.trans (Witt.ofData_hyperbolic _ hq)

end Novikov

namespace Novikov

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]

set_option backward.isDefEq.respectTransparency false in
theorem witt_zero_of_nonpositive_pair {ι : Type} [Fintype ι] (a : HermitianFormData R ι)
    (p : (singleObjAdjointData R).matrixAdjointData.SymmetricPoincarePair 1)
    (hp : p.boundary (singleObjAdjointData R).matrixAdjointData=hermitianPoincareComplex a)
    (h₁ : IsZero (p.chain.X 1)) (h₂ : IsZero (p.chain.X 2)) : Witt.ofData a=0 := by
  let d := (singleObjAdjointData R).matrixAdjointData
  let P := hermitianProjective a
  let b := hermitianDegreeZeroIso a
  have hb : d.pairingTranspose b.hom=b.hom := by
    apply Karoubi.hom_ext
    change matrixAsMorphism a.inverseᴴ=matrixAsMorphism a.inverse
    rw [a.inverse_selfAdjoint]
  obtain ⟨X,Y,hXBound,hYBound,f,B,u,hBu,huB,U,hU,V,hUV,hVU⟩ := p
  have hX : X=AdditiveAdjoint.zeroDegreeChain P := congrArg (fun q : d.SymmetricPoincareComplex 0 => q.chain) hp
  subst X
  have hB : B.boundaryStructure.leading ⟨(0,0),rfl⟩ = b.hom := by
    let x : d.SymmetricPoincareComplex 0 :=
      { chain := AdditiveAdjoint.zeroDegreeChain P
        bounded := hXBound
        structureData := B.boundaryStructure
        homotopyInverse := u
        formInv := hBu
        invForm := huB }
    have hp' : x = hermitianPoincareComplex a := hp
    injection hp' with _hchain he
    have H : B.boundaryStructure = (hermitianPoincareComplex a).structureData := he
    rw [H]
    change 𝟙 _ ≫ b.hom ≫ 𝟙 _ = b.hom
    rw [Category.id_comp,Category.comp_id]
  obtain ⟨Q,g,s,k,hs,hiso,hspan⟩ :=
    d.nonpositiveRelativeLagrangian f B b.hom hB U (hU 1) V hVU h₁ h₂
  exact categoricalLagrangian_witt_zero (Equiv.refl ι) b hb g s k hs hiso hspan

end Novikov
