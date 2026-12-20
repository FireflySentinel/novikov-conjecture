module

public import Novikov.SurgerySplitConeMaps
public import Novikov.SurgeryConeHomotopyMap
public import Novikov.SurgeryRelative
public import Novikov.SurgeryDualDegree
public import Novikov.SurgeryDualSplit
public import Novikov.LBoundarySum
public import Novikov.ProjectiveAdHornFilling
public import Novikov.LZeroStrictComplex
public import Novikov.ProjectiveAdLowerColimits
public import Novikov.ProjectiveGeneralCylinder
public import Novikov.ProjectiveDualGeneral
public import Novikov.SurgerySplitCancellation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
  CategoryTheory.Pretriangulated
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped Simplicial

namespace Novikov

universe u v

section ChainComparison

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V] [HasZeroObject V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {X Y Z A B K : ChainComplex V ℤ}
    {f : X ⟶ Y} {s : Y ⟶ Z} {k : K ⟶ A} {p : A ⟶ B}
    (S : DegreewiseSplit f s) (P : DegreewiseSplit k p)
    {a : X ⟶ A} {b : Y ⟶ B} (h : f≫b=a≫p)
    (g : Z ⟶ degreeShiftUp K)
    (T : ∀ i : ℤ,Y.X i ⟶ A.X i)

def gluingComparisonHomotopyComponent (i j : ℤ) :
    (homotopyCofiber f).X i ⟶ (homotopyCofiber p).X j :=
  if h : (ComplexShape.down ℤ).Rel j i then sndX f i≫T i≫inlX p i j h else 0

omit [HasZeroObject V] in
theorem gluingComparisonHomotopyComponent_rel (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
    gluingComparisonHomotopyComponent (f:=f) (p:=p) T i j = sndX f i≫T i≫inlX p i j hij := by
  rw [gluingComparisonHomotopyComponent,dite_eq_left hij]

def gluingPairConeHomotopy
    (h₁ : ∀ i, f.f i≫T i=a.f i) (h₂ : ∀ i,T i≫p.f i=b.f i)
    (h₃ : ∀ i, T i≫A.d i (i-1) - Y.d i (i-1)≫T (i-1) =
      s.f i≫g.f i≫k.f (i-1)) :
    Homotopy (chainConeMap a b h)
      (coneSplitMonoQuotientMap S≫g≫(coneSplitEpiKernelEquiv P).hom) where
  hom := gluingComparisonHomotopyComponent T
  zero i j h := by rw [gluingComparisonHomotopyComponent,dite_eq_right h]
  comm i := by
    let j := i-1
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    have hki : (ComplexShape.down ℤ).Rel (i+1) i := rfl
    rw [dNext_eq _ hij,prevD_eq _ hki,gluingComparisonHomotopyComponent_rel _ _ _ hij,
      gluingComparisonHomotopyComponent_rel _ _ _ hki]
    simp only [HomologicalComplex.comp_f]
    rw [coneSplitEpiKernelEquiv_component P i j hij]
    simp only [Category.assoc,eqToHom_refl,Category.id_comp]
    have hfl : inlX f j i hij ≫ (homotopyCofiber f).d i j ≫ sndX f j = f.f j := by
      change inlX f j i hij ≫ homotopyCofiber.d f i j ≫ sndX f j = _
      rw [d_sndX f i j hij]
      simp only [comp_add,inlX_fstX_assoc,inlX_sndX_assoc,zero_comp,add_zero]
    have hfr : inrX f i ≫ (homotopyCofiber f).d i j ≫ sndX f j = Y.d i j := by
      change inrX f i ≫ homotopyCofiber.d f i j ≫ sndX f j = _
      rw [d_sndX f i j hij]
      simp only [comp_add,inrX_fstX_assoc,inrX_sndX_assoc,zero_comp,zero_add]
    have hpl : inlX p i (i+1) hki ≫ (homotopyCofiber p).d (i+1) i =
      -A.d i j ≫ inlX p j i hij + p.f i ≫ inrX p i := inlX_d p (i+1) i j hki hij
    apply ext_from_X f j i hij
    · rw [chainConeMap_inl]
      simp only [comp_add,inlX_sndX_assoc,zero_comp,coneSplitMonoQuotientMap_inl_assoc,add_zero]
      calc
        _ = (f.f j ≫ T j) ≫ inlX p j i hij :=
          (congrArg (fun t : X.X j ⟶ A.X j => t ≫ inlX p j i hij) (h₁ j)).symm
        _ = _ := by rw [← hfl]; simp only [Category.assoc]
    · rw [chainConeMap_inr]
      simp only [comp_add,inrX_sndX_assoc,coneSplitMonoQuotientMap_inr_assoc]
      have h₁' :
          inrX f i ≫ (homotopyCofiber f).d i j ≫ sndX f j ≫ T j ≫ inlX p j i hij =
            Y.d i j ≫ T j ≫ inlX p j i hij := by
        simpa only [Category.assoc] using
          congrArg (fun t : Y.X i ⟶ Y.X j => t ≫ T j ≫ inlX p j i hij) hfr
      rw [h₁',hpl,comp_add]
      simp only [comp_neg]
      rw [← Category.assoc (T i) (p.f i),h₂]
      have ht := congrArg (fun v : Y.X i ⟶ A.X j => v ≫ inlX p j i hij) (h₃ i)
      simp only [sub_comp,Category.assoc] at ht
      rw [← ht]
      abel

include S P h in
theorem gluingPair_homotopyEquivalence
    (h₁ : ∀ i, f.f i≫T i=a.f i) (h₂ : ∀ i,T i≫p.f i=b.f i)
    (h₃ : ∀ i, T i≫A.d i (i-1) - Y.d i (i-1)≫T (i-1) =
      s.f i≫g.f i≫k.f (i-1))
    (hb : HomologicalComplex.homotopyEquivalences _ _ b)
    (hg : HomologicalComplex.homotopyEquivalences _ _ g) :
    HomologicalComplex.homotopyEquivalences _ _ a := by
  let e := Classical.choose (coneSplitMonoQuotientMap_equiv S)
  have he := Classical.choose_spec (coneSplitMonoQuotientMap_equiv S)
  let eg := Classical.choose hg
  have heg := Classical.choose_spec hg
  let e' := e.trans (eg.trans (coneSplitEpiKernelEquiv P))
  have he' : e'.hom=coneSplitMonoQuotientMap S≫g≫(coneSplitEpiKernelEquiv P).hom := by
    change e.hom≫eg.hom≫(coneSplitEpiKernelEquiv P).hom=_
    rw [he,heg]
  let H := (gluingPairConeHomotopy S P h g T h₁ h₂ h₃).symm
  let e'' := e'.copy ((Homotopy.ofEq he').trans H)
  have e''h : e''.hom=chainConeMap a b h := rfl
  let q := HomotopyCategory.quotient V (ComplexShape.up ℤ)
  let m := CochainComplex.mappingCone.trianglehMapOfHomotopy (Homotopy.ofEq (chainReverse_comm a b h))
  have hb' : IsIso m.hom₂ := by
    change IsIso (q.map (chainReverse.map b))
    obtain ⟨u,hu⟩ := hb
    exact (HomotopyCategory.quotient_inverts_homotopyEquivalences V (ComplexShape.up ℤ)) _
      ⟨chainReverseHomotopyEquiv u,congrArg (fun v => chainReverse.map v) hu⟩
  have hc' : IsIso m.hom₃ := by
    let e₃ := (HomotopyEquiv.ofIso (reverseConeIso f).symm).trans
      ((chainReverseHomotopyEquiv e'').trans (HomotopyEquiv.ofIso (reverseConeIso p)))
    have he₃ : e₃.hom=CochainComplex.mappingCone.map (chainReverse.map f) (chainReverse.map p)
        (chainReverse.map a) (chainReverse.map b) (chainReverse_comm a b h) := by
      change (reverseConeIso f).inv≫chainReverse.map e''.hom≫(reverseConeIso p).hom=_
      rw [e''h,← Category.assoc,Category.assoc,reverseConeIso_natural,Iso.inv_hom_id_assoc]
    change IsIso (q.map (CochainComplex.mappingCone.mapOfHomotopy
      (Homotopy.ofEq (chainReverse_comm a b h))))
    rw [← CochainComplex.mappingCone.map_eq_mapOfHomotopy]
    exact (HomotopyCategory.quotient_inverts_homotopyEquivalences V (ComplexShape.up ℤ)) _
      ⟨e₃,he₃⟩
  have ha' : IsIso m.hom₁ :=
    isIso₁_of_isIso₂₃ m (HomotopyCategory.mappingCone_triangleh_distinguished (chainReverse.map f))
      (HomotopyCategory.mappingCone_triangleh_distinguished (chainReverse.map p)) hb' hc'
  have ha : HomologicalComplex.homotopyEquivalences _ _ (chainReverse.map a) :=
    (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).mp ha'
  exact ⟨chainReverse_reflectHomotopyEquiv a (Classical.choose ha) (Classical.choose_spec ha),rfl⟩

include S P h in
theorem gluingPair_connectionHomotopyEquivalence
    (h₁ : ∀ i, f.f i≫T i=a.f i) (h₂ : ∀ i,T i≫p.f i=b.f i)
    (h₃ : ∀ i, T i≫A.d i (i-1) - Y.d i (i-1)≫T (i-1) =
      s.f i≫g.f i≫k.f (i-1))
    (ha : HomologicalComplex.homotopyEquivalences _ _ a)
    (hb : HomologicalComplex.homotopyEquivalences _ _ b) :
    HomologicalComplex.homotopyEquivalences _ _ g := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  let H : Homotopy (f ≫ v.hom) (u.hom ≫ p) := Homotopy.ofEq (by rw [hu,hv,h])
  let e := chainConeMapOfHomotopyEquiv u v H
  have he : e.hom = chainConeMap a b h := by
    change chainConeMapOfHomotopy H = _
    apply HomologicalComplex.Hom.ext
    funext i
    have hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    apply ext_from_X f (i-1) i hij
    · rw [chainConeMapOfHomotopy_inl,chainConeMap_inl]
      change u.hom.f (i-1) ≫ inlX p (i-1) i hij + (0 : _ ⟶ _) ≫ inrX p i = _
      rw [hu,zero_comp,add_zero]
    · rw [chainConeMapOfHomotopy_inr,chainConeMap_inr,hv]
  let q := Classical.choose (coneSplitMonoQuotientMap_equiv S)
  have hq := Classical.choose_spec (coneSplitMonoQuotientMap_equiv S)
  let z := coneSplitEpiKernelEquiv P
  let E := (q.symm.trans e).trans z.symm
  have hc : Homotopy E.hom (q.inv ≫ (q.hom ≫ g ≫ z.hom) ≫ z.inv) := by
    change Homotopy ((q.inv ≫ e.hom) ≫ z.inv) _
    rw [he,hq]
    let C := gluingPairConeHomotopy S P h g T h₁ h₂ h₃
    exact ((C.compLeft q.inv).compRight z.inv).trans (Homotopy.ofEq (Category.assoc _ _ _))
  have hg : Homotopy (q.inv ≫ (q.hom ≫ g ≫ z.hom) ≫ z.inv) g := by
    let H₁ : Homotopy ((q.hom ≫ g ≫ z.hom) ≫ z.inv) (q.hom ≫ g) :=
      (Homotopy.ofEq (by simp only [Category.assoc])).trans
        (z.homotopyHomInvId.compLeftId (q.hom ≫ g))
    exact (H₁.compLeft q.inv).trans ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans
      (q.homotopyInvHomId.compRightId g))
  exact ⟨E.copy (hc.trans hg),rfl⟩

end ChainComparison

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {L Y R : ProjectiveChain (C := C)} {f : L ⟶ Y} {p : Y ⟶ R}
    (S : DegreewiseSplit f p) {n : ℤ} (r : RelativeSymmetricStructure d f n)

def relativeQuotientPoincareMap : projectiveDualChain d n Y ⟶ R :=
  relativeStructureChainMap d r≫coneSplitMonoQuotientMap S

theorem relativeQuotientPoincareMap_component (i : ℤ) :
    (relativeQuotientPoincareMap d S r).f i =
      r.leading ⟨(n-i,i),by dsimp; omega⟩≫p.f i := by
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change j+1=i; dsimp [j]; omega
  let θ : (projectiveDualChain d n Y).X i ⟶ L.X j :=
    orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i)) ≫
      r.boundaryStructure.leading ⟨(n-i,j),by dsimp [j]; omega⟩)
  let η : (projectiveDualChain d n Y).X i ⟶ Y.X i :=
    r.leading ⟨(n-i,i),by dsimp; omega⟩
  let I : L.X j ⟶ (homotopyCofiber f).X i := inlX f j i hij
  let J : Y.X i ⟶ (homotopyCofiber f).X i := inrX f i
  let P : (homotopyCofiber f).X i ⟶ R.X i := (coneSplitMonoQuotientMap S).f i
  have hI : I ≫ P = 0 := coneSplitMonoQuotientMap_inl S hij
  have hJ : J ≫ P = p.f i := coneSplitMonoQuotientMap_inr S i
  change (θ ≫ I + η ≫ J) ≫ P = η ≫ p.f i
  rw [add_comp,Category.assoc,Category.assoc,hI,hJ,comp_zero,zero_add]

theorem relativeQuotientPoincareMap_equiv
    (h : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r)) :
    HomologicalComplex.homotopyEquivalences _ _ (relativeQuotientPoincareMap d S r) := by
  let e := Classical.choose h
  have he := Classical.choose_spec h
  let b := Classical.choose (coneSplitMonoQuotientMap_equiv S)
  have hb := Classical.choose_spec (coneSplitMonoQuotientMap_equiv S)
  exact ⟨e.trans b,by change e.hom≫b.hom=_; rw [he,hb]; rfl⟩

theorem relativeQuotientPoincareMap_reflects_equiv
    (h : HomologicalComplex.homotopyEquivalences _ _ (relativeQuotientPoincareMap d S r)) :
    HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨q,hq⟩ := coneSplitMonoQuotientMap_equiv S
  let e' := e.trans q.symm
  have h' : e'.hom = relativeStructureChainMap d r ≫ q.hom ≫ q.inv := by
    change e.hom ≫ q.inv = _
    rw [he,relativeQuotientPoincareMap,← hq,Category.assoc]
  let H : Homotopy e'.hom (relativeStructureChainMap d r) :=
    (Homotopy.ofEq h').trans (q.homotopyHomInvId.compLeftId _)
  exact ⟨e'.copy H,rfl⟩

def relativeLeadingComponent (m : Y ⟶ R) (i : ℤ) :
    (projectiveDualChain d n Y).X i ⟶ R.X i :=
  r.leading ⟨(n-i,i),by dsimp; omega⟩≫m.f i

omit [HasFiniteBiproducts C] in
theorem relativeLeadingComponent_defect (m : Y ⟶ R) (i : ℤ) :
    relativeLeadingComponent d r m i≫R.d i (i-1) -
      (projectiveDualChain d n Y).d i (i-1)≫relativeLeadingComponent d r m (i-1) =
      -(orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i))≫
        r.boundaryStructure.leading ⟨(n-i,i-1),by dsimp; omega⟩≫(f≫m).f (i-1))) := by
  have hh := relativeRightComponent_comm_transport d r (n-i) (i-1) (n-(i-1)) i
    (by omega) (by omega) (by omega)
  have h := congrArg (fun t => t≫m.f (i-1)) hh
  simp only [add_comp,Category.assoc,zsmul_comp] at h
  change (r.leading ⟨(n-i,i),by dsimp; omega⟩≫m.f i)≫R.d i (i-1) -
      (orientationSign (n-i+1) • projectiveAdjoint d (Y.d (n-(i-1)) (n-i)))≫
        (r.leading ⟨(n-(i-1),i-1),by dsimp; omega⟩≫m.f (i-1)) =
      -(orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i))≫
        r.boundaryStructure.leading ⟨(n-i,i-1),by dsimp; omega⟩≫f.f (i-1)≫m.f (i-1)))
  rw [Category.assoc,m.comm,← Category.assoc (r.leading _),zsmul_comp]
  simp only [Category.assoc] at h ⊢
  exact sub_eq_iff_eq_add.mpr (by rw [← h]; abel)

section BoundaryComplement

variable [HasZeroObject (Karoubi C)]
variable {U A Q M N : ProjectiveChain (C := C)}
    {u : U ⟶ Y} {q : Y ⟶ Q} {a : A ⟶ U} {l : N ⟶ M} {j : M ⟶ R}
    {w : ℤ} (r' : RelativeSymmetricStructure d f (w+1)) (s : RelativeSymmetricStructure d a w)
    (Sᵤ : DegreewiseSplit u q) (Sᵣ : DegreewiseSplit l j)
    {v : U ⟶ N} (Sₙ : DegreewiseSplit a v)

def shiftedRelativeQuotientMap : projectiveDualChain d (w+1) U ⟶ degreeShiftUp N :=
  -((dualDegreeShiftIso d w U).hom ≫ degreeShiftUpMap (relativeQuotientPoincareMap d Sₙ s))

omit [HasZeroObject (Karoubi C)] in
theorem shiftedRelativeQuotientMap_equiv
    (hs : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d s)) :
    HomologicalComplex.homotopyEquivalences _ _ (shiftedRelativeQuotientMap d s Sₙ) := by
  obtain ⟨e,he⟩ := relativeQuotientPoincareMap_equiv d Sₙ s hs
  let h := (HomotopyEquiv.ofIso (dualDegreeShiftIso d w U)).trans (degreeShiftUpHomotopyEquiv e)
  refine ⟨negChainHomotopyEquiv h,?_⟩
  change -((dualDegreeShiftIso d w U).hom ≫ degreeShiftUpMap e.hom) = _
  rw [he]
  rfl

omit [HasZeroObject (Karoubi C)] in
theorem shiftedRelativeQuotientMap_component (i : ℤ) :
    (shiftedRelativeQuotientMap d s Sₙ).f i =
      -(orientationSign (w+1-i+1) •
        (s.leading ⟨(w+1-i,i-1),by dsimp; omega⟩ ≫ v.f (i-1))) := by
  let b := i-1
  let c := w+1-i
  have hc : c=w-b := by dsimp [b,c]; omega
  have he (x y : ℤ) (h : x=w-y) :
      eqToHom (congrArg (fun t => projectiveDualObj d (U.X t)) h) ≫
        s.leading ⟨(w-y,y),by dsimp; omega⟩ = s.leading ⟨(x,y),by dsimp; omega⟩ := by
    subst x
    rw [eqToHom_refl,Category.id_comp]
  change -((dualDegreeShiftComponent d w U i).hom ≫ (relativeQuotientPoincareMap d Sₙ s).f b) = _
  rw [relativeQuotientPoincareMap_component]
  let e := eqToHom (congrArg (fun t => projectiveDualObj d (U.X t)) hc)
  let φ := s.leading ⟨(w-b,b),by dsimp; omega⟩
  change -(((orientationSign (w+1-i+1) • 𝟙 (projectiveDualObj d (U.X c))) ≫ e) ≫ φ ≫ v.f b) = _
  rw [zsmul_comp,Category.id_comp,zsmul_comp,← Category.assoc e φ,he c b hc]

include S Sᵤ Sᵣ in
theorem relativeComplementHomotopyEquivalence
    (m : Y ⟶ M) (hp : m ≫ j = p)
    (hδ : ∀ i : ℤ,
      relativeLeadingComponent d r' m i ≫ M.d i (i-1) -
        (projectiveDualChain d (w+1) Y).d i (i-1) ≫ relativeLeadingComponent d r' m (i-1) =
      (projectiveDualChainMap d (w+1) u).f i ≫ (shiftedRelativeQuotientMap d s Sₙ).f i ≫ l.f (i-1))
    (hr : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r'))
    (hs : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d s)) :
    ∃ φ : projectiveDualChain d (w+1) Q ⟶ M,
      (∀ i, φ.f i = (projectiveDualChainMap d (w+1) q).f i ≫ relativeLeadingComponent d r' m i) ∧
      HomologicalComplex.homotopyEquivalences _ _ φ := by
  let D := projectiveDualChainMap d (w+1) q
  let E := projectiveDualChainMap d (w+1) u
  let B := relativeQuotientPoincareMap d S r'
  let DS := dualDegreewiseSplit d Sᵤ (w+1)
  let T₀ := relativeLeadingComponent d r' m
  let G := shiftedRelativeQuotientMap d s Sₙ
  let φ : projectiveDualChain d (w+1) Q ⟶ M := {
    f i := D.f i ≫ T₀ i
    comm' i l hij := by
      have hl : l=i-1 := by change l+1=i at hij; omega
      subst l
      change (D.f i ≫ T₀ i) ≫ M.d i (i-1) =
        (projectiveDualChain d (w+1) Q).d i (i-1) ≫ D.f (i-1) ≫ T₀ (i-1)
      rw [Category.assoc,← D.comm_assoc]
      apply sub_eq_zero.mp
      rw [← comp_sub,hδ,← Category.assoc (D.f i) (E.f i),DS.inclusion_projection,zero_comp] }
  have h₂ (i : ℤ) : T₀ i ≫ j.f i = B.f i := by
    let η : projectiveDualObj d (Y.X (w+1-i)) ⟶ Y.X i :=
      r'.leading ⟨(w+1-i,i),by dsimp; omega⟩
    change (η ≫ m.f i) ≫ j.f i = B.f i
    have h := congrArg (fun f : Y ⟶ R => f.f i) hp
    exact (Category.assoc η (m.f i) (j.f i)).trans
      ((congrArg (fun t : Y.X i ⟶ R.X i => η ≫ t) h).trans
        (relativeQuotientPoincareMap_component d S r' i).symm)
  have h : D ≫ B = φ ≫ j := by
    apply HomologicalComplex.Hom.ext
    funext i
    change D.f i ≫ B.f i = (D.f i ≫ T₀ i) ≫ j.f i
    rw [Category.assoc,h₂]
  exact ⟨φ,fun _ => rfl,
    gluingPair_homotopyEquivalence DS Sᵣ h G T₀ (fun _ => rfl) h₂ hδ
      (relativeQuotientPoincareMap_equiv d S r' hr) (shiftedRelativeQuotientMap_equiv d s Sₙ hs)⟩

include S Sᵤ Sᵣ Sₙ in
theorem relativeFaceComplementHomotopyEquivalence
    (c : U ⟶ L) (m : Y ⟶ M) (hu : c ≫ f = u) (hv : u ≫ m = v ≫ l) (hp : m ≫ j = p)
    (hb : ∀ t : GradingIndex w, r'.boundaryStructure.leading
      ⟨t.val,by have _ht := t.property; omega⟩ ≫ (f ≫ m).f t.val.2 =
      pushPairing d c w s.leading t ≫ (f ≫ m).f t.val.2)
    (hr : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r'))
    (hs : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d s)) :
    ∃ φ : projectiveDualChain d (w+1) Q ⟶ M,
      (∀ i, φ.f i = (projectiveDualChainMap d (w+1) q).f i ≫ relativeLeadingComponent d r' m i) ∧
      HomologicalComplex.homotopyEquivalences _ _ φ := by
  refine relativeComplementHomotopyEquivalence d S r' s Sᵤ Sᵣ Sₙ m hp (fun i => ?_) hr hs
  let t : GradingIndex w := ⟨(w+1-i,i-1),by dsimp; omega⟩
  have hleft : projectiveAdjoint d (f.f t.val.1) ≫ projectiveAdjoint d (c.f t.val.1) =
      projectiveAdjoint d (u.f t.val.1) := by
    rw [← projectiveAdjoint_comp]
    exact congrArg (projectiveAdjoint d) (congrArg (fun F : U ⟶ Y => F.f t.val.1) hu)
  have hright : c.f t.val.2 ≫ (f ≫ m).f t.val.2 = v.f t.val.2 ≫ l.f t.val.2 :=
    congrArg (fun F : U ⟶ M => F.f t.val.2) ((Category.assoc c f m).symm.trans
      ((congrArg (fun g => g ≫ m) hu).trans hv))
  rw [relativeLeadingComponent_defect,shiftedRelativeQuotientMap_component,hb t]
  change -(orientationSign (w+1-i+1) •
    (projectiveAdjoint d (f.f t.val.1) ≫
      (projectiveAdjoint d (c.f t.val.1) ≫ s.leading t ≫ c.f t.val.2) ≫ (f ≫ m).f t.val.2)) =
    projectiveAdjoint d (u.f t.val.1) ≫
      (-(orientationSign (w+1-i+1) • (s.leading t ≫ v.f t.val.2))) ≫ l.f t.val.2
  simp only [Category.assoc,comp_neg,neg_comp,comp_zsmul,zsmul_comp]
  rw [← Category.assoc (projectiveAdjoint d (f.f t.val.1)) (projectiveAdjoint d (c.f t.val.1)),
    hleft,hright]

end BoundaryComplement

section RelativeGluing

variable [HasZeroObject (Karoubi C)]

include S in
theorem relativeGluing_homotopyEquivalence
    {Y₁ Y₂ B₂ Q M R₂ : ProjectiveChain (C:=C)}
    {j₁ : Y₁ ⟶ Y} {j₂ : Y₂ ⟶ Y} {q : Y ⟶ Q} {q₁ : Y₁ ⟶ Q}
    {g : M ⟶ R} {b : R ⟶ R₂} {p₁ : Y₁ ⟶ M} {p₂ : Y₂ ⟶ R₂}
    {f₂ : B₂ ⟶ Y₂} (Sy : DegreewiseSplit j₂ q) (Sr : DegreewiseSplit g b)
    (S₂ : DegreewiseSplit f₂ p₂) (r₂ : RelativeSymmetricStructure d f₂ n)
    (θ₁ : GradedPairing d Y₁ n) (e₁ : HomotopyEquiv (projectiveDualChain d n Q) M)
    (h₁ : ∀ i, e₁.hom.f i = (projectiveDualChainMap d n q₁).f i ≫
      θ₁ ⟨(n-i,i),by dsimp; omega⟩ ≫ p₁.f i)
    (h₂ : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r₂))
    (hq : j₁ ≫ q = q₁) (hp₁ : j₁ ≫ p = p₁ ≫ g) (hp₂ : j₂ ≫ p ≫ b = p₂)
    (hθ : r.leading = pushPairing d j₁ n θ₁ + pushPairing d j₂ n r₂.leading) :
    HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r) := by
  obtain ⟨e₂,he₂⟩ := relativeQuotientPoincareMap_equiv d S₂ r₂ h₂
  let F := relativeQuotientPoincareMap d S r
  let Dq := projectiveDualChainMap d n q
  let DJ := projectiveDualChainMap d n j₂
  have hp₀ (i : ℤ) : j₁.f i ≫ p.f i ≫ b.f i = 0 := by
    have h := congrArg (fun f : Y₁ ⟶ R => f.f i) hp₁
    change j₁.f i ≫ p.f i = p₁.f i ≫ g.f i at h
    rw [← Category.assoc,h,Category.assoc,Sr.inclusion_projection,comp_zero]
  have hl : e₁.hom ≫ g = Dq ≫ F := by
    apply HomologicalComplex.Hom.ext
    funext i
    let a := n-i
    let t : GradingIndex n := ⟨(a,i),by dsimp [a]; omega⟩
    have hq' : j₁.f a ≫ q.f a = q₁.f a := congrArg (fun f : Y₁ ⟶ Q => f.f a) hq
    have hp' : j₁.f i ≫ p.f i = p₁.f i ≫ g.f i := congrArg (fun f : Y₁ ⟶ R => f.f i) hp₁
    change e₁.hom.f i ≫ g.f i = projectiveAdjoint d (q.f a) ≫ F.f i
    rw [h₁ i,relativeQuotientPoincareMap_component d S r i,hθ]
    change (projectiveAdjoint d (q₁.f a) ≫ θ₁ t ≫ p₁.f i) ≫ g.f i =
      projectiveAdjoint d (q.f a) ≫
        (projectiveAdjoint d (j₁.f a) ≫ θ₁ t ≫ j₁.f i +
          projectiveAdjoint d (j₂.f a) ≫ r₂.leading t ≫ j₂.f i) ≫ p.f i
    simp only [Category.assoc,add_comp,comp_add]
    rw [← Category.assoc (projectiveAdjoint d (q.f a)) (projectiveAdjoint d (j₁.f a)),
      ← projectiveAdjoint_comp,hq',
      ← Category.assoc (projectiveAdjoint d (q.f a)) (projectiveAdjoint d (j₂.f a)),
      ← projectiveAdjoint_comp,Sy.inclusion_projection,projectiveAdjoint_zero,zero_comp,add_zero,hp']
  have hr : F ≫ b = DJ ≫ e₂.hom := by
    apply HomologicalComplex.Hom.ext
    funext i
    let a := n-i
    let t : GradingIndex n := ⟨(a,i),by dsimp [a]; omega⟩
    have hp' : j₂.f i ≫ p.f i ≫ b.f i = p₂.f i := congrArg (fun f : Y₂ ⟶ R₂ => f.f i) hp₂
    change F.f i ≫ b.f i = projectiveAdjoint d (j₂.f a) ≫ e₂.hom.f i
    rw [he₂,relativeQuotientPoincareMap_component d S r i,relativeQuotientPoincareMap_component d S₂ r₂ i,hθ]
    change ((projectiveAdjoint d (j₁.f a) ≫ θ₁ t ≫ j₁.f i +
      projectiveAdjoint d (j₂.f a) ≫ r₂.leading t ≫ j₂.f i) ≫ p.f i) ≫ b.f i =
      projectiveAdjoint d (j₂.f a) ≫ r₂.leading t ≫ p₂.f i
    simp only [add_comp,Category.assoc,hp₀ i,hp',comp_zero,zero_add]
  apply relativeQuotientPoincareMap_reflects_equiv d S r
  exact ⟨splitMiddleHomotopyEquiv (dualDegreewiseSplit d Sy n) Sr e₁ F e₂ hl hr,rfl⟩

end RelativeGluing

section RelativeBoundary

variable [HasZeroObject (Karoubi C)]

def relativeDualQuotientLeadingMap (S : DegreewiseSplit f p) (r : RelativeSymmetricStructure d f n) :
    projectiveDualChain d n R ⟶ Y where
  f i := (projectiveDualChainMap d n p).f i ≫ relativeLeadingComponent d r (𝟙 Y) i
  comm' i j h := by
    have hj : j=i-1 := by change j+1=i at h; omega
    subst j
    let D := projectiveDualChainMap d n p
    change (D.f i ≫ relativeLeadingComponent d r (𝟙 Y) i) ≫ Y.d i (i-1) =
      (projectiveDualChain d n R).d i (i-1) ≫ D.f (i-1) ≫ relativeLeadingComponent d r (𝟙 Y) (i-1)
    rw [Category.assoc,← D.comm_assoc]
    apply sub_eq_zero.mp
    rw [← comp_sub,relativeLeadingComponent_defect]
    change projectiveAdjoint d (p.f (n-i)) ≫
      (-(orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i)) ≫
        r.boundaryStructure.leading ⟨(n-i,i-1),by dsimp; omega⟩ ≫ (f ≫ 𝟙 Y).f (i-1)))) = 0
    rw [comp_neg,comp_zsmul,← Category.assoc (projectiveAdjoint d (p.f (n-i))),
      ← projectiveAdjoint_comp,S.inclusion_projection,
      projectiveAdjoint_zero,zero_comp,smul_zero,neg_zero]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem relativeDualQuotientLeadingMap_component (r : RelativeSymmetricStructure d f n) (i : ℤ) :
    (relativeDualQuotientLeadingMap d S r).f i =
      (projectiveDualChainMap d n p).f i ≫ r.leading ⟨(n-i,i),by dsimp; omega⟩ := by
  let t : GradingIndex n := ⟨(n-i,i),by dsimp; omega⟩
  exact congrArg (fun q => projectiveAdjoint d (p.f (n-i)) ≫ q) (Category.comp_id (r.leading t))

end RelativeBoundary

section SplitDouble

abbrev projectiveDoubleLeft (p : Y ⟶ R) : Y ⟶ binaryChain R Y :=
  p ≫ binaryChainInl R Y + binaryChainInr R Y

include S in
theorem projectiveDouble_condition : f ≫ projectiveDoubleLeft p = f ≫ binaryChainInr R Y := by
  have h : f ≫ p = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact S.inclusion_projection i
  rw [projectiveDoubleLeft,comp_add,← Category.assoc,h,zero_comp,zero_add]

abbrev projectiveDoubleCocone (S : DegreewiseSplit f p) : PushoutCocone f f :=
  PushoutCocone.mk (projectiveDoubleLeft p) (binaryChainInr R Y) (projectiveDouble_condition S)

def projectiveDoubleCocone_isColimit : IsColimit (projectiveDoubleCocone S) := by
  let coker := splitChainQuotient_isCokernel ⟨R,p,S⟩
  let c' (T : PushoutCocone f f) : CokernelCofork f :=
    CokernelCofork.ofπ (T.inl-T.inr) (by rw [comp_sub,T.condition,sub_self])
  let h (T : PushoutCocone f f) := coker.desc (c' T)
  have hf (T : PushoutCocone f f) : p ≫ h T = T.inl-T.inr :=
    coker.fac (c' T) WalkingParallelPair.one
  refine PushoutCocone.isColimitAux (projectiveDoubleCocone S)
    (fun T => binaryChainDesc (h T) T.inr) ?_ ?_ ?_
  · intro T
    change (p ≫ binaryChainInl R Y + binaryChainInr R Y) ≫ binaryChainDesc (h T) T.inr = T.inl
    rw [add_comp,Category.assoc,binaryChainInl_desc,binaryChainInr_desc,hf,sub_add_cancel]
  · intro T
    exact binaryChainInr_desc _ _
  · intro T z hz
    have hL : projectiveDoubleLeft p ≫ z = T.inl := hz WalkingSpan.left
    have hR : binaryChainInr R Y ≫ z = T.inr := hz WalkingSpan.right
    apply binaryChain_hom_ext
    · apply Cofork.IsColimit.hom_ext coker
      change p ≫ binaryChainInl R Y ≫ z = p ≫ binaryChainInl R Y ≫ binaryChainDesc (h T) T.inr
      rw [binaryChainInl_desc,hf]
      rw [projectiveDoubleLeft,add_comp,Category.assoc,hR] at hL
      exact eq_sub_of_add_eq hL
    · exact hR.trans (binaryChainInr_desc _ _).symm

def projectiveDoublePairing (r : RelativeSymmetricStructure d f n) :
    QuasiSymmetricStructure d (binaryChain R Y) n :=
  quasiSymmetricPush d (projectiveDoubleLeft p) n (quasiOfRelative d r) -
    quasiSymmetricPush d (binaryChainInr R Y) n (quasiOfRelative d r)

include S in
theorem projectiveDoublePairing_boundary (r : RelativeSymmetricStructure d f n) :
    quasiSymmetricBoundary d (binaryChain R Y) n (projectiveDoublePairing (p:=p) d r) = 0 := by
  change quasiSymmetricDifferential d (binaryChain R Y) n (projectiveDoublePairing (p:=p) d r) = 0
  rw [projectiveDoublePairing,map_sub]
  change quasiSymmetricBoundary d _ n (quasiSymmetricPush d (projectiveDoubleLeft p) n (quasiOfRelative d r)) -
    quasiSymmetricBoundary d _ n (quasiSymmetricPush d (binaryChainInr R Y) n (quasiOfRelative d r)) = 0
  rw [quasiSymmetricBoundary_push,quasiSymmetricBoundary_push,quasiSymmetricBoundary_ofRelative,
    ← quasiSymmetricPush_comp,← quasiSymmetricPush_comp,projectiveDouble_condition S,sub_self]

theorem projectiveDoubleLeft_fold :
    projectiveDoubleLeft p ≫ binaryChainSnd R Y = 𝟙 Y := by
  unfold projectiveDoubleLeft
  rw [add_comp,Category.assoc,binaryChainInl_snd,comp_zero,binaryChainInr_snd,zero_add]

def projectiveDoubleBoundary (S : DegreewiseSplit f p) (r : RelativeSymmetricStructure d f n) :
    SymmetricStructure d (binaryChain R Y) n :=
  symmetricOfQuasi d (projectiveDoublePairing (p:=p) d r) (projectiveDoublePairing_boundary d S r)

theorem projectiveDoubleBoundary_push_fold (S : DegreewiseSplit f p) (r : RelativeSymmetricStructure d f n)
    {m : ℤ} (h : n=m) :
    quasiSymmetricPush d (binaryChainSnd R Y) m
      (quasiOfSymmetric d (cast (congrArg (SymmetricStructure d (binaryChain R Y)) h)
        (projectiveDoubleBoundary d S r))) = 0 := by
  subst m
  change quasiSymmetricPush d (binaryChainSnd R Y) n (projectiveDoublePairing (p:=p) d r) = 0
  rw [projectiveDoublePairing,map_sub,← quasiSymmetricPush_comp,← quasiSymmetricPush_comp,
    projectiveDoubleLeft_fold,binaryChainInr_snd,sub_self]

def projectiveDoubleRelativeStructure (S : DegreewiseSplit f p) (r : RelativeSymmetricStructure d f n) :
    RelativeSymmetricStructure d (binaryChainSnd R Y) (n+1) :=
  relativeOfQuasi d (binaryChain R Y) (binaryChainSnd R Y) (n+1)
    (cast (congrArg (SymmetricStructure d (binaryChain R Y)) (by omega : n=(n+1)-1))
      (projectiveDoubleBoundary d S r)) 0
    ((quasiSymmetricBoundary_zero d Y (n+1)).trans
      (projectiveDoubleBoundary_push_fold d S r (by omega)).symm)

theorem projectiveDoubleRelative_leading (r : RelativeSymmetricStructure d f n) :
    (projectiveDoubleRelativeStructure d S r).leading = 0 := rfl

theorem projectiveDoubleRelative_boundaryLeading (r : RelativeSymmetricStructure d f n)
    (t : GradingIndex ((n+1)-1)) :
    (projectiveDoubleRelativeStructure d S r).boundaryStructure.leading t =
      (pushPairing d (projectiveDoubleLeft p) n r.leading -
       pushPairing d (binaryChainInr R Y) n r.leading)
        ⟨t.val,by have _ht := t.property; omega⟩ := by
  change (cast (congrArg (SymmetricStructure d (binaryChain R Y)) (by omega : n=(n+1)-1))
    (projectiveDoubleBoundary d S r)).leading t = _
  rw [castSymmetricStructure_leading d (show n=(n+1)-1 by omega)]
  rfl

theorem projectiveDoubleLeading_fold_component (r : RelativeSymmetricStructure d f n)
    (t : GradingIndex n) :
    projectiveAdjoint d ((binaryChainSnd R Y).f t.val.1) ≫
      (pushPairing d (projectiveDoubleLeft p) n r.leading -
        pushPairing d (binaryChainInr R Y) n r.leading) t =
      r.leading t ≫ p.f t.val.2 ≫ (binaryChainInl R Y).f t.val.2 := by
  let a := t.val.1
  let b := t.val.2
  let F := binaryChainSnd R Y
  let l := projectiveDoubleLeft p
  let q := binaryChainInr R Y
  have hl : l.f a ≫ F.f a = 𝟙 _ := congrArg (fun k : Y ⟶ Y => k.f a) projectiveDoubleLeft_fold
  have hq : q.f a ≫ F.f a = 𝟙 _ := congrArg (fun k : Y ⟶ Y => k.f a) (binaryChainInr_snd R Y)
  have hb : l.f b = p.f b ≫ (binaryChainInl R Y).f b + q.f b := rfl
  change projectiveAdjoint d (F.f a) ≫
    (projectiveAdjoint d (l.f a) ≫ r.leading t ≫ l.f b -
      projectiveAdjoint d (q.f a) ≫ r.leading t ≫ q.f b) = _
  rw [comp_sub,← Category.assoc (projectiveAdjoint d (F.f a)) (projectiveAdjoint d (l.f a)),
    ← Category.assoc (projectiveAdjoint d (F.f a)) (projectiveAdjoint d (q.f a)),
    ← projectiveAdjoint_comp,← projectiveAdjoint_comp,hl,hq,projectiveAdjoint_id,
    Category.id_comp,Category.id_comp,← comp_sub,hb,add_sub_cancel_right]

variable [HasZeroObject (Karoubi C)]

theorem projectiveDoubleRelativeMap_factor (r : RelativeSymmetricStructure d f n) :
    relativeStructureChainMap d (projectiveDoubleRelativeStructure d S r) =
      (-(shiftedRelativeQuotientMap d r S)) ≫
        (coneSplitEpiKernelEquiv (binaryFirstSplitting R Y)).hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  let a := n+1-i
  let F := binaryChainSnd R Y
  have h : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  let t : GradingIndex n := ⟨(a,j),by dsimp [a,j]; omega⟩
  change (projectiveDoubleRelativeStructure d S r).relativeComponent d i =
    (-(shiftedRelativeQuotientMap d r S).f i) ≫
      (coneSplitEpiKernelEquiv (binaryFirstSplitting R Y)).hom.f i
  rw [coneSplitEpiKernelEquiv_component _ i j h,shiftedRelativeQuotientMap_component]
  change (projectiveDoubleRelativeStructure d S r).relativeComponent d i =
    (-(-(orientationSign (n+1-i+1) • (r.leading t ≫ p.f j)))) ≫
      eqToHom (rfl : R.X j=R.X j) ≫ (binaryChainInl R Y).f j ≫ inlX F j i h
  rw [neg_neg]
  rw [eqToHom_refl,Category.id_comp]
  unfold RelativeSymmetricStructure.relativeComponent
  rw [projectiveDoubleRelative_leading,projectiveDoubleRelative_boundaryLeading]
  change (orientationSign (n+1-i+1) • (projectiveAdjoint d (F.f a) ≫
      (pushPairing d (projectiveDoubleLeft p) n r.leading -
        pushPairing d (binaryChainInr R Y) n r.leading) t)) ≫ inlX F j i h +
        (0 : projectiveDualObj d (Y.X a) ⟶ Y.X i) ≫ inrX F i =
    (orientationSign (n+1-i+1) • (r.leading t ≫ p.f j)) ≫
      (binaryChainInl R Y).f j ≫ inlX F j i h
  have hF : projectiveAdjoint d (F.f a) ≫
      (pushPairing d (projectiveDoubleLeft p) n r.leading -
        pushPairing d (binaryChainInr R Y) n r.leading) t =
      r.leading t ≫ p.f j ≫ (binaryChainInl R Y).f j :=
    projectiveDoubleLeading_fold_component d r t
  rw [zero_comp,add_zero,hF]
  simp only [zsmul_comp,Category.assoc]

theorem projectiveDoubleRelative_homotopyEquivalence (r : RelativeSymmetricStructure d f n)
    (hr : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r)) :
    HomologicalComplex.homotopyEquivalences _ _
      (relativeStructureChainMap d (projectiveDoubleRelativeStructure d S r)) := by
  obtain ⟨h,he⟩ := shiftedRelativeQuotientMap_equiv d r S hr
  refine ⟨(negChainHomotopyEquiv h).trans
      (coneSplitEpiKernelEquiv (binaryFirstSplitting R Y)),?_⟩
  change (-h.hom) ≫ (coneSplitEpiKernelEquiv (binaryFirstSplitting R Y)).hom = _
  rw [he,projectiveDoubleRelativeMap_factor]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
private theorem gradedPairingDoubleDualComponent {X : ProjectiveChain (C:=C)}
    (s : GradedPairing d X n) (i : ℤ) :
    projectiveAdjoint d (s ⟨(n-(n-i),n-i),by dsimp; omega⟩) ≫
      (projectiveDoubleDualIso d n X).hom.f i = gradedTranspose d X n s ⟨(n-i,i),by dsimp; omega⟩ := by
  let a := n-(n-i)
  have ha : a=i := by dsimp [a]; omega
  change projectiveAdjoint d (s ⟨(a,n-i),by dsimp [a]; omega⟩) ≫
      (eqToHom (doubleDualObjectEq d n i X) ≫ (orientationSign (i*(n-i)) • 𝟙 _)) =
    orientationSign ((n-i)*i) • pairingTranspose d (s ⟨(i,n-i),by dsimp; omega⟩)
  have hd : eqToHom (doubleDualObjectEq d n i X) =
      eqToHom (projectiveDualObj_dual d (X.X a)) ≫ eqToHom (congrArg X.X ha) :=
    (congrArg eqToHom (Subsingleton.elim _ _)).trans (eqToHom_trans _ _).symm
  have hp (b : ℤ) (e : b=i) : pairingTranspose d
      (s ⟨(b,n-i),by omega⟩) ≫ eqToHom (congrArg X.X e) =
      pairingTranspose d (s ⟨(i,n-i),by dsimp; omega⟩) := by
    subst b
    rw [eqToHom_refl,Category.comp_id]
  rw [comp_zsmul,comp_zsmul,Category.comp_id,mul_comm i (n-i),hd,
    ← Category.assoc,projectiveAdjoint_pairingTranspose,hp a ha]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem pairingHomotopyComponent_boundary {X : ProjectiveChain (C:=C)}
    (s : GradedPairing d X (n+1)) (i : ℤ) :
    (orientationSign (n-i+1) • projectiveAdjoint d (X.d (n-(i-1)) (n-i))) ≫
        pairingHomotopyComponent d X n s (i-1) i +
      pairingHomotopyComponent d X n s i (i+1) ≫ X.d (i+1) i =
    pairingBoundary d X (n+1) s ⟨(n-i,i),by dsimp; omega⟩ := by
  unfold pairingHomotopyComponent
  rw [dite_eq_left (show i=i-1+1 by omega),dite_eq_left rfl,zsmul_comp,comp_zsmul,smul_smul]
  have hs : orientationSign (n-i+1) * orientationSign (n-(i-1)) = 1 := by
    rw [show n-(i-1)=n-i+1 by omega,orientationSign_sq]
  rw [hs,one_smul,zsmul_comp]
  let F (a : {a : ℤ // a+i=n+1}) : projectiveDualObj d (X.X (n-i)) ⟶ X.X i :=
    projectiveAdjoint d (X.d a.val (n-i)) ≫ s ⟨(a.val,i),a.property⟩
  have he : (⟨n-(i-1),by omega⟩ : {a : ℤ // a+i=n+1}) = ⟨n-i+1,by omega⟩ := by
    apply Subtype.ext
    dsimp
    omega
  exact congrArg (fun (x : projectiveDualObj d (X.X (n-i)) ⟶ X.X i) => x + orientationSign (n-i) •
    (s ⟨(n-i,i+1),by dsimp; omega⟩ ≫ X.d (i+1) i)) (congrArg F he)

omit [HasZeroObject (Karoubi C)] in
theorem relativeDualQuotientLeadingMap_dualComponent (r : RelativeSymmetricStructure d f n) (i : ℤ) :
    (projectiveDualChainMap d n (relativeQuotientPoincareMap d S r) ≫ (projectiveDoubleDualIso d n Y).hom).f i =
      (projectiveDualChainMap d n p).f i ≫ gradedTranspose d Y n r.leading ⟨(n-i,i),by dsimp; omega⟩ := by
  change projectiveAdjoint d ((relativeQuotientPoincareMap d S r).f (n-i)) ≫
    (projectiveDoubleDualIso d n Y).hom.f i = _
  let θ : (projectiveDualChain d n Y).X (n-i) ⟶ Y.X (n-i) :=
    r.leading ⟨(n-(n-i),n-i),by dsimp; omega⟩
  have hθ : (relativeQuotientPoincareMap d S r).f (n-i) = θ ≫ p.f (n-i) :=
    relativeQuotientPoincareMap_component d S r (n-i)
  rw [hθ,projectiveAdjoint_comp]
  exact (Category.assoc (projectiveAdjoint d (p.f (n-i))) (projectiveAdjoint d θ) _).trans
    (congrArg (fun v => (projectiveDualChainMap d n p).f i ≫ v)
      (gradedPairingDoubleDualComponent d r.leading i))

def relativeDualQuotientLeadingMap_dualHomotopy (r : RelativeSymmetricStructure d f n) :
    Homotopy (projectiveDualChainMap d n (relativeQuotientPoincareMap d S r) ≫
      (projectiveDoubleDualIso d n Y).hom) (relativeDualQuotientLeadingMap d S r) where
  hom i j := (projectiveDualChainMap d n p).f i ≫ pairingHomotopyComponent d Y n (r.higher 0) i j
  zero i j hij := by
    unfold pairingHomotopyComponent
    change ¬ i+1=j at hij
    rw [dite_eq_right (fun h => hij h.symm)]
    change projectiveAdjoint d (p.f (n-i)) ≫ (0 : projectiveDualObj d (Y.X (n-i)) ⟶ Y.X j) = 0
    exact comp_zero
  comm i := by
    have hd₁ : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    have hd₂ : (ComplexShape.down ℤ).Rel (i+1) i := rfl
    let D := projectiveDualChainMap d n p
    let η := r.higher 0
    let t : GradingIndex n := ⟨(n-i,i),by dsimp; omega⟩
    let dp (j : ℤ) := projectiveAdjoint d (p.f (n-j))
    let dr := orientationSign (n-i+1) • projectiveAdjoint d (R.d (n-(i-1)) (n-i))
    let dy := orientationSign (n-i+1) • projectiveAdjoint d (Y.d (n-(i-1)) (n-i))
    have hD : dr ≫ dp (i-1) = dp i ≫ dy := (D.comm i (i-1)).symm
    rw [dNext_eq (C := projectiveDualChain d n R) (D := Y) _ hd₁,
      prevD_eq (C := projectiveDualChain d n R) (D := Y) _ hd₂,
      relativeDualQuotientLeadingMap_component d S r i,relativeDualQuotientLeadingMap_dualComponent d S r i]
    change dp i ≫ gradedTranspose d Y n r.leading t =
      dr ≫ dp (i-1) ≫ pairingHomotopyComponent d Y n η (i-1) i +
        (dp i ≫ pairingHomotopyComponent d Y n η i (i+1)) ≫ Y.d (i+1) i + dp i ≫ r.leading t
    rw [← Category.assoc dr,hD,Category.assoc (dp i),Category.assoc (dp i),← comp_add,← comp_add]
    rw [show dy ≫ pairingHomotopyComponent d Y n η (i-1) i +
        pairingHomotopyComponent d Y n η i (i+1) ≫ Y.d (i+1) i =
        pairingBoundary d Y (n+1) η ⟨t.val,by have ht := t.property; omega⟩ from
      pairingHomotopyComponent_boundary d η i]
    have h := r.firstBoundary t
    rw [h,comp_add,comp_add,comp_neg,comp_sub]
    have hz : dp i ≫ (pushPairing d f (n-1+1) (r.boundaryStructure.higher 0))
        ⟨t.val,by have ht := t.property; omega⟩ = 0 := by
      change projectiveAdjoint d (p.f (n-i)) ≫
        (projectiveAdjoint d (f.f (n-i)) ≫ r.boundaryStructure.higher 0
          ⟨t.val,by have ht := t.property; omega⟩ ≫ f.f i) = 0
      rw [← Category.assoc,← projectiveAdjoint_comp,S.inclusion_projection,projectiveAdjoint_zero,zero_comp]
    rw [hz]
    abel

omit [HasZeroObject (Karoubi C)] in
theorem relativeDualQuotientLeadingMap_equiv (r : RelativeSymmetricStructure d f n)
    (hr : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r)) :
    HomologicalComplex.homotopyEquivalences _ _ (relativeDualQuotientLeadingMap d S r) := by
  obtain ⟨e,he⟩ := relativeQuotientPoincareMap_equiv d S r hr
  let t := (projectiveDualChainHomotopyEquiv d n e).trans
    (HomotopyEquiv.ofIso (projectiveDoubleDualIso d n Y))
  have H : Homotopy t.hom (relativeDualQuotientLeadingMap d S r) := by
    change Homotopy (projectiveDualChainMap d n e.hom ≫ (projectiveDoubleDualIso d n Y).hom) _
    rw [he]
    exact relativeDualQuotientLeadingMap_dualHomotopy d S r
  exact ⟨t.copy H,rfl⟩

include S in
theorem relativeBoundary_homotopyEquivalence (r : RelativeSymmetricStructure d f (n+1))
    (hr : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r)) :
    HomologicalComplex.homotopyEquivalences _ _ (r.boundaryStructure.chainMap d) := by
  let b := relativeQuotientPoincareMap d S r
  let a := relativeDualQuotientLeadingMap d S r
  let T := relativeLeadingComponent d r (𝟙 Y)
  let Dp := projectiveDualChainMap d (n+1) p
  let Df := projectiveDualChainMap d (n+1) f
  let e : (n+1)-1=n := by omega
  let σ := cast (congrArg (SymmetricStructure d L) e) r.boundaryStructure
  let P := σ.chainMap d
  let I := dualDegreeShiftIso d n L
  let g := -(I.hom ≫ degreeShiftUpMap P)
  have ha (i : ℤ) : Dp.f i ≫ T i = a.f i := rfl
  have hb (i : ℤ) : T i ≫ p.f i = b.f i := by
    let t : GradingIndex (n+1) := ⟨(n+1-i,i),by dsimp; omega⟩
    change (r.leading t ≫ 𝟙 _) ≫ p.f i = b.f i
    exact (congrArg (fun q => q ≫ p.f i) (Category.comp_id (r.leading t))).trans
      (relativeQuotientPoincareMap_component d S r i).symm
  have h : Dp ≫ b = a ≫ p := by
    apply HomologicalComplex.Hom.ext
    funext i
    change Dp.f i ≫ b.f i = a.f i ≫ p.f i
    rw [← ha,Category.assoc,hb]
  have hg (i : ℤ) : g.f i =
      -(orientationSign (n+1-i+1) • r.boundaryStructure.leading
        ⟨(n+1-i,i-1),by dsimp; omega⟩) := by
    let j := i-1
    let w := n+1-i
    have hw : w=n-j := by dsimp [w,j]; omega
    have he (x y : ℤ) (hxy : x=n-y) :
        eqToHom (congrArg (fun t => projectiveDualObj d (L.X t)) hxy) ≫
          P.f y = r.boundaryStructure.leading ⟨(x,y),by dsimp; omega⟩ := by
      subst x
      rw [eqToHom_refl]
      change 𝟙 _ ≫ σ.leading ⟨(n-y,y),by dsimp; omega⟩ = _
      rw [Category.id_comp]
      exact castSymmetricStructure_leading d e r.boundaryStructure _
    let b : projectiveDualObj d (L.X (n-j)) ⟶ L.X j := P.f j
    let e' := eqToHom (congrArg (fun t => projectiveDualObj d (L.X t)) hw)
    let s := orientationSign (n+1-i+1)
    change -(((s • 𝟙 (projectiveDualObj d (L.X w))) ≫ e') ≫ b) = _
    have hB : ((s • 𝟙 (projectiveDualObj d (L.X w))) ≫ e') ≫ b = s • (e' ≫ b) := by
      rw [Category.assoc,zsmul_comp,Category.id_comp]
    exact congrArg (fun x => -x) (hB.trans (congrArg (s • ·) (he w j hw)))
  have hd (i : ℤ) : T i ≫ Y.d i (i-1) - (projectiveDualChain d (n+1) Y).d i (i-1) ≫ T (i-1) =
      Df.f i ≫ g.f i ≫ f.f (i-1) := by
    change relativeLeadingComponent d r (𝟙 Y) i ≫ Y.d i (i-1) -
      (projectiveDualChain d (n+1) Y).d i (i-1) ≫ relativeLeadingComponent d r (𝟙 Y) (i-1) = _
    rw [relativeLeadingComponent_defect,hg]
    change -(orientationSign (n+1-i+1) • (projectiveAdjoint d (f.f (n+1-i)) ≫
      r.boundaryStructure.leading ⟨(n+1-i,i-1),by dsimp; omega⟩ ≫ f.f (i-1) ≫ 𝟙 _)) =
      projectiveAdjoint d (f.f (n+1-i)) ≫
        (-(orientationSign (n+1-i+1) • r.boundaryStructure.leading ⟨(n+1-i,i-1),by dsimp; omega⟩)) ≫ f.f (i-1)
    simp only [Category.comp_id,neg_comp,zsmul_comp,comp_neg,comp_zsmul]
  obtain ⟨E,hE⟩ := gluingPair_connectionHomotopyEquivalence (dualDegreewiseSplit d S (n+1))
    S h g T ha hb hd (relativeDualQuotientLeadingMap_equiv d S r hr) (relativeQuotientPoincareMap_equiv d S r hr)
  let F := (HomotopyEquiv.ofIso I.symm).trans (negChainHomotopyEquiv E)
  have hF : F.hom = degreeShiftUpMap P := by
    change I.inv ≫ (-E.hom) = _
    rw [hE]
    change I.inv ≫ (-(-(I.hom ≫ degreeShiftUpMap P))) = _
    rw [neg_neg,Iso.inv_hom_id_assoc]
  have hcast (m : ℤ) (h : (n+1)-1=m) :
      HomologicalComplex.homotopyEquivalences _ _
        ((cast (congrArg (SymmetricStructure d L) h) r.boundaryStructure).chainMap d) →
      HomologicalComplex.homotopyEquivalences _ _ (r.boundaryStructure.chainMap d) := by
    subst m
    exact id
  exact hcast n e ⟨degreeShiftUp_reflectHomotopyEquiv P F hF,rfl⟩

include S in
theorem relativeNondegenerate_of_relativeEquivalence (r : RelativeSymmetricStructure d f (n+1))
    (hr : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r)) :
    relativeSymmetricNondegenerate d r := by
  obtain ⟨b,hb⟩ := relativeBoundary_homotopyEquivalence d S r hr
  obtain ⟨e,he⟩ := hr
  exact ⟨⟨b,hb⟩,⟨e,fun i => congrArg (fun v => v.f i) he⟩⟩

include S in
theorem relativeGluing_nondegenerate
    {Y₁ Y₂ B₁ B₂ U K Q M N R₁ R₂ : ProjectiveChain (C:=C)}
    {j₁ : Y₁ ⟶ Y} {j₂ : Y₂ ⟶ Y} {q : Y ⟶ Q} {q₁ : Y₁ ⟶ Q}
    {f₁ : B₁ ⟶ Y₁} {f₂ : B₂ ⟶ Y₂} {u : U ⟶ Y₁} {a : K ⟶ U}
    {p₁ : Y₁ ⟶ M} {v : U ⟶ N} {l : N ⟶ M} {b₁ : M ⟶ R₁} {q₂ : Y₁ ⟶ R₁}
    {g : M ⟶ R} {b₂ : R ⟶ R₂} {p₂ : Y₂ ⟶ R₂}
    (Sy : DegreewiseSplit j₂ q) (Sr : DegreewiseSplit g b₂) (Su : DegreewiseSplit u q₁)
    (S₁ : DegreewiseSplit f₁ q₂) (S₂ : DegreewiseSplit f₂ p₂)
    (Sa : DegreewiseSplit a v) (Sv : DegreewiseSplit l b₁)
    (r : RelativeSymmetricStructure d f (n+1))
    (r₁ : RelativeSymmetricStructure d f₁ (n+1)) (r₂ : RelativeSymmetricStructure d f₂ (n+1))
    (s : RelativeSymmetricStructure d a n) (c : U ⟶ B₁)
    (hu : c ≫ f₁ = u) (hv : u ≫ p₁ = v ≫ l) (hp : p₁ ≫ b₁ = q₂)
    (hb : ∀ t : GradingIndex n, r₁.boundaryStructure.leading
      ⟨t.val,by have _ht := t.property; omega⟩ ≫ (f₁ ≫ p₁).f t.val.2 =
      pushPairing d c n s.leading t ≫ (f₁ ≫ p₁).f t.val.2)
    (hr₁ : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r₁))
    (hr₂ : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r₂))
    (hs : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d s))
    (hq : j₁ ≫ q = q₁) (hp₁ : j₁ ≫ p = p₁ ≫ g) (hp₂ : j₂ ≫ p ≫ b₂ = p₂)
    (hθ : r.leading = pushPairing d j₁ (n+1) r₁.leading + pushPairing d j₂ (n+1) r₂.leading) :
    relativeSymmetricNondegenerate d r := by
  obtain ⟨φ,hφ,⟨e,he⟩⟩ := relativeFaceComplementHomotopyEquivalence d S₁ r₁ s Su Sv Sa c p₁
    hu hv hp hb hr₁ hs
  apply relativeNondegenerate_of_relativeEquivalence d S r
  refine relativeGluing_homotopyEquivalence d S r Sy Sr S₂ r₂ r₁.leading e (fun i => ?_) hr₂ hq hp₁ hp₂ hθ
  rw [he,hφ i]
  rfl

theorem projectiveDoubleCylinder_relative (r : RelativeSymmetricStructure d f n)
    (hr : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r)) :
    ∃ q : RelativeSymmetricStructure d (hornCylinderInclusion (binaryChainSnd R Y)) (n+1),
      q.boundaryStructure = (projectiveDoubleRelativeStructure d S r).boundaryStructure ∧
      relativeSymmetricNondegenerate d q := by
  let f := binaryChainSnd R Y
  let p := projectiveDoubleRelativeStructure d S r
  obtain ⟨q,hq,hpush,_⟩ := hornCylinder_relative_lift d f p
  have hE := relativeStructureEquivalence_of_equiv d (hornCylinderEquivalence f)
    (hornCylinderInclusion_projection f) p q hq (congrArg Prod.fst hpush)
    (projectiveDoubleRelative_homotopyEquivalence d S r hr)
  let Q := splitChainQuotient (hornCylinderInclusion f) (hornCylinderInclusion_split f)
  exact ⟨q,hq,relativeNondegenerate_of_relativeEquivalence d Q.split q hE⟩

include S in
omit [HasZeroObject (Karoubi C)] in
theorem projectiveDoubleCylinder_bounded (hY : boundedProjectiveChain Y) :
    boundedProjectiveChain (hornCylinder (binaryChainSnd R Y)) := by
  have hR : boundedProjectiveChain R := by
    obtain ⟨a,b,h⟩ := hY
    refine ⟨a,b,fun i hi => (IsZero.iff_id_eq_zero _).2 ?_⟩
    rw [← S.section_projection i,(h i hi).eq_of_tgt (S.sectionHom i) 0,zero_comp]
  exact hornCylinder_bounded (binaryChainSnd R Y) (binaryProjectiveChain_bounded hR hY) hY

end SplitDouble

section LowerInclusion

variable {I V : Type*} [PartialOrder I] [Fintype I]
    [Category V] [Preadditive V] [HasFiniteBiproducts V] [IsIdempotentComplete V]
    (F : I ⥤ ChainComplex V ℤ) (latch : ∀ x, LowerLatchingSplit F x)

omit [HasFiniteBiproducts V] [IsIdempotentComplete V] in
theorem chainComponentSplitComp {X Y Z : ChainComplex V ℤ} (p : X ⟶ Y) (q : Y ⟶ Z)
    (j : ℤ) (hp : IsSplitMono (p.f j)) (hq : IsSplitMono (q.f j)) :
    IsSplitMono ((p ≫ q).f j) := by
  obtain ⟨r⟩ := hp.exists_splitMono
  obtain ⟨s⟩ := hq.exists_splitMono
  refine ⟨⟨s.retraction ≫ r.retraction,?_⟩⟩
  change (p.f j ≫ q.f j) ≫ s.retraction ≫ r.retraction = 𝟙 _
  rw [Category.assoc,← Category.assoc (q.f j),s.id,Category.id_comp,r.id]

include latch in
private theorem existsSplitLowerInclusion {P Q : ObjectProperty I} (hP : lowerObjectProperty P)
    (hQ : lowerObjectProperty Q) (c : Cocone (P.ι ⋙ F)) (hc : IsColimit c)
    (hPQ : ∀ y, P y → Q y) :
    ∃ t : Cocone (Q.ι ⋙ F), Nonempty (IsColimit t) ∧
      ∀ i : ℤ, IsSplitMono ((hc.desc (restrictLowerCocone F hPQ t)).f i) := by
  classical
  let faces (Q : ObjectProperty I) := Finset.univ.filter (fun y => Q y ∧ ¬ P y)
  have hmem (Q : ObjectProperty I) (i : I) : i∈faces Q ↔ Q i ∧ ¬ P i := by simp [faces]
  generalize hsize : (faces Q).card = n
  induction n using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases hex : ∃ x, Q x ∧ ¬ P x
    · obtain ⟨x,hx⟩ := (Set.toFinite {i | Q i ∧ ¬ P i}).exists_maximal hex
      have hxQ : Q x := hx.prop.1
      have hxP : ¬ P x := hx.prop.2
      let T : ObjectProperty I := fun y => Q y ∧ y ≠ x
      have hT : lowerObjectProperty T := by
        intro y z hyz hz
        refine ⟨hQ hyz hz.1, fun he => hz.2 ?_⟩
        have hxz : x ≤ z := he ▸ hyz
        have hzP : ¬ P z := fun h => hxP (hP hxz h)
        exact hx.eq_of_ge ⟨hz.1,hzP⟩ hxz
      have hxT : ¬ T x := fun h => h.2 rfl
      have hPT (y : I) (hy : P y) : T y := ⟨hPQ y hy,fun e => hxP (e ▸ hy)⟩
      have hpred (y : I) (hy : y<x) : T y := ⟨hQ (le_of_lt hy) hxQ,ne_of_lt hy⟩
      have hn : (faces T).card < n := by
        rw [← hsize]
        have he : faces T = (faces Q).erase x := by
          ext y
          rw [hmem,Finset.mem_erase,hmem]
          change (Q y ∧ y ≠ x) ∧ ¬ P y ↔ y ≠ x ∧ (Q y ∧ ¬ P y)
          tauto
        rw [he]
        exact Finset.card_erase_lt_of_mem ((hmem Q x).mpr ⟨hxQ,hxP⟩)
      obtain ⟨t,⟨ht⟩,hs⟩ := ih (faces T).card hn (Q:=T) hT hPT rfl
      let l := latch x
      let f := l.isColimit.desc (lowerLatchingCocone F x)
      let g := l.isColimit.desc (restrictLowerCocone F hpred t)
      let a' := (splitPushoutCocone f g l.split).inr
      let a := attachLowerCocone F hT hxT hpred t l.cocone l.isColimit l.split
      let ha := attachLowerCocone_isColimit F hT hxT hpred t ht l.cocone l.isColimit l.split
      have hEq : attachLowerObject T x = Q := by
        funext y
        apply propext
        constructor
        · rintro (h|rfl)
          · exact h.1
          · exact hxQ
        · intro h
          by_cases he : y=x
          · exact Or.inr he
          · exact Or.inl ⟨h,he⟩
      have ha' : ∀ (hPA : ∀ y, P y → attachLowerObject T x y),
          ∃ b : Cocone ((attachLowerObject T x).ι ⋙ F), Nonempty (IsColimit b) ∧
            ∀ i : ℤ, IsSplitMono ((hc.desc (restrictLowerCocone F hPA b)).f i) := by
        intro hPA
        have hf : hc.desc (restrictLowerCocone F hPA a) =
            hc.desc (restrictLowerCocone F hPT t) ≫ a' := by
          apply hc.hom_ext
          intro y
          rw [hc.fac,← Category.assoc,hc.fac]
          change attachLowerLeg F t a' _ ⟨y.obj,hPA y.obj y.property⟩ =
            t.ι.app ⟨y.obj,hPT y.obj y.property⟩ ≫ a'
          rw [attachLowerLeg,dite_eq_left (hPT y.obj y.property)]
        exact ⟨a,⟨ha⟩,fun i => hf ▸ chainComponentSplitComp _ _ i (hs i)
          (splitPushoutCocone_inr_split f g l.split i)⟩
      exact (hEq ▸ ha') hPQ
    · have hEq : Q = P := by
        funext y
        exact propext ⟨fun h => by by_contra nh; exact hex ⟨y,h,nh⟩,hPQ y⟩
      subst Q
      have hid : hc.desc (restrictLowerCocone F hPQ c) = 𝟙 c.pt := by
        apply hc.hom_ext
        intro y
        rw [hc.fac,Category.comp_id]
      exact ⟨c,⟨hc⟩,fun j => hid ▸ ⟨⟨𝟙 _,Category.id_comp _⟩⟩⟩

include latch in
theorem lowerColimitInclusion_split {P Q : ObjectProperty I} (hP : lowerObjectProperty P)
    (hQ : lowerObjectProperty Q) (hPQ : ∀ y, P y → Q y)
    (c : Cocone (P.ι ⋙ F)) (hc : IsColimit c) (t : Cocone (Q.ι ⋙ F)) (ht : IsColimit t)
    (i : ℤ) : IsSplitMono ((hc.desc (restrictLowerCocone F hPQ t)).f i) := by
  obtain ⟨a,⟨ha⟩,hs⟩ := existsSplitLowerInclusion F latch hP hQ c hc hPQ
  let e := ha.coconePointUniqueUpToIso ht
  have he : hc.desc (restrictLowerCocone F hPQ t) =
      hc.desc (restrictLowerCocone F hPQ a) ≫ e.hom := by
    apply hc.hom_ext
    intro y
    rw [hc.fac,← Category.assoc,hc.fac]
    exact (IsColimit.comp_coconePointUniqueUpToIso_hom ha ht ⟨y.obj,hPQ _ y.property⟩).symm
  have hE : IsSplitMono (e.hom.f i) :=
    ⟨⟨e.inv.f i,congrArg (fun p : a.pt ⟶ a.pt => p.f i) e.hom_inv_id⟩⟩
  rw [he]
  exact chainComponentSplitComp _ _ i (hs i) hE

end LowerInclusion

section LowerUnion

variable {I D : Type*} [PartialOrder I] [Category D] (F : I ⥤ D)
    {P Q : ObjectProperty I} (c : Cocone (P.ι ⋙ F)) (t : Cocone (Q.ι ⋙ F))

abbrev lowerUnion (P Q : ObjectProperty I) : ObjectProperty I := fun x => P x ∨ Q x

def lowerUnionLeg {Z : D} (u : c.pt ⟶ Z) (v : t.pt ⟶ Z)
    (x : (lowerUnion P Q).FullSubcategory) : F.obj x.obj ⟶ Z := by
  classical
  exact if h : P x.obj then c.ι.app ⟨x.obj,h⟩ ≫ u
    else t.ι.app ⟨x.obj,x.property.resolve_left h⟩ ≫ v

theorem lowerUnionLeg_left {Z : D} (u : c.pt ⟶ Z) (v : t.pt ⟶ Z)
    (x : (lowerUnion P Q).FullSubcategory) (hx : P x.obj) :
    lowerUnionLeg F c t u v x = c.ι.app ⟨x.obj,hx⟩ ≫ u := by
  rw [lowerUnionLeg,dite_eq_left hx]

theorem lowerUnionLeg_right {Z : D} (u : c.pt ⟶ Z) (v : t.pt ⟶ Z)
    (h : ∀ x (hp : P x) (hq : Q x), c.ι.app ⟨x,hp⟩ ≫ u = t.ι.app ⟨x,hq⟩ ≫ v)
    (x : (lowerUnion P Q).FullSubcategory) (hx : Q x.obj) :
    lowerUnionLeg F c t u v x = t.ι.app ⟨x.obj,hx⟩ ≫ v := by
  by_cases hxp : P x.obj
  · rw [lowerUnionLeg_left F c t u v x hxp,h _ hxp hx]
  · rw [lowerUnionLeg,dite_eq_right hxp]

def lowerUnionComparisonCocone (hP : lowerObjectProperty P) (hQ : lowerObjectProperty Q)
    {Z : D} (u : c.pt ⟶ Z) (v : t.pt ⟶ Z)
    (h : ∀ x (hp : P x) (hq : Q x), c.ι.app ⟨x,hp⟩ ≫ u = t.ι.app ⟨x,hq⟩ ≫ v) :
    Cocone ((lowerUnion P Q).ι ⋙ F) where
  pt := Z
  ι :=
    { app x := lowerUnionLeg F c t u v x
      naturality x y a := by
        change F.map a.hom ≫ lowerUnionLeg F c t u v y = lowerUnionLeg F c t u v x ≫ 𝟙 _
        rw [Category.comp_id]
        rcases y.property with hy | hy
        · have hx := hP (leOfHom a.hom) hy
          rw [lowerUnionLeg_left F c t u v y hy,lowerUnionLeg_left F c t u v x hx,← Category.assoc]
          let a' : (⟨x.obj,hx⟩ : P.FullSubcategory) ⟶ ⟨y.obj,hy⟩ := ObjectProperty.homMk a.hom
          have h' := c.ι.naturality a'
          change F.map a.hom ≫ c.ι.app ⟨y.obj,hy⟩ = c.ι.app ⟨x.obj,hx⟩ ≫ 𝟙 _ at h'
          exact congrArg (fun z => z ≫ u) (h'.trans (Category.comp_id _))
        · have hx := hQ (leOfHom a.hom) hy
          rw [lowerUnionLeg_right F c t u v h y hy,lowerUnionLeg_right F c t u v h x hx,← Category.assoc]
          let a' : (⟨x.obj,hx⟩ : Q.FullSubcategory) ⟶ ⟨y.obj,hy⟩ := ObjectProperty.homMk a.hom
          have h' := t.ι.naturality a'
          change F.map a.hom ≫ t.ι.app ⟨y.obj,hy⟩ = t.ι.app ⟨x.obj,hx⟩ ≫ 𝟙 _ at h'
          exact congrArg (fun z => z ≫ v) (h'.trans (Category.comp_id _)) }

end LowerUnion

section PushoutQuotient

variable {V : Type*} [Category V] [Preadditive V] [HasFiniteBiproducts V] [IsIdempotentComplete V]
    {X Y Z R : ChainComplex V ℤ} {f : X ⟶ Y} {g : X ⟶ Z} {p : Y ⟶ R}

omit [HasFiniteBiproducts V] in
theorem splitPushoutRight_quotient (S : DegreewiseSplit f p) (u : PushoutCocone f g)
    (hu : IsColimit u) (hs : ∀ i, IsSplitMono (u.inr.f i)) :
    ∃ q : u.pt ⟶ R, u.inl ≫ q = p ∧ Nonempty (DegreewiseSplit u.inr q) := by
  let P : SplitChainQuotient f := ⟨R,p,S⟩
  have hfp : f ≫ p = 0 := S.chain_comp_zero
  let v : PushoutCocone f g := PushoutCocone.mk p 0 (by rw [hfp,comp_zero])
  let q := hu.desc v
  have hl : u.inl ≫ q = p := hu.fac v WalkingSpan.left
  have hr : u.inr ≫ q = 0 := hu.fac v WalkingSpan.right
  let C := CokernelCofork.ofπ q hr
  let hP := splitChainQuotient_isCokernel P
  let F (t : CokernelCofork u.inr) : CokernelCofork f :=
    CokernelCofork.ofπ (u.inl ≫ t.π) (by rw [← Category.assoc,u.condition,Category.assoc,t.condition,comp_zero])
  have hf (t : CokernelCofork u.inr) : p ≫ hP.desc (F t) = u.inl ≫ t.π :=
    hP.fac (F t) WalkingParallelPair.one
  have hC : IsColimit C := by
    refine CategoryTheory.Limits.isColimitAux C (fun t => hP.desc (F t)) ?_ ?_
    · intro t
      apply PushoutCocone.IsColimit.hom_ext hu
      · change u.inl ≫ q ≫ hP.desc (F t) = u.inl ≫ t.π
        rw [← Category.assoc,hl,hf]
      · change u.inr ≫ q ≫ hP.desc (F t) = u.inr ≫ t.π
        rw [← Category.assoc,hr,t.condition,zero_comp]
    · intro t h hh
      apply Cofork.IsColimit.hom_ext hP
      change p ≫ h = p ≫ hP.desc (F t)
      have h' : q ≫ h = t.π := hh
      rw [← hl,Category.assoc,h',hl]
      exact (hf t).symm
  let T := splitChainQuotient u.inr hs
  let hT := splitChainQuotient_isCokernel T
  let e := hT.coconePointUniqueUpToIso hC
  have he : T.projection ≫ e.hom = q :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hT hC WalkingParallelPair.one
  have hf' (i : ℤ) : T.projection.f i ≫ e.hom.f i = q.f i :=
    congrArg (fun h : u.pt ⟶ R => h.f i) he
  have h₁ (i : ℤ) : e.hom.f i ≫ e.inv.f i = 𝟙 _ :=
    congrArg (fun h : T.quotient ⟶ T.quotient => h.f i) e.hom_inv_id
  have h₂ (i : ℤ) : e.inv.f i ≫ e.hom.f i = 𝟙 _ :=
    congrArg (fun h : R ⟶ R => h.f i) e.inv_hom_id
  refine ⟨q,hl,⟨{
    retract := T.split.retract
    sectionHom i := e.inv.f i ≫ T.split.sectionHom i
    inclusion_retract := T.split.inclusion_retract
    section_projection := fun i => ?_
    inclusion_projection := fun i => ?_
    section_retract := fun i => ?_
    split_identity := fun i => ?_ }⟩⟩
  · rw [← hf',Category.assoc,← Category.assoc (T.split.sectionHom i),
      T.split.section_projection,Category.id_comp,h₂]
    rfl
  · rw [← hf',← Category.assoc,T.split.inclusion_projection,zero_comp]
  · rw [Category.assoc,T.split.section_retract,comp_zero]
  · rw [← hf',Category.assoc,← Category.assoc (e.hom.f i),h₁,Category.id_comp,T.split.split_identity]

omit [HasFiniteBiproducts V] [IsIdempotentComplete V] in
theorem splitNestedQuotient {A B T : ChainComplex V ℤ}
    {f : X ⟶ Y} {g : Y ⟶ Z} {p : Y ⟶ A} {q : Z ⟶ B} {r : Z ⟶ T}
    (S : DegreewiseSplit f p) (U : DegreewiseSplit g q) (W : DegreewiseSplit (f ≫ g) r) :
    ∃ (a : A ⟶ T) (b : T ⟶ B), p ≫ a = g ≫ r ∧ r ≫ b = q ∧ Nonempty (DegreewiseSplit a b) := by
  let hS := splitChainQuotient_isCokernel ⟨A,p,S⟩
  let hW := splitChainQuotient_isCokernel ⟨T,r,W⟩
  let a : A ⟶ T :=
    hS.desc (CokernelCofork.ofπ (g ≫ r) ((Category.assoc _ _ _).symm.trans W.chain_comp_zero))
  let b : T ⟶ B := hW.desc (CokernelCofork.ofπ q (by rw [Category.assoc,U.chain_comp_zero,comp_zero]))
  have ha : p ≫ a = g ≫ r := hS.fac _ WalkingParallelPair.one
  have hb : r ≫ b = q := hW.fac _ WalkingParallelPair.one
  have ha' (i : ℤ) : p.f i ≫ a.f i = g.f i ≫ r.f i := congrArg (fun w : Y ⟶ T => w.f i) ha
  have hb' (i : ℤ) : r.f i ≫ b.f i = q.f i := congrArg (fun w : Z ⟶ B => w.f i) hb
  let m (i : ℤ) := U.retract i ≫ p.f i
  have hm (i : ℤ) : (f.f i ≫ g.f i) ≫ m i = 0 := by
    unfold m
    rw [Category.assoc,← Category.assoc (g.f i),U.inclusion_retract,Category.id_comp,S.inclusion_projection]
  have hRm (i : ℤ) : r.f i ≫ W.sectionHom i ≫ m i = m i := by
    have h := congrArg (fun k => k ≫ m i) (W.split_identity i)
    change (W.retract i ≫ (f.f i ≫ g.f i) + r.f i ≫ W.sectionHom i) ≫ m i = 𝟙 _ ≫ m i at h
    have h₃ : f.f i ≫ g.f i ≫ m i = 0 := (Category.assoc _ _ _).symm.trans (hm i)
    rw [add_comp,Category.assoc,Category.assoc,h₃,comp_zero,zero_add,Category.id_comp,Category.assoc] at h
    exact h
  have has (i : ℤ) : a.f i = S.sectionHom i ≫ g.f i ≫ r.f i :=
    (Category.id_comp _).symm.trans ((congrArg (fun k => k ≫ a.f i) (S.section_projection i)).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (fun k => S.sectionHom i ≫ k) (ha' i))))
  refine ⟨a,b,ha,hb,⟨{
    retract i := W.sectionHom i ≫ m i
    sectionHom i := U.sectionHom i ≫ r.f i
    inclusion_retract := fun i => ?_
    section_projection := fun i => ?_
    inclusion_projection := fun i => ?_
    section_retract := fun i => ?_
    split_identity := fun i => ?_ }⟩⟩
  · rw [has,Category.assoc,Category.assoc,hRm]
    unfold m
    rw [← Category.assoc (g.f i),U.inclusion_retract,Category.id_comp,S.section_projection]
  · rw [Category.assoc,hb',U.section_projection]
  · rw [has,Category.assoc,Category.assoc,hb',U.inclusion_projection,comp_zero]
  · rw [Category.assoc,hRm]
    unfold m
    rw [← Category.assoc,U.section_retract,zero_comp]
  · have h := congrArg (fun k => W.sectionHom i ≫ k ≫ r.f i) (U.split_identity i)
    rw [Category.id_comp] at h
    change (W.sectionHom i ≫ U.retract i ≫ p.f i) ≫ a.f i + b.f i ≫ U.sectionHom i ≫ r.f i = 𝟙 _
    simp only [Category.assoc]
    rw [ha']
    have hb'' : b.f i = W.sectionHom i ≫ q.f i := by
      rw [← hb',← Category.assoc,W.section_projection,Category.id_comp]
    rw [hb'']
    simpa only [add_comp,comp_add,Category.assoc,W.section_projection] using h

end PushoutQuotient

section HornFaceOrder

variable {k : ℤ} {S : SemiSimplexCategory} {i : Fin (S.len+1)}

abbrev HornFaceOrder (S : SemiSimplexCategory) (i : Fin (S.len+1)) :=
  {x : SimplexFaceOrder S // hornFaces S i x.face}

noncomputable instance : Fintype (HornFaceOrder S i) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

abbrev hornFaceOrderForget : HornFaceOrder S i ⥤ (hornFaces S i).FullSubcategory where
  obj x := ⟨x.val.face,x.property⟩
  map h := ObjectProperty.homMk (simplexOverHomOfRange (leOfHom h))
  map_id _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
  map_comp _ _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)

abbrev hornFaceOrderDiagram (A : ProjectiveHornData d k S i) :
    HornFaceOrder S i ⥤ ProjectiveChain (C:=C) := hornFaceOrderForget ⋙ A.chain

def hornLowerOrderEquiv (x : HornFaceOrder S i) :
    (strictLowerObjects x.val).FullSubcategory ≌ (strictLowerObjects x).FullSubcategory where
  functor :=
    { obj y := ⟨⟨y.obj,hornFaces_downward (simplexOverHomOfRange (le_of_lt y.property)) x.property⟩,y.property⟩
      map h := ObjectProperty.homMk (homOfLE (leOfHom h.hom))
      map_id _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
      map_comp _ _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _) }
  inverse :=
    { obj y := ⟨y.obj.val,y.property⟩
      map h := ObjectProperty.homMk (homOfLE (leOfHom h.hom))
      map_id _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
      map_comp _ _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _) }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
  functor_unitIso_comp _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)

abbrev hornProperFaceEquiv (x : HornFaceOrder S i) :
    (properSimplexFaces x.val.face.left).FullSubcategory ≌ (strictLowerObjects x).FullSubcategory :=
  (properFaceOverMap x.val.face).asEquivalence.trans (hornLowerOrderEquiv x)

omit [HasFiniteBiproducts C] in
theorem hornLatchingDiagram_eq (A : ProjectiveHornData d k S i) (x : HornFaceOrder S i) :
    (hornProperFaceEquiv x).functor ⋙ ((strictLowerObjects x).ι ⋙ hornFaceOrderDiagram d A) =
      projectiveAdBoundaryDiagram d (A.restrictFace d (hornFaceOrderForget.obj x)) := by
  fapply CategoryTheory.Functor.ext
  · intro y
    rfl
  · intro y z h
    change A.chain.map _ = eqToHom rfl ≫ A.chain.map _ ≫ eqToHom rfl
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    congr 1
    exact ObjectProperty.hom_ext _ (Subsingleton.elim _ _)

theorem hornFaceDiagramFunctor_top (E : (hornFaces S i).FullSubcategory) :
    E = (hornFaceDiagramFunctor E).obj (projectiveAdTop E.obj.left) := by
  apply ObjectProperty.FullSubcategory.ext
  change E.obj = (Over.map E.obj.hom).obj (projectiveAdTop E.obj.left)
  rcases E.obj with ⟨X,r,p⟩
  cases r
  change Over.mk p = Over.mk (𝟙 X ≫ p)
  rw [Category.id_comp]

def hornOrderLatching (A : ProjectiveHornData d k S i) (hA : A.IsHorn d)
    (x : HornFaceOrder S i) : LowerLatchingSplit (hornFaceOrderDiagram d A) x := by
  let E := hornFaceOrderForget.obj x
  let B := A.restrictFace d E
  let e := hornProperFaceEquiv x
  let F := hornFaceOrderDiagram d A
  let J := (strictLowerObjects x).ι ⋙ F
  have hP := (hA E).2.2 E.obj.left (𝟙 _)
  rw [ProjectiveAdData.restrict_id] at hP
  unfold projectiveAdTopPoincare at hP
  let c := Classical.choose hP
  let hc := Classical.choose (Classical.choose_spec hP)
  have hs := (Classical.choose_spec (Classical.choose_spec hP)).2.1
  let I : e.functor ⋙ J ≅ projectiveAdBoundaryDiagram d B := eqToIso (hornLatchingDiagram_eq d A x)
  let b := (Cocone.precompose I.hom).obj c
  let hb := (IsColimit.precomposeHomEquiv I c).symm hc
  let a := (Cocone.whiskeringEquivalence e).inverse.obj b
  let ha := IsColimit.ofLeftAdjoint (Cocone.whiskeringEquivalence e).symm.toAdjunction hb
  let t := lowerLatchingCocone F x
  let t' := t.whisker e.functor
  let ha' := ha.whiskerEquivalence e
  have hTop := hornFaceDiagramFunctor_top E
  let H : t.pt ≅ (projectiveAdBoundaryCocone d B).pt := eqToIso (congrArg A.chain.obj hTop)
  have hlegs (y : (properSimplexFaces E.obj.left).FullSubcategory) :
      t'.ι.app y ≫ H.hom = I.hom.app y ≫ (projectiveAdBoundaryCocone d B).ι.app y := by
    have hi : I.hom.app y = 𝟙 (A.chain.obj ((hornFaceDiagramFunctor E).obj y.obj)) := by
      change (eqToHom (hornLatchingDiagram_eq d A x)).app y = 𝟙 _
      rw [eqToHom_app]
      rfl
    let f := hornFaceOrderForget.map (homOfLE (le_of_lt (e.functor.obj y).property))
    let g := (hornFaceDiagramFunctor E).map (projectiveAdTopInclusion y.obj)
    change A.chain.map f ≫ eqToHom (congrArg A.chain.obj hTop) = I.hom.app y ≫ A.chain.map g
    have hh : f ≫ eqToHom hTop = g := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
    have hm := A.chain.map_comp f (eqToHom hTop)
    rw [eqToHom_map] at hm
    exact (hm.symm.trans (congrArg A.chain.map hh)).trans
      ((congrArg (fun a => a ≫ A.chain.map g) hi).trans (Category.id_comp _)).symm
  have h₁ : ha'.desc t' = ha.desc t := by
    apply ha'.hom_ext
    intro y
    rw [ha'.fac]
    exact (ha.fac t (e.functor.obj y)).symm
  have h₂ : hb.desc t' ≫ H.hom = hc.desc (projectiveAdBoundaryCocone d B) := by
    apply hb.hom_ext
    intro y
    rw [← Category.assoc,hb.fac,hlegs]
    change I.hom.app y ≫ (projectiveAdBoundaryCocone d B).ι.app y =
      (I.hom.app y ≫ c.ι.app y) ≫ hc.desc (projectiveAdBoundaryCocone d B)
    rw [Category.assoc,hc.fac]
  let U := ha'.coconePointUniqueUpToIso hb
  have h₃ : ha.desc t ≫ H.hom = U.hom ≫ hc.desc (projectiveAdBoundaryCocone d B) := by
    rw [← h₁,← h₂,← Category.assoc,IsColimit.coconePointUniqueUpToIso_hom_desc]
  have h₄ : ha.desc t = U.hom ≫ hc.desc (projectiveAdBoundaryCocone d B) ≫ H.inv := by
    calc
      _ = (ha.desc t ≫ H.hom) ≫ H.inv := by rw [Category.assoc,H.hom_inv_id,Category.comp_id]
      _ = (U.hom ≫ hc.desc (projectiveAdBoundaryCocone d B)) ≫ H.inv := congrArg (fun v => v ≫ H.inv) h₃
      _ = _ := Category.assoc _ _ _
  refine ⟨a,ha,fun j => ?_⟩
  rw [h₄]
  have hU : IsSplitMono (U.hom.f j) :=
    ⟨⟨U.inv.f j,congrArg (fun f => f.f j) U.hom_inv_id⟩⟩
  have hH : IsSplitMono (H.inv.f j) :=
    ⟨⟨H.hom.f j,congrArg (fun f => f.f j) H.inv_hom_id⟩⟩
  exact chainComponentSplitComp _ _ j hU (chainComponentSplitComp _ _ j (hs j) hH)

omit [HasFiniteBiproducts C] in
theorem boundedLowerProjectiveColimit {I : Type*} [PartialOrder I] [Fintype I]
    (F : I ⥤ ProjectiveChain (C:=C)) {P : ObjectProperty I}
    (hF : ∀ x, boundedProjectiveChain (F.obj x)) (c : Cocone (P.ι ⋙ F))
    (hc : ∀ i : ℤ, Nonempty (IsColimit (mappedLowerCocone F (𝟭 (Karoubi C)) i c))) :
    boundedProjectiveChain c.pt := by
  classical
  choose a b hab using hF
  let M : ℤ := ∑ x : I, (|a x| + |b x|)
  refine ⟨-M,M,fun j hj => ?_⟩
  obtain ⟨h⟩ := hc j
  apply (IsZero.iff_id_eq_zero _).2
  change 𝟙 (mappedLowerCocone F (𝟭 (Karoubi C)) j c).pt = 0
  apply h.hom_ext
  intro x
  have hn : |a x.obj| + |b x.obj| ≤ M := Finset.single_le_sum (fun y _ =>
    add_nonneg (abs_nonneg (a y)) (abs_nonneg (b y))) (Finset.mem_univ x.obj)
  have h₁ := neg_abs_le (a x.obj)
  have h₂ := le_abs_self (b x.obj)
  have h₃ := abs_nonneg (a x.obj)
  have h₄ := abs_nonneg (b x.obj)
  have hz : IsZero ((F.obj x.obj).X j) := hab x.obj j (by omega)
  exact hz.eq_of_src _ _

end HornFaceOrder

section QuasiInjective

omit [HasFiniteBiproducts C] in
theorem quasiSymmetricPush_injective_of_split {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y)
    (h : ∀ i, IsSplitMono (f.f i)) (n : ℤ) : Function.Injective (quasiSymmetricPush d f n) := by
  let g (i : ℤ) := @retraction _ _ _ _ (f.f i) (h i)
  have hg (i : ℤ) : f.f i ≫ g i = 𝟙 _ := @IsSplitMono.id _ _ _ _ (f.f i) (h i)
  intro a b hab
  apply Prod.ext
  · exact pushPairing_injective_of_gradedRetract d f g hg n (congrArg Prod.fst hab)
  · funext j
    exact pushPairing_injective_of_gradedRetract d f g hg (n+(j+1:ℕ))
      (congrArg (fun a : QuasiSymmetricStructure d Y n => a.2 j) hab)

end QuasiInjective

end AdditiveAdjoint

end Novikov
