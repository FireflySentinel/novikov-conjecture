module

public import Novikov.SurgeryGluingProjection
public import Novikov.SurgeryGluingLift

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {W Y A : ProjectiveChain (C:=C)} (f : gluingBoundary W Y ⟶ A)
  (s : RelativeSymmetricStructure d f 1) (p : SymmetricStructure d W 0) (r : SymmetricStructure d Y 0)
  (hs : s.boundaryStructure.leading=gluingBoundaryPairing d p.leading r.leading)

abbrev gluingDualProjection := projectiveDualChainMap d 1 (inr (gluingArrow f))

abbrev gluingOldLefschetzOnCone := gluingDualProjection d f≫relativeStructureChainMap d s

include p hs in
def gluingQuotientNullHomotopy :
    Homotopy (gluingOldLefschetzOnCone d f s≫gluedCofiberProjection f) 0 := by
  let a := gluingArrow f
  let e := (dualOneShiftIso d Y).hom≫degreeShiftUpMap (r.chainMap d)
  let h := projectiveDualChainHomotopy d 1 (inrCompHomotopy a (fun j=>⟨j+1,rfl⟩))
  have hE : (gluingOldLefschetzOnCone d f s≫gluedCofiberProjection f) =
      projectiveDualChainMap d 1 (a≫inr a)≫e := by
    unfold gluingOldLefschetzOnCone gluingDualProjection
    rw [Category.assoc,gluingOldLefschetz_projection d f s p r hs]
    simp only [a,e,projectiveDualChainMap_comp,Category.assoc]
  exact (Homotopy.ofEq hE).trans ((h.compRight e).trans
    (Homotopy.ofEq (by rw [projectiveDualChainMap_zero,zero_comp])))

set_option backward.isDefEq.respectTransparency false in
theorem gluingQuotientNullHomotopy_component (i : ℤ) :
    (gluingQuotientNullHomotopy d f s p r hs).hom i (i+1) =
      coneDualRetract d (gluingArrow f) i≫(r.chainMap d).f i≫
        eqToHom (congrArg Y.X (show i=i+1-1 by omega)) := by
  unfold gluingQuotientNullHomotopy
  simp only [Homotopy.trans,Homotopy.ofEq,Homotopy.compRight,zero_add,add_zero,projectiveDualChainHomotopy]
  let a := gluingArrow f
  let j := i+1
  let m := 1-i
  let n := 1-j
  let n' := m-1
  let D := fun k => projectiveDualObj d (Y.X k)
  have hn : n=n' := by dsimp [n,n',m,j]; omega
  have hrel : (ComplexShape.down ℤ).Rel m n := by change n+1=m; omega
  have hrel' : (ComplexShape.down ℤ).Rel m n' := by change m-1+1=m; omega
  have hk : i=j-1 := by dsimp [j]; omega
  have hs₁ : 1-j+1=m := by dsimp [m,j]; omega
  rw [inrCompHomotopy_hom _ _ _ _ hrel]
  change (orientationSign m • projectiveAdjoint d (inlX a n m hrel))≫
    (((orientationSign (1-j+1) • 𝟙 (D n))≫eqToHom (congrArg D (show n=0-(j-1) by dsimp [n]; omega)))≫
      (r.chainMap d).f (j-1)) = _
  rw [hs₁,Category.assoc,← Category.assoc (orientationSign m • projectiveAdjoint d (inlX a n m hrel)),
    zsmul_comp,comp_zsmul,smul_smul,orientationSign_sq,one_smul,Category.comp_id]
  have hT (u v : ℤ) (e : u=v) (hu : (ComplexShape.down ℤ).Rel m u)
      (hv : (ComplexShape.down ℤ).Rel m v) :
      projectiveAdjoint d (inlX a u m hu)≫eqToHom (congrArg D e) =
        projectiveAdjoint d (inlX a v m hv) := by
    subst v
    rw [eqToHom_refl,Category.comp_id]
  have hF (u v w : ℤ) (e₁ : u=v) (e₂ : v=w) :
      eqToHom (congrArg D (e₁.trans e₂)) =
        eqToHom (congrArg D e₁)≫eqToHom (congrArg D e₂) := by
    subst v
    subst w
    rw [eqToHom_refl,Category.id_comp]
  let e₁ : n'=0-i := by dsimp [n',m]; omega
  let e₂ : 0-i=0-(j-1) := by omega
  calc
    _ = (projectiveAdjoint d (inlX a n m hrel)≫eqToHom (congrArg D hn))≫
      (eqToHom (congrArg D e₁)≫eqToHom (congrArg D e₂))≫(r.chainMap d).f (j-1) := by
      rw [← hF _ _ _ e₁ e₂,Category.assoc,← Category.assoc (eqToHom (congrArg D hn)),
        ← hF _ _ _ hn (e₁.trans e₂)]
    _ = _ := by
      rw [hT _ _ hn hrel hrel']
      simp only [Category.assoc]
      rw [complex_map_transport (r.chainMap d) hk]
      unfold coneDualRetract dualOneOfShiftComponent
      simp only [Category.assoc,eqToIso.hom]
      rfl

variable (H₀ : ProjectiveHomUniqueHalf (C:=C))

def gluingMidpointSection (i : ℤ) : (degreeShiftUp Y).X i ⟶ (homotopyCofiber f).X i :=
  halfAddEquiv (H₀ _ _) (((gluingBoundaryPositive W Y).f (i-1)+
      (gluingBoundaryNegative W Y).f (i-1))≫
    inlX f (i-1) i (by change i-1+1=i; omega))

set_option backward.isDefEq.respectTransparency false in
theorem gluingMidpointSection_projection (i : ℤ) :
    gluingMidpointSection f H₀ i≫(gluedCofiberProjection f).f i=𝟙 _ := by
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  let a := ((gluingBoundaryPositive W Y).f j+(gluingBoundaryNegative W Y).f j)≫inlX f j i hij
  let q := (gluedCofiberProjection f).f i
  have hq : inlX f j i hij≫q=(gluingBoundaryProjection W Y).f j :=
    (gluedCofiberProjection_inl f hij).trans (Category.comp_id _)
  have h₁ : (gluingBoundaryPositive W Y).f j≫(gluingBoundaryProjection W Y).f j=𝟙 _ :=
    congrArg (fun g => HomologicalComplex.Hom.f g j) (gluingPositive_projection W Y)
  have h₂ : (gluingBoundaryNegative W Y).f j≫(gluingBoundaryProjection W Y).f j=𝟙 _ :=
    congrArg (fun g => HomologicalComplex.Hom.f g j) (gluingSection_projection W Y)
  have h : a≫q=𝟙 _+𝟙 _ := by
    unfold a
    rw [Category.assoc,hq,add_comp,h₁,h₂]
  apply (H₀ _ _).injective
  change halfAddEquiv (H₀ _ _) a≫q+halfAddEquiv (H₀ _ _) a≫q=_
  rw [← add_comp,halfAddEquiv_double,h]

def gluedLefschetzLift :=
  (gluedCofiberSplitting f).liftOfNullHomotopy (gluingMidpointSection f H₀)
    (gluingMidpointSection_projection f H₀) (gluingQuotientNullHomotopy d f s p r hs)

set_option backward.isDefEq.respectTransparency false in
theorem gluedLefschetzLift_equiv
    (old : HomotopyEquiv (projectiveDualChain d 1 A) (homotopyCofiber f))
    (oldFormula : old.hom=relativeStructureChainMap d s)
    (hp : HomologicalComplex.homotopyEquivalences _ _ (r.chainMap d)) :
    HomologicalComplex.homotopyEquivalences _ _ (gluedLefschetzLift d f s p r hs H₀) := by
  let a := gluingArrow f
  let q := gluedCofiberProjection f
  let t := gluedCofiberSplitting f
  let e := old.copy (Homotopy.ofEq oldFormula)
  let u := dualDegreewiseSplit d (coneShiftSplitting a) 1
  let H := gluingQuotientNullHomotopy d f s p r hs
  let g := gluedLefschetzLift d f s p r hs H₀
  let K := t.liftOfNullHomotopy_homotopy (gluingMidpointSection f H₀) (gluingMidpointSection_projection f H₀) H
  have hR : gluingComparisonMap u t e g K =
      degreeShiftUpMap ((dualOneOfShiftIso d Y).hom≫r.chainMap d) := by
    apply HomologicalComplex.Hom.ext
    funext j
    let i := j-1
    have hij : i+1=j := by dsimp [i]; omega
    rw [gluingComparisonMap_component]
    change (projectiveDualChainMap d 1 (coneShiftProjection a)).f i≫K.hom i j≫q.f j =
      (dualOneOfShiftComponent d Y i).hom≫(r.chainMap d).f i
    rw [DegreewiseSplit.liftOfNullHomotopy_homotopy_component]
    have hC : H.hom i j=coneDualRetract d a i≫(r.chainMap d).f i := by
      have ht (k : ℤ) (e : i+1=k) :
          H.hom i k = coneDualRetract d a i≫(r.chainMap d).f i≫
            eqToHom (congrArg Y.X (show i=k-1 by omega)) := by
        subst k
        exact gluingQuotientNullHomotopy_component d f s p r hs i
      rw [ht j hij]
      change _≫_≫eqToHom (congrArg Y.X (show i=i from rfl))=_
      rw [eqToHom_refl,Category.comp_id]
    rw [hC]
    have ha := dualOneOfShiftComponent_fst_retract d a i
    have hInv := congrArg (fun z => (dualOneOfShiftComponent d Y i).hom≫z) ha
    simp only [← Category.assoc, Iso.hom_inv_id,Category.id_comp,Category.comp_id] at hInv
    rw [← Category.assoc, hInv]
  apply gluing_homotopyEquivalence u t e g K
  rw [hR]
  let eR := Classical.choose hp
  let eY := (HomotopyEquiv.ofIso (dualOneOfShiftIso d Y)).trans eR
  exact ⟨degreeShiftUpHomotopyEquiv eY, by
    change degreeShiftUpMap ((dualOneOfShiftIso d Y).hom≫eR.hom) = _
    rw [Classical.choose_spec hp]⟩

end Novikov.AdditiveAdjoint
