module

public import Novikov.SurgeryOddGluingProjection
public import Novikov.SurgeryGluingLefschetz
public import Novikov.SurgeryOddLefschetzEquivalence

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint.OddGluing

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {W Y A : ProjectiveChain (C:=C)} (f : gluingBoundary W Y ⟶ A)
  (s : RelativeSymmetricStructure d f 2) (p : SymmetricStructure d W 1) (r : SymmetricStructure d Y 1)
  (hs : s.boundaryStructure.leading=gluingBoundaryPairing d p.leading r.leading)

abbrev gluingDualProjection := projectiveDualChainMap d 2 (inr (gluingArrow f))

abbrev gluingOldLefschetzOnCone := gluingDualProjection d f≫relativeStructureChainMap d s

include p hs in
def gluingQuotientNullHomotopy :
    Homotopy (gluingOldLefschetzOnCone d f s≫gluedCofiberProjection f) 0 := by
  let a := gluingArrow f
  let e := (dualDegreeShiftIso d 1 Y).hom≫degreeShiftUpMap (r.chainMap d)
  let h := projectiveDualChainHomotopy d 2 (inrCompHomotopy a (fun j=>⟨j+1,rfl⟩))
  have hE : (gluingOldLefschetzOnCone d f s≫gluedCofiberProjection f) =
      projectiveDualChainMap d 2 (a≫inr a)≫e := by
    unfold gluingOldLefschetzOnCone gluingDualProjection
    rw [Category.assoc,gluingOldLefschetz_projection d f s p r hs]
    simp only [a,e,projectiveDualChainMap_comp,Category.assoc]
  exact (Homotopy.ofEq hE).trans ((h.compRight e).trans
    (Homotopy.ofEq (by rw [projectiveDualChainMap_zero,zero_comp])))

set_option backward.isDefEq.respectTransparency false in
theorem gluingQuotientNullHomotopy_component (i : ℤ) :
    (gluingQuotientNullHomotopy d f s p r hs).hom i (i+1) =
      oddConeDualRetract d (gluingArrow f) i≫(r.chainMap d).f i≫
        eqToHom (congrArg Y.X (show i=i+1-1 by omega)) := by
  unfold gluingQuotientNullHomotopy
  simp only [Homotopy.trans,Homotopy.ofEq,Homotopy.compRight,zero_add,add_zero,projectiveDualChainHomotopy]
  let a := gluingArrow f
  let j := i+1
  let m := 2-i
  let n := 2-j
  let n' := m-1
  let D := fun k => projectiveDualObj d (Y.X k)
  have hn : n=n' := by dsimp [n,n',m,j]; omega
  have hrel : (ComplexShape.down ℤ).Rel m n := by change n+1=m; omega
  have hrel' : (ComplexShape.down ℤ).Rel m n' := by change m-1+1=m; omega
  have hk : i=j-1 := by dsimp [j]; omega
  have hs₁ : 2-j+1=m := by dsimp [m,j]; omega
  rw [inrCompHomotopy_hom _ _ _ _ hrel]
  change (orientationSign m • projectiveAdjoint d (inlX a n m hrel))≫
    (((orientationSign (2-j+1) • 𝟙 (D n))≫eqToHom (congrArg D (show n=1-(j-1) by dsimp [n]; omega)))≫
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
  let e₁ : n'=1-i := by dsimp [n',m]; omega
  let e₂ : 1-i=1-(j-1) := by omega
  calc
    _ = (projectiveAdjoint d (inlX a n m hrel)≫eqToHom (congrArg D hn))≫
      (eqToHom (congrArg D e₁)≫eqToHom (congrArg D e₂))≫(r.chainMap d).f (j-1) := by
      rw [← hF _ _ _ e₁ e₂,Category.assoc,← Category.assoc (eqToHom (congrArg D hn)),
        ← hF _ _ _ hn (e₁.trans e₂)]
    _ = _ := by
      rw [hT _ _ hn hrel hrel']
      simp only [Category.assoc]
      rw [complex_map_transport (r.chainMap d) hk]
      unfold oddConeDualRetract dualDegreeOfShiftComponent
      simp only [Category.assoc,eqToIso.hom]
      rfl

variable (H₀ : ProjectiveHomUniqueHalf (C:=C))

def gluedLefschetzLift :=
  (gluedCofiberSplitting f).liftOfNullHomotopy (gluingMidpointSection f H₀)
    (gluingMidpointSection_projection f H₀) (gluingQuotientNullHomotopy d f s p r hs)

set_option backward.isDefEq.respectTransparency false in
theorem gluedLefschetzLift_equiv
    (old : HomotopyEquiv (projectiveDualChain d 2 A) (homotopyCofiber f))
    (oldFormula : old.hom=relativeStructureChainMap d s)
    (hp : HomologicalComplex.homotopyEquivalences _ _ (r.chainMap d)) :
    HomologicalComplex.homotopyEquivalences _ _ (gluedLefschetzLift d f s p r hs H₀) := by
  let a := gluingArrow f
  let q := gluedCofiberProjection f
  let t := gluedCofiberSplitting f
  let e := old.copy (Homotopy.ofEq oldFormula)
  let u := dualDegreewiseSplit d (coneShiftSplitting a) 2
  let H := gluingQuotientNullHomotopy d f s p r hs
  let g := gluedLefschetzLift d f s p r hs H₀
  let K := t.liftOfNullHomotopy_homotopy (gluingMidpointSection f H₀) (gluingMidpointSection_projection f H₀) H
  have hR : gluingComparisonMap u t e g K =
      degreeShiftUpMap ((dualDegreeOfShiftIso d 1 Y).hom≫r.chainMap d) := by
    apply HomologicalComplex.Hom.ext
    funext j
    let i := j-1
    have hij : i+1=j := by dsimp [i]; omega
    rw [gluingComparisonMap_component]
    change (projectiveDualChainMap d 2 (coneShiftProjection a)).f i≫K.hom i j≫q.f j =
      (dualDegreeOfShiftComponent d 1 Y i).hom≫(r.chainMap d).f i
    rw [DegreewiseSplit.liftOfNullHomotopy_homotopy_component]
    have hC : H.hom i j=oddConeDualRetract d a i≫(r.chainMap d).f i := by
      have ht (k : ℤ) (e : i+1=k) :
          H.hom i k = oddConeDualRetract d a i≫(r.chainMap d).f i≫
            eqToHom (congrArg Y.X (show i=k-1 by omega)) := by
        subst k
        exact gluingQuotientNullHomotopy_component d f s p r hs i
      rw [ht j hij]
      change _≫_≫eqToHom (congrArg Y.X (show i=i from rfl))=_
      rw [eqToHom_refl,Category.comp_id]
    rw [hC]
    have ha := dualDegreeOneOfShiftComponent_fst_retract d a i
    have hInv := congrArg (fun z => (dualDegreeOfShiftComponent d 1 Y i).hom≫z) ha
    simp only [← Category.assoc, Iso.hom_inv_id,Category.id_comp,Category.comp_id] at hInv
    rw [← Category.assoc, hInv]
  apply gluing_homotopyEquivalence u t e g K
  rw [hR]
  let eR := Classical.choose hp
  let eY := (HomotopyEquiv.ofIso (dualDegreeOfShiftIso d 1 Y)).trans eR
  exact ⟨degreeShiftUpHomotopyEquiv eY, by
    change degreeShiftUpMap ((dualDegreeOfShiftIso d 1 Y).hom≫eR.hom) = _
    rw [Classical.choose_spec hp]⟩

end Novikov.AdditiveAdjoint.OddGluing
