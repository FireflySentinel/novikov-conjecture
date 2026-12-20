module

public import Novikov.SurgeryConeChange

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {K X X' Y Y' Q : ChainComplex V ℤ}
  {i : K ⟶ X} {p : X ⟶ X'} {j : Y ⟶ Y'} {q : Y' ⟶ Q}
  (s : DegreewiseSplit i p) (t : DegreewiseSplit j q)
  (f : HomotopyEquiv X' Y') (g : X ⟶ Y) (h : Homotopy (p≫f.hom) (g≫j))

def gluingComparisonEquiv :
    HomotopyEquiv (degreeShiftUp K) (homotopyCofiber ((p≫f.hom))) :=
  (coneSplitEpiKernelEquiv s).trans
    (chainConeMapHomotopyEquiv (HomotopyEquiv.refl X) f (Category.id_comp _).symm)

def gluingComparisonProjection : homotopyCofiber (p≫f.hom) ⟶ Q :=
  (chainConeHomotopyIso h).hom≫(coneRightSplitting t (f:=g) (f':=g≫j) rfl).right

def gluingComparisonMap : degreeShiftUp K ⟶ Q :=
  (gluingComparisonEquiv s f).hom≫gluingComparisonProjection t f g h

set_option backward.isDefEq.respectTransparency false in
theorem gluingComparisonMap_component (n : ℤ) :
    (gluingComparisonMap s t f g h).f n = i.f (n-1)≫h.hom (n-1) n≫q.f n := by
  let hn : (ComplexShape.down ℤ).Rel n (n-1) := by change n-1+1=n; omega
  change ((coneSplitEpiKernelEquiv s).hom.f n≫
    (chainConeMap (𝟙 X) f.hom _).f n)≫(chainConeHomotopyIso h).hom.f n≫
      (coneRightSplitting t (f:=g) (f':=g≫j) rfl).right.f n = _
  rw [coneSplitEpiKernelEquiv_component s n (n-1) hn,eqToHom_refl,Category.id_comp]
  simp only [Category.assoc,chainConeMap_inl_assoc,HomologicalComplex.id_f,Category.id_comp,
    chainConeHomotopyIso_hom_inl_assoc,add_comp]
  change _ =
    i.f (n-1)≫h.hom (n-1) n≫q.f n
  simp only [coneRightProjection_inl,coneRightProjection_inr,zero_add]

set_option backward.isDefEq.respectTransparency false in
theorem gluing_homotopyEquivalence
    (hc : HomologicalComplex.homotopyEquivalences _ _ (gluingComparisonMap s t f g h)) :
    HomologicalComplex.homotopyEquivalences _ _ g := by
  let r := (coneRightSplitting t (f:=g) (f':=g≫j) rfl).changeMiddle (chainConeHomotopyIso h).symm
  let e := gluingComparisonEquiv s f
  let c := Classical.choose hc
  have he : e.hom≫r.right=c.hom := (Classical.choose_spec hc).symm
  let q₀ := e.symm.trans c
  let hq : Homotopy q₀.hom r.right :=
    (Homotopy.ofEq (show e.inv≫c.hom = (e.inv≫e.hom)≫r.right by rw [Category.assoc,he])).trans
      ((e.homotopyInvHomId.compRight r.right).trans (Homotopy.ofEq (Category.id_comp _)))
  let qE := q₀.copy hq
  have h₀ := splitKernel_homotopyEquiv r (trivialHeadSplitting Q) 0 qE
    (HomotopyEquiv.refl Q)
      (by change _ = r.left≫r.right; rw [zero_comp,r.chain_comp_zero])
      (by change r.right≫𝟙 Q = r.right≫𝟙 Q; rfl)
  let E := Classical.choose h₀
  have eE := Classical.choose_spec h₀
  have H := E.homotopyHomInvId
  rw [eE,zero_comp] at H
  exact (chainCone_contractible_iff g).mp ⟨H.symm⟩

end Novikov
