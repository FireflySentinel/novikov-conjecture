module

public import Novikov.SymmetricSignature
public import Novikov.ActualSymmetricSignature
public import Novikov.SurgeryPairing
public import Novikov.SurgerySplitConeMaps
public import Novikov.ManifoldCollar
public import Novikov.CoverFiniteProjectiveModel
public import Novikov.GroupRingCapNaturality
public import Novikov.GroupRingCapCycleHomotopy
public import Novikov.GroupRingCapHomologyInvariant
public import Novikov.EuclideanCompactLocal
public import Novikov.IntegralLocalHomologyComparison
public import Novikov.EquivariantSmallChains
public import Novikov.SingularMayerVietoris
public import Novikov.ComplexProjectiveIntegralChern
public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Algebra.Homology.Linear

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Novikov.AdditiveAdjoint
open Representation HomologicalComplex Opposite CategoryTheory.Preadditive
open scoped Classical Simplicial Topology unitInterval

namespace Novikov

universe u v w

section SplitComplexes

variable {V : Type w} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
    {ι : Type*} {c : ComplexShape ι} {A B P Q : HomologicalComplex V c}

def swappedSummandHomotopyEquiv
    (E : HomotopyEquiv (A ⊞ B) (P ⊞ Q)) (f : A ⟶ Q)
    (h₁ : biprod.inl ≫ E.hom = f ≫ biprod.inr)
    (h₂ : E.hom ≫ biprod.snd = biprod.fst ≫ f) : HomotopyEquiv A Q where
  hom := f
  inv := biprod.inr ≫ E.inv ≫ biprod.fst
  homotopyHomInvId := by
    have h := (E.homotopyHomInvId.compLeft (biprod.inl : A ⟶ A ⊞ B)).compRight
      (biprod.fst : A ⊞ B ⟶ A)
    rw [Category.comp_id, biprod.inl_fst] at h
    simpa only [Category.assoc, reassoc_of% h₁] using h
  homotopyInvHomId := by
    have h := (E.homotopyInvHomId.compLeft (biprod.inr : Q ⟶ P ⊞ Q)).compRight
      (biprod.snd : P ⊞ Q ⟶ Q)
    rw [Category.comp_id, biprod.inr_snd] at h
    simpa only [Category.assoc, h₂] using h


abbrev chainBiprodReflection (A B : HomologicalComplex V c) : A ⊞ B ⟶ A ⊞ B :=
  biprod.map (𝟙 A) (-𝟙 B)

@[simp] theorem chainBiprodReflection_sq (A B : HomologicalComplex V c) :
    chainBiprodReflection A B ≫ chainBiprodReflection A B = 𝟙 _ := by
  apply biprod.hom_ext
  · simp only [chainBiprodReflection,Category.assoc,biprod.map_fst,Category.comp_id,Category.id_comp]
  · simp only [chainBiprodReflection,Category.assoc,biprod.map_snd,comp_neg,neg_neg,
      Category.comp_id,Category.id_comp]

variable [CategoryTheory.Linear ℚ V]

def antiInvariantCapHomotopyEquiv (E : HomotopyEquiv (A ⊞ B) (P ⊞ Q))
    (h : chainBiprodReflection A B ≫ E.hom = -(E.hom ≫ chainBiprodReflection P Q)) :
    HomotopyEquiv A Q := by
  let f : A ⟶ Q := biprod.inl ≫ E.hom ≫ biprod.snd
  have hdiag₁ : (biprod.inl : A ⟶ A ⊞ B) ≫ E.hom ≫ biprod.fst = 0 := by
    let x : A ⟶ P := biprod.inl ≫ E.hom ≫ biprod.fst
    have hx := congrArg (fun t => (biprod.inl : A ⟶ A ⊞ B) ≫ t ≫ (biprod.fst : P ⊞ Q ⟶ P)) h
    have hx' : x = -x := by
      simpa only [x,chainBiprodReflection,Category.assoc,biprod.inl_map_assoc,
        biprod.map_fst,Category.id_comp,Category.comp_id,comp_neg,neg_comp] using hx
    have hz : (2 : ℚ) • x = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hx'
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hdiag₂ : (biprod.inr : B ⟶ A ⊞ B) ≫ E.hom ≫ biprod.snd = 0 := by
    let x : B ⟶ Q := biprod.inr ≫ E.hom ≫ biprod.snd
    have hx := congrArg (fun t => (biprod.inr : B ⟶ A ⊞ B) ≫ t ≫ (biprod.snd : P ⊞ Q ⟶ Q)) h
    have hx' : -x = x := by
      simpa only [x,chainBiprodReflection,Category.assoc,biprod.inr_map_assoc,
        biprod.map_snd,Category.id_comp,Category.comp_id,comp_neg,neg_comp,neg_neg] using hx
    have hz : (2 : ℚ) • x = 0 := by
      rw [two_smul]
      exact (eq_neg_iff_add_eq_zero).mp hx'.symm
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  exact swappedSummandHomotopyEquiv E f (by
    apply biprod.hom_ext
    · simpa only [Category.assoc,biprod.inr_fst,comp_zero] using hdiag₁
    · simp only [f,Category.assoc,biprod.inr_snd,Category.comp_id]) (by
    apply biprod.hom_ext'
    · simp only [f,←Category.assoc,biprod.inl_fst,Category.id_comp]
    · simpa only [Category.assoc,biprod.inr_fst_assoc,zero_comp] using hdiag₂)

theorem antiInvariantCapHomotopyEquivOfHomotopy (E : HomotopyEquiv (A ⊞ B) (P ⊞ Q))
    (h : Homotopy (chainBiprodReflection A B ≫ E.hom) (-(E.hom ≫ chainBiprodReflection P Q))) :
    ∃ e : HomotopyEquiv A Q, e.hom = biprod.inl ≫ E.hom ≫ biprod.snd := by
  let r := chainBiprodReflection A B
  let t := chainBiprodReflection P Q
  let F := (1/2:ℚ) • (E.hom - r ≫ E.hom ≫ t)
  have hr : r ≫ r = 𝟙 _ := chainBiprodReflection_sq _ _
  have ht : t ≫ t = 𝟙 _ := chainBiprodReflection_sq _ _
  have hh : Homotopy (-(r ≫ E.hom ≫ t)) E.hom := by
    have g := (h.compRight t).smul (-1:ℚ)
    simpa only [r,t,Category.assoc,neg_comp,chainBiprodReflection_sq,Category.comp_id,neg_one_smul,neg_neg] using g
  have hEF : Homotopy E.hom F := by
    have g := ((Homotopy.refl E.hom).add hh).smul (1/2:ℚ)
    have hg : (1/2:ℚ) • (E.hom+E.hom) = E.hom := by
      rw [←two_smul ℚ,smul_smul]
      norm_num
    simpa only [hg,F,sub_eq_add_neg] using g.symm
  have hF : r ≫ F = -(F ≫ t) := by
    simp only [F,CategoryTheory.Linear.comp_smul,CategoryTheory.Linear.smul_comp,comp_sub,sub_comp,
      Category.assoc,ht,Category.comp_id]
    rw [show r ≫ r ≫ E.hom ≫ t = E.hom ≫ t by rw [←Category.assoc r r,hr,Category.id_comp]]
    rw [←smul_neg,neg_sub]
  let e := antiInvariantCapHomotopyEquiv (E.copy hEF) hF
  refine ⟨e,?_⟩
  change biprod.inl ≫ F ≫ biprod.snd = _
  simp only [F,r,t,Category.assoc,CategoryTheory.Linear.comp_smul,CategoryTheory.Linear.smul_comp,sub_comp,
    chainBiprodReflection,biprod.map_snd,Category.comp_id,comp_neg,sub_neg_eq_add]
  rw [comp_add,biprod.inl_map_assoc,Category.id_comp,←two_smul ℚ,smul_smul]
  norm_num

theorem reflectedCapBlockHomotopyEquiv {X Y : HomologicalComplex V c}
    (E : HomotopyEquiv X Y) (L : HomotopyEquiv (A ⊞ B) X) (R : HomotopyEquiv (P ⊞ Q) Y)
    (rx : X ⟶ X) (ry : Y ⟶ Y)
    (hL : chainBiprodReflection A B ≫ L.hom = L.hom ≫ rx)
    (hR : chainBiprodReflection P Q ≫ R.hom = R.hom ≫ ry)
    (hE : rx ≫ E.hom = -(E.hom ≫ ry)) (u : A ⟶ Q)
    (hu : Homotopy (biprod.inl ≫ L.hom ≫ E.hom) (u ≫ biprod.inr ≫ R.hom)) :
    ∃ U : HomotopyEquiv A Q, U.hom = u := by
  let r := chainBiprodReflection A B
  let s := chainBiprodReflection P Q
  let F := L.trans (E.trans R.symm)
  have hr : Homotopy (ry ≫ R.inv) (R.inv ≫ s) := by
    have h₁ := R.homotopyInvHomId.compRightId (ry ≫ R.inv)
    have h₂ := R.homotopyHomInvId.compLeftId (R.inv ≫ s)
    have hh : (R.inv ≫ R.hom) ≫ ry ≫ R.inv = (R.inv ≫ s) ≫ R.hom ≫ R.inv := by
      simp only [Category.assoc,reassoc_of% (show s ≫ R.hom = R.hom ≫ ry from hR)]
    exact h₁.symm.trans ((Homotopy.ofEq hh).trans h₂)
  have hF : Homotopy (r ≫ F.hom) (-(F.hom ≫ s)) := by
    change Homotopy (r ≫ L.hom ≫ E.hom ≫ R.inv) (-((L.hom ≫ E.hom ≫ R.inv) ≫ s))
    have hh : r ≫ L.hom ≫ E.hom ≫ R.inv = -(L.hom ≫ E.hom ≫ ry ≫ R.inv) := by
      simp only [Category.assoc,reassoc_of% (show r ≫ L.hom = L.hom ≫ rx from hL),
        reassoc_of% hE,neg_comp,comp_neg]
    have h := (hr.compLeft (L.hom ≫ E.hom)).smul (-1:ℚ)
    rw [hh]
    simpa only [Category.assoc,neg_one_smul] using h
  obtain ⟨U,hU⟩ := antiInvariantCapHomotopyEquivOfHomotopy F hF
  have hᵤ : Homotopy U.hom u := by
    rw [hU]
    have hh := hu.compRight (R.inv ≫ biprod.snd)
    change Homotopy (biprod.inl ≫ (L.hom ≫ E.hom ≫ R.inv) ≫ biprod.snd) u
    have g := (R.homotopyHomInvId.compLeftId (u ≫ biprod.inr)).compRight biprod.snd
    have h₁ : Homotopy (biprod.inl ≫ (L.hom ≫ E.hom ≫ R.inv) ≫ biprod.snd)
        ((u ≫ biprod.inr) ≫ (R.hom ≫ R.inv) ≫ biprod.snd) := by
      simpa only [Category.assoc] using hh
    exact h₁.trans (by simpa only [Category.assoc,biprod.inr_snd,Category.comp_id] using g)
  exact ⟨U.copy hᵤ,rfl⟩

omit [HasBinaryBiproducts V] in
theorem equivariantHomotopyEquivInverse {X Y : HomologicalComplex V c}
    (E : HomotopyEquiv X Y) (r : X ⟶ X) (s : Y ⟶ Y)
    (hr : r ≫ r = 𝟙 _) (hs : s ≫ s = 𝟙 _) (h : r ≫ E.hom = E.hom ≫ s) :
    ∃ F : HomotopyEquiv X Y, F.hom = E.hom ∧ s ≫ F.inv = F.inv ≫ r := by
  let g := (1/2:ℚ) • (E.inv+s ≫ E.inv ≫ r)
  have h₁ := E.homotopyInvHomId.compRightId (s ≫ E.inv)
  have h₂ := E.homotopyHomInvId.compLeftId (E.inv ≫ r)
  have hh : (E.inv ≫ E.hom) ≫ s ≫ E.inv = (E.inv ≫ r) ≫ E.hom ≫ E.inv := by
    simp only [Category.assoc,reassoc_of% h]
  have he : Homotopy (s ≫ E.inv) (E.inv ≫ r) := h₁.symm.trans ((Homotopy.ofEq hh).trans h₂)
  have h₃ : Homotopy (s ≫ E.inv ≫ r) E.inv := by
    simpa only [Category.assoc,hr,Category.comp_id] using he.compRight r
  have hg : Homotopy E.inv g := by
    have h' := ((Homotopy.refl E.inv).add h₃).smul (1/2:ℚ)
    have h'' : (1/2:ℚ) • (E.inv+E.inv) = E.inv := by
      rw [←two_smul ℚ,smul_smul]
      norm_num
    simpa only [g,h''] using h'.symm
  let F := (E.symm.copy hg).symm
  refine ⟨F,rfl,?_⟩
  change s ≫ g = g ≫ r
  simp only [g,CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,comp_add,add_comp,
    Category.assoc,hr,Category.comp_id]
  rw [show s ≫ s ≫ E.inv ≫ r = E.inv ≫ r by rw [←Category.assoc s s,hs,Category.id_comp],add_comm]

end SplitComplexes

section DoubleQuotient

variable {V : Type w} [Category.{v} V] [Preadditive V] [CategoryTheory.Linear ℚ V]
    [HasBinaryBiproducts V] [HasCokernels V] {A B : V}

abbrev signedDoubleBoundary (f : A ⟶ B) : A ⟶ B ⊞ B := biprod.lift f (-f)

set_option backward.isDefEq.respectTransparency false in
def signedDoubleQuotientIso (f : A ⟶ B) : cokernel (signedDoubleBoundary f) ≅ B ⊞ cokernel f := by
  let δ := signedDoubleBoundary f
  let q := cokernel.π δ
  let π := cokernel.π f
  let r : ℚ := 1/2
  have hr {L M : V} (g : L ⟶ M) : r • g + r • g = g := by
    rw [←add_smul]
    norm_num [r]
  let u₁ : B ⟶ B ⊞ cokernel f := biprod.lift (r • 𝟙 B) π
  let u₂ : B ⟶ B ⊞ cokernel f := biprod.lift (r • 𝟙 B) (-π)
  let u := biprod.desc u₁ u₂
  have hu : δ ≫ u = 0 := by
    dsimp only [δ,signedDoubleBoundary,u]
    rw [biprod.lift_desc]
    apply biprod.hom_ext
    · simp [u₁,u₂,add_comp,Category.assoc]
    · simp [u₁,u₂,add_comp,Category.assoc,π]
  let U := cokernel.desc δ u hu
  let x₁ : B ⟶ cokernel δ := biprod.inl ≫ q
  let x₂ : B ⟶ cokernel δ := biprod.inr ≫ q
  have hx₁ : x₁ ≫ U = u₁ := by simp [x₁,q,U,u]
  have hx₂ : x₂ ≫ U = u₂ := by simp [x₂,q,U,u]
  let y₁ := x₁+x₂
  let y₂ := r • (x₁-x₂)
  have hy : f ≫ y₂ = 0 := by
    dsimp only [y₂]
    rw [CategoryTheory.Linear.comp_smul]
    have hq : f ≫ (x₁-x₂) = 0 := by
      simpa only [δ,signedDoubleBoundary,biprod.lift_eq,add_comp,neg_comp,Category.assoc,
        sub_eq_add_neg,comp_add,comp_neg,x₁,x₂,q] using cokernel.condition δ
    rw [hq,smul_zero]
  let Z := cokernel.desc f y₂ hy
  let W := biprod.desc y₁ Z
  have hz : π ≫ Z = y₂ := cokernel.π_desc f y₂ hy
  have h₁ : x₁ ≫ U ≫ W = x₁ := by
    rw [←Category.assoc,hx₁]
    dsimp only [u₁,W]
    rw [biprod.lift_desc,hz,CategoryTheory.Linear.smul_comp,Category.id_comp]
    change r • (x₁+x₂) + r • (x₁-x₂) = x₁
    rw [←smul_add,show x₁+x₂+(x₁-x₂)=x₁+x₁ by abel,smul_add,hr]
  have h₂ : x₂ ≫ U ≫ W = x₂ := by
    rw [←Category.assoc,hx₂]
    dsimp only [u₂,W]
    rw [biprod.lift_desc,neg_comp,hz,CategoryTheory.Linear.smul_comp,Category.id_comp]
    rw [←sub_eq_add_neg]
    change r • (x₁+x₂) - r • (x₁-x₂) = x₂
    rw [←smul_sub,show x₁+x₂-(x₁-x₂)=x₂+x₂ by abel,smul_add,hr]
  refine ⟨U,W,?_,?_⟩
  · apply (cancel_epi q).mp
    change q ≫ U ≫ W = q ≫ 𝟙 (cokernel δ)
    rw [Category.comp_id]
    apply biprod.hom_ext'
    · simpa only [x₁,Category.assoc] using h₁
    · simpa only [x₂,Category.assoc] using h₂
  · apply biprod.hom_ext'
    · dsimp only [W]
      rw [biprod.inl_desc_assoc,Category.comp_id]
      change (x₁+x₂) ≫ U = biprod.inl
      rw [add_comp,hx₁,hx₂]
      apply biprod.hom_ext
      · simp [u₁,u₂,add_comp,hr]
      · simp [u₁,u₂,add_comp]
    · dsimp only [W]
      rw [biprod.inr_desc_assoc,Category.comp_id]
      apply (cancel_epi π).mp
      rw [reassoc_of% hz]
      change (r • (x₁-x₂)) ≫ U = π ≫ biprod.inr
      rw [CategoryTheory.Linear.smul_comp,sub_comp,hx₁,hx₂]
      apply biprod.hom_ext
      · simp [u₁,u₂,CategoryTheory.Linear.smul_comp,sub_comp]
      · simp only [u₁,u₂,CategoryTheory.Linear.smul_comp,sub_comp,biprod.lift_snd,
          Category.assoc,biprod.inr_snd,Category.comp_id,sub_neg_eq_add,smul_add,hr]

theorem signedDoubleQuotientIso_projection (f : A ⟶ B) :
    cokernel.π (signedDoubleBoundary f) ≫ (signedDoubleQuotientIso f).hom =
      biprod.desc (biprod.lift ((1/2:ℚ) • 𝟙 B) (cokernel.π f))
        (biprod.lift ((1/2:ℚ) • 𝟙 B) (-cokernel.π f)) := by
  exact cokernel.π_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem signedDoubleQuotientIso_inv_left (f : A ⟶ B) :
    biprod.inl ≫ (signedDoubleQuotientIso f).inv =
      (biprod.inl+biprod.inr) ≫ cokernel.π (signedDoubleBoundary f) := by
  apply (cancel_mono (signedDoubleQuotientIso f).hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,signedDoubleQuotientIso_projection]
  apply biprod.hom_ext
  · simp only [add_comp,Category.assoc,biprod.inl_desc_assoc,biprod.inr_desc_assoc,biprod.lift_fst,biprod.inl_fst]
    rw [←add_smul]
    norm_num
  · simp only [add_comp,Category.assoc,biprod.inl_desc_assoc,biprod.inr_desc_assoc,biprod.lift_snd,
      biprod.inl_snd,add_neg_cancel]

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem signedDoubleQuotientIso_inv_right (f : A ⟶ B) :
    cokernel.π f ≫ biprod.inr ≫ (signedDoubleQuotientIso f).inv =
      (1/2:ℚ) • ((biprod.inl-biprod.inr) ≫ cokernel.π (signedDoubleBoundary f)) := by
  apply (cancel_mono (signedDoubleQuotientIso f).hom).mp
  simp only [Category.assoc,CategoryTheory.Linear.smul_comp,signedDoubleQuotientIso_projection]
  have h : cokernel.π f ≫ biprod.inr ≫ (signedDoubleQuotientIso f).inv ≫ (signedDoubleQuotientIso f).hom =
      cokernel.π f ≫ biprod.inr := by
    rw [Iso.inv_hom_id,Category.comp_id]
  rw [h]
  apply biprod.hom_ext
  · simp only [Category.assoc,CategoryTheory.Linear.smul_comp,sub_comp,biprod.inl_desc_assoc,
      biprod.inr_desc_assoc,biprod.lift_fst,biprod.inr_fst,comp_zero,sub_self,smul_zero]
  · simp only [Category.assoc,CategoryTheory.Linear.smul_comp,sub_comp,biprod.inl_desc_assoc,
      biprod.inr_desc_assoc,biprod.lift_snd,biprod.inr_snd,Category.comp_id,sub_neg_eq_add,←two_smul ℚ,smul_smul]
    norm_num

set_option backward.isDefEq.respectTransparency false in
def signedDoubleQuotientReflection (f : A ⟶ B) : cokernel (signedDoubleBoundary f) ⟶ cokernel (signedDoubleBoundary f) :=
  cokernel.desc (signedDoubleBoundary f)
    (biprod.lift biprod.snd biprod.fst ≫ cokernel.π (signedDoubleBoundary f)) (by
      have h : signedDoubleBoundary f ≫ biprod.lift biprod.snd biprod.fst = -signedDoubleBoundary f := by
        apply biprod.hom_ext <;> simp [signedDoubleBoundary,Category.assoc,neg_comp]
      rw [←Category.assoc,h,neg_comp,cokernel.condition,neg_zero])

theorem signedDoubleQuotientReflection_comp (f : A ⟶ B) :
    signedDoubleQuotientReflection f ≫ (signedDoubleQuotientIso f).hom =
      (signedDoubleQuotientIso f).hom ≫ biprod.map (𝟙 B) (-𝟙 (cokernel f)) := by
  apply (cancel_epi (cokernel.π (signedDoubleBoundary f))).mp
  rw [←Category.assoc,show cokernel.π (signedDoubleBoundary f) ≫ signedDoubleQuotientReflection f = _ from
    cokernel.π_desc _ _ _,Category.assoc,signedDoubleQuotientIso_projection,←Category.assoc,
    signedDoubleQuotientIso_projection]
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc]
  · apply biprod.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc]

end DoubleQuotient

section DualSplitComplexes

variable {G : Type} [Group G] {C D : ChainComplex (Rep ℚ G) ℕ}

theorem repSignedDualMap_add (f g : C ⟶ D) :
    repSignedDualMap (f+g) = repSignedDualMap f + repSignedDualMap g := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact (repGroupDualFunctor (G:=G)).map_add

theorem repSignedDualMap_zero :
    repSignedDualMap (0 : C ⟶ D) = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact repGroupDualMap_zero _ _

theorem repSignedDualMap_neg (f : C ⟶ D) :
    repSignedDualMap (-f) = -repSignedDualMap f := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact (repGroupDualFunctor (G:=G)).map_neg

theorem repSignedDualMap_smul (r : ℚ) (f : C ⟶ D) :
    repSignedDualMap (r • f) = r • repSignedDualMap f := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact repGroupDualMap_smul r (f.f n)

def repSignedDualBiprodIso (C D : ChainComplex (Rep ℚ G) ℕ) :
    repSignedDual (C ⊞ D) ≅ repSignedDual C ⊞ repSignedDual D where
  hom := biprod.lift (repSignedDualMap biprod.inl) (repSignedDualMap biprod.inr)
  inv := biprod.desc (repSignedDualMap biprod.fst) (repSignedDualMap biprod.snd)
  hom_inv_id := by
    rw [biprod.lift_desc,←repSignedDualMap_comp,←repSignedDualMap_comp,←repSignedDualMap_add,
      biprod.total,repSignedDualMap_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_fst,←repSignedDualMap_comp,
          biprod.inl_fst,repSignedDualMap_id,Category.comp_id]
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_snd,←repSignedDualMap_comp,
          biprod.inr_fst,repSignedDualMap_zero,Category.comp_id,biprod.inl_snd]
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_fst,←repSignedDualMap_comp,
          biprod.inl_snd,repSignedDualMap_zero,Category.comp_id,biprod.inr_fst]
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_snd,←repSignedDualMap_comp,
          biprod.inr_snd,repSignedDualMap_id,Category.comp_id]

theorem repSignedDualBiprodIso_reflection (C D : ChainComplex (Rep ℚ G) ℕ) :
    repSignedDualMap (chainBiprodReflection C D) ≫ (repSignedDualBiprodIso C D).hom =
      (repSignedDualBiprodIso C D).hom ≫ chainBiprodReflection (repSignedDual C) (repSignedDual D) := by
  apply biprod.hom_ext
  · simp only [Category.assoc,repSignedDualBiprodIso,biprod.lift_fst,←repSignedDualMap_comp,
      chainBiprodReflection,biprod.inl_map,biprod.map_fst,Category.comp_id,Category.id_comp]
  · simp only [Category.assoc,repSignedDualBiprodIso,biprod.lift_snd,←repSignedDualMap_comp,
      chainBiprodReflection,biprod.inr_map,biprod.map_snd,neg_comp,comp_neg,Category.comp_id,
      Category.id_comp,repSignedDualMap_neg]

def repSignedDualHomotopyEquivBiprod {C D T : ChainComplex (Rep ℚ G) ℕ} (E : HomotopyEquiv (C ⊞ D) T) :
    HomotopyEquiv (repSignedDual C ⊞ repSignedDual D) (repSignedDual T) :=
  (HomotopyEquiv.ofIso (repSignedDualBiprodIso C D).symm).trans (repSignedDualHomotopyEquiv E.symm)

theorem repSignedDualHomotopyEquivBiprod_inl {C D T : ChainComplex (Rep ℚ G) ℕ}
    (E : HomotopyEquiv (C ⊞ D) T) :
    biprod.inl ≫ (repSignedDualHomotopyEquivBiprod E).hom = repSignedDualMap (E.inv ≫ biprod.fst) := by
  change biprod.inl ≫ biprod.desc (repSignedDualMap biprod.fst) (repSignedDualMap biprod.snd) ≫
    repSignedDualMap E.inv = _
  rw [biprod.inl_desc_assoc,repSignedDualMap_comp]

theorem repSignedDualHomotopyEquivBiprod_reflection {C D T : ChainComplex (Rep ℚ G) ℕ}
    (E : HomotopyEquiv (C ⊞ D) T) (r : T ⟶ T) (h : r ≫ E.inv = E.inv ≫ chainBiprodReflection C D) :
    chainBiprodReflection (repSignedDual C) (repSignedDual D) ≫ (repSignedDualHomotopyEquivBiprod E).hom =
      (repSignedDualHomotopyEquivBiprod E).hom ≫ repSignedDualMap r := by
  let I₀ := repSignedDualBiprodIso C D
  have hI : chainBiprodReflection (repSignedDual C) (repSignedDual D) ≫ I₀.inv =
      I₀.inv ≫ repSignedDualMap (chainBiprodReflection C D) := by
    apply (cancel_mono I₀.hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,repSignedDualBiprodIso_reflection,
      Iso.inv_hom_id_assoc]
  change chainBiprodReflection (repSignedDual C) (repSignedDual D) ≫ I₀.inv ≫ repSignedDualMap E.inv =
    (I₀.inv ≫ repSignedDualMap E.inv) ≫ repSignedDualMap r
  rw [←Category.assoc,hI,Category.assoc,Category.assoc,←repSignedDualMap_comp,←repSignedDualMap_comp,h]

end DualSplitComplexes

section RelativePairing

variable {C : Type w} [Category.{v} C] [Preadditive C]
    (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C:=C))
    {X Y : ProjectiveChain (C:=C)} (g : X ⟶ Y) {n : ℤ}

def relativeSymmetricStructureOfDiagonal
    (a : GradedPairing d X (n-1)) (ha : pairingBoundary d X (n-1) a = 0)
    (b : GradedPairing d Y n) (hb : pairingBoundary d Y n b = pushPairing d g (n-1) a) :
    RelativeSymmetricStructure d g n :=
  relativeSymmetricPairingStructure d
    (averageGradedPairing d H X (n-1) a) (by rw [averageGradedPairing_boundary,ha,map_zero])
    (averageGradedPairing_transpose d H X (n-1) a) (averageGradedPairing d H Y n b)
    (by rw [averageGradedPairing_boundary,hb,averageGradedPairing_push])
    (averageGradedPairing_transpose d H Y n b)

@[simp] theorem relativeSymmetricStructureOfDiagonal_boundary
    (a : GradedPairing d X (n-1)) (ha : pairingBoundary d X (n-1) a = 0)
    (b : GradedPairing d Y n) (hb : pairingBoundary d Y n b = pushPairing d g (n-1) a) :
    (relativeSymmetricStructureOfDiagonal d H g a ha b hb).boundaryStructure =
      symmetricStructureOfDiagonal d H a ha := rfl

end RelativePairing

section RelativeAlexanderWhitney

variable {C : Type w} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℚ C]
    (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C:=C))
    {G : Type u} [Group G] {S T S' T' : SSet.{u}}
    {A : SimplicialGroupAction G S} {A' : SimplicialGroupAction G S'}
    {f : S ⟶ T} {f' : S' ⟶ T'}
    (P : FreeSimplicialOrbit A f) (P' : FreeSimplicialOrbit A' f')
    {X Y : ProjectiveChain (C:=C)}
    (L : EquivariantProjectiveChainMap A d Y) (L' : EquivariantProjectiveChainMap A' d X)
    (g : X ⟶ Y) (a : S' ⟶ S) (b : T' ⟶ T)
    (ha : ∀ n t x, a.app _ (@SMul.smul G _ (A'.action n).toSMul t x) =
      @SMul.smul G _ (A.action n).toSMul t (a.app _ x))
    (hb : a ≫ f = f' ≫ b)
    (hg : L'.push A' d g = L.pull A d a ha)

def relativeBoundaryDiagonal (n : ℕ) (z : freeSimplicialChain T' n) :
    GradedPairing d X (((n+1 : ℕ):ℤ)-1) :=
  fun t => projectiveDiagonal A' d L' P' n z ⟨t.val, by have h := t.property; omega⟩

include hb hg in
theorem projectiveDiagonal_relativeBoundary (n : ℕ)
    (c : freeSimplicialChain T (n+1)) (z : freeSimplicialChain T' n)
    (hz : freeSimplicialBoundary T n c = freeSimplicialMap b n z) :
    pairingBoundary d Y (n+1 : ℕ) (projectiveDiagonal A d L P (n+1) c) =
      pushPairing d g (((n+1 : ℕ):ℤ)-1) (relativeBoundaryDiagonal d P' L' n z) := by
  funext t
  let t' : GradingIndex (n:ℤ) := ⟨t.val, by have h := t.property; omega⟩
  have he := projectiveDiagonal_boundary A d L P n c t'
  rw [hz,←projectiveDiagonal_pull A d L P a ha P' b hb n z,←hg,
    projectiveDiagonal_push A' d L' P' g n z] at he
  exact he

theorem relativeBoundaryDiagonal_cycle (n : ℕ) (z : freeSimplicialChain T' n)
    (hz : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T' k (h ▸ z)=0) :
    pairingBoundary d X (((n+1 : ℕ):ℤ)-1) (relativeBoundaryDiagonal d P' L' n z) = 0 := by
  let q := projectiveDiagonal A' d L' P' n z
  have hq : pairingBoundary d X n q = 0 := projectiveDiagonal_cycle A' d L' P' n z hz
  let m : ℤ := ((n+1 : ℕ):ℤ)-1
  have aux (k : ℤ) (hk : k=(n:ℤ)) :
      pairingBoundary d X k (fun t => q ⟨t.val,t.property.trans hk⟩) = 0 := by
    subst k
    exact hq
  exact aux m (by dsimp [m]; omega)

include hb hg in
def relativeSymmetricStructureOfCoverCycle (n : ℕ)
    (c : freeSimplicialChain T (n+1)) (z : freeSimplicialChain T' n)
    (hz : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T' k (h ▸ z)=0)
    (hc : freeSimplicialBoundary T n c = freeSimplicialMap b n z) :
    RelativeSymmetricStructure d g ((n+1 : ℕ):ℤ) :=
  relativeSymmetricStructureOfDiagonal d H g _ (relativeBoundaryDiagonal_cycle d P' L' n z hz) _
    (projectiveDiagonal_relativeBoundary d P P' L L' g a b ha hb hg n c z hc)

end RelativeAlexanderWhitney




section GroupRingCapLinearity

variable {G : Type u} [Group G] {S T : SSet.{u}} {A : SimplicialGroupAction G S} {f : S ⟶ T}
    (P : FreeSimplicialOrbit A f)

theorem groupRingCapMap_neg (p q n : ℕ) (h : p+q=n) (z : freeSimplicialChain T n) :
    groupRingCapMap P p q n h (-z) = -groupRingCapMap P p q n h z := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro φ
  exact map_neg (groupRingCap P p q n h φ) z

set_option backward.isDefEq.respectTransparency false in
theorem groupRingCapComponent_neg (n : ℕ) (z : freeSimplicialChain T n) (i : ℤ) :
    groupRingCapComponent P n (-z) i = -groupRingCapComponent P n z i := by
  by_cases hi : 0 ≤ i ∧ i ≤ n
  · simp only [groupRingCapComponent,dite_eq_left hi,groupRingCapMap_neg]
    rw [neg_comp,comp_neg]
  · simp only [groupRingCapComponent,dite_eq_right hi,neg_zero]

end GroupRingCapLinearity

section RelativeGroupRingCap

variable {G : Type u} [Group G] {S T S' T' : SSet.{u}}
    {A : SimplicialGroupAction G S} {A' : SimplicialGroupAction G S'}
    {f : S ⟶ T} {f' : S' ⟶ T'}
    (P : FreeSimplicialOrbit A f) (P' : FreeSimplicialOrbit A' f')
    (a : S' ⟶ S) (b : T' ⟶ T)
    (ha : ∀ n t x, a.app _ (@SMul.smul G _ (A'.action n).toSMul t x) =
      @SMul.smul G _ (A.action n).toSMul t (a.app _ x))
    (hb : a ≫ f = f' ≫ b)

local notation "F" => equivariantSimplicialMap A' A a ha

set_option backward.isDefEq.respectTransparency false in
include P' hb in
theorem groupRingCapMap_boundary_projection_zero (p q : ℕ)
    (w : freeSimplicialChain T (p+q+1)) (z : freeSimplicialChain T' (p+q))
    (h : freeSimplicialBoundary T (p+q) w = freeSimplicialMap b (p+q) z) :
    groupRingCapMap P p q (p+q) rfl (freeSimplicialBoundary T (p+q) w) ≫ (cokernel.π F).f q = 0 := by
  have hπ := congrArg (fun f => f.f q) (cokernel.condition F)
  change (F).f q ≫ (cokernel.π F).f q = 0 at hπ
  rw [h,←groupRingCapMap_natural a ha P' P b hb p q (p+q) rfl z]
  simp only [Category.assoc,hπ,comp_zero]

set_option backward.isDefEq.respectTransparency false in
include P' hb in
theorem groupRingCapMap_relative_comm_nat (p q : ℕ)
    (w : freeSimplicialChain T (p+q+1)) (z : freeSimplicialChain T' (p+q))
    (h : freeSimplicialBoundary T (p+q) w = freeSimplicialMap b (p+q) z) :
    (groupRingCapMap P p (q+1) (p+q+1) (by omega) w ≫ (cokernel.π F).f (q+1)) ≫
      (cokernel F).d (q+1) q =
      ((-1:ℚ)^(p+1) • groupRingDualCoboundary A p) ≫
        groupRingCapMap P (p+1) q (p+q+1) (by omega) w ≫ (cokernel.π F).f q := by
  let x := groupRingCapMap P p (q+1) (p+q+1) (by omega) w
  let y := groupRingCapMap P (p+1) q (p+q+1) (by omega) w
  let π := cokernel.π F
  let d := equivariantChainBoundary A q
  let δ := groupRingDualCoboundary A p
  have hπ : π.f (q+1) ≫ (cokernel F).d (q+1) q = d ≫ π.f q := by
    rw [π.comm, equivariantSimplicialComplex_d]
  have hzero := groupRingCapMap_boundary_projection_zero P P' a b ha hb p q w z h
  have he := groupRingCapMap_boundary_eq P p q w
  rw [he] at hzero
  change (δ ≫ y + (-1:ℚ)^p • (x ≫ d)) ≫ π.f q = 0 at hzero
  rw [add_comp,CategoryTheory.Linear.smul_comp] at hzero
  have hs : ((-1:ℚ)^p)*(-1)^p=1 := by rw [←mul_pow]; norm_num
  have hh := congrArg (fun t => (-1:ℚ)^p • t) hzero
  rw [smul_add,smul_smul,hs,one_smul,smul_zero] at hh
  change (x ≫ π.f (q+1)) ≫ (cokernel F).d (q+1) q =
    ((-1:ℚ)^(p+1) • δ) ≫ y ≫ π.f q
  rw [Category.assoc,hπ,CategoryTheory.Linear.smul_comp,pow_succ,mul_smul,neg_one_smul]
  simp only [Category.assoc] at hh ⊢
  simpa only [neg_comp, smul_neg] using eq_neg_of_add_eq_zero_right hh


abbrev relativeGroupRingCapTarget (n : ℕ) : CochainComplex (Rep.{u} ℚ G) ℤ :=
  (cokernel F).extend (ComplexShape.embeddingUpIntLE n)

def relativeGroupRingCapComponent (n : ℕ) (w : freeSimplicialChain T n) (i : ℤ) :
    (groupRingCapSource A).X i ⟶ (relativeGroupRingCapTarget a ha n).X i :=
  groupRingCapComponent P n w i ≫
    (extendMap (cokernel.π F) (ComplexShape.embeddingUpIntLE n)).f i

set_option backward.isDefEq.respectTransparency false in
theorem relativeGroupRingCapComponent_nat (p q n : ℕ) (h : p+q=n)
    (w : freeSimplicialChain T n) :
    relativeGroupRingCapComponent P a ha n w p =
      ((signedGroupRingDualComplex A).extendXIso (ComplexShape.embeddingUpIntGE 0)
        (show (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) by simp [ComplexShape.embeddingUpIntGE])).hom ≫
      (groupRingCapMap P p q n h w ≫ (cokernel.π F).f q) ≫
      ((cokernel F).extendXIso (ComplexShape.embeddingUpIntLE n)
        (show (ComplexShape.embeddingUpIntLE n).f q=(p:ℤ) by
          change (n:ℤ)-q=p
          omega)).inv := by
  have hq : (ComplexShape.embeddingUpIntLE n).f q = (p:ℤ) := by
    change (n:ℤ)-q=p
    omega
  rw [relativeGroupRingCapComponent,groupRingCapComponent_nat P p q n h w,
    HomologicalComplex.extendMap_f _ _ hq]
  let e := (equivariantSimplicialComplex A).extendXIso (ComplexShape.embeddingUpIntLE n) hq
  have he : e.inv ≫ e.hom ≫ (cokernel.π F).f q ≫
      ((cokernel F).extendXIso (ComplexShape.embeddingUpIntLE n) hq).inv =
      (cokernel.π F).f q ≫ ((cokernel F).extendXIso (ComplexShape.embeddingUpIntLE n) hq).inv :=
    e.inv_hom_id_assoc _
  simp only [Category.assoc, e] at he ⊢
  rw [he]

include P' hb in
theorem relativeGroupRingCapComponent_comm_nat (p q : ℕ) (w : freeSimplicialChain T (p+q+1))
    (z : freeSimplicialChain T' (p+q))
    (h : freeSimplicialBoundary T (p+q) w = freeSimplicialMap b (p+q) z) :
    relativeGroupRingCapComponent P a ha (p+q+1) w (p:ℤ) ≫
      (relativeGroupRingCapTarget a ha (p+q+1)).d (p:ℤ) ((p+1:ℕ):ℤ) =
      (groupRingCapSource A).d (p:ℤ) ((p+1:ℕ):ℤ) ≫
        relativeGroupRingCapComponent P a ha (p+q+1) w ((p+1:ℕ):ℤ) := by
  let E := ComplexShape.embeddingUpIntGE 0
  let J := ComplexShape.embeddingUpIntLE ((p+q+1:ℕ):ℤ)
  have hp0 : E.f p=(p:ℤ) := by simp [E,ComplexShape.embeddingUpIntGE]
  have hp1 : E.f (p+1)=((p+1:ℕ):ℤ) := by simp [E,ComplexShape.embeddingUpIntGE]
  have hq0 : J.f (q+1)=p := by
    change ((p+q+1:ℕ):ℤ)-((q+1:ℕ):ℤ)=(p:ℤ)
    omega
  have hq1 : J.f q=(p+1:ℕ) := by
    change ((p+q+1:ℕ):ℤ)-q=((p+1:ℕ):ℤ)
    omega
  rw [relativeGroupRingCapComponent_nat P a ha p (q+1) _ (by omega),
    relativeGroupRingCapComponent_nat P a ha (p+1) q _ (by omega),
    HomologicalComplex.extend_d_eq _ _ hq0 hq1,HomologicalComplex.extend_d_eq _ _ hp0 hp1,
    signedGroupRingDualComplex_d]
  exact conjugatedChainSquare
    ((signedGroupRingDualComplex A).extendXIso E hp0)
    ((cokernel F).extendXIso J hq0)
    ((signedGroupRingDualComplex A).extendXIso E hp1)
    ((cokernel F).extendXIso J hq1)
    _ _ _ _ (groupRingCapMap_relative_comm_nat P P' a b ha hb p q w z h)

include P' hb in
def relativeGroupRingCapComplexMap (n : ℕ) (w : freeSimplicialChain T (n+1))
    (z : freeSimplicialChain T' n)
    (h : freeSimplicialBoundary T n w = freeSimplicialMap b n z) :
    groupRingCapSource A ⟶ relativeGroupRingCapTarget a ha (n+1) where
  f := relativeGroupRingCapComponent P a ha (n+1) w
  comm' i j hij := by
    have hj : j = i+1 := hij.symm
    by_cases hi : i<0
    · have h0 : IsZero ((groupRingCapSource A).X i) :=
        (signedGroupRingDualComplex A).isZero_extend_X (ComplexShape.embeddingUpIntGE 0) i
          (fun p hp => by change (0:ℤ)+p=i at hp; omega)
      exact h0.eq_of_src _ _
    by_cases hj' : ((n+1:ℕ):ℤ)<j
    · have h0 : IsZero ((relativeGroupRingCapTarget a ha (n+1)).X j) :=
        (cokernel F).isZero_extend_X (ComplexShape.embeddingUpIntLE (n+1:ℕ)) j
          (fun q hq => by change ((n+1:ℕ):ℤ)-q=j at hq; omega)
      exact h0.eq_of_tgt _ _
    obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
    have hj'' : j=(p+1:ℕ) := by omega
    subst j
    have hn : p≤n := by omega
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hn
    subst n
    exact relativeGroupRingCapComponent_comm_nat P P' a b ha hb p q w z h

end RelativeGroupRingCap

section Reflection

variable {C : Type w} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℚ C]
    (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C:=C))
    {G : Type u} [Group G] {S T : SSet.{u}} {A : SimplicialGroupAction G S}
    {f : S ⟶ T} (P : FreeSimplicialOrbit A f)
    {X : ProjectiveChain (C:=C)} (L : EquivariantProjectiveChainMap A d X)
    (g : X ⟶ X) (a : S ⟶ S) (b : T ⟶ T)
    (ha : ∀ n t x, a.app _ (@SMul.smul G _ (A.action n).toSMul t x) =
      @SMul.smul G _ (A.action n).toSMul t (a.app _ x))
    (hb : a ≫ f = f ≫ b)
    (hg : L.push A d g = L.pull A d a ha)

include hb hg in
theorem symmetricCycleDiagonal_antiInvariant (n : ℕ) (z : freeSimplicialChain T n)
    (hz : freeSimplicialMap b n z = -z) :
    pushPairing d g n (averageGradedPairing d H X n (projectiveDiagonal A d L P n z)) =
      -averageGradedPairing d H X n (projectiveDiagonal A d L P n z) := by
  have h := projectiveDiagonal_pull A d L P a ha P b hb n z
  rw [←hg,projectiveDiagonal_push,hz] at h
  change pushPairing d g n (projectiveDiagonal A d L P n z) =
    projectiveDiagonalAddHom A d L P n (-z) at h
  rw [map_neg] at h
  rw [averageGradedPairing_push,h,map_neg]
  rfl

end Reflection

section ClosedCapEquivalence

variable {V : Type w} [Category.{v} V] [Preadditive V] [HasZeroObject V]

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

def chainHomotopyEquivExtend {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    {C D : HomologicalComplex V c} (E : HomotopyEquiv C D) (e : c.Embedding c') [e.IsRelIff] :
    HomotopyEquiv (C.extend e) (D.extend e) where
  hom := extendMap E.hom e
  inv := extendMap E.inv e
  homotopyHomInvId := by
    rw [←HomologicalComplex.extendMap_comp,←HomologicalComplex.extendMap_id]
    exact E.homotopyHomInvId.extend e
  homotopyInvHomId := by
    rw [←HomologicalComplex.extendMap_comp,←HomologicalComplex.extendMap_id]
    exact E.homotopyInvHomId.extend e

theorem extendMap_rat_smul {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    [CategoryTheory.Linear ℚ V] {C D : HomologicalComplex V c} (f : C ⟶ D) (r : ℚ)
    (e : c.Embedding c') : extendMap (r • f) e = r • extendMap f e := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases h : ∃ p, e.f p = i
  · obtain ⟨p,hp⟩ := h
    change (extendMap (r • f) e).f i = r • (extendMap f e).f i
    rw [HomologicalComplex.extendMap_f _ _ hp,HomologicalComplex.extendMap_f _ _ hp,HomologicalComplex.smul_f_apply]
    simp only [CategoryTheory.Linear.comp_smul,CategoryTheory.Linear.smul_comp]
  · exact (C.isZero_extend_X e i (fun p hp => h ⟨p,hp⟩)).eq_of_src _ _

def chainHomotopyEquivExtendBiprod {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    [HasBinaryBiproducts V] {C D T : HomologicalComplex V c} (E : HomotopyEquiv (C ⊞ D) T)
    (e : c.Embedding c') [e.IsRelIff] : HomotopyEquiv (C.extend e ⊞ D.extend e) (T.extend e) :=
  (HomotopyEquiv.ofIso ((e.extendFunctor V).mapBiprod C D).symm).trans (chainHomotopyEquivExtend E e)

theorem chainHomotopyEquivExtendBiprod_inl {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    [HasBinaryBiproducts V] {C D T : HomologicalComplex V c} (E : HomotopyEquiv (C ⊞ D) T)
    (e : c.Embedding c') [e.IsRelIff] :
    biprod.inl ≫ (chainHomotopyEquivExtendBiprod E e).hom = extendMap (biprod.inl ≫ E.hom) e := by
  change biprod.inl ≫ ((e.extendFunctor V).mapBiprod C D).inv ≫ (e.extendFunctor V).map E.hom =
    (e.extendFunctor V).map (biprod.inl ≫ E.hom)
  rw [Functor.mapBiprod_inv,biprod.inl_desc_assoc,Functor.map_comp]

theorem chainHomotopyEquivExtendBiprod_inr {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    [HasBinaryBiproducts V] {C D T : HomologicalComplex V c} (E : HomotopyEquiv (C ⊞ D) T)
    (e : c.Embedding c') [e.IsRelIff] :
    biprod.inr ≫ (chainHomotopyEquivExtendBiprod E e).hom = extendMap (biprod.inr ≫ E.hom) e := by
  change biprod.inr ≫ ((e.extendFunctor V).mapBiprod C D).inv ≫ (e.extendFunctor V).map E.hom =
    (e.extendFunctor V).map (biprod.inr ≫ E.hom)
  rw [Functor.mapBiprod_inv,biprod.inr_desc_assoc,Functor.map_comp]

theorem chainHomotopyEquivExtendBiprod_reflection {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    [HasBinaryBiproducts V] {C D T : HomologicalComplex V c} (E : HomotopyEquiv (C ⊞ D) T)
    (e : c.Embedding c') [e.IsRelIff] (r : T ⟶ T)
    (h : chainBiprodReflection C D ≫ E.hom = E.hom ≫ r) :
    chainBiprodReflection (C.extend e) (D.extend e) ≫ (chainHomotopyEquivExtendBiprod E e).hom =
      (chainHomotopyEquivExtendBiprod E e).hom ≫ extendMap r e := by
  let F := e.extendFunctor V
  change chainBiprodReflection _ _ ≫ (F.mapBiprod C D).inv ≫ F.map E.hom =
    ((F.mapBiprod C D).inv ≫ F.map E.hom) ≫ F.map r
  rw [Functor.mapBiprod_inv]
  apply biprod.hom_ext'
  · simp only [Category.assoc,chainBiprodReflection,biprod.inl_map_assoc,biprod.inl_desc_assoc,
      Category.id_comp,←Functor.map_comp]
    exact congrArg F.map (by simpa only [Category.assoc,chainBiprodReflection,biprod.inl_map_assoc,
      Category.id_comp] using congrArg (fun t => (biprod.inl : C ⟶ C ⊞ D) ≫ t) h)
  · simp only [Category.assoc,chainBiprodReflection,biprod.inr_map_assoc,biprod.inr_desc_assoc,
      neg_comp,Category.id_comp,←Functor.map_neg,←Functor.map_comp]
    exact congrArg F.map (by simpa only [Category.assoc,chainBiprodReflection,biprod.inr_map_assoc,
      neg_comp,Category.id_comp] using congrArg (fun t => (biprod.inr : D ⟶ C ⊞ D) ≫ t) h)

variable {G : Type} [Group G] {n : ℕ} {M : ClosedOrientedManifold n}
    {f : M.space ⟶ classifyingSpace G}

def coverMatrixCapEquivalence (P : MatrixCoverModel M f) :
    HomotopyEquiv (coverModelRepDual P) (coverModelRepTarget P) := by
  let p := actualCoverSymmetricPoincare P
  let E : HomotopyEquiv (projectiveDualChain (coverAdjoint G) n (matrixCoverModelExtended P))
      (matrixCoverModelExtended P) :=
    ⟨p.structureData.chainMap (coverAdjoint G),p.homotopyInverse,p.formInv,p.invForm⟩
  let Er := E.copy (actualCoverRawSym_homotopy P).symm
  let Fun := matrixCoverRepFunctor (G:=G)
  let Er' := Fun.mapHomotopyEquiv Er
  let R := chainHomotopyEquivExtend Er' (reverseChainEmbeddingDown n)
  let D := reverseExtensionIso n ((Fun.mapHomologicalComplex (.down ℤ)).obj
    (projectiveDualChain (coverAdjoint G) n (matrixCoverModelExtended P)))
  let T := reverseExtensionIso n ((Fun.mapHomologicalComplex (.down ℤ)).obj (matrixCoverModelExtended P))
  let S := (HomotopyEquiv.ofIso D).trans (R.trans (HomotopyEquiv.ofIso T.symm))
  have hS : S.hom = reversedCoverRepMap n (coverMatrixRawCap P) := by
    change D.hom ≫ extendMap ((Fun.mapHomologicalComplex (.down ℤ)).map (coverMatrixRawCap P))
      (reverseChainEmbeddingDown n) ≫ T.inv = _
    dsimp only [D,T]
    rw [←Category.assoc,reverseExtensionIso_natural,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  let Q := (HomotopyEquiv.ofIso (coverRealizedDualIso P).symm).trans
    (S.trans (HomotopyEquiv.ofIso (coverRealizedTargetIso P)))
  exact Q.copy (g:=coverMatrixCapMap P) (Homotopy.ofEq (by
    change (coverRealizedDualIso P).inv ≫ S.hom ≫ (coverRealizedTargetIso P).hom =
      (coverRealizedDualIso P).inv ≫ reversedCoverRepMap n (coverMatrixRawCap P) ≫ (coverRealizedTargetIso P).hom
    rw [hS]))

theorem coverMatrixCapEquivalence_hom (P : MatrixCoverModel M f) :
    (coverMatrixCapEquivalence P).hom = coverMatrixCapMap P := rfl

theorem coverFundamentalCapMap_homotopyEquiv (M : ClosedOrientedManifold n)
    (f : M.space ⟶ classifyingSpace G) :
    ∃ E : HomotopyEquiv (groupRingCapSource (classifyingCoverSingularAction f))
      (groupRingCapTarget (classifyingCoverSingularAction f) n), E.hom = coverFundamentalCapMap M f := by
  let P := (matrixCoverModel_exists M f).some
  let A := classifyingCoverSingularAction f
  let D := chainHomotopyEquivExtend
    ((repSignedDualHomotopyEquiv P.equivalence.symm).trans (HomotopyEquiv.ofIso (repSignedDual_equivariantSingularIso A)))
    (ComplexShape.embeddingUpIntGE 0)
  let T := chainHomotopyEquivExtend P.equivalence (ComplexShape.embeddingUpIntLE n)
  let E := D.symm.trans ((coverMatrixCapEquivalence P).trans T)
  have h : E.hom = D.inv ≫ coverMatrixCapMap P ≫ T.hom := by
    change D.inv ≫ (coverMatrixCapEquivalence P).hom ≫ T.hom = _
    rw [coverMatrixCapEquivalence_hom]
  have hd : D.hom = coverModelToSingularDual P := rfl
  have ht : T.inv = coverSingularToModelTarget P := rfl
  have hc : coverMatrixCapMap P = D.hom ≫ coverFundamentalCapMap M f ≫ T.inv := by
    simpa only [hd,ht,Category.assoc] using coverMatrixCapMap_comparison P
  have he : Homotopy E.hom (coverFundamentalCapMap M f) := by
    rw [h,hc]
    have h₁ := D.homotopyInvHomId.compRightId (coverFundamentalCapMap M f ≫ T.inv ≫ T.hom)
    have h₂ := T.homotopyInvHomId.compLeftId (coverFundamentalCapMap M f)
    exact (Homotopy.ofEq (by simp only [Category.assoc])).trans (h₁.trans h₂)
  exact ⟨E.copy he,rfl⟩

theorem coverCapMapOfFundamentalCycle_homotopyEquiv (M : ClosedOrientedManifold n)
    (f : M.space ⟶ classifyingSpace G)
    (z : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (TopCat.toSSet.obj M.space)) n).g.hom)
    (hz : chainClass _ n z = chainClass _ n M.fundamentalFreeCycleData) :
    ∃ E : HomotopyEquiv (groupRingCapSource (classifyingCoverSingularAction f))
      (groupRingCapTarget (classifyingCoverSingularAction f) n),
      E.hom = groupRingCapComplexMap (classifyingCoverSingularFreeOrbit f) n z.val
        (freeSimplicialCycle_boundary_zero n z) := by
  obtain ⟨E,hE⟩ := coverFundamentalCapMap_homotopyEquiv M f
  obtain ⟨H⟩ := groupRingCapComplexMap_homotopyOfSameClass (classifyingCoverSingularFreeOrbit f)
    n M.fundamentalFreeCycleData z hz.symm
  have h : Homotopy E.hom (groupRingCapComplexMap (classifyingCoverSingularFreeOrbit f) n z.val
      (freeSimplicialCycle_boundary_zero n z)) := by
    rw [hE]
    exact H
  exact ⟨E.copy h,rfl⟩

end ClosedCapEquivalence

section CoverRetract

variable {G : Type} [Group G] {X Y : TopCat.{0}} (f : X ⟶ classifyingSpace G)
    (a : X ⟶ Y) (b : Y ⟶ X) (h : a ≫ b = 𝟙 X)

theorem classifyingCoverMap_embedding (hb : Topology.IsEmbedding b) :
    Topology.IsEmbedding (classifyingCoverMap f b) := by
  apply (Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).mp
  exact (hb.prodMap Topology.IsEmbedding.id).comp Topology.IsEmbedding.subtypeVal

theorem classifyingCoverMap_range :
    Set.range (classifyingCoverMap f b) = classifyingCoverFirst f ⁻¹' Set.range b := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val.1,rfl⟩
  · rintro ⟨y,hy⟩
    change b y = z.val.1 at hy
    have h : classifyingModelMap (b ≫ f) y = universalProjectionMap G z.val.2 := by
      change classifyingModelMap f (b y) = _
      rw [hy]
      exact z.property
    exact ⟨⟨(y,z.val.2),h⟩,Subtype.ext (Prod.ext hy rfl)⟩

def classifyingCoverRetractSection : classifyingCoverTop f ⟶ classifyingCoverTop (b ≫ f) := by
  have ht : a ≫ b ≫ f = f := by rw [←Category.assoc,h,Category.id_comp]
  refine TopCat.ofHom ⟨fun z => ⟨(a z.val.1,z.val.2),?_⟩,?_⟩
  · change classifyingModelMap (a ≫ b ≫ f) z.val.1 = universalProjectionMap G z.val.2
    rw [ht]
    exact z.property
  · exact (((a.hom.continuous.comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtype_val).subtype_mk _

theorem classifyingCoverRetractSection_comp :
    classifyingCoverRetractSection f a b h ≫ classifyingCoverMap f b = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  exact Prod.ext (ConcreteCategory.congr_hom h x.val.1) rfl

theorem classifyingCoverRetractSection_translate (g : G) :
    TopCat.ofHom (classifyingCoverTranslate f g) ≫ classifyingCoverRetractSection f a b h =
      classifyingCoverRetractSection f a b h ≫ TopCat.ofHom (classifyingCoverTranslate (b ≫ f) g) := by
  apply ConcreteCategory.hom_ext
  intro x
  exact Subtype.ext rfl

theorem classifyingCoverRetractSection_simplicialEquivariant (n : ℕ) (g : G)
    (x : classifyingCoverSingular f _⦋n⦌) :
    (TopCat.toSSet.map (classifyingCoverRetractSection f a b h)).app _
      (@SMul.smul G _ ((classifyingCoverSingularAction f).action n).toSMul g x) =
      @SMul.smul G _ ((classifyingCoverSingularAction (b ≫ f)).action n).toSMul g
        ((TopCat.toSSet.map (classifyingCoverRetractSection f a b h)).app _ x) := by
  have hh := congrArg TopCat.toSSet.map (classifyingCoverRetractSection_translate f a b h g)
  simp only [Functor.map_comp] at hh
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hh (op ⦋n⦌)) x

abbrev coverRetractSectionChain :=
  equivariantSimplicialMap (classifyingCoverSingularAction f) (classifyingCoverSingularAction (b ≫ f))
    (TopCat.toSSet.map (classifyingCoverRetractSection f a b h))
    (classifyingCoverRetractSection_simplicialEquivariant f a b h)

abbrev coverRetractProjectionChain :=
  equivariantSimplicialMap (classifyingCoverSingularAction (b ≫ f)) (classifyingCoverSingularAction f)
    (TopCat.toSSet.map (classifyingCoverMap f b)) (classifyingCoverMap_simplicialEquivariant f b)

set_option backward.isDefEq.respectTransparency false in
theorem coverRetractSectionChain_comp :
    coverRetractSectionChain f a b h ≫ coverRetractProjectionChain f b = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  let i := TopCat.toSSet.map (classifyingCoverRetractSection f a b h)
  let p := TopCat.toSSet.map (classifyingCoverMap f b)
  have hi : i ≫ p = 𝟙 _ := by
    dsimp only [i,p]
    rw [←TopCat.toSSet.map_comp,classifyingCoverRetractSection_comp,TopCat.toSSet.map_id]
  let c : freeSimplicialChain (TopCat.toSSet.obj (classifyingCoverTop f)) n := z
  change freeSimplicialMap p n (freeSimplicialMap i n c) = c
  rw [←freeSimplicialMap_comp i p n c,hi]
  have hh : ∀ w : freeSimplicialChain (TopCat.toSSet.obj (classifyingCoverTop f)) n,
      freeSimplicialMap (𝟙 _) n w = w := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add,hx,hy]
    | single x q => simp
  exact hh c

set_option backward.isDefEq.respectTransparency false in
theorem groupRingCapMap_retractPush (p q n : ℕ) (hn : p+q=n)
    (z : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    repGroupDualMap ((coverRetractProjectionChain f b).f p) ≫
      groupRingCapMap (classifyingCoverSingularFreeOrbit (b ≫ f)) p q n hn
        (freeSimplicialMap (TopCat.toSSet.map a) n z) =
      groupRingCapMap (classifyingCoverSingularFreeOrbit f) p q n hn z ≫
        (coverRetractSectionChain f a b h).f q := by
  let s := TopCat.toSSet.map (classifyingCoverRetractSection f a b h)
  have hs : s ≫ classifyingCoverSingularProjection (b ≫ f) =
      classifyingCoverSingularProjection f ≫ TopCat.toSSet.map a := by
    dsimp only [s,classifyingCoverSingularProjection]
    rw [←TopCat.toSSet.map_comp,←TopCat.toSSet.map_comp]
    rfl
  have he := groupRingCapMap_natural s (classifyingCoverRetractSection_simplicialEquivariant f a b h)
    (classifyingCoverSingularFreeOrbit f) (classifyingCoverSingularFreeOrbit (b ≫ f))
    (TopCat.toSSet.map a) hs p q n hn z
  let P := coverRetractProjectionChain f b
  let J := coverRetractSectionChain f a b h
  have hPI : repGroupDualMap (P.f p) ≫ repGroupDualMap (J.f p) = 𝟙 _ := by
    rw [←repGroupDualMap_comp,←HomologicalComplex.comp_f,coverRetractSectionChain_comp,
      HomologicalComplex.id_f,repGroupDualMap_id]
  change repGroupDualMap (J.f p) ≫ groupRingCapMap (classifyingCoverSingularFreeOrbit f) p q n hn z ≫
    J.f q = _ at he
  rw [←he]
  simp only [←Category.assoc]
  change ((repGroupDualMap (P.f p) ≫ repGroupDualMap (J.f p)) ≫
    groupRingCapMap (classifyingCoverSingularFreeOrbit f) p q n hn z) ≫ J.f q =
    groupRingCapMap (classifyingCoverSingularFreeOrbit f) p q n hn z ≫ J.f q
  rw [hPI,Category.id_comp]

theorem coverModuleFiniteProjectiveModel_of_retract {n : ℕ} (M : ClosedOrientedManifold n)
    (a : X ⟶ M.space) (b : M.space ⟶ X) (h : a ≫ b = 𝟙 X) :
    ∃ D : ChainComplex (ModuleCat (MonoidAlgebra ℚ G)) ℕ,
      Nonempty (HomotopyEquiv D (coverGroupRingChains f)) ∧
      (∀ q, Projective (D.X q)) ∧ (∀ q, n<q → IsZero (D.X q)) ∧
      (∀ q, Module.Finite (MonoidAlgebra ℚ G) (D.X q)) := by
  obtain ⟨F,⟨e⟩,_,hFzero,hF⟩ := coverModuleFiniteProjectiveModel M (b ≫ f)
  let E := Rep.equivalenceModuleMonoidAlgebra (k:=ℚ) (G:=G)
  let J := E.functor.mapHomologicalComplex (.down ℕ)
  let a' := J.map (coverRetractSectionChain f a b h)
  let b' := J.map (coverRetractProjectionChain f b)
  have h' : a' ≫ b' = 𝟙 _ := by
    change J.map (coverRetractSectionChain f a b h) ≫ J.map (coverRetractProjectionChain f b) = _
    rw [←J.map_comp,coverRetractSectionChain_comp,J.map_id]
  let g := a' ≫ e.inv
  let i := e.hom ≫ b'
  have H : Homotopy (𝟙 (coverGroupRingChains f)) (g ≫ i) := by
    have t := (e.homotopyInvHomId.compLeft a').compRight b'
    rw [Category.comp_id,h'] at t
    simpa only [g,i,Category.assoc] using t.symm
  let T := boundedDominatedChain g i H n
  let t := boundedDominatedChainEquiv g i H n hFzero
  let HD : ChainDomination (coverGroupRingChains f) F := ⟨g,i,H⟩
  have hC (q : ℕ) : Projective ((coverGroupRingChains f).X q) :=
    (E.map_projective_iff _).mpr (orbitChain_projective (classifyingCoverSingularFreeOrbit f) q)
  have hp : ∀ q, Projective (T.X q) := boundedDominatedChain_projective g i H n hFzero hC
  have hz : ∀ q, n<q → IsZero (T.X q) := boundedDominatedChain_zero g i H n hFzero
  obtain ⟨D,⟨s⟩,hs,hz',hf⟩ := finiteProjectiveModel_of_bounded_domination (HD.transport t) n hF hp hz
  exact ⟨D,⟨s.trans t⟩,hs,hz',hf⟩

end CoverRetract



section RelativeSingularNaturality

open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

variable (R : Type) [CommRing R]
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {U : Set X} {V : Set Y} {W : Set Z}
    (f : C(X,Y)) (g : C(Y,Z))
    (hf : Set.MapsTo f U V) (hg : Set.MapsTo g V W)

theorem relativeSingularInducedMap_comp :
    (Relative.inducedMap R V W g hg).comp (Relative.inducedMap R U V f hf) =
      Relative.inducedMap R U W (g.comp f) (hg.comp hf) := by
  apply ChainMap.ext
  funext n
  apply LinearMap.ext
  intro x
  obtain ⟨c,rfl⟩ := (Chains.supportedComplex R U).shortExact.surjective n x
  change (Chains.supportedComplex R W).projection.f n (push R g n (push R f n c)) =
    (Chains.supportedComplex R W).projection.f n (push R (g.comp f) n c)
  exact congrArg (fun u : Chains R Z n => (Chains.supportedComplex R W).projection.f n u)
    (push_comp R f g n c)

end RelativeSingularNaturality


section LocalExcision

open OAI.Topology.SingularHomology

variable (R : Type) [CommRing R]
    {X Y : Type} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] [T1Space Y]

theorem localRelative_quasiIso_of_open_neighborhood (f : C(X,Y)) (x : X)
    (U : Set X) (hU : IsOpen U) (hx : x ∈ U)
    (hf : f ⁻¹' {f x} = {x})
    (hE : Topology.IsOpenEmbedding (f.comp (Chains.inclusion U))) :
    (Relative.inducedMap R ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) f
      (fun y hy hy' => hy (show y ∈ ({x} : Set X) from hf ▸ hy'))).QuasiIso := by
  let i := Chains.inclusion U
  let g := f.comp i
  let A : Set X := {x}ᶜ
  let B : Set Y := {f x}ᶜ
  let A' := i ⁻¹' A
  have hg : g ⁻¹' B = A' := by
    change i ⁻¹' (f ⁻¹' ({f x}ᶜ : Set Y)) = i ⁻¹' ({x}ᶜ : Set X)
    rw [Set.preimage_compl,hf]
  let hi : Set.MapsTo i A' A := fun _ h => h
  let hgi : Set.MapsTo g A' B := fun t h => show t ∈ g ⁻¹' B from hg.symm ▸ h
  let hfb : Set.MapsTo f A B := fun y hy hy' => hy (show y ∈ ({x} : Set X) from hf ▸ hy')
  have hcover : Set.range i ∪ A = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    by_cases hy : y=x
    · exact Or.inl ⟨⟨x,hx⟩,hy.symm⟩
    · exact Or.inr hy
  have hcover' : Set.range g ∪ B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    by_cases hy : y=f x
    · exact Or.inl ⟨⟨x,hx⟩,hy.symm⟩
    · exact Or.inr hy
  have h₁ := Relative.excision R i (isOpen_compl_singleton : IsOpen A)
    hU.isOpenEmbedding_subtypeVal hcover
  have h₂ : (Relative.inducedMap R A' B g hgi).QuasiIso := by
    have he (S : Set U) (hs : g ⁻¹' B = S) (hm : Set.MapsTo g S B) :
        (Relative.inducedMap R S B g hm).QuasiIso := by
      subst S
      exact Relative.excision R g (isOpen_compl_singleton : IsOpen B) hE hcover'
    exact he A' hg hgi
  have he : (Relative.inducedMap R A B f hfb).comp (Relative.inducedMap R A' A i hi) =
      Relative.inducedMap R A' B g hgi :=
    relativeSingularInducedMap_comp R i f hi hfb
  rw [←he] at h₂
  intro n
  have h₂' := h₂ n
  rw [ChainMap.homologyMap_comp] at h₂'
  constructor
  · intro y z hyz
    obtain ⟨a,rfl⟩ := (h₁ n).surjective y
    obtain ⟨b,rfl⟩ := (h₁ n).surjective z
    exact congrArg _ (h₂'.injective hyz)
  · intro y
    obtain ⟨z,hz⟩ := h₂'.surjective y
    exact ⟨(Relative.inducedMap R A' A i hi).homologyMap n z,hz⟩

end LocalExcision

section OffCenterBall

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def puncturedTranslation (y : E) : puncturedSpace E ≃ₜ (↥({y}ᶜ : Set E)) :=
  (IsometryEquiv.vaddConst y).toHomeomorph.subtype (fun x => by
    change x ≠ 0 ↔ x + y ≠ y
    exact ⟨fun h he => h (add_right_cancel (he.trans (zero_add y).symm)),
      fun h he => h (by rw [he,zero_add])⟩)

def outsideBallOffCenterInclusion (R : ℝ) (y : E) (hy : ‖y‖ < R) :
    C(outsideClosedBall E R,↥({y}ᶜ : Set E)) := by
  have h (x : outsideClosedBall E R) : x.val ∈ ({y}ᶜ : Set E) := by
    intro he
    exact hy.not_ge (le_trans x.property.le (le_of_eq (congrArg (fun a : E => ‖a‖) he)))
  exact ⟨fun x => ⟨x.val,h x⟩,continuous_subtype_val.subtype_mk _⟩

theorem outsideBallOffCenterHomotopy (R : ℝ) (y : E) (hy : ‖y‖ < R) :
    (outsideBallOffCenterInclusion R y hy).Homotopic
      (((puncturedTranslation y : C(puncturedSpace E,↥({y}ᶜ : Set E)))).comp
        (outsideClosedBallInclusion E R ((norm_nonneg y).trans hy.le))) := by
  have hmem (p : unitInterval × outsideClosedBall E R) : p.2.val+(p.1:ℝ) • y ∈ ({y}ᶜ : Set E) := by
    intro h
    have he : p.2.val = (1-(p.1:ℝ)) • y := by
      rw [sub_smul,one_smul,eq_sub_iff_add_eq]
      exact h
    have hn : ‖p.2.val‖ ≤ ‖y‖ := by
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ p.1.property.1)
    exact (not_lt_of_ge hn) (hy.trans p.2.property)
  refine ⟨{
    toFun := fun p => ⟨p.2.val+(p.1:ℝ) • y,hmem p⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · exact ((continuous_subtype_val.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _
  · intro x
    apply Subtype.ext
    change x.val+(0:ℝ) • y = x.val
    rw [zero_smul,add_zero]
  · intro x
    apply Subtype.ext
    change x.val+(1:ℝ) • y = x.val+y
    rw [one_smul]


open OAI.Topology.SingularHomology in
theorem outsideBallOffCenterRelative_quasiIso (R₀ : Type) [CommRing R₀]
    (R : ℝ) (y : E) (hy : ‖y‖ < R) :
    (Relative.inducedMap R₀ (Set.ofPred fun x : E => R < ‖x‖) ({y}ᶜ : Set E)
      (ContinuousMap.id E) (fun _ hx => (outsideBallOffCenterInclusion R y hy ⟨_,hx⟩).property)).QuasiIso := by
  let U : Set E := Set.ofPred (fun x => R < ‖x‖)
  let V : Set E := {y}ᶜ
  let h : Set.MapsTo (ContinuousMap.id E) U V :=
    fun x hx => (outsideBallOffCenterInclusion R y hy ⟨x,hx⟩).property
  change (Relative.inducedMap R₀ U V (ContinuousMap.id E) h).QuasiIso
  apply Relative.quasiIso_of_pair
  · intro n
    change Function.Bijective (Homology.map R₀ (ContinuousMap.id E) n)
    rw [Homology.map_id]
    exact Function.bijective_id
  · intro n
    change Function.Bijective (Homology.map R₀ (outsideBallOffCenterInclusion R y hy) n)
    rw [Homology.map_eq_of_homotopic R₀ (outsideBallOffCenterHomotopy R y hy)]
    let e := (outsideClosedBallHomotopyEquiv E R ((norm_nonneg y).trans hy.le)).trans
      (puncturedTranslation y).toHomotopyEquiv
    exact Homology.quasiIso_of_homotopy_inverse R₀ e.toFun e.invFun e.left_inv e.right_inv n


section SupportSpecialization

open OAI.Topology.SingularHomology

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [ProperSpace E]
    (j : C(E,Z)) (hj : Topology.IsOpenEmbedding j)

abbrev embeddedClosedBall (R : ℝ) : Set Z := j '' Metric.closedBall (0 : E) R

include hj in
theorem embeddedClosedBall_specialize_quasiIso (R₀ : Type) [CommRing R₀]
    (R : ℝ) (y : E) (hy : ‖y‖ < R) :
    (Relative.inducedMap R₀ (embeddedClosedBall j R)ᶜ ({j y}ᶜ : Set Z)
      (ContinuousMap.id Z) (fun z hz h => hz ⟨y,by simpa only [Metric.mem_closedBall,dist_zero_right] using hy.le,h.symm⟩)).QuasiIso := by
  let U : Set E := Set.ofPred (fun x => R < ‖x‖)
  let V : Set Z := (embeddedClosedBall j R)ᶜ
  let U' : Set E := {y}ᶜ
  let V' : Set Z := {j y}ᶜ
  have hU : j ⁻¹' V = U := by
    rw [show V = (j '' Metric.closedBall (0 : E) R)ᶜ from rfl,Set.preimage_compl,
      Set.preimage_image_eq _ hj.injective]
    ext x
    simp only [Set.mem_compl_iff,Metric.mem_closedBall,dist_zero_right,not_le,U,Set.mem_ofPred_eq]
  have hU' : j ⁻¹' V' = U' := by
    ext x
    simp only [U',V',Set.mem_preimage,Set.mem_compl_iff,Set.mem_singleton_iff,hj.injective.eq_iff]
  have hV : IsOpen V := ((isCompact_closedBall (0:E) R).image j.continuous).isClosed.isOpen_compl
  have hcover : Set.range j ∪ V = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z ∈ V
    · exact Or.inr hz
    · have he : z ∈ embeddedClosedBall j R := by simpa [V] using hz
      rcases he with ⟨x,_,rfl⟩
      exact Or.inl ⟨x,rfl⟩
  have hcover' : Set.range j ∪ V' = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z = j y
    · exact Or.inl ⟨y,hz.symm⟩
    · exact Or.inr hz
  let q : Set.MapsTo j U V := fun x hx => show x ∈ j ⁻¹' V from hU.symm ▸ hx
  let q' : Set.MapsTo j U' V' := fun x hx => show x ∈ j ⁻¹' V' from hU'.symm ▸ hx
  let s : Set.MapsTo (ContinuousMap.id E) U U' :=
    fun x hx => (outsideBallOffCenterInclusion R y hy ⟨x,hx⟩).property
  let t : Set.MapsTo (ContinuousMap.id Z) V V' := fun z hz h =>
    hz ⟨y,by simpa only [Metric.mem_closedBall,dist_zero_right] using hy.le,h.symm⟩
  have exc {B : Set Z} (hB : IsOpen B) (hcov : Set.range j ∪ B = Set.univ)
      (C : Set E) (hC : j ⁻¹' B = C) (u : Set.MapsTo j C B) :
      (Relative.inducedMap R₀ C B j u).QuasiIso := by
    subst C
    exact Relative.excision R₀ j hB hj hcov
  have hq := exc hV hcover U hU q
  have hq' := exc isOpen_compl_singleton hcover' U' hU' q'
  have hs : (Relative.inducedMap R₀ U U' (ContinuousMap.id E) s).QuasiIso :=
    outsideBallOffCenterRelative_quasiIso R₀ R y hy
  have he : (Relative.inducedMap R₀ V V' (ContinuousMap.id Z) t).comp
      (Relative.inducedMap R₀ U V j q) =
      (Relative.inducedMap R₀ U' V' j q').comp
        (Relative.inducedMap R₀ U U' (ContinuousMap.id E) s) := by
    rw [relativeSingularInducedMap_comp,relativeSingularInducedMap_comp]
    rfl
  intro n
  have hr := (ChainMap.quasiIso_comp _ _ hs hq') n
  rw [←he,ChainMap.homologyMap_comp] at hr
  constructor
  · intro x z hx
    obtain ⟨x',rfl⟩ := (hq n).surjective x
    obtain ⟨z',rfl⟩ := (hq n).surjective z
    exact congrArg _ (hr.injective hx)
  · intro z
    obtain ⟨w,hw⟩ := hr.surjective z
    exact ⟨(Relative.inducedMap R₀ U V j q).homologyMap n w,hw⟩


abbrev localIntegralGenerator {n : ℕ} (z : OAI.Topology.SingularHomology.Homology ℤ Z n) (x : Z) : Prop :=
  ∃ e : Relative.Homology ℤ ({x}ᶜ : Set Z) n ≃ₗ[ℤ] ℤ,
    e ((Chains.supportedComplex ℤ ({x}ᶜ : Set Z)).projection.homologyMap n z) = 1

include hj in
theorem embeddedClosedBall_localGenerator (R : ℝ) {n : ℕ} {y y' : E}
    (hy : ‖y‖ < R) (hy' : ‖y'‖ < R)
    (z : Homology ℤ Z n)
    (h : localIntegralGenerator z (j y)) : localIntegralGenerator z (j y') := by
  let B : Set Z := (embeddedClosedBall j R)ᶜ
  let xB := (Chains.supportedComplex ℤ B).projection.homologyMap n z
  have compare (v : E) (hv : ‖v‖ < R) :
      ∃ e : Relative.Homology ℤ B n ≃ₗ[ℤ] Relative.Homology ℤ ({j v}ᶜ : Set Z) n,
        e xB = (Chains.supportedComplex ℤ ({j v}ᶜ : Set Z)).projection.homologyMap n z := by
    let V : Set Z := {j v}ᶜ
    let l : Set.MapsTo (ContinuousMap.id Z) B V := fun x hx he =>
      hx ⟨v,by simpa only [Metric.mem_closedBall,dist_zero_right] using hv.le,he.symm⟩
    let m := Relative.inducedMap ℤ B V (ContinuousMap.id Z) l
    let e := m.homologyEquiv (embeddedClosedBall_specialize_quasiIso j hj ℤ R v hv) n
    refine ⟨e,?_⟩
    have hm : m.comp (Chains.supportedComplex ℤ B).projection =
        (Chains.supportedComplex ℤ V).projection := by
      apply ChainMap.ext
      funext k
      apply LinearMap.ext
      intro c
      change (Chains.supportedComplex ℤ V).projection.f k
          (Chains.push ℤ (ContinuousMap.id Z) k c) =
        (Chains.supportedComplex ℤ V).projection.f k c
      exact congrArg (fun q : Chains ℤ Z k => (Chains.supportedComplex ℤ V).projection.f k q)
        (push_id ℤ k c)
    have hh := congrArg (fun f => f.homologyMap n z) hm
    rw [ChainMap.homologyMap_comp,LinearMap.comp_apply] at hh
    exact hh
  obtain ⟨e,he⟩ := compare y hy
  obtain ⟨e',he'⟩ := compare y' hy'
  obtain ⟨v,hv⟩ := h
  refine ⟨e'.symm.trans (e.trans v),?_⟩
  change v (e (e'.symm _)) = 1
  rw [←he',e'.symm_apply_apply,he,hv]

end SupportSpecialization

end OffCenterBall

section PinchedCover

open OAI.Topology.SingularHomology

variable {X : Type*} [TopologicalSpace X] (R : Type*) [CommRing R]

private theorem prismHomotopy_supportedIn {f g : C(X,X)}
    (T : ContinuousMap.Homotopy f g) (A : Set X)
    (h : ∀ t x, x ∈ A → T (t,x) ∈ A) (n : ℕ) :
    Chains.supportedIn R A n ≤
      (Chains.supportedIn R A (n+1)).comap ((Prism.chainHomotopy R T).h n) := by
  apply Chains.supported_le
  intro s hs
  change (Prism.realization T).evaluate _ (Chains.generator s) ∈ Chains.supportedIn R A (n+1)
  rw [CosemisimplicialSpace.Realization.evaluate_generator]
  exact Chains.push_supportedIn R _ (fun p _ => h p.1 (s p.2) (hs p.2)) _
    (Chains.mem_supportedIn_univ _)

private theorem push_smallChains (f : C(X,X)) {U V U' V' : Set X}
    (hu : Set.MapsTo f U U') (hv : Set.MapsTo f V V') (n : ℕ)
    (x : Chains R X n) (hx : x ∈ Excision.smallChains R U V n) :
    Chains.push R f n x ∈ Excision.smallChains R U' V' n := by
  change x ∈ Chains.supportedIn R U n ⊔ Chains.supportedIn R V n at hx
  change Chains.push R f n x ∈ Chains.supportedIn R U' n ⊔ Chains.supportedIn R V' n
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,Chains.push_supportedIn R f hu n ha,
    _,Chains.push_supportedIn R f hv n hb,rfl⟩

theorem pinchedSmallComplex_quasiIso {U V U' V' : Set X} (hu : U ⊆ U') (hv : V ⊆ V')
    (hU : IsOpen U') (hV : IsOpen V') (hUV : U' ∪ V' = Set.univ) (f : C(X,X))
    (T : (ContinuousMap.id X).Homotopy f)
    (hTU : ∀ t, Set.MapsTo (fun x => T (t,x)) U U)
    (hTV : ∀ t, Set.MapsTo (fun x => T (t,x)) V V)
    (hfU : Set.MapsTo f U' U) (hfV : Set.MapsTo f V' V) :
    (Excision.smallComplex R U V).inclusion.QuasiIso := by
  let B := Excision.smallComplex R U V
  let P := Excision.smallComplex R U' V'
  let E := Chains.supportedComplex R (Set.univ : Set X)
  have hb : B ≤ P := sup_le_sup (Chains.supportedComplex_mono hu) (Chains.supportedComplex_mono hv)
  have htop : B ≤ E := fun n _ _ => Chains.mem_supportedIn_univ _
  have hE : E.inclusion.QuasiIso := E.inclusion.quasiIso_of_bijective (fun n =>
    ⟨E.shortExact.injective n, fun x => ⟨⟨x,Chains.mem_supportedIn_univ x⟩,rfl⟩⟩)
  have hB : (Subcomplex.inclusionOfLE htop).QuasiIso := by
    apply Subcomplex.quasiIso_inclusion htop
    intro n x _ hx
    change Chains R X n at x
    have hx' : P.projection.f n x ∈ P.quotientComplex.cycles n := by
      cases n with
      | zero => simp
      | succ n => exact P.projection_mem_cycles.mpr (hb n (B.projection_mem_cycles.mp hx))
    have hxUV : x ∈ Excision.unionChains R U' V' n := by
      change x ∈ Chains.supportedIn R (U' ∪ V') n
      rw [hUV]
      exact Chains.mem_supportedIn_univ x
    obtain ⟨y,_,hy⟩ := Excision.exists_small_representative hU hV x hxUV hx'
    let H := Prism.chainHomotopy R T
    let Φ (n : ℕ) : Chains R X n →ₗ[R] Chains R X (n+1) := H.h n
    let w : Chains R X (n+1) := Φ n x + Chains.push R f (n+1) y
    have hw : x-Chains.push R f n x-Chains.boundary R n (Φ n x) ∈ Excision.smallChains R U V n := by
      cases n with
      | zero =>
        have e := H.comm_zero x
        rw [show ((Prism.realization T).chainMap (Prism.sliceChains R 0)).f 0 =
          (inducedMap R (ContinuousMap.id X)).f 0 from congrArg (fun m => m.f 0) (Prism.chainMap_zero R T),
          show ((Prism.realization T).chainMap (Prism.sliceChains R 1)).f 0 =
          (inducedMap R f).f 0 from congrArg (fun m => m.f 0) (Prism.chainMap_one R T),inducedMap_id] at e
        change x-Chains.push R f 0 x = Chains.boundary R 0 (Φ 0 x) at e
        rw [e,sub_self]
        exact Submodule.zero_mem _
      | succ n =>
        have e := H.comm_succ n x
        rw [show ((Prism.realization T).chainMap (Prism.sliceChains R 0)).f (n+1) =
          (inducedMap R (ContinuousMap.id X)).f (n+1) from congrArg (fun m => m.f (n+1)) (Prism.chainMap_zero R T),
          show ((Prism.realization T).chainMap (Prism.sliceChains R 1)).f (n+1) =
          (inducedMap R f).f (n+1) from congrArg (fun m => m.f (n+1)) (Prism.chainMap_one R T),inducedMap_id] at e
        change x-Chains.push R f (n+1) x =
          Chains.boundary R (n+1) (Φ (n+1) x) + Φ n (Chains.boundary R n x) at e
        rw [e,add_sub_cancel_left]
        exact Excision.preserves_smallChains R U V _ (B.projection_mem_cycles.mp hx) _
          (prismHomotopy_supportedIn R T U (fun t _ hx => hTU t hx) n)
          (prismHomotopy_supportedIn R T V (fun t _ hx => hTV t hx) n)
    have hp := push_smallChains R f hfU hfV n _ hy
    refine ⟨w,Chains.mem_supportedIn_univ w,?_⟩
    change x-Chains.boundary R n w ∈ B.chains n
    have he : x-Chains.boundary R n w =
        (x-Chains.push R f n x-Chains.boundary R n (Φ n x)) +
          Chains.push R f n (x-Chains.boundary R n y) := by
      simp only [w,map_add,map_sub,Chains.push_boundary]
      abel
    rw [he]
    exact Submodule.add_mem _ hw hp
  change (E.inclusion.comp (Subcomplex.inclusionOfLE htop)).QuasiIso
  exact ChainMap.quasiIso_comp _ _ hB hE

theorem pinchedSmallComplex_preimage_quasiIso {Y : Type*} [TopologicalSpace Y]
    (p : C(Y,X)) (hp : IsCoveringMap p) {U V U' V' : Set X}
    (hu : U ⊆ U') (hv : V ⊆ V') (hU : IsOpen U') (hV : IsOpen V')
    (hUV : U' ∪ V' = Set.univ) (f : C(X,X)) (T : (ContinuousMap.id X).Homotopy f)
    (hTU : ∀ t, Set.MapsTo (fun x => T (t,x)) U U)
    (hTV : ∀ t, Set.MapsTo (fun x => T (t,x)) V V)
    (hfU : Set.MapsTo f U' U) (hfV : Set.MapsTo f V' V) :
    (Excision.smallComplex R (p ⁻¹' U) (p ⁻¹' V)).inclusion.QuasiIso := by
  let H := T.toContinuousMap.comp (ContinuousMap.fst.prodMk (p.comp ContinuousMap.snd))
  have hH (y : Y) : H (0,y) = p y := T.apply_zero (p y)
  let L := hp.liftHomotopy H (ContinuousMap.id Y) hH
  have hL (t : unitInterval) (y : Y) : p (L (t,y)) = T (t,p y) :=
    congrFun (hp.liftHomotopy_lifts H (ContinuousMap.id Y) hH) (t,y)
  let g := L.comp ((ContinuousMap.const Y (1 : unitInterval)).prodMk (ContinuousMap.id Y))
  let S : (ContinuousMap.id Y).Homotopy g := {
    toFun := L
    continuous_toFun := L.continuous
    map_zero_left := hp.liftHomotopy_zero H (ContinuousMap.id Y) hH
    map_one_left := fun _ => rfl }
  apply pinchedSmallComplex_quasiIso R (Set.preimage_mono hu) (Set.preimage_mono hv)
    (hU.preimage p.continuous) (hV.preimage p.continuous)
    (by rw [←Set.preimage_union,hUV,Set.preimage_univ]) g S
  · intro t x hx
    change p (L (t,x)) ∈ U
    rw [hL]
    exact hTU t hx
  · intro t x hx
    change p (L (t,x)) ∈ V
    rw [hL]
    exact hTV t hx
  · intro x hx
    change p (L (1,x)) ∈ U
    rw [hL,T.apply_one]
    exact hfU hx
  · intro x hx
    change p (L (1,x)) ∈ V
    rw [hL,T.apply_one]
    exact hfV hx

private theorem oaiSmallInclusion_quasiIso {X : TopCat.{0}} {U V : Set X}
    (h : (Excision.smallComplex ℚ U V).inclusion.QuasiIso) :
    QuasiIso (oaiIntegralChainMap (Excision.smallComplex ℚ U V).inclusion) := by
  let A := (Excision.smallComplex ℚ U V).complex
  let B := singularComplex ℚ X
  let f : ChainMap A B := (Excision.smallComplex ℚ U V).inclusion
  change QuasiIso (oaiIntegralChainMap f)
  rw [_root_.quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap,ConcreteCategory.isIso_iff_bijective]
  have he : (fun z => oaiIntegralHomologyEquiv B n (HomologicalComplex.homologyMap
      (oaiIntegralChainMap f) n z)) = fun z => f.homologyMap n (oaiIntegralHomologyEquiv A n z) :=
    funext (oaiIntegralHomologyEquiv_natural f n)
  have hf : Function.Bijective (fun z => oaiIntegralHomologyEquiv B n (HomologicalComplex.homologyMap
      (oaiIntegralChainMap f) n z)) := by
    rw [he]
    exact (h n).comp (oaiIntegralHomologyEquiv A n).bijective
  exact ⟨fun x y hxy => hf.1 (congrArg (oaiIntegralHomologyEquiv B n) hxy),fun y => by
    obtain ⟨x,hx⟩ := hf.2 (oaiIntegralHomologyEquiv B n y)
    exact ⟨x,(oaiIntegralHomologyEquiv B n).injective hx⟩⟩

def rationalSingularOAIEquiv (X : TopCat.{0}) (n : ℕ) :
    freeSimplicialChain (TopCat.toSSet.obj X) n ≃ₗ[ℚ] Chains ℚ X n :=
  Finsupp.domLCongr (integralSingularSimplexEquiv X n)

private theorem rationalSingularOAIEquiv_boundary (X : TopCat.{0}) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) (n+1)) :
    rationalSingularOAIEquiv X n (freeSimplicialBoundary (TopCat.toSSet.obj X) n c) =
      Chains.boundary ℚ n (rationalSingularOAIEquiv X (n+1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single s a =>
    simp only [rationalSingularOAIEquiv,freeSimplicialBoundary_single,map_sum,map_smul,
      Finsupp.domLCongr_single,integralSingularSimplexEquiv_face]
    rw [show Finsupp.single (integralSingularSimplexEquiv X (n+1) s) a =
      a • (Chains.generator (integralSingularSimplexEquiv X (n+1) s) : Chains ℚ X (n+1)) by
      simp [Chains.generator,Finsupp.smul_single]]
    simp only [map_smul,Chains.boundary_generator,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Chains.generator,Finsupp.smul_single,mul_comm]

def rationalSingularOAI_iso (X : TopCat.{0}) :
    freeSimplicialComplex (TopCat.toSSet.obj X) ≅ oaiIntegralChain (singularComplex ℚ X) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (rationalSingularOAIEquiv X n).toModuleIso) (by
    intro i j hij
    obtain rfl : i=j+1 := hij.symm
    rw [freeSimplicialComplex_d,oaiIntegralChain_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact (rationalSingularOAIEquiv_boundary X j c).symm)

theorem rationalSingularOAI_small_support {X : TopCat.{0}} (U V : Set X) (n : ℕ) :
    (smallSingularSubmodule (twoOpenCover U V) n).map
      (rationalSingularOAIEquiv X n).toLinearMap = Excision.smallChains ℚ U V n := by
  let e := integralSingularSimplexEquiv X n
  have he : (rationalSingularOAIEquiv X n).toLinearMap = Finsupp.lmapDomain ℚ ℚ e := by
    apply Finsupp.lhom_ext
    intro s a
    rw [LinearEquiv.coe_coe,rationalSingularOAIEquiv,Finsupp.domLCongr_single]
    simp [e]
  rw [he,smallSingularSubmodule,Finsupp.lmapDomain_supported,Excision.smallChains_eq_supported]
  congr 1
  ext t
  obtain ⟨s,rfl⟩ := e.surjective t
  have h_range : Set.range (e s) = singularSimplexRange X n s := by
    change Set.range ((X.toSSetObjEquiv (op ⦋n⦌) s) ∘ (singularFunctionSimplexHomeomorph n).symm) = _
    rw [Set.range_comp,(singularFunctionSimplexHomeomorph n).symm.surjective.range_eq,Set.image_univ]
    rfl
  have ht : e s ∈ e '' {t | IsSmallSingularSimplex (twoOpenCover U V) n t} ↔
      IsSmallSingularSimplex (twoOpenCover U V) n s := by
    constructor
    · rintro ⟨t,ht,hts⟩
      exact e.injective hts ▸ ht
    · intro hs
      exact ⟨s,hs,rfl⟩
  rw [ht]
  change IsSmallSingularSimplex (twoOpenCover U V) n s ↔
    e s ∈ Chains.simplicesIn U n ∪ Chains.simplicesIn V n
  rw [show e s ∈ Chains.simplicesIn U n ∪ Chains.simplicesIn V n ↔
      Set.range (e s) ⊆ U ∨ Set.range (e s) ⊆ V by
    simp only [Set.mem_union,Chains.simplicesIn,Set.mem_ofPred_eq,Set.range_subset_iff],h_range]
  constructor
  · rintro ⟨b,hb⟩
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  · rintro (hu | hv)
    · exact ⟨true,hu⟩
    · exact ⟨false,hv⟩

def rationalSingularSmallOAIEquiv {X : TopCat.{0}} (U V : Set X) (n : ℕ) :
    smallSingularSubmodule (twoOpenCover U V) n ≃ₗ[ℚ] Excision.smallChains ℚ U V n :=
  (rationalSingularOAIEquiv X n).ofSubmodules _ _ (rationalSingularOAI_small_support U V n)

def rationalSingularSmallOAI_iso {X : TopCat.{0}} (U V : Set X) :
    smallSingularComplex (twoOpenCover U V) ≅
      oaiIntegralChain (Excision.smallComplex ℚ U V).complex :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (rationalSingularSmallOAIEquiv U V n).toModuleIso) (by
    intro i j hij
    obtain rfl : i=j+1 := hij.symm
    rw [smallSingularComplex_d,oaiIntegralChain_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact (rationalSingularOAIEquiv_boundary X j c.val).symm)

theorem rationalSmallSingularInclusion_quasiIso {X : TopCat.{0}} {U V : Set X}
    (h : (Excision.smallComplex ℚ U V).inclusion.QuasiIso) :
    QuasiIso (smallSingularInclusion (twoOpenCover U V)) := by
  rw [←quasiIso_iff_comp_right _ (rationalSingularOAI_iso X).hom]
  have he : smallSingularInclusion (twoOpenCover U V) ≫ (rationalSingularOAI_iso X).hom =
      (rationalSingularSmallOAI_iso U V).hom ≫ oaiIntegralChainMap (Excision.smallComplex ℚ U V).inclusion := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change rationalSingularOAIEquiv X n c.val = (rationalSingularSmallOAIEquiv U V n c).val
    exact (LinearEquiv.ofSubmodules_apply _ _ _).symm
  rw [he,quasiIso_iff_comp_left]
  exact oaiSmallInclusion_quasiIso h

theorem coverBinarySmallInclusion_quasiIso {G : Type} [Group G] {X : TopCat.{0}}
    (f : X ⟶ classifyingSpace G) {U V : Set X}
    (h : (Excision.smallComplex ℚ (classifyingCoverFirst f ⁻¹' U)
      (classifyingCoverFirst f ⁻¹' V)).inclusion.QuasiIso) :
    QuasiIso (coverSmallInclusion f (twoOpenCover U V)) := by
  let F := forget₂ (Rep ℚ G) (ModuleCat ℚ)
  let W := twoOpenCover U V
  have hW : (fun b => classifyingCoverFirst f ⁻¹' W b) =
      twoOpenCover (classifyingCoverFirst f ⁻¹' U) (classifyingCoverFirst f ⁻¹' V) := by
    funext b
    cases b <;> rfl
  have hs : QuasiIso (smallSingularInclusion (fun b => classifyingCoverFirst f ⁻¹' W b)) := by
    rw [hW]
    exact rationalSmallSingularInclusion_quasiIso h
  rw [←HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F,
    ←quasiIso_iff_comp_right _ (equivariantForgetIso (classifyingCoverSingularAction f)).hom]
  have he : (F.mapHomologicalComplex (.down ℕ)).map (coverSmallInclusion f W) ≫
      (equivariantForgetIso (classifyingCoverSingularAction f)).hom = (coverSmallForgetIso f W).hom ≫
        smallSingularInclusion (fun b => classifyingCoverFirst f ⁻¹' W b) := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl
  rw [he,quasiIso_iff_comp_left]
  exact hs

end PinchedCover

section EquivariantDoubleChains

variable {G : Type} [Group G] {X : TopCat.{0}} (f : X ⟶ classifyingSpace G)

abbrev coverInsideSubmodule (U : Set X) (n : ℕ) :=
  coverSupportedSubmodule (f:=classifyingCoverSingularProjection f) n (baseSmallSimplexSet (fun _ : Unit => U) n)

abbrev coverInsideDegree (U : Set X) (n : ℕ) := coverSmallDegree f (fun _ : Unit => U) n

abbrev coverInsideComplex (U : Set X) := coverSmallComplex f (fun _ : Unit => U)

theorem coverInsideSubmodule_eq (U : Set X) (n : ℕ) :
    coverInsideSubmodule f U n = insideChainDegree (classifyingCoverFirst f ⁻¹' U) n := by
  rw [coverInsideSubmodule,coverSmallSubmodule_eq]
  unfold smallSingularSubmodule
  congr 1
  ext s
  change (∃ _ : Unit, singularSimplexRange (classifyingCoverTop f) n s ⊆ classifyingCoverFirst f ⁻¹' U) ↔ _
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨(),h⟩⟩

theorem coverInsideSubmodule_inf (U V : Set X) (n : ℕ) :
    coverInsideSubmodule f (U ∩ V) n = coverInsideSubmodule f U n ⊓ coverInsideSubmodule f V n := by
  rw [coverInsideSubmodule_eq,coverInsideSubmodule_eq,coverInsideSubmodule_eq,
    Set.preimage_inter,insideChainDegree_inter]

theorem coverSmallSubmodule_sup (U V : Set X) (n : ℕ) :
    coverSupportedSubmodule (f:=classifyingCoverSingularProjection f) n (baseSmallSimplexSet (twoOpenCover U V) n) =
      coverInsideSubmodule f U n ⊔ coverInsideSubmodule f V n := by
  rw [coverSmallSubmodule_eq,coverInsideSubmodule_eq,coverInsideSubmodule_eq]
  have h : (fun b => classifyingCoverFirst f ⁻¹' twoOpenCover U V b) =
      twoOpenCover (classifyingCoverFirst f ⁻¹' U) (classifyingCoverFirst f ⁻¹' V) := by
    funext b
    cases b <;> rfl
  rw [h]
  exact smallTwoOpenCover (classifyingCoverFirst f ⁻¹' U) (classifyingCoverFirst f ⁻¹' V) n

def coverInsidePairDegree (U V : Set X) (n : ℕ) : Rep ℚ G :=
  Rep.of ((coverInsideDegree f U n).ρ.prod (coverInsideDegree f V n).ρ)

def coverInsidePairBoundary (U V : Set X) (n : ℕ) :
    coverInsidePairDegree f U V (n+1) ⟶ coverInsidePairDegree f U V n :=
  Rep.ofHom ⟨(coverSmallBoundary f (fun _ : Unit => U) n).hom.toLinearMap.prodMap
    (coverSmallBoundary f (fun _ : Unit => V) n).hom.toLinearMap, by
      intro g
      apply LinearMap.ext
      intro c
      exact Prod.ext (Rep.hom_comm_apply (coverSmallBoundary f (fun _ : Unit => U) n) g c.1)
        (Rep.hom_comm_apply (coverSmallBoundary f (fun _ : Unit => V) n) g c.2)⟩

def coverInsidePairComplex (U V : Set X) : ChainComplex (Rep ℚ G) ℕ :=
  ChainComplex.of (coverInsidePairDegree f U V) (coverInsidePairBoundary f U V) (by
    intro n
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    apply Prod.ext <;> apply Subtype.ext <;> exact freeSimplicialBoundary_sq_zero _ _ _)

def coverInsidePairFirst (U V : Set X) : coverInsidePairComplex f U V ⟶ coverInsideComplex f U :=
  ChainComplex.ofHom (fun n => (Rep.binaryBicone (coverInsideDegree f U n) (coverInsideDegree f V n)).fst) (by
    intro n
    simp only [coverInsidePairComplex,coverInsideComplex,coverSmallComplex,ChainComplex.of_d]
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    rfl)

def coverInsidePairSecond (U V : Set X) : coverInsidePairComplex f U V ⟶ coverInsideComplex f V :=
  ChainComplex.ofHom (fun n => (Rep.binaryBicone (coverInsideDegree f U n) (coverInsideDegree f V n)).snd) (by
    intro n
    simp only [coverInsidePairComplex,coverInsideComplex,coverSmallComplex,ChainComplex.of_d]
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    rfl)

def coverInsidePairBiprodIso (U V : Set X) :
    coverInsidePairComplex f U V ≅ coverInsideComplex f U ⊞ coverInsideComplex f V := by
  let p := coverInsidePairFirst f U V
  let q := coverInsidePairSecond f U V
  let t := biprod.lift p q
  have h (n : ℕ) : IsIso (t.f n) := by
    let e := biprodXIso (coverInsideComplex f U) (coverInsideComplex f V) n
    let P := (Rep.binaryBiconeIsBilimit (coverInsideDegree f U n) (coverInsideDegree f V n)).isLimit
    let Q := BinaryBiproduct.isLimit (coverInsideDegree f U n) (coverInsideDegree f V n)
    let E := P.conePointUniqueUpToIso Q
    have hP : E.hom ≫ biprod.fst = p.f n := IsLimit.conePointUniqueUpToIso_hom_comp P Q ⟨.left⟩
    have hQ : E.hom ≫ biprod.snd = q.f n := IsLimit.conePointUniqueUpToIso_hom_comp P Q ⟨.right⟩
    have he : t.f n ≫ e.hom = E.hom := by
      apply biprod.hom_ext
      · simp only [e,Category.assoc,biprodXIso_hom_fst,←HomologicalComplex.comp_f,
          t,biprod.lift_fst]
        exact hP.symm
      · simp only [e,Category.assoc,biprodXIso_hom_snd,←HomologicalComplex.comp_f,
          t,biprod.lift_snd]
        exact hQ.symm
    let _ : IsIso (t.f n ≫ e.hom) := by
      rw [he]
      exact E.isIso_hom
    exact IsIso.of_isIso_comp_right _ e.hom
  let _ (n : ℕ) : IsIso (t.f n) := h n
  let _ : IsIso t := HomologicalComplex.Hom.isIso_of_components t
  exact asIso t

theorem coverInsidePairBiprodIso_inv_first (U V : Set X) :
    (coverInsidePairBiprodIso f U V).inv ≫ coverInsidePairFirst f U V = biprod.fst := by
  have h : (coverInsidePairBiprodIso f U V).hom ≫ biprod.fst = coverInsidePairFirst f U V := biprod.lift_fst _ _
  rw [←h,Iso.inv_hom_id_assoc]

theorem coverInsidePairBiprodIso_inv_second (U V : Set X) :
    (coverInsidePairBiprodIso f U V).inv ≫ coverInsidePairSecond f U V = biprod.snd := by
  have h : (coverInsidePairBiprodIso f U V).hom ≫ biprod.snd = coverInsidePairSecond f U V := biprod.lift_snd _ _
  rw [←h,Iso.inv_hom_id_assoc]

def coverInsideIntersectionLinearMap (U V : Set X) (n : ℕ) :
    coverInsideSubmodule f (U ∩ V) n →ₗ[ℚ] coverInsideSubmodule f U n × coverInsideSubmodule f V n :=
  (Submodule.inclusion (show coverInsideSubmodule f (U ∩ V) n ≤ coverInsideSubmodule f U n by
    rw [coverInsideSubmodule_inf]; exact inf_le_left)).prod
  (-(Submodule.inclusion (show coverInsideSubmodule f (U ∩ V) n ≤ coverInsideSubmodule f V n by
    rw [coverInsideSubmodule_inf]; exact inf_le_right)))

def coverInsideUnionLinearMap (U V : Set X) (n : ℕ) :
    coverInsideSubmodule f U n × coverInsideSubmodule f V n →ₗ[ℚ]
      coverSupportedSubmodule (f:=classifyingCoverSingularProjection f) n (baseSmallSimplexSet (twoOpenCover U V) n) :=
  (Submodule.inclusion (show coverInsideSubmodule f U n ≤ _ by rw [coverSmallSubmodule_sup]; exact le_sup_left)).coprod
  (Submodule.inclusion (show coverInsideSubmodule f V n ≤ _ by rw [coverSmallSubmodule_sup]; exact le_sup_right))

def coverInsideIntersectionChainMap (U V : Set X) :
    coverInsideComplex f (U ∩ V) ⟶ coverInsidePairComplex f U V :=
  ChainComplex.ofHom (fun n => Rep.ofHom ⟨coverInsideIntersectionLinearMap f U V n, by
    intro g
    apply LinearMap.ext
    intro c
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (map_neg (equivariantChainRep (classifyingCoverSingularAction f) n g) c.val).symm⟩) (by
        intro n
        simp only [coverInsidePairComplex,coverInsideComplex,coverSmallComplex,ChainComplex.of_d]
        apply Rep.hom_ext
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro c
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change freeSimplicialBoundary (classifyingCoverSingular f) n (-c.val) =
            -freeSimplicialBoundary (classifyingCoverSingular f) n c.val
          exact map_neg _ _)

def coverInsideUnionChainMap (U V : Set X) :
    coverInsidePairComplex f U V ⟶ coverSmallComplex f (twoOpenCover U V) :=
  ChainComplex.ofHom (fun n => Rep.ofHom ⟨coverInsideUnionLinearMap f U V n, by
    intro g
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact (map_add (equivariantChainRep (classifyingCoverSingularAction f) n g) c.1.val c.2.val).symm⟩) (by
        intro n
        simp only [coverInsidePairComplex,coverSmallComplex,ChainComplex.of_d]
        apply Rep.hom_ext
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro c
        apply Subtype.ext
        exact map_add (freeSimplicialBoundary (classifyingCoverSingular f) n) c.1.val c.2.val)

set_option backward.isDefEq.respectTransparency false in
theorem coverInsideUnion_left (U V : Set X) :
    biprod.inl ≫ (coverInsidePairBiprodIso f U V).inv ≫ coverInsideUnionChainMap f U V ≫
      coverSmallInclusion f (twoOpenCover U V) = coverSmallInclusion f (fun _ : Unit => U) := by
  let l : coverInsideComplex f U ⟶ coverInsidePairComplex f U V :=
    biprod.inl ≫ (coverInsidePairBiprodIso f U V).inv
  have h₁ : l ≫ coverInsidePairFirst f U V = 𝟙 _ := by
    rw [show l ≫ coverInsidePairFirst f U V = biprod.inl ≫
      (coverInsidePairBiprodIso f U V).inv ≫ coverInsidePairFirst f U V from Category.assoc _ _ _,
      coverInsidePairBiprodIso_inv_first,biprod.inl_fst]
  have h₂ : l ≫ coverInsidePairSecond f U V = 0 := by
    rw [show l ≫ coverInsidePairSecond f U V = biprod.inl ≫
      (coverInsidePairBiprodIso f U V).inv ≫ coverInsidePairSecond f U V from Category.assoc _ _ _,
      coverInsidePairBiprodIso_inv_second,biprod.inl_snd]
  rw [←Category.assoc biprod.inl (coverInsidePairBiprodIso f U V).inv]
  apply HomologicalComplex.Hom.ext
  funext n
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  have hfst : ((l.f n) c).1 = c := ConcreteCategory.congr_hom (congrArg (fun a => a.f n) h₁) c
  have hsnd : ((l.f n) c).2 = 0 := ConcreteCategory.congr_hom (congrArg (fun a => a.f n) h₂) c
  change ((l.f n) c).1.val+((l.f n) c).2.val = c.val
  rw [hfst,hsnd,Submodule.coe_zero,add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem coverInsideUnion_right (U V : Set X) :
    biprod.inr ≫ (coverInsidePairBiprodIso f U V).inv ≫ coverInsideUnionChainMap f U V ≫
      coverSmallInclusion f (twoOpenCover U V) = coverSmallInclusion f (fun _ : Unit => V) := by
  let l : coverInsideComplex f V ⟶ coverInsidePairComplex f U V :=
    biprod.inr ≫ (coverInsidePairBiprodIso f U V).inv
  have h₁ : l ≫ coverInsidePairFirst f U V = 0 := by
    rw [show l ≫ coverInsidePairFirst f U V = biprod.inr ≫
      (coverInsidePairBiprodIso f U V).inv ≫ coverInsidePairFirst f U V from Category.assoc _ _ _,
      coverInsidePairBiprodIso_inv_first,biprod.inr_fst]
  have h₂ : l ≫ coverInsidePairSecond f U V = 𝟙 _ := by
    rw [show l ≫ coverInsidePairSecond f U V = biprod.inr ≫
      (coverInsidePairBiprodIso f U V).inv ≫ coverInsidePairSecond f U V from Category.assoc _ _ _,
      coverInsidePairBiprodIso_inv_second,biprod.inr_snd]
  rw [←Category.assoc biprod.inr (coverInsidePairBiprodIso f U V).inv]
  apply HomologicalComplex.Hom.ext
  funext n
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  have hfst : ((l.f n) c).1 = 0 := ConcreteCategory.congr_hom (congrArg (fun a => a.f n) h₁) c
  have hsnd : ((l.f n) c).2 = c := ConcreteCategory.congr_hom (congrArg (fun a => a.f n) h₂) c
  change ((l.f n) c).1.val+((l.f n) c).2.val = c.val
  rw [hfst,hsnd,Submodule.coe_zero,zero_add]

theorem coverInsideIntersectionUnion_zero (U V : Set X) :
    coverInsideIntersectionChainMap f U V ≫ coverInsideUnionChainMap f U V = 0 := by
  ext n : 1
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  change c.val + -c.val = 0
  exact add_neg_cancel _

def coverInsideShortComplex (U V : Set X) : ShortComplex (ChainComplex (Rep ℚ G) ℕ) :=
  ShortComplex.mk _ _ (coverInsideIntersectionUnion_zero f U V)

theorem coverInsideShortExact (U V : Set X) : (coverInsideShortComplex f U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (forget₂ (Rep ℚ G) (ModuleCat ℚ)).reflects_exact_of_faithful
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (coverInsideIntersectionLinearMap f U V n) =
      LinearMap.ker (coverInsideUnionLinearMap f U V n)
    ext c
    constructor
    · rintro ⟨d,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      exact add_neg_cancel _
    · intro hc
      have he : c.1.val+c.2.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hc)
      have hn : c.2.val = -c.1.val := eq_neg_of_add_eq_zero_right he
      have hd : c.1.val ∈ coverInsideSubmodule f (U ∩ V) n := by
        rw [coverInsideSubmodule_inf]
        exact ⟨c.1.property,by rw [←neg_neg c.1.val,←hn]; exact Submodule.neg_mem _ c.2.property⟩
      exact ⟨⟨c.1.val,hd⟩,Prod.ext rfl (Subtype.ext hn.symm)⟩
  · apply (Rep.mono_iff_injective _).mpr
    intro c d h
    exact Subtype.ext (congrArg (fun z : coverInsideSubmodule f U n × coverInsideSubmodule f V n => z.1.val) h)
  · apply (Rep.epi_iff_surjective _).mpr
    intro c
    have hc := c.property
    change c.val ∈ coverSupportedSubmodule (f:=classifyingCoverSingularProjection f) n
      (baseSmallSimplexSet (twoOpenCover U V) n) at hc
    rw [coverSmallSubmodule_sup,Submodule.mem_sup] at hc
    obtain ⟨x,hx,y,hy,hxy⟩ := hc
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext hxy⟩

def coverInsideCokernelIso (U V : Set X) :
    cokernel (coverInsideIntersectionChainMap f U V) ≅ coverSmallComplex f (twoOpenCover U V) :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) (coverInsideShortExact f U V).gIsCokernel

@[reassoc] theorem coverInsideCokernelIso_projection (U V : Set X) :
    cokernel.π (coverInsideIntersectionChainMap f U V) ≫ (coverInsideCokernelIso f U V).hom =
      coverInsideUnionChainMap f U V :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
    (coverInsideShortExact f U V).gIsCokernel WalkingParallelPair.one

theorem singularEmbedding_app_injective {Y : TopCat.{0}} (a : Y ⟶ X) (ha : Topology.IsEmbedding a) (n : ℕ) :
    Function.Injective ((TopCat.toSSet.map a).app (op ⦋n⦌)) := by
  intro s t h
  have he := congrArg (X.toSSetObjEquiv (op ⦋n⦌)) h
  apply (Y.toSSetObjEquiv (op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro x
  exact ha.injective (ContinuousMap.congr_fun he x)

theorem singularEmbedding_app_range {Y : TopCat.{0}} (a : Y ⟶ X) (ha : Topology.IsEmbedding a) (n : ℕ) :
    Set.range ((TopCat.toSSet.map a).app (op ⦋n⦌)) = singularInside (Set.range a) n := by
  ext s
  constructor
  · rintro ⟨t,rfl⟩ _ ⟨x,rfl⟩
    exact ⟨Y.toSSetObjEquiv (op ⦋n⦌) t x,rfl⟩
  · intro hs
    let sX := X.toSSetObjEquiv (op ⦋n⦌) s
    let sR : C(SimplexWeight ⦋n⦌,Set.range a) := ⟨fun x => ⟨sX x,hs ⟨x,rfl⟩⟩,sX.continuous.subtype_mk _⟩
    let sY : C(SimplexWeight ⦋n⦌,Y) := (ha.toHomeomorph.symm : C(Set.range a,Y)).comp sR
    refine ⟨(Y.toSSetObjEquiv (op ⦋n⦌)).symm sY,?_⟩
    apply (X.toSSetObjEquiv (op ⦋n⦌)).injective
    apply ContinuousMap.ext
    intro x
    change a ((Y.toSSetObjEquiv (op ⦋n⦌)) ((Y.toSSetObjEquiv (op ⦋n⦌)).symm sY) x) = sX x
    rw [Equiv.apply_symm_apply]
    exact congrArg Subtype.val (ha.toHomeomorph.apply_symm_apply (sR x))

theorem classifyingCoverInside_linearRange {Y : TopCat.{0}} (a : Y ⟶ X) (ha : Topology.IsEmbedding a)
    {U : Set X} (hU : Set.range a = U) (n : ℕ) :
    LinearMap.range (freeSimplicialMap (TopCat.toSSet.map (classifyingCoverMap f a)) n) =
      coverInsideSubmodule f U n := by
  let e := (TopCat.toSSet.map (classifyingCoverMap f a)).app (op ⦋n⦌)
  have he : freeSimplicialMap (TopCat.toSSet.map (classifyingCoverMap f a)) n =
      Finsupp.lmapDomain ℚ ℚ e := by
    apply LinearMap.ext
    intro c
    exact freeSimplicialMap_eq_mapDomain _ _ _
  have hr := singularEmbedding_app_range (classifyingCoverMap f a) (classifyingCoverMap_embedding f a ha) n
  rw [classifyingCoverMap_range,hU] at hr
  rw [coverInsideSubmodule_eq,he,←Submodule.map_top,←Finsupp.supported_univ,Finsupp.lmapDomain_supported,
    Set.image_univ,hr]

def classifyingCoverInsideChainMap {Y : TopCat.{0}} (a : Y ⟶ X) (ha : Topology.IsEmbedding a)
    {U : Set X} (hU : Set.range a = U) :
    equivariantSimplicialComplex (classifyingCoverSingularAction (a ≫ f)) ⟶ coverInsideComplex f U :=
  ChainComplex.ofHom (fun n => Rep.ofHom ⟨
    (freeSimplicialMap (TopCat.toSSet.map (classifyingCoverMap f a)) n).codRestrict (coverInsideSubmodule f U n)
      (fun c => by rw [←classifyingCoverInside_linearRange f a ha hU]; exact ⟨c,rfl⟩),by
        intro g
        apply LinearMap.ext
        intro c
        apply Subtype.ext
        exact Rep.hom_comm_apply ((equivariantSimplicialMap (classifyingCoverSingularAction (a ≫ f))
          (classifyingCoverSingularAction f) (TopCat.toSSet.map (classifyingCoverMap f a))
          (classifyingCoverMap_simplicialEquivariant f a)).f n) g c⟩) (by
            intro n
            simp only [equivariantSimplicialComplex,coverInsideComplex,coverSmallComplex,ChainComplex.of_d]
            apply Rep.hom_ext
            apply IntertwiningMap.ext
            apply LinearMap.ext
            intro c
            apply Subtype.ext
            exact freeSimplicialMap_boundary (TopCat.toSSet.map (classifyingCoverMap f a)) n c)

def classifyingCoverInsideIso {Y : TopCat.{0}} (a : Y ⟶ X) (ha : Topology.IsEmbedding a)
    {U : Set X} (hU : Set.range a = U) :
    equivariantSimplicialComplex (classifyingCoverSingularAction (a ≫ f)) ≅ coverInsideComplex f U := by
  let t := classifyingCoverInsideChainMap f a ha hU
  have ht (n : ℕ) : IsIso (t.f n) := by
    let _ : Mono (t.f n) := (Rep.mono_iff_injective _).mpr (by
      intro c d h
      change freeSimplicialChain (classifyingCoverSingular (a ≫ f)) n at c d
      have he := congrArg Subtype.val h
      change freeSimplicialMap (TopCat.toSSet.map (classifyingCoverMap f a)) n c =
        freeSimplicialMap (TopCat.toSSet.map (classifyingCoverMap f a)) n d at he
      rw [freeSimplicialMap_eq_mapDomain,freeSimplicialMap_eq_mapDomain] at he
      exact Finsupp.mapDomain_injective (singularEmbedding_app_injective (classifyingCoverMap f a)
        (classifyingCoverMap_embedding f a ha) n) he)
    let _ : Epi (t.f n) := (Rep.epi_iff_surjective _).mpr (by
      intro c
      have hc : c.val ∈ coverInsideSubmodule f U n := c.property
      rw [←classifyingCoverInside_linearRange f a ha hU] at hc
      obtain ⟨z,hz⟩ := hc
      exact ⟨z,Subtype.ext hz⟩)
    exact isIso_of_mono_of_epi _
  let _ (n : ℕ) : IsIso (t.f n) := ht n
  let _ : IsIso t := HomologicalComplex.Hom.isIso_of_components t
  exact asIso t

@[reassoc] theorem classifyingCoverInsideIso_inclusion {Y : TopCat.{0}} (a : Y ⟶ X)
    (ha : Topology.IsEmbedding a) {U : Set X} (hU : Set.range a = U) :
    (classifyingCoverInsideIso f a ha hU).hom ≫ coverSmallInclusion f (fun _ : Unit => U) =
      equivariantSimplicialMap (classifyingCoverSingularAction (a ≫ f)) (classifyingCoverSingularAction f)
        (TopCat.toSSet.map (classifyingCoverMap f a)) (classifyingCoverMap_simplicialEquivariant f a) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  rfl

set_option backward.isDefEq.respectTransparency false in
def coverInsideRestriction (U : Set X) (n : ℕ) :
    (equivariantSimplicialComplex (classifyingCoverSingularAction f)).X n ⟶ (coverInsideComplex f U).X n := by
  let A := classifyingCoverSingularAction f
  let P := classifyingCoverSingularFreeOrbit f
  let D := (classifyingCoverSingularProjection f).app (op ⦋n⦌) ⁻¹' baseSmallSimplexSet (fun _ : Unit => U) n
  refine Rep.ofHom ⟨Finsupp.restrictDom ℚ ℚ D,?_⟩
  intro g
  apply Finsupp.lhom_ext
  intro x r
  apply Subtype.ext
  let y := @SMul.smul G _ (A.action n).toSMul g x
  change ((equivariantChainRep A n) g (Finsupp.single x r)).filter (· ∈ D) =
    (equivariantChainRep A n) g ((Finsupp.single x r).filter (· ∈ D))
  rw [equivariantChainRep_single]
  have hy : y ∈ D ↔ x ∈ D := by
    change (classifyingCoverSingularProjection f).app _ y ∈ baseSmallSimplexSet (fun _ : Unit => U) n ↔
      (classifyingCoverSingularProjection f).app _ x ∈ baseSmallSimplexSet (fun _ : Unit => U) n
    rw [P.equivariant n g x]
  by_cases hx : x ∈ D
  · rw [Finsupp.filter_single_of_pos _ (hy.mpr hx),Finsupp.filter_single_of_pos _ hx,equivariantChainRep_single]
  · rw [Finsupp.filter_single_of_neg _ (fun h => hx (hy.mp h)),Finsupp.filter_single_of_neg _ hx,map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem coverInsideInclusion_restriction (U : Set X) (n : ℕ) :
    (coverSmallInclusion f (fun _ : Unit => U)).f n ≫ coverInsideRestriction f U n = 𝟙 _ := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  exact Finsupp.restrictDom_comp_subtype _

end EquivariantDoubleChains

namespace ManifoldCollar

variable {W : TopCat.{0}} {A : Set W} (K : ManifoldCollar W A)

def boundaryCoordinate (x : W) : ℝ :=
  if hx : x ∈ K.carrier then ((K.chart.symm ⟨x,hx⟩).2 : ℝ) else 1

theorem boundaryCoordinate_continuous : Continuous K.boundaryCoordinate := by
  let f (x : W) := K.boundaryCoordinate x
  have he : K.boundaryCoordinate = K.carrier.piecewise f (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ K.carrier
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      exact dite_eq_right hx
  rw [he]
  apply continuous_piecewise
  · intro x hx
    have hxc : x ∈ K.carrier := by
      rw [←K.closed_carrier.closure_eq]
      exact frontier_subset_closure hx
    have hxn : x ∉ K.neighborhood 1 := fun h =>
      hx.2 (interior_maximal (K.neighborhood_subset_carrier 1) K.open_initial h)
    change K.boundaryCoordinate x = 1
    rw [boundaryCoordinate,dite_eq_left hxc,K.neighborhood_frontier_parameter x hxc hxn]
    rfl
  · rw [K.closed_carrier.closure_eq,continuousOn_iff_continuous_domRestrict]
    have hf : Set.domRestrict K.carrier f = fun x : K.carrier => ((K.chart.symm x).2 : ℝ) := by
      funext x
      change K.boundaryCoordinate x.val = _
      rw [boundaryCoordinate,dite_eq_left x.property]
    rw [hf]
    exact continuous_subtype_val.comp (continuous_snd.comp K.chart.symm.continuous)
  · exact continuous_const.continuousOn

theorem boundaryCoordinate_nonnegative (x : W) : 0 ≤ K.boundaryCoordinate x := by
  unfold boundaryCoordinate
  split
  · exact ((K.chart.symm _).2).property.1
  · norm_num

theorem boundaryCoordinate_eq_zero_iff (x : W) : K.boundaryCoordinate x = 0 ↔ x ∈ A := by
  by_cases hx : x ∈ K.carrier
  · let p := K.chart.symm ⟨x,hx⟩
    have hp : K.embed p = x := congrArg Subtype.val (K.chart.apply_symm_apply ⟨x,hx⟩)
    rw [boundaryCoordinate,dite_eq_left hx]
    change (p.2 : ℝ) = 0 ↔ x ∈ A
    rw [←hp,K.embed_mem_boundary_iff]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  · rw [boundaryCoordinate,dite_eq_right hx]
    refine ⟨fun h => (one_ne_zero h).elim,fun h => (hx ?_).elim⟩
    exact K.neighborhood_subset_carrier 1 (K.boundary_subset_neighborhood 1 zero_lt_one h)

def doubleSpace : Set (W × ℝ) :=
  {p | p.2 = K.boundaryCoordinate p.1 ∨ p.2 = -K.boundaryCoordinate p.1}

abbrev doubleTop : TopCat.{0} := TopCat.of K.doubleSpace

def doublePlus : C(W,K.doubleSpace) :=
  ⟨fun x => ⟨(x,K.boundaryCoordinate x),Or.inl rfl⟩,
    (continuous_id.prodMk K.boundaryCoordinate_continuous).subtype_mk _⟩

def doubleMinus : C(W,K.doubleSpace) :=
  ⟨fun x => ⟨(x,-K.boundaryCoordinate x),Or.inr rfl⟩,
    (continuous_id.prodMk K.boundaryCoordinate_continuous.neg).subtype_mk _⟩

def doubleFold : C(K.doubleSpace,W) :=
  ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩

def doubleReflection : C(K.doubleSpace,K.doubleSpace) := by
  have hr (p : K.doubleSpace) : (p.val.1,-p.val.2) ∈ K.doubleSpace := by
    change -p.val.2 = K.boundaryCoordinate p.val.1 ∨
      -p.val.2 = -K.boundaryCoordinate p.val.1
    rcases p.property with hp | hp
    · exact Or.inr (congrArg Neg.neg hp)
    · exact Or.inl ((congrArg Neg.neg hp).trans (neg_neg _))
  exact ⟨fun p => ⟨(p.val.1,-p.val.2),hr p⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _⟩

@[simp] theorem doubleFold_plus : K.doubleFold.comp K.doublePlus = ContinuousMap.id W := rfl

@[simp] theorem doubleFold_minus : K.doubleFold.comp K.doubleMinus = ContinuousMap.id W := rfl

@[simp] theorem doubleFold_reflection : K.doubleFold.comp K.doubleReflection = K.doubleFold := rfl

@[simp] theorem doubleReflection_plus : K.doubleReflection.comp K.doublePlus = K.doubleMinus := rfl

@[simp] theorem doubleReflection_sq : K.doubleReflection.comp K.doubleReflection = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (Prod.ext rfl (neg_neg x.val.2))

theorem doublePlus_eq_minus_iff (x : W) : K.doublePlus x = K.doubleMinus x ↔ x ∈ A := by
  constructor
  · intro h
    have hs : K.boundaryCoordinate x = -K.boundaryCoordinate x :=
      congrArg (fun p : K.doubleSpace => p.val.2) h
    exact (K.boundaryCoordinate_eq_zero_iff x).mp (by linarith)
  · intro h
    have hx := (K.boundaryCoordinate_eq_zero_iff x).mpr h
    exact Subtype.ext (Prod.ext rfl (by change K.boundaryCoordinate x = -K.boundaryCoordinate x; rw [hx,neg_zero]))

theorem doubleCover : Set.range K.doublePlus ∪ Set.range K.doubleMinus = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rcases x.property with hx | hx
  · exact Or.inl ⟨x.val.1,Subtype.ext (Prod.ext rfl hx.symm)⟩
  · exact Or.inr ⟨x.val.1,Subtype.ext (Prod.ext rfl hx.symm)⟩

theorem doublePlus_range : Set.range K.doublePlus = {x | 0 ≤ x.val.2} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact K.boundaryCoordinate_nonnegative y
  · intro hx
    change 0 ≤ x.val.2 at hx
    have he : K.boundaryCoordinate x.val.1 = x.val.2 := by
      rcases x.property with he | he
      · exact he.symm
      · linarith [K.boundaryCoordinate_nonnegative x.val.1]
    exact ⟨x.val.1,Subtype.ext (Prod.ext rfl he)⟩

theorem doubleMinus_range : Set.range K.doubleMinus = {x | x.val.2 ≤ 0} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact neg_nonpos.mpr (K.boundaryCoordinate_nonnegative y)
  · intro hx
    change x.val.2 ≤ 0 at hx
    have he : -K.boundaryCoordinate x.val.1 = x.val.2 := by
      rcases x.property with he | he
      · linarith [K.boundaryCoordinate_nonnegative x.val.1]
      · exact he.symm
    exact ⟨x.val.1,Subtype.ext (Prod.ext rfl he)⟩

theorem doubleBoundary_range : Set.range (K.doublePlus ∘ (Subtype.val : A → W)) =
    Set.range K.doublePlus ∩ Set.range K.doubleMinus := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨y.val,rfl⟩,⟨y.val,((K.doublePlus_eq_minus_iff y.val).mpr y.property).symm⟩⟩
  · rintro ⟨⟨y,rfl⟩,⟨z,hz⟩⟩
    have he : z = y := congrArg (fun x : K.doubleSpace => x.val.1) hz
    subst z
    exact ⟨⟨y,(K.doublePlus_eq_minus_iff y).mp hz.symm⟩,rfl⟩

theorem doublePlus_embedding : Topology.IsEmbedding K.doublePlus :=
  Topology.IsEmbedding.of_leftInverse (show Function.LeftInverse K.doubleFold K.doublePlus from fun _ => rfl)
    K.doubleFold.continuous K.doublePlus.continuous

theorem doubleMinus_embedding : Topology.IsEmbedding K.doubleMinus :=
  Topology.IsEmbedding.of_leftInverse (show Function.LeftInverse K.doubleFold K.doubleMinus from fun _ => rfl)
    K.doubleFold.continuous K.doubleMinus.continuous

variable {G : Type} [Group G]

abbrev doubleClassifyingMap (f : W ⟶ classifyingSpace G) : K.doubleTop ⟶ classifyingSpace G :=
  TopCat.ofHom K.doubleFold ≫ f

def classifyingCoverDoubleReflection (f : W ⟶ classifyingSpace G) :
    C(classifyingCoverTop (K.doubleClassifyingMap f),classifyingCoverTop (K.doubleClassifyingMap f)) :=
  ⟨fun z => ⟨(K.doubleReflection z.val.1,z.val.2),z.property⟩,
    ((K.doubleReflection.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

theorem classifyingCoverDoubleReflection_sq (f : W ⟶ classifyingSpace G) :
    (K.classifyingCoverDoubleReflection f).comp (K.classifyingCoverDoubleReflection f) =
      ContinuousMap.id (classifyingCoverTop (K.doubleClassifyingMap f)) := by
  ext z
  have h := DFunLike.congr_fun K.doubleReflection_sq z.val.1
  exact Subtype.ext (Prod.ext h rfl)

theorem classifyingCoverDoubleReflection_translate (f : W ⟶ classifyingSpace G) (g : G)
    (z : ClassifyingCover (K.doubleClassifyingMap f)) :
    K.classifyingCoverDoubleReflection f (classifyingCoverTranslate (K.doubleClassifyingMap f) g z) =
      classifyingCoverTranslate (K.doubleClassifyingMap f) g (K.classifyingCoverDoubleReflection f z) := rfl

theorem classifyingCoverDoubleReflection_eq_self_iff (f : W ⟶ classifyingSpace G)
    (z : ClassifyingCover (K.doubleClassifyingMap f)) :
    K.classifyingCoverDoubleReflection f z = z ↔ z.val.1.val.2 = 0 := by
  constructor
  · intro hz
    have h := congrArg (fun x : ClassifyingCover (K.doubleClassifyingMap f) => x.val.1.val.2) hz
    change -z.val.1.val.2 = z.val.1.val.2 at h
    linarith
  · intro h
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (Prod.ext rfl (show -z.val.1.val.2 = z.val.1.val.2 by rw [h,neg_zero]))
    · rfl

abbrev coverDoubleReflectionChain (f : W ⟶ classifyingSpace G) :=
  equivariantSimplicialMap (classifyingCoverSingularAction (K.doubleClassifyingMap f))
    (classifyingCoverSingularAction (K.doubleClassifyingMap f))
    (TopCat.toSSet.map (TopCat.ofHom (K.classifyingCoverDoubleReflection f)))
    (classifyingCoverMap_simplicialEquivariant (K.doubleClassifyingMap f) (TopCat.ofHom K.doubleReflection))

theorem coverDoubleReflectionChain_sq (f : W ⟶ classifyingSpace G) :
    K.coverDoubleReflectionChain f ≫ K.coverDoubleReflectionChain f = 𝟙 _ := by
  let F := K.doubleClassifyingMap f
  let r : classifyingCoverTop F ⟶ classifyingCoverTop F := TopCat.ofHom (K.classifyingCoverDoubleReflection f)
  have hr : r ≫ r = 𝟙 _ := by
    apply TopCat.ext
    exact fun z => DFunLike.congr_fun (K.classifyingCoverDoubleReflection_sq f) z
  let s := TopCat.toSSet.map r
  have hs : s ≫ s = 𝟙 _ := by
    dsimp only [s]
    rw [←TopCat.toSSet.map_comp,hr,TopCat.toSSet.map_id]
  apply HomologicalComplex.Hom.ext
  funext n
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  change freeSimplicialChain (classifyingCoverSingular F) n at c
  change freeSimplicialMap s n (freeSimplicialMap s n c) = c
  rw [←freeSimplicialMap_comp,hs,freeSimplicialMap_eq_mapDomain]
  exact Finsupp.mapDomain_id

instance [CompactSpace W] : CompactSpace K.doubleSpace :=
  ⟨by
    rw [←K.doubleCover]
    exact (isCompact_range K.doublePlus.continuous).union (isCompact_range K.doubleMinus.continuous)⟩


theorem boundaryCoordinate_embed (a : A) (t : unitInterval) :
    K.boundaryCoordinate (K.embed (a,t)) = (t:ℝ) := by
  have h : K.embed (a,t) ∈ K.carrier := (K.chart (a,t)).property
  rw [boundaryCoordinate,dite_eq_left h]
  change ((K.chart.symm (K.chart (a,t))).2 : ℝ) = t
  rw [K.chart.symm_apply_apply]

def doubleCollar : Set K.doubleSpace := K.doubleFold ⁻¹' K.neighborhood 1

theorem doubleCollar_isOpen : IsOpen K.doubleCollar :=
  K.open_initial.preimage K.doubleFold.continuous

def doubleCollarAbs (t : Set.Ioo (-1 : ℝ) 1) : unitInterval :=
  ⟨|(t : ℝ)|,abs_nonneg _,(abs_lt.mpr t.property).le⟩

theorem doubleCollarAbs_continuous :
    Continuous (doubleCollarAbs : Set.Ioo (-1 : ℝ) 1 → unitInterval) :=
  continuous_subtype_val.abs.subtype_mk _

def doubleCollarPoint (a : A) (t : Set.Ioo (-1 : ℝ) 1) : K.doubleSpace := by
  let p := K.embed (a,doubleCollarAbs t)
  refine ⟨(p,t),?_⟩
  change (t:ℝ) = K.boundaryCoordinate p ∨ (t:ℝ) = -K.boundaryCoordinate p
  rw [boundaryCoordinate_embed]
  change (t:ℝ) = |(t:ℝ)| ∨ (t:ℝ) = -|(t:ℝ)|
  by_cases h : (0:ℝ) ≤ t
  · exact Or.inl (abs_of_nonneg h).symm
  · exact Or.inr (by rw [abs_of_nonpos (le_of_not_ge h),neg_neg])

theorem doubleCollarPoint_mem (a : A) (t : Set.Ioo (-1 : ℝ) 1) :
    K.doubleCollarPoint a t ∈ K.doubleCollar := by
  change K.embed (a,doubleCollarAbs t) ∈ K.neighborhood 1
  exact (K.embed_mem_neighborhood_iff _ _).mpr (abs_lt.mpr t.property)

theorem doubleSpace_snd_abs (x : K.doubleSpace) :
    |x.val.2| = K.boundaryCoordinate x.val.1 := by
  rcases x.property with hx | hx
  · rw [hx,abs_of_nonneg (K.boundaryCoordinate_nonnegative _)]
  · rw [hx,abs_neg,abs_of_nonneg (K.boundaryCoordinate_nonnegative _)]

def doubleCollarCoordinates (x : K.doubleCollar) : A × Set.Ioo (-1 : ℝ) 1 := by
  let p := K.chart.symm ⟨x.val.val.1,K.neighborhood_subset_carrier 1 x.property⟩
  refine ⟨p.1,⟨x.val.val.2,abs_lt.mp ?_⟩⟩
  rw [doubleSpace_snd_abs]
  have hp : K.embed p = x.val.val.1 := congrArg Subtype.val (K.chart.apply_symm_apply _)
  rw [←hp,boundaryCoordinate_embed]
  apply (K.embed_mem_neighborhood_iff p 1).mp
  rw [hp]
  exact x.property

set_option backward.isDefEq.respectTransparency false in
def doubleCollarHomeomorph : (A × Set.Ioo (-1 : ℝ) 1) ≃ₜ K.doubleCollar where
  toFun p := ⟨K.doubleCollarPoint p.1 p.2,K.doubleCollarPoint_mem p.1 p.2⟩
  invFun := K.doubleCollarCoordinates
  left_inv := by
    intro p
    obtain ⟨a,t⟩ := p
    apply Prod.ext
    · change (K.chart.symm (K.chart (a,doubleCollarAbs t))).1 = a
      rw [K.chart.symm_apply_apply]
    · exact Subtype.ext rfl
  right_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    let p := K.chart.symm ⟨x.val.val.1,K.neighborhood_subset_carrier 1 x.property⟩
    have hp : K.embed p = x.val.val.1 := congrArg Subtype.val (K.chart.apply_symm_apply _)
    have ht : doubleCollarAbs (K.doubleCollarCoordinates x).2 = p.2 := by
      apply Subtype.ext
      change |x.val.val.2| = (p.2 : ℝ)
      rw [doubleSpace_snd_abs,←hp,boundaryCoordinate_embed]
    change (K.embed (p.1,doubleCollarAbs (K.doubleCollarCoordinates x).2),x.val.val.2) = x.val.val
    rw [ht]
    exact Prod.ext hp rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp K.chart.continuous).comp
      (continuous_fst.prodMk (doubleCollarAbs_continuous.comp continuous_snd))).prodMk
        (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    apply Continuous.prodMk
    · exact continuous_fst.comp (K.chart.symm.continuous.comp
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
    · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _


def doubleSide (positive : Bool) : Set K.doubleSpace :=
  if positive then {p | 0 < p.val.2} else {p | p.val.2 < 0}

theorem doubleSide_isOpen (positive : Bool) : IsOpen (K.doubleSide positive) := by
  cases positive
  · exact isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
  · exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)

def doubleSideInclusion (positive : Bool) : C(W,K.doubleSpace) :=
  if positive then K.doublePlus else K.doubleMinus

theorem doubleSideInclusion_mem (positive : Bool) (x : ↥(Aᶜ)) :
    K.doubleSideInclusion positive x.val ∈ K.doubleSide positive := by
  have hx : 0 < K.boundaryCoordinate x.val :=
    lt_of_le_of_ne (K.boundaryCoordinate_nonnegative _) fun h =>
      x.property ((K.boundaryCoordinate_eq_zero_iff _).mp h.symm)
  cases positive
  · exact neg_neg_of_pos hx
  · exact hx

theorem doubleSide_fold_interior (positive : Bool) (x : K.doubleSide positive) :
    K.doubleFold x.val ∈ Aᶜ := by
  intro hx
  have hzero : K.boundaryCoordinate x.val.val.1 = 0 :=
    (K.boundaryCoordinate_eq_zero_iff _).mpr hx
  have hs := K.doubleSpace_snd_abs x.val
  rw [hzero] at hs
  have h := abs_eq_zero.mp hs
  cases positive
  · have hp : x.val.val.2 < 0 := x.property
    rw [h] at hp
    exact (lt_irrefl _ hp)
  · have hp : 0 < x.val.val.2 := x.property
    rw [h] at hp
    exact (lt_irrefl _ hp)

def doubleSideHomeomorph (positive : Bool) : ↥(Aᶜ) ≃ₜ K.doubleSide positive where
  toFun x := ⟨K.doubleSideInclusion positive x.val,K.doubleSideInclusion_mem positive x⟩
  invFun x := ⟨K.doubleFold x.val,K.doubleSide_fold_interior positive x⟩
  left_inv x := by cases positive <;> rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · cases positive <;> rfl
    · have hs := K.doubleSpace_snd_abs x.val
      cases positive
      · have hx : x.val.val.2 < 0 := x.property
        change -K.boundaryCoordinate x.val.val.1 = x.val.val.2
        rw [←hs,abs_of_neg hx,neg_neg]
      · have hx : 0 < x.val.val.2 := x.property
        change K.boundaryCoordinate x.val.val.1 = x.val.val.2
        rw [←hs,abs_of_pos hx]
  continuous_toFun :=
    ((K.doubleSideInclusion positive).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (K.doubleFold.continuous.comp continuous_subtype_val).subtype_mk _

theorem double_snd_zero_mem_collar (x : K.doubleSpace) (hx : x.val.2 = 0) :
    x ∈ K.doubleCollar := by
  have hz := K.doubleSpace_snd_abs x
  rw [hx,abs_zero] at hz
  change x.val.1 ∈ K.neighborhood 1
  exact K.boundary_subset_neighborhood 1 zero_lt_one
    ((K.boundaryCoordinate_eq_zero_iff _).mp hz.symm)

theorem double_mem_collar_of_abs_lt_one (x : K.doubleSpace) (hx : |x.val.2| < 1) :
    x ∈ K.doubleCollar := by
  rw [K.doubleSpace_snd_abs] at hx
  have h : x.val.1 ∈ K.carrier := by
    by_contra h
    rw [boundaryCoordinate,dite_eq_right h] at hx
    exact (lt_irrefl _ hx)
  let p := K.chart.symm ⟨x.val.1,h⟩
  have hp : K.embed p = x.val.1 := congrArg Subtype.val (K.chart.apply_symm_apply _)
  change x.val.1 ∈ K.neighborhood 1
  rw [←hp,boundaryCoordinate_embed] at hx
  exact ⟨p,hx,hp⟩

def pinchPositive (x : ℝ) : ℝ := min (max 0 x) (max 0 (2*x-1/2))

def pinchCoordinate (x : ℝ) : ℝ := pinchPositive x - pinchPositive (-x)

private theorem pinchPositive_of_nonpos {x : ℝ} (h : x ≤ 0) : pinchPositive x = 0 := by
  rw [pinchPositive,max_eq_left h,min_eq_left (le_max_left _ _)]

private theorem pinchCoordinate_nonneg_le {x : ℝ} (h : 0 ≤ x) :
    0 ≤ pinchCoordinate x ∧ pinchCoordinate x ≤ x := by
  unfold pinchCoordinate
  rw [pinchPositive_of_nonpos (neg_nonpos.mpr h),sub_zero,pinchPositive,max_eq_right h]
  exact ⟨le_min h (le_max_left _ _),min_le_left _ _⟩

private theorem pinchCoordinate_neg (x : ℝ) : pinchCoordinate (-x) = -pinchCoordinate x := by
  simp only [pinchCoordinate,neg_neg,neg_sub]

private theorem pinchCoordinate_eq_zero {x : ℝ} (h : |x| ≤ 1/4) : pinchCoordinate x = 0 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hp : 2*x-1/2 ≤ 0 := by linarith
  have hn : 2*(-x)-1/2 ≤ 0 := by linarith
  rw [pinchCoordinate,pinchPositive,pinchPositive,max_eq_left hp,max_eq_left hn,
    min_eq_right (le_max_left 0 x),min_eq_right (le_max_left 0 (-x)),sub_self]

private theorem pinchCoordinate_eq_self {x : ℝ} (h : 1/2 ≤ |x|) : pinchCoordinate x = x := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at h
    have ht : x ≤ 2*x-1/2 := by linarith
    rw [pinchCoordinate,pinchPositive_of_nonpos (neg_nonpos.mpr hx),sub_zero,
      pinchPositive,max_eq_right hx,min_eq_left (ht.trans (le_max_right _ _))]
  · have hn : 0 ≤ -x := by linarith
    rw [abs_of_neg (lt_of_not_ge hx)] at h
    have ht : -x ≤ 2*(-x)-1/2 := by linarith
    rw [pinchCoordinate,pinchPositive_of_nonpos (le_of_not_ge hx),zero_sub,
      pinchPositive,max_eq_right hn,min_eq_left (ht.trans (le_max_right _ _)),neg_neg]

def doublePinchCoordinate (s : unitInterval) (x : ℝ) : ℝ :=
  (1-(s:ℝ))*x + (s:ℝ)*pinchCoordinate x

private theorem doublePinchCoordinate_continuous :
    Continuous (fun z : unitInterval × ℝ => doublePinchCoordinate z.1 z.2) := by
  unfold doublePinchCoordinate pinchCoordinate pinchPositive
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (((continuous_const.max continuous_snd).min
        (continuous_const.max ((continuous_const.mul continuous_snd).sub continuous_const))).sub
      ((continuous_const.max continuous_snd.neg).min
        (continuous_const.max ((continuous_const.mul continuous_snd.neg).sub continuous_const)))))

private theorem doublePinchCoordinate_nonneg_le (s : unitInterval) {x : ℝ} (h : 0 ≤ x) :
    0 ≤ doublePinchCoordinate s x ∧ doublePinchCoordinate s x ≤ x := by
  obtain ⟨hp,hq⟩ := pinchCoordinate_nonneg_le h
  have hs : 0 ≤ 1-(s:ℝ) := sub_nonneg.mpr s.2.2
  exact ⟨add_nonneg (mul_nonneg hs h) (mul_nonneg s.2.1 hp),by
    unfold doublePinchCoordinate
    nlinarith [mul_le_mul_of_nonneg_left hq s.2.1]⟩

private theorem doublePinchCoordinate_neg (s : unitInterval) (x : ℝ) :
    doublePinchCoordinate s (-x) = -doublePinchCoordinate s x := by
  rw [doublePinchCoordinate,pinchCoordinate_neg,doublePinchCoordinate]
  ring

theorem doublePinchCoordinate_abs_le (s : unitInterval) (x : ℝ) :
    |doublePinchCoordinate s x| ≤ |x| := by
  by_cases hx : 0 ≤ x
  · obtain ⟨h₁,h₂⟩ := doublePinchCoordinate_nonneg_le s hx
    simpa only [abs_of_nonneg h₁,abs_of_nonneg hx] using h₂
  · have hn : 0 ≤ -x := by linarith
    obtain ⟨h₁,h₂⟩ := doublePinchCoordinate_nonneg_le s hn
    rw [doublePinchCoordinate_neg] at h₁ h₂
    simpa only [abs_of_nonpos (neg_nonneg.mp h₁),abs_of_nonpos (le_of_not_ge hx)] using h₂

private theorem doublePinchCoordinate_eq_self (s : unitInterval) {x : ℝ} (h : 1/2 ≤ |x|) :
    doublePinchCoordinate s x = x := by
  rw [doublePinchCoordinate,pinchCoordinate_eq_self h]
  ring

def doublePinchInCollar (s : unitInterval) (x : K.doubleCollar) : K.doubleSpace :=
  let p := K.doubleCollarCoordinates x
  K.doubleCollarPoint p.1 ⟨doublePinchCoordinate s p.2,
    abs_lt.mp ((doublePinchCoordinate_abs_le s p.2).trans_lt (abs_lt.mpr p.2.property))⟩

private theorem doublePinchInCollar_eq_self (s : unitInterval) (x : K.doubleCollar)
    (h : 1/2 ≤ |x.val.val.2|) : K.doublePinchInCollar s x = x.val := by
  let p := K.doubleCollarCoordinates x
  have hh : doublePinchCoordinate s p.2 = (p.2 : ℝ) := doublePinchCoordinate_eq_self s h
  have ha : (⟨doublePinchCoordinate s p.2,
      abs_lt.mp ((doublePinchCoordinate_abs_le s p.2).trans_lt (abs_lt.mpr p.2.property))⟩ :
        Set.Ioo (-1 : ℝ) 1) = p.2 := Subtype.ext hh
  change K.doubleCollarPoint p.1 _ = x.val
  rw [ha]
  exact congrArg Subtype.val (K.doubleCollarHomeomorph.apply_symm_apply x)

def doublePinch (z : unitInterval × K.doubleSpace) : K.doubleSpace :=
  if h : |z.2.val.2| ≤ 1/2 then
    K.doublePinchInCollar z.1 ⟨z.2,K.double_mem_collar_of_abs_lt_one z.2 (h.trans_lt (by norm_num))⟩
  else z.2

theorem doublePinch_continuous : Continuous K.doublePinch := by
  let S : Set (unitInterval × K.doubleSpace) := {z | |z.2.val.2| ≤ 1/2}
  have hcont : Continuous (fun z : unitInterval × K.doubleSpace => |z.2.val.2|) :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).abs
  have hS : IsClosed S := isClosed_le hcont continuous_const
  have he : K.doublePinch = S.piecewise K.doublePinch Prod.snd := by
    funext z
    by_cases h : z ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
    · rw [Set.piecewise_eq_of_notMem _ _ _ h]
      exact dite_eq_right h
  rw [he]
  apply continuous_piecewise
  · intro z hz
    have hc : z ∈ S := by
      rw [←hS.closure_eq]
      exact frontier_subset_closure hz
    change |z.2.val.2| ≤ (1/2:ℝ) at hc
    have hle : 1/2 ≤ |z.2.val.2| := le_of_not_gt (fun ht => hz.2
      (interior_maximal (fun _ hx => hx.le) (isOpen_lt hcont continuous_const) ht))
    rw [doublePinch,dite_eq_left hc]
    exact K.doublePinchInCollar_eq_self z.1
      ⟨z.2,K.double_mem_collar_of_abs_lt_one z.2 (hc.trans_lt (by norm_num))⟩ hle
  · rw [hS.closure_eq,continuousOn_iff_continuous_domRestrict]
    let p (z : S) := K.doubleCollarCoordinates
      ⟨z.val.2,K.double_mem_collar_of_abs_lt_one z.val.2 (z.property.trans_lt (by norm_num))⟩
    have hp : Continuous p := K.doubleCollarHomeomorph.symm.continuous.comp
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hq : Set.domRestrict S K.doublePinch =
        fun z : S => (K.doubleCollarHomeomorph ((p z).1,⟨doublePinchCoordinate z.val.1 (p z).2,
          abs_lt.mp ((doublePinchCoordinate_abs_le z.val.1 (p z).2).trans_lt
            (abs_lt.mpr (p z).2.property))⟩)).val := by
      funext z
      change K.doublePinch z.val = _
      have hz : |z.val.2.val.2| ≤ (1/2:ℝ) := z.property
      rw [doublePinch,dite_eq_left hz]
      rfl
    rw [hq]
    exact (continuous_subtype_val.comp K.doubleCollarHomeomorph.continuous).comp
      ((continuous_fst.comp hp).prodMk ((doublePinchCoordinate_continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp hp)))).subtype_mk _))
  · exact continuous_snd.continuousOn

private theorem doublePinch_snd (s : unitInterval) (x : K.doubleSpace) :
    (K.doublePinch (s,x)).val.2 = doublePinchCoordinate s x.val.2 := by
  by_cases h : |x.val.2| ≤ 1/2
  · rw [doublePinch,dite_eq_left h]
    rfl
  · rw [doublePinch,dite_eq_right h,doublePinchCoordinate_eq_self s (le_of_not_ge h)]

def doublePinchHomotopy : (ContinuousMap.id K.doubleSpace).Homotopy
    (⟨fun x => K.doublePinch (1,x),K.doublePinch_continuous.comp
      (continuous_const.prodMk continuous_id)⟩ : C(K.doubleSpace,K.doubleSpace)) where
  toFun := K.doublePinch
  continuous_toFun := K.doublePinch_continuous
  map_zero_left x := by
    change K.doublePinch (0,x) = x
    by_cases h : |x.val.2| ≤ 1/2
    · rw [doublePinch,dite_eq_left h]
      let xx : K.doubleCollar := ⟨x,K.double_mem_collar_of_abs_lt_one x (h.trans_lt (by norm_num))⟩
      let p := K.doubleCollarCoordinates xx
      have he : (⟨doublePinchCoordinate 0 (p.2 : ℝ),
          abs_lt.mp ((doublePinchCoordinate_abs_le 0 p.2).trans_lt (abs_lt.mpr p.2.property))⟩ :
            Set.Ioo (-1 : ℝ) 1) = p.2 := by
        apply Subtype.ext
        simp [doublePinchCoordinate]
      change K.doubleCollarPoint p.1 _ = x
      rw [he]
      exact congrArg Subtype.val (K.doubleCollarHomeomorph.apply_symm_apply xx)
    · exact dite_eq_right h
  map_one_left _ := rfl

theorem doublePinchHomotopy_snd_small (x : K.doubleSpace) (hx : |x.val.2| ≤ 1/4) :
    (K.doublePinchHomotopy (1,x)).val.2 = 0 := by
  change (K.doublePinch (1,x)).val.2 = 0
  rw [doublePinch_snd]
  simp [doublePinchCoordinate,pinchCoordinate_eq_zero hx]

theorem doublePinchHomotopy_snd_positive (s : unitInterval) (x : K.doubleSpace)
    (hx : 0 ≤ x.val.2) : 0 ≤ (K.doublePinchHomotopy (s,x)).val.2 := by
  change 0 ≤ (K.doublePinch (s,x)).val.2
  rw [doublePinch_snd]
  exact (doublePinchCoordinate_nonneg_le s hx).1

theorem doublePinchHomotopy_snd_negative (s : unitInterval) (x : K.doubleSpace)
    (hx : x.val.2 ≤ 0) : (K.doublePinchHomotopy (s,x)).val.2 ≤ 0 := by
  change (K.doublePinch (s,x)).val.2 ≤ 0
  rw [doublePinch_snd]
  have h := (doublePinchCoordinate_nonneg_le s (neg_nonneg.mpr hx)).1
  rw [doublePinchCoordinate_neg] at h
  exact neg_nonneg.mp h

open OAI.Topology.SingularHomology in
theorem doubleClosedHalvesSmallComplex_quasiIso (R : Type*) [CommRing R]
    {Y : Type*} [TopologicalSpace Y] (p : C(Y,K.doubleSpace)) (hp : IsCoveringMap p) :
    (Excision.smallComplex R (p ⁻¹' ({x | 0 ≤ x.val.2} : Set K.doubleSpace))
      (p ⁻¹' ({x | x.val.2 ≤ 0} : Set K.doubleSpace))).inclusion.QuasiIso := by
  let U : Set K.doubleSpace := {x | -(1/4:ℝ) < x.val.2}
  let V : Set K.doubleSpace := {x | x.val.2 < (1/4:ℝ)}
  have hc : Continuous (fun x : K.doubleSpace => x.val.2) := continuous_snd.comp continuous_subtype_val
  have hh : U ∪ V = Set.univ := Set.eq_univ_of_forall fun x => by
    by_cases hx : -(1/4:ℝ) < x.val.2
    · exact Or.inl hx
    · exact Or.inr (lt_of_le_of_lt (le_of_not_gt hx) (by norm_num))
  apply pinchedSmallComplex_preimage_quasiIso R p hp (U':=U) (V':=V)
    (fun x hx => show -(1/4:ℝ) < x.val.2 from lt_of_lt_of_le (by norm_num) hx)
    (fun x hx => show x.val.2 < (1/4:ℝ) from lt_of_le_of_lt hx (by norm_num))
    (isOpen_lt continuous_const hc) (isOpen_lt hc continuous_const) hh _ K.doublePinchHomotopy
  · exact fun t x hx => K.doublePinchHomotopy_snd_positive t x hx
  · exact fun t x hx => K.doublePinchHomotopy_snd_negative t x hx
  · intro x hx
    change -(1/4:ℝ) < x.val.2 at hx
    change 0 ≤ (K.doublePinchHomotopy (1,x)).val.2
    by_cases h : 0 ≤ x.val.2
    · exact K.doublePinchHomotopy_snd_positive 1 x h
    · rw [K.doublePinchHomotopy_snd_small x (abs_le.mpr ⟨hx.le,(le_of_not_ge h).trans (by norm_num)⟩)]
  · intro x hx
    change x.val.2 < (1/4:ℝ) at hx
    change (K.doublePinchHomotopy (1,x)).val.2 ≤ 0
    by_cases h : x.val.2 ≤ 0
    · exact K.doublePinchHomotopy_snd_negative 1 x h
    · rw [K.doublePinchHomotopy_snd_small x (abs_le.mpr ⟨(by norm_num : -(1/4:ℝ) ≤ 0).trans
        (le_of_not_ge h),hx.le⟩)]

abbrev doubleClosedHalves : Bool → Set K.doubleSpace :=
  twoOpenCover (X:=K.doubleTop) (Set.range K.doublePlus) (Set.range K.doubleMinus)

theorem coverDoubleClosedHalvesSmallComplex_quasiIso {G : Type} [Group G]
    (f : K.doubleTop ⟶ classifyingSpace G) :
    QuasiIso (coverSmallInclusion f K.doubleClosedHalves) := by
  unfold doubleClosedHalves
  rw [K.doublePlus_range,K.doubleMinus_range]
  exact coverBinarySmallInclusion_quasiIso f
    (K.doubleClosedHalvesSmallComplex_quasiIso ℚ (classifyingCoverFirst f).hom (classifyingCover_isCoveringMap f))

theorem coverDoubleClosedHalvesSmallComplex_homotopyEquiv {G : Type} [Group G]
    (f : K.doubleTop ⟶ classifyingSpace G) :
    ∃ e : HomotopyEquiv (coverSmallComplex f K.doubleClosedHalves)
        (equivariantSimplicialComplex (classifyingCoverSingularAction f)),
      e.hom = coverSmallInclusion f K.doubleClosedHalves := by
  let _ (n : ℕ) : Projective ((coverSmallComplex f K.doubleClosedHalves).X n) :=
    coverSmallComplex_projective f K.doubleClosedHalves n
  let _ (n : ℕ) : Projective ((equivariantSimplicialComplex (classifyingCoverSingularAction f)).X n) := by
    change Projective (equivariantChainDegree (classifyingCoverSingularAction f) n)
    exact orbitChain_projective (classifyingCoverSingularFreeOrbit f) n
  exact (ChainComplex.quasiIso_iff_of_projective (coverSmallInclusion f K.doubleClosedHalves)).mp
    (K.coverDoubleClosedHalvesSmallComplex_quasiIso f)

abbrev coverCollaredBoundaryChainMap (f : W ⟶ classifyingSpace G) :=
  equivariantSimplicialMap (classifyingCoverSingularAction (singularSubspaceIncl A ≫ f))
    (classifyingCoverSingularAction f) (TopCat.toSSet.map (classifyingCoverMap f (singularSubspaceIncl A)))
    (classifyingCoverMap_simplicialEquivariant f (singularSubspaceIncl A))

set_option backward.isDefEq.respectTransparency false in
def coverCollaredBoundarySplitMono (f : W ⟶ classifyingSpace G) (n : ℕ) :
    SplitMono ((coverCollaredBoundaryChainMap (A:=A) f).f n) := by
  let a := singularSubspaceIncl A
  have ha : Topology.IsEmbedding a := Topology.IsEmbedding.subtypeVal
  let e := classifyingCoverInsideIso f a ha rfl
  refine ⟨coverInsideRestriction f (Set.range a) n ≫ e.inv.f n,?_⟩
  have he := congrArg (fun k => k.f n) (classifyingCoverInsideIso_inclusion f a ha rfl)
  change e.hom.f n ≫ (coverSmallInclusion f (fun _ : Unit => Set.range a)).f n = _ at he
  rw [←he,Category.assoc,←Category.assoc ((coverSmallInclusion f (fun _ : Unit => Set.range a)).f n),
    coverInsideInclusion_restriction,Category.id_comp]
  exact congrArg (fun k => k.f n) e.hom_inv_id

set_option backward.isDefEq.respectTransparency false in
def coverCollaredBoundaryDegreewiseSplit (f : W ⟶ classifyingSpace G) :
    DegreewiseSplit (extendMap (coverCollaredBoundaryChainMap (A:=A) f) naturalChainEmbedding)
      (extendMap (cokernel.π (coverCollaredBoundaryChainMap (A:=A) f)) naturalChainEmbedding) := by
  let j := naturalChainEmbedding
  let i := coverCollaredBoundaryChainMap (A:=A) f
  let π := cokernel.π i
  let i' := extendMap i j
  let π' := extendMap π j
  have split (p : ℤ) : ∃ r : _ ⟶ _, ∃ s : _ ⟶ _,
      i'.f p ≫ r = 𝟙 _ ∧ s ≫ π'.f p = 𝟙 _ ∧ i'.f p ≫ π'.f p = 0 ∧
      s ≫ r = 0 ∧ r ≫ i'.f p + π'.f p ≫ s = 𝟙 _ := by
    by_cases hp : 0 ≤ p
    · obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le hp
      let V := Rep ℚ G
      let _ : IsSplitMono ((HomologicalComplex.eval V (.down ℕ) q).map i) :=
        ⟨⟨coverCollaredBoundarySplitMono (A:=A) f q⟩⟩
      let hc := CokernelCofork.mapIsColimit _ (cokernelIsCokernel i) (HomologicalComplex.eval V (.down ℕ) q)
      let b := binaryBiconeOfIsSplitMonoOfCokernel hc
      have ht := CategoryTheory.Limits.IsBilimit.binary_total (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel hc)
      let eA := (equivariantSimplicialComplex (classifyingCoverSingularAction (singularSubspaceIncl A ≫ f))).extendXIso
        j (naturalChainEmbedding_apply q)
      let eW := (equivariantSimplicialComplex (classifyingCoverSingularAction f)).extendXIso
        j (naturalChainEmbedding_apply q)
      let eQ := (cokernel i).extendXIso j (naturalChainEmbedding_apply q)
      have hi : i'.f q = eA.hom ≫ b.inl ≫ eW.inv := extendMap_f _ _ (naturalChainEmbedding_apply q)
      have hπ : π'.f q = eW.hom ≫ b.snd ≫ eQ.inv := extendMap_f _ _ (naturalChainEmbedding_apply q)
      refine ⟨eW.hom ≫ b.fst ≫ eA.inv,eQ.hom ≫ b.inr ≫ eW.inv,?_⟩
      rw [hi,hπ]
      refine ⟨?_,?_,?_,?_,?_⟩
      · simp only [Category.assoc,Iso.inv_hom_id_assoc,b.inl_fst_assoc,Iso.hom_inv_id]
      · simp only [Category.assoc,Iso.inv_hom_id_assoc,b.inr_snd_assoc,Iso.hom_inv_id]
      · simp only [Category.assoc,Iso.inv_hom_id_assoc,b.inl_snd_assoc,zero_comp,comp_zero]
      · simp only [Category.assoc,Iso.inv_hom_id_assoc,b.inr_fst_assoc,zero_comp,comp_zero]
      · calc
          _ = eW.hom ≫ (b.fst ≫ b.inl + b.snd ≫ b.inr) ≫ eW.inv := by
            simp only [comp_add,add_comp,Category.assoc,Iso.inv_hom_id_assoc]
          _ = eW.hom ≫ eW.inv :=
            congrArg (eW.hom ≫ ·) ((congrArg (· ≫ eW.inv) ht).trans (Category.id_comp _))
          _ = _ := eW.hom_inv_id
    · have h (q : ℕ) : j.f q ≠ p := by rw [naturalChainEmbedding_apply]; omega
      refine ⟨0,0,?_,?_,?_,?_,?_⟩
      · exact (isZero_extend_X _ j p h).eq_of_src _ _
      · exact (isZero_extend_X _ j p h).eq_of_src _ _
      · exact (isZero_extend_X _ j p h).eq_of_src _ _
      · rw [zero_comp]
      · exact (isZero_extend_X _ j p h).eq_of_src _ _
  choose r s e₁ e₂ e₃ e₄ e₅ using split
  exact ⟨r,s,e₁,e₂,e₃,e₄,e₅⟩

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts in
theorem coverCollaredBoundaryCone_homotopyEquiv (f : W ⟶ classifyingSpace G) :
    HomologicalComplex.homotopyEquivalences _ _
      (coneSplitMonoQuotientMap (coverCollaredBoundaryDegreewiseSplit (A:=A) f)) :=
  coneSplitMonoQuotientMap_equiv _

abbrev coverDoublePlusChain (f : W ⟶ classifyingSpace G) :=
  coverRetractSectionChain f (TopCat.ofHom K.doublePlus) (TopCat.ofHom K.doubleFold) rfl

abbrev coverDoubleMinusChain (f : W ⟶ classifyingSpace G) :=
  coverRetractSectionChain f (TopCat.ofHom K.doubleMinus) (TopCat.ofHom K.doubleFold) rfl

theorem coverDoublePlusChain_reflection (f : W ⟶ classifyingSpace G) :
    K.coverDoublePlusChain f ≫ K.coverDoubleReflectionChain f = K.coverDoubleMinusChain f := by
  let F := K.doubleClassifyingMap f
  let a₁ : classifyingCoverTop f ⟶ classifyingCoverTop F :=
    classifyingCoverRetractSection f (TopCat.ofHom K.doublePlus) (TopCat.ofHom K.doubleFold) rfl
  let a₂ : classifyingCoverTop f ⟶ classifyingCoverTop F :=
    classifyingCoverRetractSection f (TopCat.ofHom K.doubleMinus) (TopCat.ofHom K.doubleFold) rfl
  let b : classifyingCoverTop F ⟶ classifyingCoverTop F := TopCat.ofHom (K.classifyingCoverDoubleReflection f)
  have h : a₁ ≫ b = a₂ := rfl
  apply HomologicalComplex.Hom.ext
  funext n
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  change freeSimplicialChain (classifyingCoverSingular f) n at c
  change freeSimplicialMap (TopCat.toSSet.map b) n (freeSimplicialMap (TopCat.toSSet.map a₁) n c) =
    freeSimplicialMap (TopCat.toSSet.map a₂) n c
  rw [←freeSimplicialMap_comp,←TopCat.toSSet.map_comp,h]

set_option backward.isDefEq.respectTransparency false in
theorem coverDoubleMinusChain_reflection (f : W ⟶ classifyingSpace G) :
    K.coverDoubleMinusChain f ≫ K.coverDoubleReflectionChain f = K.coverDoublePlusChain f := by
  rw [←K.coverDoublePlusChain_reflection f,Category.assoc,K.coverDoubleReflectionChain_sq,Category.comp_id]

structure CoverDoubleSplitting (f : W ⟶ classifyingSpace G) where
  iso : coverSmallComplex (K.doubleClassifyingMap f) K.doubleClosedHalves ≅
      equivariantSimplicialComplex (classifyingCoverSingularAction f) ⊞
        cokernel (coverCollaredBoundaryChainMap (A:=A) f)
  absoluteInclusion : biprod.inl ≫ iso.inv ≫
    coverSmallInclusion (K.doubleClassifyingMap f) K.doubleClosedHalves =
      K.coverDoublePlusChain f + K.coverDoubleMinusChain f
  relativeInclusion : cokernel.π (coverCollaredBoundaryChainMap (A:=A) f) ≫ biprod.inr ≫ iso.inv ≫
      coverSmallInclusion (K.doubleClassifyingMap f) K.doubleClosedHalves =
    (1/2:ℚ) • (K.coverDoublePlusChain f - K.coverDoubleMinusChain f)

set_option backward.isDefEq.respectTransparency false in
def coverDoubleSplitting (f : W ⟶ classifyingSpace G) : CoverDoubleSplitting K f := by
  let F := K.doubleClassifyingMap f
  let p : W ⟶ K.doubleTop := TopCat.ofHom K.doublePlus
  let m : W ⟶ K.doubleTop := TopCat.ofHom K.doubleMinus
  let a := singularSubspaceIncl A
  let U := Set.range K.doublePlus
  let V := Set.range K.doubleMinus
  let i := coverCollaredBoundaryChainMap (A:=A) f
  let b := coverInsidePairBiprodIso F U V
  let eP : equivariantSimplicialComplex (classifyingCoverSingularAction f) ≅ coverInsideComplex F U :=
    classifyingCoverInsideIso F p K.doublePlus_embedding rfl
  let eM : equivariantSimplicialComplex (classifyingCoverSingularAction f) ≅ coverInsideComplex F V :=
    classifyingCoverInsideIso F m K.doubleMinus_embedding rfl
  let eA : equivariantSimplicialComplex (classifyingCoverSingularAction (a ≫ f)) ≅ coverInsideComplex F (U∩V) :=
    classifyingCoverInsideIso F (a ≫ p) (K.doublePlus_embedding.comp Topology.IsEmbedding.subtypeVal)
      K.doubleBoundary_range
  let E := (biprod.mapIso eP eM) ≪≫ b.symm
  let j := coverInsideIntersectionChainMap F U V
  have hbP : b.hom ≫ biprod.fst = coverInsidePairFirst F U V := biprod.lift_fst _ _
  have hbM : b.hom ≫ biprod.snd = coverInsidePairSecond F U V := biprod.lift_snd _ _
  have hbPi : b.inv ≫ coverInsidePairFirst F U V = biprod.fst := by
    rw [←hbP,Iso.inv_hom_id_assoc]
  have hbMi : b.inv ≫ coverInsidePairSecond F U V = biprod.snd := by
    rw [←hbM,Iso.inv_hom_id_assoc]
  have hpm : a ≫ p = a ≫ m := by
    apply TopCat.ext
    intro x
    exact (K.doublePlus_eq_minus_iff x.val).mpr x.property
  have hP : classifyingCoverMap f a ≫ classifyingCoverMap F p = classifyingCoverMap F (a ≫ p) := rfl
  have hM : classifyingCoverMap f a ≫ classifyingCoverMap F m = classifyingCoverMap F (a ≫ p) := by
    change classifyingCoverMap F (a ≫ m) = classifyingCoverMap F (a ≫ p)
    apply TopCat.ext
    intro z
    exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom hpm.symm z.val.1) rfl)
  let iS : classifyingCoverTop (a ≫ f) ⟶ classifyingCoverTop f := classifyingCoverMap f a
  let pS : classifyingCoverTop f ⟶ classifyingCoverTop F := classifyingCoverMap F p
  let mS : classifyingCoverTop f ⟶ classifyingCoverTop F := classifyingCoverMap F m
  have hpS : TopCat.toSSet.map iS ≫ TopCat.toSSet.map pS =
      TopCat.toSSet.map (classifyingCoverMap F (a ≫ p)) := by
    rw [←TopCat.toSSet.map_comp]
    exact congrArg TopCat.toSSet.map hP
  have hmS : TopCat.toSSet.map iS ≫ TopCat.toSSet.map mS =
      TopCat.toSSet.map (classifyingCoverMap F (a ≫ p)) := by
    rw [←TopCat.toSSet.map_comp]
    exact congrArg TopCat.toSSet.map hM
  have h : signedDoubleBoundary i ≫ E.hom = eA.hom ≫ j := by
    apply (cancel_mono b.hom).mp
    apply biprod.hom_ext
    · simp only [Category.assoc]
      change signedDoubleBoundary i ≫ ((biprod.mapIso eP eM).hom ≫ b.inv) ≫ b.hom ≫ biprod.fst = _
      simp only [Category.assoc,signedDoubleBoundary,biprod.mapIso,
        hbP,hbPi,biprod.map_fst,biprod.lift_fst_assoc]
      apply HomologicalComplex.Hom.ext
      funext n
      apply Rep.hom_ext
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro c
      change freeSimplicialChain (classifyingCoverSingular (a ≫ f)) n at c
      apply Subtype.ext
      change freeSimplicialMap (TopCat.toSSet.map pS) n
          (freeSimplicialMap (TopCat.toSSet.map iS) n c) =
        freeSimplicialMap (TopCat.toSSet.map (classifyingCoverMap F (a ≫ p))) n c
      rw [←freeSimplicialMap_comp,hpS]
      rfl
    · simp only [Category.assoc]
      change signedDoubleBoundary i ≫ ((biprod.mapIso eP eM).hom ≫ b.inv) ≫ b.hom ≫ biprod.snd = _
      simp only [Category.assoc,signedDoubleBoundary,biprod.mapIso,
        hbM,hbMi,biprod.map_snd,biprod.lift_snd_assoc]
      apply HomologicalComplex.Hom.ext
      funext n
      apply Rep.hom_ext
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro c
      change freeSimplicialChain (classifyingCoverSingular (a ≫ f)) n at c
      apply Subtype.ext
      change freeSimplicialMap (TopCat.toSSet.map mS) n
          (-freeSimplicialMap (TopCat.toSSet.map iS) n c) =
        -freeSimplicialMap (TopCat.toSSet.map (classifyingCoverMap F (a ≫ p))) n c
      rw [map_neg,←freeSimplicialMap_comp,hmS]
      rfl
  let δ := signedDoubleBoundary i
  let S := coverInsideCokernelIso F U V
  let H := cokernel.mapIso δ j eA E h
  let N := signedDoubleQuotientIso i
  let J := S.symm ≪≫ H.symm ≪≫ N
  let k := coverSmallInclusion F K.doubleClosedHalves
  let u := coverInsideUnionChainMap F U V
  let t := H.hom ≫ S.hom ≫ k
  have hH : cokernel.π δ ≫ H.hom = E.hom ≫ cokernel.π j := cokernel.π_desc _ _ _
  have hS : cokernel.π j ≫ S.hom = u := coverInsideCokernelIso_projection F U V
  have ht : cokernel.π δ ≫ t = E.hom ≫ u ≫ k := by
    dsimp only [t]
    rw [reassoc_of% hH,reassoc_of% hS]
  have hPlus : biprod.inl ≫ E.hom ≫ u ≫ k = K.coverDoublePlusChain f := by
    simp only [E,Iso.trans_hom,Iso.symm_hom,biprod.mapIso,Category.assoc,biprod.inl_map_assoc]
    dsimp only [b,u,k,doubleClosedHalves]
    rw [coverInsideUnion_left,classifyingCoverInsideIso_inclusion]
    rfl
  have hMinus : biprod.inr ≫ E.hom ≫ u ≫ k = K.coverDoubleMinusChain f := by
    simp only [E,Iso.trans_hom,Iso.symm_hom,biprod.mapIso,Category.assoc,biprod.inr_map_assoc]
    dsimp only [b,u,k,doubleClosedHalves]
    rw [coverInsideUnion_right,classifyingCoverInsideIso_inclusion]
    rfl
  refine ⟨J,?_,?_⟩
  · change biprod.inl ≫ (N.inv ≫ H.hom ≫ S.hom) ≫ k = _
    simp only [Category.assoc]
    rw [signedDoubleQuotientIso_inv_left_assoc]
    change (biprod.inl+biprod.inr) ≫ cokernel.π δ ≫ t = _
    rw [ht,add_comp]
    simp only [hPlus,hMinus]
  · change cokernel.π i ≫ biprod.inr ≫ (N.inv ≫ H.hom ≫ S.hom) ≫ k = _
    simp only [Category.assoc]
    rw [signedDoubleQuotientIso_inv_right_assoc,CategoryTheory.Linear.smul_comp,Category.assoc]
    change (1/2:ℚ) • ((biprod.inl-biprod.inr) ≫ cokernel.π δ ≫ t) = _
    rw [ht,sub_comp]
    simp only [hPlus,hMinus]

abbrev coverDoubleClosedHalvesSplitIso (f : W ⟶ classifyingSpace G) := (K.coverDoubleSplitting f).iso

set_option backward.isDefEq.respectTransparency false in
theorem coverDoubleSplitting_reflection (f : W ⟶ classifyingSpace G) :
    chainBiprodReflection (equivariantSimplicialComplex (classifyingCoverSingularAction f))
        (cokernel (coverCollaredBoundaryChainMap (A:=A) f)) ≫ (K.coverDoubleClosedHalvesSplitIso f).inv ≫
        coverSmallInclusion (K.doubleClassifyingMap f) K.doubleClosedHalves =
      (K.coverDoubleClosedHalvesSplitIso f).inv ≫ coverSmallInclusion (K.doubleClassifyingMap f) K.doubleClosedHalves ≫
        K.coverDoubleReflectionChain f := by
  let D := K.coverDoubleSplitting f
  let s := D.iso.inv ≫ coverSmallInclusion (K.doubleClassifyingMap f) K.doubleClosedHalves
  let r := K.coverDoubleReflectionChain f
  let π := cokernel.π (coverCollaredBoundaryChainMap (A:=A) f)
  have h₁ : biprod.inl ≫ s = K.coverDoublePlusChain f + K.coverDoubleMinusChain f := D.absoluteInclusion
  have h₂ : π ≫ biprod.inr ≫ s = (1/2:ℚ) • (K.coverDoublePlusChain f - K.coverDoubleMinusChain f) :=
    D.relativeInclusion
  change chainBiprodReflection _ _ ≫ s = s ≫ r
  apply biprod.hom_ext'
  · simp only [chainBiprodReflection,biprod.inl_map_assoc,Category.id_comp,
      reassoc_of% h₁,h₁,add_comp,r,K.coverDoublePlusChain_reflection,K.coverDoubleMinusChain_reflection]
    exact add_comm _ _
  · apply (cancel_epi π).mp
    simp only [chainBiprodReflection,biprod.inr_map_assoc,neg_comp,Category.id_comp,comp_neg,
      reassoc_of% h₂,h₂,CategoryTheory.Linear.smul_comp,sub_comp,r,
        K.coverDoublePlusChain_reflection,K.coverDoubleMinusChain_reflection]
    rw [←smul_neg,neg_sub]

set_option backward.isDefEq.respectTransparency false in
theorem coverDoubleSplitting_fold (f : W ⟶ classifyingSpace G) :
    (K.coverDoubleClosedHalvesSplitIso f).inv ≫ coverSmallInclusion (K.doubleClassifyingMap f) K.doubleClosedHalves ≫
      coverRetractProjectionChain f (TopCat.ofHom K.doubleFold) = (2:ℚ) • biprod.fst := by
  let D := K.coverDoubleSplitting f
  let s := D.iso.inv ≫ coverSmallInclusion (K.doubleClassifyingMap f) K.doubleClosedHalves
  let r := coverRetractProjectionChain f (TopCat.ofHom K.doubleFold)
  let π := cokernel.π (coverCollaredBoundaryChainMap (A:=A) f)
  have h₁ : biprod.inl ≫ s = K.coverDoublePlusChain f + K.coverDoubleMinusChain f := D.absoluteInclusion
  have h₂ : π ≫ biprod.inr ≫ s = (1/2:ℚ) • (K.coverDoublePlusChain f - K.coverDoubleMinusChain f) :=
    D.relativeInclusion
  have hP : K.coverDoublePlusChain f ≫ r = 𝟙 _ := coverRetractSectionChain_comp _ _ _ _
  have hM : K.coverDoubleMinusChain f ≫ r = 𝟙 _ := coverRetractSectionChain_comp _ _ _ _
  change (s ≫ r) = (2:ℚ) • biprod.fst
  apply biprod.hom_ext'
  · simp only [reassoc_of% h₁,add_comp,hP,hM,two_smul,comp_add,biprod.inl_fst]
  · apply (cancel_epi π).mp
    simp only [reassoc_of% h₂,CategoryTheory.Linear.smul_comp,sub_comp,hP,hM,
      sub_self,smul_zero,CategoryTheory.Linear.comp_smul,biprod.inr_fst,comp_zero]

theorem coverDoubleSplittingHomotopyEquiv (f : W ⟶ classifyingSpace G) :
    ∃ E : HomotopyEquiv
      (equivariantSimplicialComplex (classifyingCoverSingularAction f) ⊞
        cokernel (coverCollaredBoundaryChainMap (A:=A) f))
      (equivariantSimplicialComplex (classifyingCoverSingularAction (K.doubleClassifyingMap f))),
      E.hom = (K.coverDoubleClosedHalvesSplitIso f).inv ≫
        coverSmallInclusion (K.doubleClassifyingMap f) K.doubleClosedHalves := by
  obtain ⟨e,he⟩ := K.coverDoubleClosedHalvesSmallComplex_homotopyEquiv (K.doubleClassifyingMap f)
  exact ⟨(HomotopyEquiv.ofIso (K.coverDoubleClosedHalvesSplitIso f).symm).trans e,
    congrArg (fun t => (K.coverDoubleClosedHalvesSplitIso f).inv ≫ t) he⟩

def euclideanSuccHomeomorph (n : ℕ) :
    ((Fin n → ℝ) × ℝ) ≃ₜ (Fin (n+1) → ℝ) :=
  (Homeomorph.prodComm _ _).trans (Fin.consEquivL ℝ (fun _ : Fin (n+1) => ℝ)).toHomeomorph

set_option backward.isDefEq.respectTransparency false in
@[instance_reducible] def doubleChartedSpace (n : ℕ) [ChartedSpace (Fin n → ℝ) A]
    [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))] :
    ChartedSpace (Fin (n+1) → ℝ) K.doubleSpace := by
  let F := Fin (n+1) → ℝ
  let : Nonempty (Set.Ioo (-1 : ℝ) 1) := ⟨⟨0,by norm_num⟩⟩
  let e := K.doubleCollarHomeomorph
  let J : OpenPartialHomeomorph (Set.Ioo (-1 : ℝ) 1) ℝ :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph Subtype.val
      ((isOpen_Ioo : IsOpen (Set.Ioo (-1 : ℝ) 1)).isOpenEmbedding_subtypeVal)
  let c (x : K.doubleCollar) : OpenPartialHomeomorph K.doubleCollar F :=
    let chart := (chartAt (Fin n → ℝ) (e.symm x).1).prod J
    (e.symm.toOpenPartialHomeomorph.trans chart).trans (euclideanSuccHomeomorph n).toOpenPartialHomeomorph
  let q (b : Bool) (x : K.doubleSide b) : OpenPartialHomeomorph (K.doubleSide b) F :=
    (K.doubleSideHomeomorph b).symm.toOpenPartialHomeomorph.trans
      (chartAt F ((K.doubleSideHomeomorph b).symm x))
  let chart (x : K.doubleSpace) : OpenPartialHomeomorph K.doubleSpace F :=
    if hx : 0 < x.val.2 then
      (q true ⟨x,hx⟩).lift_openEmbedding ((K.doubleSide_isOpen true).isOpenEmbedding_subtypeVal)
    else if hx' : x.val.2 < 0 then
      (q false ⟨x,hx'⟩).lift_openEmbedding ((K.doubleSide_isOpen false).isOpenEmbedding_subtypeVal)
    else
      OpenPartialHomeomorph.lift_openEmbedding
        (c ⟨x,K.double_snd_zero_mem_collar x (le_antisymm (le_of_not_gt hx) (le_of_not_gt hx'))⟩)
        K.doubleCollar_isOpen.isOpenEmbedding_subtypeVal
  refine ⟨Set.range chart,chart,?_,fun x => ⟨x,rfl⟩⟩
  intro x
  unfold chart
  split_ifs with hp hn
  · exact ⟨⟨x,hp⟩,by simp [q],rfl⟩
  · exact ⟨⟨x,hn⟩,by simp [q],rfl⟩
  · let y : K.doubleCollar := ⟨x,K.double_snd_zero_mem_collar x
      (le_antisymm (le_of_not_gt hp) (le_of_not_gt hn))⟩
    exact ⟨y,by simp [c,J,y],rfl⟩


@[simp] theorem doubleReflection_minus : K.doubleReflection.comp K.doubleMinus = K.doublePlus := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (Prod.ext rfl (neg_neg _))

theorem doubleBoundaryGlue :
    singularSubspaceIncl A ≫ TopCat.ofHom K.doublePlus =
      singularSubspaceIncl A ≫ TopCat.ofHom K.doubleMinus := by
  apply ConcreteCategory.hom_ext
  intro x
  exact (K.doublePlus_eq_minus_iff x.val).mpr x.property

def doubledFreeChain (n : ℕ) (z : freeSimplicialChain (TopCat.toSSet.obj W) n) :
    freeSimplicialChain (TopCat.toSSet.obj K.doubleTop) n :=
  freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom K.doublePlus)) n z -
    freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom K.doubleMinus)) n z

theorem doubledFreeChain_cycle (n : ℕ) (z : freeSimplicialChain (TopCat.toSSet.obj W) (n+1))
    (c : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of A)) n)
    (hc : freeSimplicialBoundary (TopCat.toSSet.obj W) n z =
      freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) n c) :
    freeSimplicialBoundary (TopCat.toSSet.obj K.doubleTop) n (K.doubledFreeChain (n+1) z) = 0 := by
  rw [doubledFreeChain,map_sub,freeSimplicialMap_boundary,freeSimplicialMap_boundary,hc,
    ←freeSimplicialMap_comp,←freeSimplicialMap_comp,←Functor.map_comp,←Functor.map_comp,
    K.doubleBoundaryGlue,sub_self]

theorem doubledFreeChain_reflection (n : ℕ) (z : freeSimplicialChain (TopCat.toSSet.obj W) n) :
    freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom K.doubleReflection)) n (K.doubledFreeChain n z) =
      -(K.doubledFreeChain n z) := by
  rw [doubledFreeChain,map_sub,←freeSimplicialMap_comp,←freeSimplicialMap_comp,
    ←Functor.map_comp,←Functor.map_comp]
  change freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom (K.doubleReflection.comp K.doublePlus))) n z -
      freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom (K.doubleReflection.comp K.doubleMinus))) n z = _
  rw [K.doubleReflection_plus,K.doubleReflection_minus,neg_sub]

theorem doubledFreeChain_fold (n : ℕ) (z : freeSimplicialChain (TopCat.toSSet.obj W) n) :
    freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom K.doubleFold)) n (K.doubledFreeChain n z) = 0 := by
  rw [doubledFreeChain,map_sub,←freeSimplicialMap_comp,←freeSimplicialMap_comp,
    ←Functor.map_comp,←Functor.map_comp]
  change freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom (K.doubleFold.comp K.doublePlus))) n z -
      freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom (K.doubleFold.comp K.doubleMinus))) n z = _
  rw [K.doubleFold_plus,K.doubleFold_minus,sub_self]


set_option backward.isDefEq.respectTransparency false in
theorem groupRingCapMap_doubleFold (f : W ⟶ classifyingSpace G) (p q n : ℕ) (hn : p+q=n)
    (w : freeSimplicialChain (TopCat.toSSet.obj W) n) :
    repGroupDualMap ((coverRetractProjectionChain f (TopCat.ofHom K.doubleFold)).f p) ≫
      groupRingCapMap (classifyingCoverSingularFreeOrbit (K.doubleClassifyingMap f)) p q n hn
        (K.doubledFreeChain n w) = groupRingCapMap (classifyingCoverSingularFreeOrbit f) p q n hn w ≫
      ((coverRetractSectionChain f (TopCat.ofHom K.doublePlus) (TopCat.ofHom K.doubleFold) rfl).f q -
        (coverRetractSectionChain f (TopCat.ofHom K.doubleMinus) (TopCat.ofHom K.doubleFold) rfl).f q) := by
  rw [doubledFreeChain,groupRingCapMap_sub,comp_sub,
    groupRingCapMap_retractPush f (TopCat.ofHom K.doublePlus) (TopCat.ofHom K.doubleFold) rfl,
    groupRingCapMap_retractPush f (TopCat.ofHom K.doubleMinus) (TopCat.ofHom K.doubleFold) rfl,comp_sub]

set_option backward.isDefEq.respectTransparency false in
theorem groupRingCapMap_doubleReflection (f : W ⟶ classifyingSpace G) (p q n : ℕ) (hn : p+q=n)
    (w : freeSimplicialChain (TopCat.toSSet.obj W) n) :
    repGroupDualMap ((K.coverDoubleReflectionChain f).f p) ≫
      groupRingCapMap (classifyingCoverSingularFreeOrbit (K.doubleClassifyingMap f)) p q n hn
        (K.doubledFreeChain n w) ≫ (K.coverDoubleReflectionChain f).f q =
      -groupRingCapMap (classifyingCoverSingularFreeOrbit (K.doubleClassifyingMap f)) p q n hn
        (K.doubledFreeChain n w) := by
  let F := K.doubleClassifyingMap f
  let a : K.doubleTop ⟶ K.doubleTop := TopCat.ofHom K.doubleReflection
  have h := groupRingCapMap_natural (TopCat.toSSet.map (classifyingCoverMap F a))
    (classifyingCoverMap_simplicialEquivariant F a) (classifyingCoverSingularFreeOrbit F)
    (classifyingCoverSingularFreeOrbit (a ≫ F)) (TopCat.toSSet.map a)
    (classifyingCoverMap_simplicialSquare F a) p q n hn (K.doubledFreeChain n w)
  change repGroupDualMap ((K.coverDoubleReflectionChain f).f p) ≫
      groupRingCapMap (classifyingCoverSingularFreeOrbit F) p q n hn (K.doubledFreeChain n w) ≫
      (K.coverDoubleReflectionChain f).f q =
      groupRingCapMap (classifyingCoverSingularFreeOrbit F) p q n hn
        (freeSimplicialMap (TopCat.toSSet.map a) n (K.doubledFreeChain n w)) at h
  rw [K.doubledFreeChain_reflection] at h
  rw [h]
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro φ
  exact map_neg (groupRingCap (classifyingCoverSingularFreeOrbit F) p q n hn φ) _

section IntegralDouble

open OAI.Topology.SingularHomology
open OAI.Topology.SingularHomology.Chains

variable [T2Space W]

omit [T2Space W] in
theorem doubleSideInclusion_injective (positive : Bool) :
    Function.Injective (K.doubleSideInclusion positive) := by
  intro x y h
  have he := congrArg (fun z : K.doubleSpace => z.val.1) h
  cases positive <;> exact he

theorem doubleSide_localRelative_quasiIso (R : Type) [CommRing R]
    (hA : IsClosed A) (positive : Bool) (x : W) (hx : x ∉ A) :
    (Relative.inducedMap R ({x}ᶜ : Set W) ({K.doubleSideInclusion positive x}ᶜ : Set K.doubleSpace)
      (K.doubleSideInclusion positive)
      (fun _ h hy => h (K.doubleSideInclusion_injective positive hy))).QuasiIso := by
  have he : (K.doubleSideInclusion positive) ⁻¹' {K.doubleSideInclusion positive x} = {x} := by
    ext y
    simp only [Set.mem_preimage,Set.mem_singleton_iff,(K.doubleSideInclusion_injective positive).eq_iff]
  have hE : Topology.IsOpenEmbedding ((K.doubleSideInclusion positive).comp (Chains.inclusion Aᶜ)) := by
    change Topology.IsOpenEmbedding
      (Subtype.val ∘ (K.doubleSideHomeomorph positive : (↥(Aᶜ)) → K.doubleSide positive))
    exact (K.doubleSide_isOpen positive).isOpenEmbedding_subtypeVal.comp
      (K.doubleSideHomeomorph positive).isOpenEmbedding
  exact localRelative_quasiIso_of_open_neighborhood R (K.doubleSideInclusion positive) x
    Aᶜ hA.isOpen_compl hx he hE

def integralDoubledChain (n : ℕ) (c : Chains ℤ W n) :
    Chains ℤ K.doubleSpace n :=
  push ℤ K.doublePlus n c - push ℤ K.doubleMinus n c

omit [T2Space W] in
theorem integralDoubledChain_cycle {n : ℕ} (c : Chains ℤ W (n+1)) (z : Chains ℤ A n)
    (hz : boundary ℤ n c = push ℤ (Chains.inclusion A) n z) :
    integralDoubledChain K (n+1) c ∈ (singularComplex ℤ K.doubleSpace).cycles (n+1) := by
  apply (Complex.mem_cycles_succ _ _ _).mpr
  change boundary ℤ n (push ℤ K.doublePlus (n+1) c - push ℤ K.doubleMinus (n+1) c) = 0
  have he : K.doublePlus.comp (Chains.inclusion A) = K.doubleMinus.comp (Chains.inclusion A) := by
    apply ContinuousMap.ext
    intro x
    exact (K.doublePlus_eq_minus_iff x.val).mpr x.property
  rw [map_sub,←push_boundary,←push_boundary,hz,push_comp,push_comp,he,sub_self]

def integralDoubledClass {n : ℕ} (c : Chains ℤ W (n+1)) (z : Chains ℤ A n)
    (hz : boundary ℤ n c = push ℤ (Chains.inclusion A) n z) :
    Homology ℤ K.doubleSpace (n+1) :=
  (singularComplex ℤ K.doubleSpace).cycleClass (K.integralDoubledChain (n+1) c)
    (K.integralDoubledChain_cycle c z hz)

def integralRelativeChainClass {n : ℕ} (c : Chains ℤ W (n+1))
    (U : Set W) (hc : boundary ℤ n c ∈ supportedIn ℤ U n) :
    Relative.Homology ℤ U (n+1) :=
  (Relative.complex ℤ U).cycleClass ((supportedComplex ℤ U).projection.f (n+1) c)
    ((supportedComplex ℤ U).projection_mem_cycles.mpr hc)

omit [T2Space W] in
theorem integralRelativeChainClass_cycle {n : ℕ} (c : Chains ℤ W (n+1)) (z : Chains ℤ A n)
    (hz : boundary ℤ n c = push ℤ (Chains.inclusion A) n z) (x : W) (hx : x ∉ A) :
    boundary ℤ n c ∈ supportedIn ℤ ({x}ᶜ : Set W) n := by
  rw [hz]
  have h : Set.MapsTo (Chains.inclusion A) Set.univ ({x}ᶜ : Set W) := by
    intro y _ he
    have he' : y.val = x := he
    exact hx (he' ▸ y.property)
  exact push_supportedIn ℤ (Chains.inclusion A) h n (mem_supportedIn_univ z)

structure CollaredFundamentalCycle (n : ℕ) where
  boundaryClosed : IsClosed A
  chain : Chains ℤ W (n+1)
  edge : Chains ℤ A n
  edge_eq : boundary ℤ n chain = push ℤ (Chains.inclusion A) n edge
  localOrientation (x : W) (hx : x ∉ A) :
    ∃ e : Relative.Homology ℤ ({x}ᶜ : Set W) (n+1) ≃ₗ[ℤ] ℤ,
      e (integralRelativeChainClass chain ({x}ᶜ : Set W)
        (integralRelativeChainClass_cycle chain edge edge_eq x hx)) = 1


omit [T2Space W] in
theorem doubleSide_opposite_avoids (b : Bool) (x : W) (hx : x ∉ A) :
    Set.MapsTo (K.doubleSideInclusion (!b)) Set.univ ({K.doubleSideInclusion b x}ᶜ : Set K.doubleSpace) := by
  intro y _ he
  have hx' : 0 < K.boundaryCoordinate x :=
    lt_of_le_of_ne (K.boundaryCoordinate_nonnegative x) fun h =>
      hx ((K.boundaryCoordinate_eq_zero_iff x).mp h.symm)
  have hy' := K.boundaryCoordinate_nonnegative y
  have hh := congrArg (fun z : K.doubleSpace => z.val.2) he
  cases b
  · change K.boundaryCoordinate y = -K.boundaryCoordinate x at hh
    linarith
  · change -K.boundaryCoordinate y = K.boundaryCoordinate x at hh
    linarith

set_option backward.isDefEq.respectTransparency false in
omit [T2Space W] in
theorem integralDoubledChain_localProjection {n : ℕ} (c : Chains ℤ W n)
    (b : Bool) (x : W) (hx : x ∉ A) :
    (supportedComplex ℤ ({K.doubleSideInclusion b x}ᶜ : Set K.doubleSpace)).projection.f n
      (K.integralDoubledChain n c) =
    (if b then 1 else -1 : ℤ) •
      (supportedComplex ℤ ({K.doubleSideInclusion b x}ᶜ : Set K.doubleSpace)).projection.f n
        (push ℤ (K.doubleSideInclusion b) n c) := by
  let V : Set K.doubleSpace := {K.doubleSideInclusion b x}ᶜ
  have hz : (supportedComplex ℤ V).projection.f n (push ℤ (K.doubleSideInclusion (!b)) n c) = 0 :=
    (supportedComplex ℤ V).projection_eq_zero_iff.mpr
      (push_supportedIn ℤ _ (K.doubleSide_opposite_avoids b x hx) n (mem_supportedIn_univ c))
  rcases b with _ | _
  · change (supportedComplex ℤ ({K.doubleMinus x}ᶜ : Set K.doubleSpace)).projection.f n
        ((push ℤ K.doublePlus n) c - (push ℤ K.doubleMinus n) c) =
      (-1:ℤ) • (supportedComplex ℤ ({K.doubleMinus x}ᶜ : Set K.doubleSpace)).projection.f n
        ((push ℤ K.doubleMinus n) c)
    rw [map_sub,show (supportedComplex ℤ ({K.doubleMinus x}ᶜ : Set K.doubleSpace)).projection.f n
      (push ℤ K.doublePlus n c)=0 from hz,zero_sub,neg_one_zsmul]
  · change (supportedComplex ℤ ({K.doublePlus x}ᶜ : Set K.doubleSpace)).projection.f n
        ((push ℤ K.doublePlus n) c - (push ℤ K.doubleMinus n) c) =
      (1:ℤ) • (supportedComplex ℤ ({K.doublePlus x}ᶜ : Set K.doubleSpace)).projection.f n
        ((push ℤ K.doublePlus n) c)
    rw [map_sub,show (supportedComplex ℤ ({K.doublePlus x}ᶜ : Set K.doubleSpace)).projection.f n
      (push ℤ K.doubleMinus n c)=0 from hz,sub_zero,one_smul]


set_option backward.isDefEq.respectTransparency false in
theorem integralDoubledClass_localGenerator {n : ℕ} (D : CollaredFundamentalCycle (W:=W) (A:=A) n)
    (b : Bool) (x : W) (hx : x ∉ A) :
    localIntegralGenerator (K.integralDoubledClass D.chain D.edge D.edge_eq)
      (K.doubleSideInclusion b x) := by
  let f := K.doubleSideInclusion b
  let U : Set W := {x}ᶜ
  let V : Set K.doubleSpace := {f x}ᶜ
  let hf : Set.MapsTo f U V := fun _ h he => h (K.doubleSideInclusion_injective b he)
  let m := Relative.inducedMap ℤ U V f hf
  let mIso := m.homologyEquiv (K.doubleSide_localRelative_quasiIso ℤ D.boundaryClosed b x hx) (n+1)
  let r := integralRelativeChainClass D.chain U
    (integralRelativeChainClass_cycle D.chain D.edge D.edge_eq x hx)
  let s := K.integralDoubledClass D.chain D.edge D.edge_eq
  let k : ℤ := if b then 1 else -1
  have he : (supportedComplex ℤ V).projection.homologyMap (n+1) s = k • m.homologyMap (n+1) r := by
    unfold s r integralDoubledClass integralRelativeChainClass
    rw [ChainMap.homologyMap_cycleClass,ChainMap.homologyMap_cycleClass,←Complex.cycleClass_smul]
    exact congrArg ((Relative.complex ℤ V).quotientMap (n+1))
      (Subtype.ext (K.integralDoubledChain_localProjection D.chain b x hx))
  obtain ⟨e,he'⟩ := D.localOrientation x hx
  change e r = 1 at he'
  let e' := mIso.symm.trans e
  have hval : e' ((supportedComplex ℤ V).projection.homologyMap (n+1) s) = k := by
    rw [he,map_smul]
    change k • e (mIso.symm (mIso r)) = k
    rw [mIso.symm_apply_apply,he',zsmul_eq_mul,mul_one]
    rfl
  cases b
  · refine ⟨e'.trans (LinearEquiv.neg ℤ),?_⟩
    change -e' ((supportedComplex ℤ V).projection.homologyMap (n+1) s) = 1
    rw [hval]
    rfl
  · exact ⟨e',hval⟩


include K in
omit [T2Space W] in
theorem collarInterior_dense : Dense (Aᶜ : Set W) := by
  intro x
  let p : C(unitInterval,W) :=
    ⟨fun t => K.collarPush (t,x),K.collarPush_continuous.comp (continuous_id.prodMk continuous_const)⟩
  let S : Set unitInterval := {t | t ≠ 0}
  have h₀ : (0:unitInterval) ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let t : ℝ := min (ε / 2) 1
    have ht : 0 < t := lt_min (by linarith) zero_lt_one
    let u : unitInterval := ⟨t,ht.le,min_le_right _ _⟩
    refine ⟨u,fun hu => ht.ne' (congrArg Subtype.val hu),?_⟩
    change dist (0:ℝ) t < ε
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_pos ht]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hp := mem_closure_image p.continuous.continuousAt h₀
  have hs : p '' S ⊆ Aᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact K.collarPush_mem_interior t x (Or.inl ht)
  change K.collarPush (0,x) ∈ closure (p '' S) at hp
  rw [K.collarPush_zero] at hp
  exact closure_mono hs hp

omit [T2Space W] in
theorem doubleSideInterior_dense :
    Dense (Set.ofPred fun p : K.doubleSpace => ∃ (b : Bool) (x : W), x ∉ A ∧ K.doubleSideInclusion b x = p) := by
  intro p
  have hcov : p ∈ Set.range K.doublePlus ∪ Set.range K.doubleMinus := by
    rw [K.doubleCover]
    exact Set.mem_univ _
  have hs (b : Bool) :
      K.doubleSideInclusion b '' (Aᶜ : Set W) ⊆
        (Set.ofPred fun p : K.doubleSpace => ∃ (b : Bool) (x : W), x ∉ A ∧ K.doubleSideInclusion b x = p) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨b,x,hx,rfl⟩
  rcases hcov with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact closure_mono (hs true)
      (mem_closure_image (K.doubleSideInclusion true).continuous.continuousAt (K.collarInterior_dense x))
  · exact closure_mono (hs false)
      (mem_closure_image (K.doubleSideInclusion false).continuous.continuousAt (K.collarInterior_dense x))

end IntegralDouble

end ManifoldCollar


section DenseOrientations

open OAI.Topology.SingularHomology

variable {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [ChartedSpace E Z]

omit [T2Space Z] [ProperSpace E] in
theorem exists_openEmbedding_centered (x : Z) :
    ∃ j : C(E,Z), Topology.IsOpenEmbedding j ∧ j 0 = x := by
  let c := chartAt E x
  obtain ⟨r,hr,hrc⟩ := Metric.isOpen_iff.mp c.open_target (c x) (mem_chart_target E x)
  let p := (OpenPartialHomeomorph.univBall (c x) r).trans c.symm
  have hp : p.source = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp,hrc ?_⟩
    rw [←OpenPartialHomeomorph.univBall_target (c x) hr]
    exact (OpenPartialHomeomorph.univBall (c x) r).map_source (by simp)
  let j : C(E,Z) := ⟨p,continuousOn_univ.mp (hp ▸ p.continuousOn)⟩
  refine ⟨j,p.isOpenEmbedding hp,?_⟩
  change (OpenPartialHomeomorph.univBall (c x) r).trans c.symm 0 = x
  rw [OpenPartialHomeomorph.trans_apply,OpenPartialHomeomorph.univBall_apply_zero]
  exact c.left_inv (mem_chart_source E x)

include E in
theorem localIntegralGenerator_everywhere_of_dense {n : ℕ} (z : Homology ℤ Z n)
    (h : Dense (Set.ofPred fun x : Z => localIntegralGenerator z x)) :
    ∀ x, localIntegralGenerator z x := by
  intro x
  obtain ⟨j,hj,hx⟩ := exists_openEmbedding_centered (E:=E) x
  let U := j '' Metric.ball (0:E) 1
  have hU : IsOpen U := hj.isOpenMap _ Metric.isOpen_ball
  have hu : U.Nonempty := ⟨j 0,0,by simp,rfl⟩
  obtain ⟨y,hy,⟨v,hv,rfl⟩⟩ := h.exists_mem_open hU hu
  have hv' : ‖v‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hv
  rw [←hx]
  exact embeddedClosedBall_localGenerator j hj 1 hv' (by simp) z hy

end DenseOrientations

section IntegralFreeCycleRationalization

open OAI.Topology.SingularHomology

def oaiIntegralChainToRationalFree (X : TopCat.{0}) (n : ℕ) :
    Chains ℤ X n →ₗ[ℤ] freeSimplicialChain (TopCat.toSSet.obj X) n :=
  (integerFreeChainToRational n).comp (integerFreeChainToOAI X n).symm.toLinearMap

theorem oaiIntegralChainToRationalFree_boundary (X : TopCat.{0}) (n : ℕ) (c : Chains ℤ X (n+1)) :
    freeSimplicialBoundary (TopCat.toSSet.obj X) n (oaiIntegralChainToRationalFree X (n+1) c) =
      oaiIntegralChainToRationalFree X n (Chains.boundary ℤ n c) := by
  change freeSimplicialBoundary (TopCat.toSSet.obj X) n
    (integerFreeChainToRational (n+1) ((integerFreeChainToOAI X (n+1)).symm c)) =
      integerFreeChainToRational n ((integerFreeChainToOAI X n).symm (Chains.boundary ℤ n c))
  rw [←integerFreeChainToRational_boundary]
  congr 1
  apply (integerFreeChainToOAI X n).injective
  rw [integerFreeChainToOAI_boundary,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem oaiIntegralChainToRationalFree_map {X Y : TopCat.{0}} (a : X ⟶ Y) (n : ℕ)
    (c : Chains ℤ X n) :
    oaiIntegralChainToRationalFree Y n (Chains.push ℤ a.hom n c) =
      freeSimplicialMap (TopCat.toSSet.map a) n (oaiIntegralChainToRationalFree X n c) := by
  change integerFreeChainToRational n ((integerFreeChainToOAI Y n).symm (Chains.push ℤ a.hom n c)) =
    freeSimplicialMap (TopCat.toSSet.map a) n (integerFreeChainToRational n ((integerFreeChainToOAI X n).symm c))
  rw [←integerFreeChainToRational_map]
  congr 1
  apply (integerFreeChainToOAI Y n).injective
  rw [integerFreeChainToOAI_map,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem oaiIntegralChainToRationalFree_class (X : TopCat.{0}) (n : ℕ) (c : Chains ℤ X (n+1))
    (hc : Chains.boundary ℤ n c = 0) :
    let C := freeSimplicialComplex (TopCat.toSSet.obj X)
    let z : LinearMap.ker (chainDegreeShortComplex C (n+1)).g.hom :=
      ⟨oaiIntegralChainToRationalFree X (n+1) c,by
        change (C.d (n+1) n) (oaiIntegralChainToRationalFree X (n+1) c) = 0
        rw [freeSimplicialComplex_d]
        change freeSimplicialBoundary (TopCat.toSSet.obj X) n (oaiIntegralChainToRationalFree X (n+1) c) = 0
        rw [oaiIntegralChainToRationalFree_boundary,hc,map_zero]⟩
    chainClass C (n+1) z = homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom (n+1)
      (integralToRationalHomology X (n+1) ((integralAbsoluteHomologyEquiv X (n+1)).symm
        ((singularComplex ℤ X).cycleClass c ((singularComplex ℤ X).mem_cycles_succ n c |>.mpr hc)))) := by
  dsimp only
  let S := TopCat.toSSet.obj X
  let e := simpChainFreeComplexIso S
  let v := (integerFreeChainToOAI X (n+1)).symm c
  have hv : integerFreeBoundary S n v = 0 := by
    apply (integerFreeChainToOAI X n).injective
    rw [integerFreeChainToOAI_boundary,show integerFreeChainToOAI X (n+1) v = c from LinearEquiv.apply_symm_apply _ _,hc,map_zero]
  have hi : integerFreeChainMap (𝟙 S) (n+1) v = v := by
    rw [integerFreeChainMap,Finsupp.lmapDomain_apply]
    exact Finsupp.mapDomain_id
  have hf : freeSimplicialComplexMap (𝟙 S) = 𝟙 (freeSimplicialComplex S) := by
    ext k : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change freeSimplicialChain S k at x
    change freeSimplicialMap (𝟙 S) k x = x
    rw [freeSimplicialMap_eq_mapDomain]
    exact Finsupp.mapDomain_id
  let C := singularComplex ℤ X
  let y : Chains ℤ X (n+1) := integerFreeChainToOAI X (n+1) (integerFreeChainMap (𝟙 S) (n+1) v)
  have hy : y = c := by
    dsimp only [y]
    rw [hi]
    exact LinearEquiv.apply_symm_apply _ _
  have hcy : y ∈ C.cycles (n+1) := by
    rw [hy]
    exact (C.mem_cycles_succ n c).mpr hc
  have hc' : C.cycleClass y hcy = C.cycleClass c ((C.mem_cycles_succ n c).mpr hc) :=
    congrArg (C.quotientMap (n+1)) (Subtype.ext hy)
  have h : integralToRationalHomology X (n+1) ((integralAbsoluteHomologyEquiv X (n+1)).symm
      (C.cycleClass y hcy)) = homologyMap (freeSimplicialComplexMap (𝟙 S) ≫ e.inv) (n+1)
        (chainClass (freeSimplicialComplex S) (n+1) ⟨oaiIntegralChainToRationalFree X (n+1) c,by
          change (freeSimplicialComplex S).d (n+1) n (oaiIntegralChainToRationalFree X (n+1) c) = 0
          rw [freeSimplicialComplex_d]
          change freeSimplicialBoundary S n (oaiIntegralChainToRationalFree X (n+1) c) = 0
          rw [oaiIntegralChainToRationalFree_boundary,hc,map_zero]⟩) :=
    integerFreeCycle_rationalization X (𝟙 S) n v hv
  rw [hc',hf,Category.id_comp] at h
  apply (asIso (homologyMap e.inv (n+1))).toLinearEquiv.injective
  have he := ConcreteCategory.congr_hom (congrArg (fun g => homologyMap g (n+1)) e.hom_inv_id)
    (integralToRationalHomology X (n+1) ((integralAbsoluteHomologyEquiv X (n+1)).symm
      ((singularComplex ℤ X).cycleClass c ((singularComplex ℤ X).mem_cycles_succ n c |>.mpr hc))))
  rw [homologyMap_comp,homologyMap_id] at he
  exact h.symm.trans he.symm

end IntegralFreeCycleRationalization


open OAI.Topology.SingularHomology in
def closedOrientedManifoldOfDenseOrientation {n : ℕ} (X : TopCat.{0})
    [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [ChartedSpace (Fin n → ℝ) X]
    (z : Homology ℤ X n) (h : Dense (Set.ofPred fun x : X => localIntegralGenerator z x)) :
    ClosedOrientedManifold n where
  space := X
  hausdorff := inferInstance
  compact := inferInstance
  secondCountable := inferInstance
  charts := inferInstance
  fundamentalClass := (integralAbsoluteHomologyEquiv X n).symm z
  localOrientation x := by
    obtain ⟨e,he⟩ := localIntegralGenerator_everywhere_of_dense (E:=Fin n → ℝ) z h x
    refine ⟨(integralLocalHomologyEquiv X x n).trans e,?_⟩
    change e (integralLocalHomologyEquiv X x n
      (localIntegralHomologyMap X x n ((integralAbsoluteHomologyEquiv X n).symm z))) = 1
    rw [integralLocalHomologyEquiv_projection,LinearEquiv.apply_symm_apply]
    exact he

set_option backward.isDefEq.respectTransparency false in
theorem relativeCapHomotopyEquiv_of_splitting {G : Type} [Group G] {n : ℕ}
    {B Q X : ChainComplex (Rep ℚ G) ℕ} (E₀ : HomotopyEquiv (B ⊞ Q) X) (r : X ⟶ X) (hr : r ≫ r = 𝟙 X)
    (h₁ : chainBiprodReflection B Q ≫ E₀.hom = E₀.hom ≫ r)
    (t : X ⟶ B) (ht : E₀.hom ≫ t = (2:ℚ) • biprod.fst)
    (j : Q ⟶ X) (hj : biprod.inr ≫ E₀.hom = j)
    {Xd Bd : CochainComplex (Rep ℚ G) ℕ} (IF : repSignedDual X ≅ Xd) (IW : repSignedDual B ≅ Bd)
    (dr : Xd ⟶ Xd) (hdr : repSignedDualMap r ≫ IF.hom = IF.hom ≫ dr)
    (df : Bd ⟶ Xd) (hdf : repSignedDualMap t ≫ IF.hom = IW.hom ≫ df)
    (C : HomotopyEquiv (Xd.extend (ComplexShape.embeddingUpIntGE 0))
      (X.extend (ComplexShape.embeddingUpIntLE (n:ℤ))))
    (hC : extendMap dr (ComplexShape.embeddingUpIntGE 0) ≫ C.hom =
      -(C.hom ≫ extendMap r (ComplexShape.embeddingUpIntLE (n:ℤ))))
    (u : Bd.extend (ComplexShape.embeddingUpIntGE 0) ⟶ Q.extend (ComplexShape.embeddingUpIntLE (n:ℤ)))
    (hu : ((1/2:ℚ) • extendMap df (ComplexShape.embeddingUpIntGE 0)) ≫ C.hom =
      u ≫ extendMap j (ComplexShape.embeddingUpIntLE (n:ℤ))) :
    ∃ E : HomotopyEquiv (Bd.extend (ComplexShape.embeddingUpIntGE 0))
      (Q.extend (ComplexShape.embeddingUpIntLE (n:ℤ))), E.hom = u := by
  let s : B ⊞ Q ⟶ B ⊞ Q := chainBiprodReflection B Q
  let e := ComplexShape.embeddingUpIntGE 0
  let d := ComplexShape.embeddingUpIntLE (n:ℤ)
  let IF' := (e.extendFunctor (Rep ℚ G)).mapIso IF
  let IW' := (e.extendFunctor (Rep ℚ G)).mapIso IW
  obtain ⟨E,hE,hEr⟩ := equivariantHomotopyEquivInverse E₀ s r (chainBiprodReflection_sq B Q) hr h₁
  let C' := (HomotopyEquiv.ofIso IF').trans C
  let L := chainHomotopyEquivExtendBiprod (repSignedDualHomotopyEquivBiprod E) e
  let R := chainHomotopyEquivExtendBiprod E d
  let rx := extendMap (repSignedDualMap r) e
  let ry := extendMap r d
  have hsr : s ≫ E.hom = E.hom ≫ r := by rw [hE,h₁]
  have hL := chainHomotopyEquivExtendBiprod_reflection (repSignedDualHomotopyEquivBiprod E) e
    (repSignedDualMap r) (repSignedDualHomotopyEquivBiprod_reflection E r hEr)
  have hR := chainHomotopyEquivExtendBiprod_reflection E d r hsr
  have hI : rx ≫ IF'.hom = IF'.hom ≫ extendMap dr e := by
    change extendMap (repSignedDualMap r) e ≫ extendMap IF.hom e = extendMap IF.hom e ≫ extendMap dr e
    rw [←HomologicalComplex.extendMap_comp,←HomologicalComplex.extendMap_comp,hdr]
  have hCap : rx ≫ C'.hom = -(C'.hom ≫ ry) := by
    change rx ≫ IF'.hom ≫ C.hom = -((IF'.hom ≫ C.hom) ≫ ry)
    rw [←Category.assoc,hI,Category.assoc,hC]
    rw [comp_neg,Category.assoc]
  have hfold : E.hom ≫ t = (2:ℚ) • biprod.fst := by
    rw [hE]
    exact ht
  have hfold' : Homotopy (E.inv ≫ biprod.fst) ((1/2:ℚ) • t) := by
    have h := E.homotopyInvHomId.compRightId ((1/2:ℚ) • t)
    have hh : (E.inv ≫ E.hom) ≫ ((1/2:ℚ) • t) = E.inv ≫ biprod.fst := by
      have hs : (1/2:ℚ) * 2 = 1 := by norm_num
      simp only [CategoryTheory.Linear.comp_smul,Category.assoc,hfold,smul_smul,hs,one_smul]
    exact (Homotopy.ofEq hh.symm).trans h
  have hLinl : Homotopy (biprod.inl ≫ L.hom) ((1/2:ℚ) • extendMap (repSignedDualMap t) e) := by
    have hh := chainHomotopyEquivExtendBiprod_inl (repSignedDualHomotopyEquivBiprod E) e
    rw [repSignedDualHomotopyEquivBiprod_inl] at hh
    rw [show biprod.inl ≫ L.hom = extendMap (repSignedDualMap (E.inv ≫ biprod.fst)) e from hh,
      ←extendMap_rat_smul,←repSignedDualMap_smul]
    exact (repSignedDualHomotopy hfold').extend e
  have hRinr : biprod.inr ≫ R.hom = extendMap j d := by
    rw [show biprod.inr ≫ R.hom = extendMap (biprod.inr ≫ E.hom) d from
      chainHomotopyEquivExtendBiprod_inr _ _,hE,hj]
  have hIw : extendMap (repSignedDualMap t) e ≫ IF'.hom = IW'.hom ≫ extendMap df e := by
    change extendMap (repSignedDualMap t) e ≫ extendMap IF.hom e = extendMap IW.hom e ≫ extendMap df e
    rw [←HomologicalComplex.extendMap_comp,←HomologicalComplex.extendMap_comp,hdf]
  have hRelative : Homotopy (biprod.inl ≫ L.hom ≫ C'.hom) ((IW'.hom ≫ u) ≫ biprod.inr ≫ R.hom) := by
    have h := hLinl.compRight C'.hom
    have hh : ((1/2:ℚ) • extendMap (repSignedDualMap t) e) ≫ C'.hom =
        (IW'.hom ≫ u) ≫ biprod.inr ≫ R.hom := by
      rw [hRinr]
      change ((1/2:ℚ) • extendMap (repSignedDualMap t) e) ≫ (IF'.hom ≫ C.hom) =
        (IW'.hom ≫ u) ≫ extendMap j d
      rw [CategoryTheory.Linear.smul_comp,←Category.assoc (extendMap (repSignedDualMap t) e),hIw,
        Category.assoc,←CategoryTheory.Linear.comp_smul,←CategoryTheory.Linear.smul_comp,hu,
        Category.assoc]
    exact (Homotopy.ofEq (Category.assoc _ _ _).symm).trans (h.trans (Homotopy.ofEq hh))
  obtain ⟨U,hU⟩ := reflectedCapBlockHomotopyEquiv C' L R rx ry hL hR hCap (IW'.hom ≫ u) hRelative
  refine ⟨(HomotopyEquiv.ofIso IW'.symm).trans U,?_⟩
  change IW'.inv ≫ U.hom = u
  rw [hU,Iso.inv_hom_id_assoc]

namespace ManifoldCollar

variable {W : TopCat.{0}} {A : Set W} (K : ManifoldCollar W A)
    [T2Space W] [CompactSpace W] [SecondCountableTopology W]

def orientedDouble {n : ℕ} [ChartedSpace (Fin n → ℝ) A]
    [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))]
    (D : CollaredFundamentalCycle (W:=W) (A:=A) n) : ClosedOrientedManifold (n+1) := by
  let : ChartedSpace (Fin (n+1) → ℝ) K.doubleSpace := K.doubleChartedSpace n
  apply closedOrientedManifoldOfDenseOrientation K.doubleTop
    (K.integralDoubledClass D.chain D.edge D.edge_eq)
  apply Dense.mono _ K.doubleSideInterior_dense
  rintro _ ⟨b,x,hx,rfl⟩
  exact K.integralDoubledClass_localGenerator D b x hx

open OAI.Topology.SingularHomology in
omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] in
theorem collaredRationalCycle_boundary {n : ℕ} (D : CollaredFundamentalCycle (W:=W) (A:=A) n) :
    freeSimplicialBoundary (TopCat.toSSet.obj W) n (oaiIntegralChainToRationalFree W (n+1) D.chain) =
      freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) n
        (oaiIntegralChainToRationalFree (TopCat.of A) n D.edge) := by
  rw [oaiIntegralChainToRationalFree_boundary,D.edge_eq]
  exact oaiIntegralChainToRationalFree_map (singularSubspaceIncl A) n D.edge

open OAI.Topology.SingularHomology in
omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] in
theorem rationalize_integralDoubledChain (n : ℕ) (c : Chains ℤ W n) :
    oaiIntegralChainToRationalFree K.doubleTop n (K.integralDoubledChain n c) =
      K.doubledFreeChain n (oaiIntegralChainToRationalFree W n c) := by
  rw [integralDoubledChain,map_sub,doubledFreeChain]
  exact congrArg₂ (· - ·) (oaiIntegralChainToRationalFree_map (TopCat.ofHom K.doublePlus) n c)
    (oaiIntegralChainToRationalFree_map (TopCat.ofHom K.doubleMinus) n c)

open OAI.Topology.SingularHomology in
omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] in
def doubledFundamentalFreeCycleData {n : ℕ} (D : CollaredFundamentalCycle (W:=W) (A:=A) n) :
    LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (TopCat.toSSet.obj K.doubleTop)) (n+1)).g.hom :=
  ⟨oaiIntegralChainToRationalFree K.doubleTop (n+1) (K.integralDoubledChain (n+1) D.chain),by
    change (freeSimplicialComplex (TopCat.toSSet.obj K.doubleTop)).d (n+1) n _ = 0
    rw [freeSimplicialComplex_d]
    change freeSimplicialBoundary (TopCat.toSSet.obj K.doubleTop) n
      (oaiIntegralChainToRationalFree K.doubleTop (n+1) (K.integralDoubledChain (n+1) D.chain)) = 0
    have h : Chains.boundary ℤ n (K.integralDoubledChain (n+1) D.chain) = 0 :=
      K.integralDoubledChain_cycle D.chain D.edge D.edge_eq
    rw [oaiIntegralChainToRationalFree_boundary,h,map_zero]⟩

omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] in
theorem doubledFundamentalFreeCycle_reflection {n : ℕ} (D : CollaredFundamentalCycle (W:=W) (A:=A) n) :
    freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom K.doubleReflection)) (n+1)
      (K.doubledFundamentalFreeCycleData D).val = -(K.doubledFundamentalFreeCycleData D).val := by
  change freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom K.doubleReflection)) (n+1)
    (oaiIntegralChainToRationalFree K.doubleTop (n+1) (K.integralDoubledChain (n+1) D.chain)) =
    -(oaiIntegralChainToRationalFree K.doubleTop (n+1) (K.integralDoubledChain (n+1) D.chain))
  rw [K.rationalize_integralDoubledChain]
  exact K.doubledFreeChain_reflection _ _

theorem doubledFundamentalFreeCycle_class {n : ℕ} [ChartedSpace (Fin n → ℝ) A]
    [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))] (D : CollaredFundamentalCycle (W:=W) (A:=A) n) :
    chainClass _ (n+1) (K.doubledFundamentalFreeCycleData D) =
      chainClass _ (n+1) (K.orientedDouble D).fundamentalFreeCycleData := by
  rw [(K.orientedDouble D).fundamentalFreeCycle_class]
  exact oaiIntegralChainToRationalFree_class K.doubleTop n (K.integralDoubledChain (n+1) D.chain)
    (K.integralDoubledChain_cycle D.chain D.edge D.edge_eq)

theorem coverDoubleCapMap_homotopyEquiv {G : Type} [Group G] {n : ℕ}
    [ChartedSpace (Fin n → ℝ) A] [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))]
    (D : CollaredFundamentalCycle (W:=W) (A:=A) n) (f : K.doubleTop ⟶ classifyingSpace G) :
    ∃ E : HomotopyEquiv (groupRingCapSource (classifyingCoverSingularAction f))
      (groupRingCapTarget (classifyingCoverSingularAction f) (n+1)),
      E.hom = groupRingCapComplexMap (classifyingCoverSingularFreeOrbit f) (n+1)
        (K.doubledFundamentalFreeCycleData D).val
        (freeSimplicialCycle_boundary_zero _ (K.doubledFundamentalFreeCycleData D)) :=
  coverCapMapOfFundamentalCycle_homotopyEquiv (K.orientedDouble D) f _ (K.doubledFundamentalFreeCycle_class D)

omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] in
abbrev coverDoubleCapMap {G : Type} [Group G] {n : ℕ}
    (D : CollaredFundamentalCycle (W:=W) (A:=A) n) (f : K.doubleTop ⟶ classifyingSpace G) :=
  groupRingCapComplexMap (classifyingCoverSingularFreeOrbit f) (n+1) (K.doubledFundamentalFreeCycleData D).val
    (freeSimplicialCycle_boundary_zero _ (K.doubledFundamentalFreeCycleData D))

abbrev coverDoubleDualReflection {G : Type} [Group G] (f : W ⟶ classifyingSpace G) :=
  signedGroupRingDualMap (TopCat.toSSet.map (TopCat.ofHom (K.classifyingCoverDoubleReflection f)))
    (classifyingCoverMap_simplicialEquivariant (K.doubleClassifyingMap f) (TopCat.ofHom K.doubleReflection))

set_option backward.isDefEq.respectTransparency false in
omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] in
theorem coverDoubleCapMap_reflection {G : Type} [Group G] {n : ℕ}
    (D : CollaredFundamentalCycle (W:=W) (A:=A) n) (f : W ⟶ classifyingSpace G) :
    extendMap (K.coverDoubleDualReflection f) (ComplexShape.embeddingUpIntGE 0) ≫
      K.coverDoubleCapMap D (K.doubleClassifyingMap f) =
      -(K.coverDoubleCapMap D (K.doubleClassifyingMap f) ≫
        extendMap (K.coverDoubleReflectionChain f) (ComplexShape.embeddingUpIntLE ((n+1:ℕ):ℤ))) := by
  let F := K.doubleClassifyingMap f
  let P := classifyingCoverSingularFreeOrbit F
  let a : K.doubleTop ⟶ K.doubleTop := TopCat.ofHom K.doubleReflection
  let z := K.doubledFundamentalFreeCycleData D
  let b := TopCat.toSSet.map a
  let z' := freeSimplicialMap b (n+1) z.val
  have hz' : ∀ k, ∀ h : n+1=k+1, freeSimplicialBoundary _ k (h ▸ z') = 0 := by
    intro k h
    have hk : k = n := by omega
    subst k
    change freeSimplicialBoundary _ n (freeSimplicialMap b (n+1) z.val) = 0
    rw [freeSimplicialMap_boundary,freeSimplicialCycle_boundary_zero _ z n rfl,map_zero]
  have hA := groupRingCapComplexMap_natural (TopCat.toSSet.map (classifyingCoverMap F a))
    (classifyingCoverMap_simplicialEquivariant F a) P (classifyingCoverSingularFreeOrbit (a ≫ F)) b
    (classifyingCoverMap_simplicialSquare F a) (n+1) z.val (freeSimplicialCycle_boundary_zero _ z) hz'
  let X := extendMap (K.coverDoubleDualReflection f) (ComplexShape.embeddingUpIntGE 0)
  let Y : groupRingCapTarget (classifyingCoverSingularAction F) (n+1) ⟶
      groupRingCapTarget (classifyingCoverSingularAction F) (n+1) :=
    extendMap (K.coverDoubleReflectionChain f) (ComplexShape.embeddingUpIntLE ((n+1:ℕ):ℤ))
  let c := K.coverDoubleCapMap D F
  change X ≫ c ≫ Y = groupRingCapComplexMap P (n+1) z' hz' at hA
  have hN : groupRingCapComplexMap P (n+1) z' hz' = -c := by
    apply HomologicalComplex.Hom.ext
    funext j
    change groupRingCapComponent P (n+1) z' j = -groupRingCapComponent P (n+1) z.val j
    rw [show z' = -z.val from K.doubledFundamentalFreeCycle_reflection D]
    exact groupRingCapComponent_neg P _ _ _
  have hY : Y ≫ Y = 𝟙 _ := by
    dsimp only [Y]
    rw [←HomologicalComplex.extendMap_comp,K.coverDoubleReflectionChain_sq,HomologicalComplex.extendMap_id]
  change X ≫ c = -(c ≫ Y)
  have he := congrArg (fun m => m ≫ Y) (hA.trans hN)
  have hl : X ≫ c ≫ Y ≫ Y = X ≫ c := by rw [hY,Category.comp_id]
  simpa only [Category.assoc,hl,neg_comp] using he

abbrev coverDoubleFoldDual {G : Type} [Group G] (f : W ⟶ classifyingSpace G) :=
  signedGroupRingDualMap (TopCat.toSSet.map (classifyingCoverMap f (TopCat.ofHom K.doubleFold)))
    (classifyingCoverMap_simplicialEquivariant f (TopCat.ofHom K.doubleFold))

abbrev coverDoubleRelativeInclusion {G : Type} [Group G] (f : W ⟶ classifyingSpace G) :
    cokernel (coverCollaredBoundaryChainMap (A:=A) f) ⟶
      equivariantSimplicialComplex (classifyingCoverSingularAction (K.doubleClassifyingMap f)) :=
  biprod.inr ≫ (K.coverDoubleClosedHalvesSplitIso f).inv ≫
    coverSmallInclusion (K.doubleClassifyingMap f) K.doubleClosedHalves

omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] in
abbrev coverCollaredRelativeCapMap {G : Type} [Group G] {n : ℕ}
    (D : CollaredFundamentalCycle (W:=W) (A:=A) n) (f : W ⟶ classifyingSpace G) :=
  relativeGroupRingCapComplexMap (classifyingCoverSingularFreeOrbit f)
    (classifyingCoverSingularFreeOrbit (singularSubspaceIncl A ≫ f))
    (TopCat.toSSet.map (classifyingCoverMap f (singularSubspaceIncl A)))
    (TopCat.toSSet.map (singularSubspaceIncl A)) (classifyingCoverMap_simplicialEquivariant f (singularSubspaceIncl A))
    (classifyingCoverMap_simplicialSquare f (singularSubspaceIncl A)) n
    (oaiIntegralChainToRationalFree W (n+1) D.chain) (oaiIntegralChainToRationalFree (TopCat.of A) n D.edge)
    (collaredRationalCycle_boundary D)

set_option backward.isDefEq.respectTransparency false in
omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] in
theorem coverDoubleCapMap_relative {G : Type} [Group G] {n : ℕ}
    (D : CollaredFundamentalCycle (W:=W) (A:=A) n) (f : W ⟶ classifyingSpace G) :
    extendMap (K.coverDoubleFoldDual f) (ComplexShape.embeddingUpIntGE 0) ≫
      K.coverDoubleCapMap D (K.doubleClassifyingMap f) =
      (2:ℚ) • (coverCollaredRelativeCapMap D f ≫
        extendMap (K.coverDoubleRelativeInclusion f) (ComplexShape.embeddingUpIntLE ((n+1:ℕ):ℤ))) := by
  let e := ComplexShape.embeddingUpIntGE 0
  let d := ComplexShape.embeddingUpIntLE ((n+1:ℕ):ℤ)
  let F := K.doubleClassifyingMap f
  let z : freeSimplicialChain (TopCat.toSSet.obj K.doubleTop) (n+1) := (K.doubledFundamentalFreeCycleData D).val
  let w := oaiIntegralChainToRationalFree W (n+1) D.chain
  let a := TopCat.toSSet.map (classifyingCoverMap f (singularSubspaceIncl A))
  let ha := classifyingCoverMap_simplicialEquivariant f (singularSubspaceIncl A)
  let r := K.coverDoubleRelativeInclusion f
  let π := cokernel.π (coverCollaredBoundaryChainMap (A:=A) f)
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases hj : 0 ≤ j
  · by_cases hN : j ≤ (n+1:ℕ)
    · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hj
      obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (show 0≤((n+1:ℕ):ℤ)-(p:ℤ) by omega)
      have hpq : p+q=n+1 := by omega
      have he : e.f p = (p:ℤ) := by change (0:ℤ)+p=p; omega
      have hd : d.f q = (p:ℤ) := by change ((n+1:ℕ):ℤ)-q=p; omega
      have hz : z = K.doubledFreeChain (n+1) w := K.rationalize_integralDoubledChain (n+1) D.chain
      have hπ : π.f q ≫ r.f q = (1/2:ℚ) • ((K.coverDoublePlusChain f).f q - (K.coverDoubleMinusChain f).f q) := by
        have h := congrArg (fun m => m.f q) (K.coverDoubleSplitting f).relativeInclusion
        simpa only [HomologicalComplex.comp_f,HomologicalComplex.smul_f_apply,HomologicalComplex.sub_f_apply,
          π,r,coverDoubleRelativeInclusion,coverDoubleClosedHalvesSplitIso,Category.assoc] using h
      change (extendMap (K.coverDoubleFoldDual f) e).f p ≫
          groupRingCapComponent (classifyingCoverSingularFreeOrbit F) (n+1) z p =
        (2:ℚ) • (relativeGroupRingCapComponent (classifyingCoverSingularFreeOrbit f) a ha (n+1) w p ≫
          (extendMap r d).f p)
      rw [HomologicalComplex.extendMap_f _ _ he,HomologicalComplex.extendMap_f _ _ hd,
        groupRingCapComponent_nat _ p q (n+1) hpq,relativeGroupRingCapComponent_nat _ a ha p q (n+1) hpq]
      simp only [Category.assoc,coverDoubleFoldDual,signedGroupRingDualMap_f]
      let iW := (signedGroupRingDualComplex (classifyingCoverSingularAction f)).extendXIso e he
      let iD := (signedGroupRingDualComplex (classifyingCoverSingularAction F)).extendXIso e he
      let jD := (equivariantSimplicialComplex (classifyingCoverSingularAction F)).extendXIso d hd
      let jQ := (cokernel (coverCollaredBoundaryChainMap (A:=A) f)).extendXIso d hd
      change iW.hom ≫ repGroupDualMap ((coverRetractProjectionChain f (TopCat.ofHom K.doubleFold)).f p) ≫
          iD.inv ≫ iD.hom ≫ groupRingCapMap (classifyingCoverSingularFreeOrbit F) p q (n+1) hpq z ≫ jD.inv =
        (2:ℚ) • (iW.hom ≫ groupRingCapMap (classifyingCoverSingularFreeOrbit f) p q (n+1) hpq w ≫
          π.f q ≫ jQ.inv ≫ jQ.hom ≫ r.f q ≫ jD.inv)
      rw [Iso.inv_hom_id_assoc,Iso.inv_hom_id_assoc,hz,
        reassoc_of% (K.groupRingCapMap_doubleFold f p q (n+1) hpq w),reassoc_of% hπ]
      simp only [CategoryTheory.Linear.comp_smul,CategoryTheory.Linear.smul_comp,smul_smul]
      norm_num
    · exact ((equivariantSimplicialComplex (classifyingCoverSingularAction F)).isZero_extend_X d j
        (fun q hq => by change ((n+1:ℕ):ℤ)-q=j at hq; omega)).eq_of_tgt _ _
  · exact ((signedGroupRingDualComplex (classifyingCoverSingularAction f)).isZero_extend_X e j
      (fun p hp => by change (0:ℤ)+p=j at hp; omega)).eq_of_src _ _

omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] in
private theorem coverDoubleCapMap_scaledFold {G : Type} [Group G] {n : ℕ}
    (D : CollaredFundamentalCycle (W:=W) (A:=A) n) (f : W ⟶ classifyingSpace G) :
    ((1/2:ℚ) • extendMap (K.coverDoubleFoldDual f) (ComplexShape.embeddingUpIntGE 0)) ≫
      K.coverDoubleCapMap D (K.doubleClassifyingMap f) =
      coverCollaredRelativeCapMap D f ≫
        extendMap (K.coverDoubleRelativeInclusion f) (ComplexShape.embeddingUpIntLE ((n+1:ℕ):ℤ)) := by
  have h : (1/2:ℚ) * 2 = 1 := by norm_num
  rw [CategoryTheory.Linear.smul_comp,K.coverDoubleCapMap_relative D f,smul_smul,h,one_smul]

include K in
set_option backward.isDefEq.respectTransparency false in
theorem coverCollaredRelativeCapMap_homotopyEquiv {G : Type} [Group G] {n : ℕ}
    [ChartedSpace (Fin n → ℝ) A] [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))]
    (D : CollaredFundamentalCycle (W:=W) (A:=A) n) (f : W ⟶ classifyingSpace G) :
    ∃ E : HomotopyEquiv (groupRingCapSource (classifyingCoverSingularAction f))
      ((cokernel (coverCollaredBoundaryChainMap (A:=A) f)).extend (ComplexShape.embeddingUpIntLE ((n+1:ℕ):ℤ))),
      E.hom = coverCollaredRelativeCapMap D f := by
  obtain ⟨E₀,h₀⟩ := K.coverDoubleSplittingHomotopyEquiv f
  obtain ⟨C,hC⟩ := K.coverDoubleCapMap_homotopyEquiv D (K.doubleClassifyingMap f)
  exact relativeCapHomotopyEquiv_of_splitting (n:=n+1) E₀ (K.coverDoubleReflectionChain f)
    (K.coverDoubleReflectionChain_sq f)
    (by simpa only [h₀,Category.assoc] using K.coverDoubleSplitting_reflection f)
    (coverRetractProjectionChain f (TopCat.ofHom K.doubleFold))
    (by rw [h₀,Category.assoc]; exact K.coverDoubleSplitting_fold f)
    (K.coverDoubleRelativeInclusion f) (by rw [h₀])
    (repSignedDual_equivariantSingularIso (classifyingCoverSingularAction (K.doubleClassifyingMap f)))
    (repSignedDual_equivariantSingularIso (classifyingCoverSingularAction f))
    (K.coverDoubleDualReflection f) (Iso.hom_inv_id_assoc _ _).symm
    (K.coverDoubleFoldDual f) (Iso.hom_inv_id_assoc _ _).symm
    C (by rw [hC]; exact K.coverDoubleCapMap_reflection D f)
    (coverCollaredRelativeCapMap D f) (by rw [hC]; exact K.coverDoubleCapMap_scaledFold D f)

include K in
theorem coverFiniteProjectiveModel_of_collared {G : Type} [Group G] {n : ℕ}
    [ChartedSpace (Fin n → ℝ) A] [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))]
    (D : CollaredFundamentalCycle (W:=W) (A:=A) n) (f : W ⟶ classifyingSpace G) :
    ∃ P : ChainComplex (ModuleCat (MonoidAlgebra ℚ G)) ℕ,
      Nonempty (HomotopyEquiv P (coverGroupRingChains f)) ∧
      (∀ q, Projective (P.X q)) ∧ (∀ q, n+1<q → IsZero (P.X q)) ∧
      (∀ q, Module.Finite (MonoidAlgebra ℚ G) (P.X q)) := by
  let M := K.orientedDouble D
  let a : W ⟶ M.space := TopCat.ofHom K.doublePlus
  let b : M.space ⟶ W := TopCat.ofHom K.doubleFold
  exact coverModuleFiniteProjectiveModel_of_retract f M a b rfl

end ManifoldCollar

end Novikov
