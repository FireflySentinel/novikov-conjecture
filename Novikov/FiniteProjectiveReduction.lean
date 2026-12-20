module

public import Novikov.ChainCancelPair
public import Novikov.ContractibleChainDisk
public import Novikov.ModuleFiniteSupport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical ZeroObject

namespace Novikov

universe u

variable {R : Type u} [Ring R]

structure ChainDomination (C F : ChainComplex (ModuleCat.{u} R) ℕ) where
  toFinite : C ⟶ F
  fromFinite : F ⟶ C
  homotopy : Homotopy (𝟙 C) (toFinite ≫ fromFinite)

def ChainDomination.transport {C D F : ChainComplex (ModuleCat.{u} R) ℕ}
    (h : ChainDomination C F) (e : HomotopyEquiv D C) : ChainDomination D F where
  toFinite := e.hom ≫ h.toFinite
  fromFinite := h.fromFinite ≫ e.inv
  homotopy := by
    have hh := (h.homotopy.compLeft e.hom).compRight e.inv
    exact e.homotopyHomInvId.symm.trans (by simpa only [Category.comp_id,Category.assoc] using hh)

def biprodZeroRightIso {A : Type u} [Category A] [Preadditive A] {P Q : A} [HasBinaryBiproduct P Q] (hQ : IsZero Q) :
    P ⊞ Q ≅ P where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    have he : (biprod.snd : P ⊞ Q ⟶ Q)=0 := hQ.eq_of_tgt _ _
    simpa only [he,zero_comp,add_zero] using (biprod.total (X:=P) (Y:=Q))
  inv_hom_id := by simp

theorem chainAddDisk_other {P : ModuleCat.{u} R} (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (q a : ℕ) (ha : a≠q) (hb : a≠q+1) :
    Nonempty ((C ⊞ chainDisk P q).X a ≅ C.X a) :=
  ⟨biprodXIso C (chainDisk P q) a ≪≫ biprodZeroRightIso (chainDiskObjZero P q a ha hb)⟩

theorem chainAddDisk_projective {P : ModuleCat.{u} R} [Projective P] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (hC : ∀ a, Projective (C.X a)) (q a : ℕ) :
    Projective ((C ⊞ chainDisk P q).X a) := by
  have : Projective ((chainDisk P q).X a) := by
    by_cases ha : a=q ∨ a=q+1
    · exact Projective.of_iso (chainDiskObjIso P q a ha).symm inferInstance
    · have hz := chainDiskObjZero P q a (by tauto) (by tauto)
      exact Projective.of_iso hz.isoZero.symm inferInstance
  let _ := hC a
  exact Projective.of_iso (biprodXIso C (chainDisk P q) a).symm inferInstance

def chainStabilized (C : ChainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :=
  C ⊞ chainDisk (moduleProjectiveComplement (C.X q)) q

def chainStabilizedFreeIso (C : ChainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) [Projective (C.X q)] :
    (chainStabilized C q).X q ≅ ModuleCat.of R ((C.X q)→₀R) :=
  biprodXIso C (chainDisk (moduleProjectiveComplement (C.X q)) q) q ≪≫
    biprod.mapIso (Iso.refl _) (chainDiskObjIso (moduleProjectiveComplement (C.X q)) q q (Or.inl rfl)) ≪≫
    moduleFreeSplitIso (C.X q)

theorem moduleFinite_of_iso {P Q : ModuleCat.{u} R} (e : P ≅ Q) (h : Module.Finite R P) : Module.Finite R Q := by
  let _ := h
  exact Module.Finite.equiv e.toLinearEquiv

theorem moduleFinite_of_isZero {P : ModuleCat.{u} R} (h : IsZero P) : Module.Finite R P := by
  have := ModuleCat.isZero_iff_subsingleton.mp h
  infer_instance

theorem moduleFiniteSupportReduction {C F : ChainComplex (ModuleCat.{u} R) ℕ}
    (H : ChainDomination C F) (n q : ℕ) (hq : q<n)
    (hF : ∀ a, Module.Finite R (F.X a)) (hC : ∀ a, Projective (C.X a))
    (hbounded : ∀ a, n<a → IsZero (C.X a))
    (hfinite : ∀ a, a<q → Module.Finite R (C.X a)) :
    ∃ D : ChainComplex (ModuleCat.{u} R) ℕ,
      Nonempty (HomotopyEquiv D C) ∧ (∀ a, Projective (D.X a)) ∧
      (∀ a, n<a → IsZero (D.X a)) ∧ (∀ a, a<q+1 → Module.Finite R (D.X a)) := by
  let _ := hC q
  let P := moduleProjectiveComplement (C.X q)
  let _ := moduleProjectiveComplement_projective (C.X q)
  let E := chainStabilized C q
  let J : HomotopyEquiv E C := chainAddDiskEquiv P q C
  let HE := H.transport J
  let b := chainStabilizedFreeIso C q
  have hEprojective : ∀ a, Projective (E.X a) := chainAddDisk_projective C hC q
  have hEbounded (a : ℕ) (ha : n<a) : IsZero (E.X a) := by
    obtain ⟨e⟩ := chainAddDisk_other (P:=P) C q a (by omega) (by omega)
    exact (hbounded a ha).of_iso e
  have hEfinite (a : ℕ) (ha : a<q) : Module.Finite R (E.X a) := by
    obtain ⟨e⟩ := chainAddDisk_other (P:=P) C q a (by omega) (by omega)
    exact moduleFinite_of_iso e.symm (hfinite a ha)
  let _ := hF q
  obtain ⟨S,hS₀,hS₁⟩ : ∃ S : Finset (C.X q),
      (HE.fromFinite.f q ≫ b.hom) ≫ moduleOtherCoordinateProj S=0 ∧
      (E.d q (q-1) ≫ HE.homotopy.hom (q-1) q ≫ b.hom) ≫ moduleOtherCoordinateProj S=0 := by
    by_cases hq0 : q=0
    · obtain ⟨S,hS⟩ := finiteModuleMap_supported (F.X q) (HE.fromFinite.f q ≫ b.hom)
      refine ⟨S,hS,?_⟩
      have hd0 : E.d q (q-1)=0 := E.shape _ _ (by change ¬q-1+1=q; omega)
      rw [hd0,zero_comp,zero_comp]
    · let _ := hEfinite (q-1) (by omega)
      obtain ⟨S,ha,hb⟩ := finiteModuleMaps_supported (F.X q) (E.X (q-1))
        (HE.fromFinite.f q ≫ b.hom) (HE.homotopy.hom (q-1) q ≫ b.hom)
      refine ⟨S,ha,?_⟩
      simpa only [Category.assoc,comp_zero] using congrArg (fun z=>E.d q (q-1) ≫ z) hb
  let p := b.hom ≫ moduleOtherCoordinateProj (R:=R) S
  let w := moduleOtherCoordinateInclusion (R:=R) S ≫ b.inv
  let u := moduleFiniteCoordinateInclusion (R:=R) S ≫ b.inv
  let v := b.hom ≫ moduleFiniteCoordinateProj (R:=R) S
  have hwp : w ≫ p=𝟙 _ := by
    dsimp [w,p]
    simp [moduleOtherCoordinateIncl_proj]
  have hup : u ≫ p=0 := by
    dsimp [u,p]
    simp [moduleFiniteCoordinateIncl_other]
  have hid : v ≫ u + p ≫ w=𝟙 _ := by
    dsimp [v,u,p,w]
    have h := congrArg (fun t=>b.hom ≫ t ≫ b.inv) (moduleCoordinate_total (R:=R) S)
    simpa only [Category.assoc,comp_add,add_comp,Category.id_comp,Category.comp_id,Iso.hom_inv_id] using h
  let s := w ≫ HE.homotopy.hom q (q+1)
  have hs : s ≫ E.d (q+1) q ≫ p=𝟙 _ := by
    have hc := HE.homotopy.comm q
    change 𝟙 (E.X q)=_ at hc
    rw [dNext_nat E E q] at hc
    have hp0 : HE.fromFinite.f q ≫ p=0 := by simpa only [p,Category.assoc] using hS₀
    have hp1 : E.d q (q-1) ≫ HE.homotopy.hom (q-1) q ≫ p=0 := by simpa only [p,Category.assoc] using hS₁
    have hprev : prevD q HE.homotopy.hom = HE.homotopy.hom q (q+1) ≫ E.d (q+1) q :=
      prevD_eq _ (by simp)
    rw [hprev] at hc
    have hh := congrArg (fun t=>w ≫ t ≫ p) hc
    have hcomp : (HE.toFinite ≫ HE.fromFinite).f q ≫ p=0 := by
      change (HE.toFinite.f q ≫ HE.fromFinite.f q) ≫ p=0
      rw [Category.assoc,hp0,comp_zero]
    simp only [Category.assoc,add_comp,hp1,hcomp,zero_add,add_zero] at hh
    calc
      _ = w ≫ 𝟙 (E.X q) ≫ p := by simpa only [s,Category.assoc] using hh.symm
      _ = _ := by rw [Category.id_comp,hwp]
  refine ⟨cancelPairComplex E q p s,⟨(cancelPairEquiv E q p s hs).trans J⟩,
    cancelPairProjective E q p s hs hEprojective,?_,?_⟩
  · intro a ha
    exact (hEbounded a ha).of_iso (cancelPairOtherIso E q p s hs a (by omega) (by omega))
  · intro a ha
    by_cases he : a=q
    · subst a
      let _ := moduleFiniteCoordinate_finite (R:=R) S
      exact moduleFinite_retract (cancelPairAtRetract E q p s hs u v w hup hid)
    · exact moduleFinite_of_iso (cancelPairOtherIso E q p s hs a (by omega) (by omega)).symm (hEfinite a (by omega))

end Novikov
