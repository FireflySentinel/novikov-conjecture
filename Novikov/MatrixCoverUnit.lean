module

public import Novikov.MatrixRepDual
public import Novikov.SymmetricSignature

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Representation Novikov.AdditiveAdjoint
open scoped Classical Simplicial

namespace Novikov

variable {G : Type} [Group G]

abbrev coverAdjoint (G : Type) [Group G] := (singleObjAdjointData (coverGroupRing G)).matrixAdjointData

instance coverMatrixCategoryLinear : CategoryTheory.Linear ℚ (CoverMatrixCategory G) where
  homModule X Y := inferInstanceAs (Module ℚ (∀ _ : X.ι, ∀ _ : Y.ι, coverGroupRing G))
  smul_comp X Y Z c f g := by
    let a : X.ι → Y.ι → coverGroupRing G := f
    let b : Y.ι → Z.ι → coverGroupRing G := g
    apply Mat_.hom_ext
    intro i j
    change (∑ k : Y.ι, b k j*(c • a i k))=c • ∑ k : Y.ι, b k j*a i k
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun k _=>mul_smul_comm c (b k j) (a i k))
  comp_smul X Y Z f c g := by
    let a : X.ι → Y.ι → coverGroupRing G := f
    let b : Y.ι → Z.ι → coverGroupRing G := g
    apply Mat_.hom_ext
    intro i j
    change (∑ k : Y.ι, (c • b k j)*a i k)=c • ∑ k : Y.ι, b k j*a i k
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun k _=>smul_mul_assoc c (b k j) (a i k))

theorem coverUniqueHalf : ProjectiveHomUniqueHalf (C:=CoverMatrixCategory G) := by
  intro P Q
  constructor
  · intro f g he
    have hh : f.f+f.f=g.f+g.f := congrArg Karoubi.Hom.f he
    have h (a : P.X ⟶ Q.X) : (1/2:ℚ) • (a+a)=a := by rw [←two_smul ℚ,smul_smul]; norm_num
    apply Karoubi.hom_ext
    exact (h f.f).symm.trans ((congrArg (fun a=> (1/2:ℚ) • a) hh).trans (h g.f))
  · intro f
    let h : P.X ⟶ Q.X := (1/2:ℚ) • f.f
    have hh : P.p ≫ h ≫ Q.p=h := by
      change P.p ≫ ((1/2:ℚ) • f.f) ≫ Q.p=(1/2:ℚ) • f.f
      rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,f.comm]
    refine ⟨⟨h,hh⟩,?_⟩
    apply Karoubi.hom_ext
    change (1/2:ℚ) • f.f+(1/2:ℚ) • f.f=f.f
    rw [←add_smul]
    norm_num

theorem coverDualProjective_eq (P : Karoubi (CoverMatrixCategory G)) :
    matrixDualProjective (coverGroupRing G) P=projectiveDualObj (coverAdjoint G) P := rfl

theorem coverDualMorphism_eq {P Q : Karoubi (CoverMatrixCategory G)} (f : P ⟶ Q) :
    matrixDualMorphism (coverGroupRing G) f=projectiveAdjoint (coverAdjoint G) f := rfl

abbrev coverMatrixUnitFree (G : Type) [Group G] : CoverMatrixCategory G :=
  ⟨PUnit,fun _=>SingleObj.star (coverGroupRing G)⟩

abbrev coverMatrixUnit (G : Type) [Group G] : Karoubi (CoverMatrixCategory G) where
  X := coverMatrixUnitFree G
  p := 𝟙 _
  idem := Category.id_comp _

def coverMatrixUnitPairing (G : Type) [Group G] :
    projectiveDualObj (coverAdjoint G) (coverMatrixUnit G) ⟶ coverMatrixUnit G where
  f := 𝟙 _
  comm := by
    change (coverAdjoint G).adj _ _ (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _=𝟙 _
    rw [(coverAdjoint G).adj_id]
    simp

theorem coverMatrixUnitPairing_transpose (G : Type) [Group G] :
    pairingTranspose (coverAdjoint G) (coverMatrixUnitPairing G)=coverMatrixUnitPairing G := by
  apply Karoubi.hom_ext
  exact (coverAdjoint G).adj_id _

def coverMatrixUnitAction (g : G) : coverMatrixUnit G ⟶ coverMatrixUnit G where
  f := fun _ _=>MonoidAlgebra.single g⁻¹ (1:ℚ)
  comm := by
    let a : coverMatrixUnitFree G ⟶ coverMatrixUnitFree G := fun _ _=>MonoidAlgebra.single g⁻¹ (1:ℚ)
    change 𝟙 _ ≫ a ≫ 𝟙 _=a
    simp

theorem coverMatrixUnitAction_preserves (g : G) :
    projectiveAdjoint (coverAdjoint G) (coverMatrixUnitAction g) ≫ coverMatrixUnitPairing G ≫
      coverMatrixUnitAction g=coverMatrixUnitPairing G := by
  apply Karoubi.hom_ext
  change (coverAdjoint G).adj _ _ (coverMatrixUnitAction g).f ≫ 𝟙 _ ≫
    (coverMatrixUnitAction g).f=𝟙 _
  rw [Category.id_comp]
  apply Mat_.hom_ext
  intro i j
  have hi : i=PUnit.unit := Subsingleton.elim _ _
  have hj : j=PUnit.unit := Subsingleton.elim _ _
  subst i j
  change (∑ _ : PUnit, MonoidAlgebra.single g⁻¹ (1:ℚ) * star (MonoidAlgebra.single g⁻¹ (1:ℚ))) =
    (𝟙 (coverMatrixUnitFree G) : coverMatrixUnitFree G ⟶ coverMatrixUnitFree G) PUnit.unit PUnit.unit
  simp only [Finset.univ_unique,Finset.sum_singleton,realCoefficientGroupStar_single,inv_inv,MonoidAlgebra.single_mul_single,inv_mul_cancel,one_mul]
  rw [Mat_.id_apply_self]
  exact MonoidAlgebra.one_def.symm

def coverMatrixUnitModuleIso :
    matrixProjectiveModule (coverGroupRing G) (coverMatrixUnit G) ≅ ModuleCat.of (coverGroupRing G) (coverGroupRing G) := by
  let R := coverGroupRing G
  let U := coverMatrixUnit G
  let F := matrixLeftModuleFunctor R
  let e : matrixProjectiveModule R U ≅ F.obj U.X :=
    { hom := matrixProjectiveInclusion R U
      inv := matrixProjectiveProjection R U
      hom_inv_id := moduleKaroubiInclusion_projection F U
      inv_hom_id := by
        rw [moduleKaroubiProjection_inclusion]
        change F.map (𝟙 U.X)=𝟙 _
        exact F.map_id _ }
  let v : (F.obj U.X) ≃ₗ[R] R :=
    { toFun:=fun x=>x PUnit.unit
      invFun:=fun r _=>r
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl
      left_inv := by intro x; funext i; exact congrArg x (Subsingleton.elim _ _)
      right_inv := fun _=>rfl }
  exact e ≪≫ v.toModuleIso

def coverMatrixUnitRepIso : (matrixCoverRepFunctor (G:=G)).obj (coverMatrixUnit G) ≅ Rep.leftRegular ℚ G :=
  (coverModuleInverse (G:=G)).mapIso (coverMatrixUnitModuleIso (G:=G)) ≪≫ coverRegularRepIso

def coverMatrixUnitGenerator : (matrixCoverRepFunctor (G:=G)).obj (coverMatrixUnit G) :=
  (coverMatrixUnitRepIso (G:=G)).inv.hom 1

theorem coverMatrixUnitHom_ext {P : Karoubi (CoverMatrixCategory G)} (f g : coverMatrixUnit G ⟶ P)
    (h : ((matrixCoverRepFunctor (G:=G)).map f).hom (coverMatrixUnitGenerator (G:=G))=
      ((matrixCoverRepFunctor (G:=G)).map g).hom (coverMatrixUnitGenerator (G:=G))) : f=g := by
  let F := matrixCoverRepFunctor (G:=G)
  apply F.map_injective
  apply (cancel_epi (coverMatrixUnitRepIso (G:=G)).inv).mp
  apply (Rep.leftRegularHomEquiv (F.obj P)).injective
  exact h

abbrev coverMatrixDualRepIso (P : Karoubi (CoverMatrixCategory G)) :
    (matrixCoverRepFunctor (G:=G)).obj (projectiveDualObj (coverAdjoint G) P) ≅
      repGroupDual ((matrixCoverRepFunctor (G:=G)).obj P) :=
  matrixRepDualIso P

theorem coverMatrixDualRepIso_natural {P Q : Karoubi (CoverMatrixCategory G)} (f : P ⟶ Q) :
    (matrixCoverRepFunctor (G:=G)).map (projectiveAdjoint (coverAdjoint G) f) ≫ (coverMatrixDualRepIso P).hom =
      (coverMatrixDualRepIso Q).hom ≫ repGroupDualMap ((matrixCoverRepFunctor (G:=G)).map f) :=
  matrixRepDualIso_natural f

@[simp] theorem coverMatrixUnitRepIso_apply (x : (matrixCoverRepFunctor (G:=G)).obj (coverMatrixUnit G)) :
    (coverMatrixUnitRepIso (G:=G)).hom.hom x=x.val PUnit.unit := rfl

theorem coverMatrixUnitGenerator_val :
    (coverMatrixUnitGenerator (G:=G)).val PUnit.unit=1 := by
  change (coverMatrixUnitRepIso (G:=G)).hom.hom (coverMatrixUnitGenerator (G:=G))=1
  exact Rep.hom_inv_apply _ _ (coverMatrixUnitRepIso (G:=G)) (1 : coverGroupRing G)

theorem coverMatrixUnitAction_apply (g : G) (x : (matrixCoverRepFunctor (G:=G)).obj (coverMatrixUnit G)) :
    (coverMatrixUnitRepIso (G:=G)).hom.hom
      (((matrixCoverRepFunctor (G:=G)).map (coverMatrixUnitAction g)).hom x) =
      ((coverMatrixUnitRepIso (G:=G)).hom.hom x)*MonoidAlgebra.single g 1 := by
  let x' : matrixProjectiveModule (coverGroupRing G) (coverMatrixUnit G) := x
  change (((matrixProjectiveModuleFunctor (coverGroupRing G)).map (coverMatrixUnitAction g)) x').val PUnit.unit =
    x'.val PUnit.unit*MonoidAlgebra.single g 1
  rw [matrixProjectiveMap_val]
  change (∑ _ : PUnit, x.val PUnit.unit * star (MonoidAlgebra.single g⁻¹ (1:ℚ))) =
    x.val PUnit.unit * MonoidAlgebra.single g 1
  simp

theorem coverMatrixUnitAction_generator (g : G) :
    ((matrixCoverRepFunctor (G:=G)).map (coverMatrixUnitAction g)).hom (coverMatrixUnitGenerator (G:=G)) =
      ((matrixCoverRepFunctor (G:=G)).obj (coverMatrixUnit G)).ρ g (coverMatrixUnitGenerator (G:=G)) := by
  apply (Rep.mono_iff_injective _).mp (inferInstance : Mono (coverMatrixUnitRepIso (G:=G)).hom)
  rw [coverMatrixUnitAction_apply,Rep.hom_comm_apply,leftRegular_single_mul]
  rw [show (coverMatrixUnitRepIso (G:=G)).hom.hom (coverMatrixUnitGenerator (G:=G))=1 from Rep.hom_inv_apply _ _ (coverMatrixUnitRepIso (G:=G)) (1 : coverGroupRing G),one_mul,mul_one]

set_option backward.isDefEq.respectTransparency false in
theorem coverMatrixUnitPairing_functional
    (x : (matrixCoverRepFunctor (G:=G)).obj (projectiveDualObj (coverAdjoint G) (coverMatrixUnit G))) :
    (coverMatrixUnitRepIso (G:=G)).hom.hom
      (((matrixCoverRepFunctor (G:=G)).map (coverMatrixUnitPairing G)).hom x) =
    star (((coverMatrixDualRepIso (coverMatrixUnit G)).hom.hom x).hom (coverMatrixUnitGenerator (G:=G))) := by
  let x' : matrixProjectiveModule (coverGroupRing G) (projectiveDualObj (coverAdjoint G) (coverMatrixUnit G)) := x
  let y' : matrixProjectiveModule (coverGroupRing G) (coverMatrixUnit G) := coverMatrixUnitGenerator (G:=G)
  change (((matrixProjectiveModuleFunctor (coverGroupRing G)).map (coverMatrixUnitPairing G)) x').val PUnit.unit =
    star (matrixProjectiveFunctional (coverGroupRing G) (coverMatrixUnit G) x' y')
  rw [matrixProjectiveMap_val]
  change ((matrixLeftModuleFunctor (coverGroupRing G)).map (𝟙 (coverMatrixUnitFree G)) x.val) PUnit.unit =
    star (∑ _ : PUnit, (coverMatrixUnitGenerator (G:=G)).val PUnit.unit * star (x.val PUnit.unit))
  rw [(matrixLeftModuleFunctor (coverGroupRing G)).map_id,ConcreteCategory.id_apply]
  simp [coverMatrixUnitGenerator_val]

end Novikov
