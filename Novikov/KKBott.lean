module

public import Novikov.KK
public import Novikov.KKSuspensionBott

@[expose] public section

noncomputable section

open CategoryTheory Bost.KK Bost.Criterion

namespace Novikov.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem naturalTransformation_natural_ofHom {D : Type*} [Category D] {U V : Obj.{u} ℂ G ⥤ D}
    (e : ∀ X, U.obj X ⟶ V.obj X)
    (h : ∀ {X Y} (f : EquivHom X Y), U.map (ofHom f) ≫ e Y = e X ≫ V.map (ofHom f))
    {X Y : Obj.{u} ℂ G} (f : X ⟶ Y) : U.map f ≫ e Y = e X ≫ V.map f := by
  obtain ⟨s⟩ := nonempty_skandalisFactorization f
  have hInv : U.map s.inv ≫ U.map (ofHom s.θ) = 𝟙 (U.obj X) := by
    rw [← U.map_comp, s.inv_hom, U.map_id]
  calc
    U.map f ≫ e Y = U.map s.inv ≫ U.map (ofHom s.θ) ≫ U.map f ≫ e Y := by
      rw [← Category.assoc (U.map s.inv), hInv, Category.id_comp]
    _ = U.map s.inv ≫ U.map (ofHom s.η) ≫ e Y := by
      rw [← Category.assoc (U.map (ofHom s.θ)), ← U.map_comp, s.fac]
    _ = U.map s.inv ≫ e s.src ≫ V.map (ofHom s.η) := by rw [h]
    _ = U.map s.inv ≫ e s.src ≫ V.map (ofHom s.θ) ≫ V.map f := by
      rw [← V.map_comp, s.fac]
    _ = e X ≫ V.map f := by
      rw [← Category.assoc (e s.src), ← h s.θ, Category.assoc (U.map (ofHom s.θ)),
        ← Category.assoc (U.map s.inv), hInv, Category.id_comp]

local notation "L" => (F0Lift (G := G))
local notation "T" => (suspensionN 2)

def F0LiftBottComponent {δ : ℝ} (hδ : 0 < δ) (X : Obj.{u} ℂ G) : (L).obj X ≅ (T ⋙ L).obj X where
  hom := AddCommGrpCat.ofHom (F0BottEquiv hδ X).toAddMonoidHom
  inv := AddCommGrpCat.ofHom (F0BottEquiv hδ X).symm.toAddMonoidHom
  hom_inv_id := by
    ext a
    exact (F0BottEquiv hδ X).symm_apply_apply a
  inv_hom_id := by
    ext a
    exact (F0BottEquiv hδ X).apply_symm_apply a

theorem F0LiftBottComponent_natural_ofHom {δ : ℝ} (hδ : 0 < δ)
    {X Y : Obj.{u} ℂ G} (f : EquivHom X Y) :
    (L).map (ofHom f) ≫ (F0LiftBottComponent hδ Y).hom =
      (F0LiftBottComponent hδ X).hom ≫ (T ⋙ L).map (ofHom f) := by
  have hf := F0Lift_map_ofHom (X := (X : StarObj ℂ G)) (Y := (Y : StarObj ℂ G)) f
  have hsf : (L).map (suspClassesN 2 (ofHom f)) =
      (F0 (G := G)).map (X := (X.suspN 2 : StarObj ℂ G)) (Y := (Y.suspN 2 : StarObj ℂ G)) (f.suspN 2) :=
    (congrArg (fun g : X.suspN 2 ⟶ Y.suspN 2 => (L).map g) (suspClassesN_ofHom 2 f)).trans
      (F0Lift_map_ofHom (X := (X.suspN 2 : StarObj ℂ G)) (Y := (Y.suspN 2 : StarObj ℂ G)) (f.suspN 2))
  ext a
  change F0BottEquiv hδ Y ((L).map (ofHom f) a) =
    (L).map (suspClassesN 2 (ofHom f)) (F0BottEquiv hδ X a)
  exact (congrArg (F0BottEquiv hδ Y) (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hf) a)).trans
    ((F0BottEquiv_natural hδ f a).symm.trans
      (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hsf) (F0BottEquiv hδ X a)).symm)

def F0LiftBottIso {δ : ℝ} (hδ : 0 < δ) : L ≅ T ⋙ L :=
  NatIso.ofComponents (F0LiftBottComponent hδ)
    (fun {_ _} f => naturalTransformation_natural_ofHom (fun X => (F0LiftBottComponent hδ X).hom)
      (fun {_ _} g => F0LiftBottComponent_natural_ofHom hδ g) f)

end Novikov.KK
