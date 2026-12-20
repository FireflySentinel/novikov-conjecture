module

public import Novikov.ProjectiveObjectEquivalence
public import Novikov.OrbitRepresentative
public import Novikov.ComponentFiniteSupport
public import Novikov.ReducedTransportCoefficient
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Bost
open Novikov.ProjectiveLFunctor
open scoped Classical TensorProduct DirectSum

namespace Novikov

section Orbits

variable {G A S : Type} [Group G] [MulAction G S] [CStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar]

def transportOrbitLabel (x : TransportCategory.Obj α S) : TransportOrbit (G:=G) (S:=S) := ⟦x.point⟧

omit [α.PreservesStar] in
theorem transportOrbitLabel_zero {X Y : TransportCategory.Obj α S}
    (h : transportOrbitLabel α X ≠ transportOrbitLabel α Y) (f : X ⟶ Y) : f=0 := by
  apply Subtype.ext
  ext g
  exact f.property g (fun he => h (by
    rw [transportOrbitLabel,transportOrbitLabel,← he]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq.symm))

def transportOrbitFunctor (q : TransportOrbit (G:=G) (S:=S)) :
    TransportCategory.Obj α (transportOrbitQuotient q) ⥤
      ComponentCategory (transportOrbitLabel α) q where
  obj x := ⟨⟨transportOrbitInclusion q x.point⟩,orbitInclusion_image q x.point⟩
  map f := ObjectProperty.homMk ((TransportCategory.mapObjects (α:=α) (transportOrbitInclusion q)).map f)
  map_id _ := rfl
  map_comp _ _ := rfl

instance transportOrbitFunctor_additive (q : TransportOrbit (G:=G) (S:=S)) :
    (transportOrbitFunctor α q).Additive where
  map_add := by intros; rfl

instance transportOrbitFunctor_faithful (q : TransportOrbit (G:=G) (S:=S)) :
    (transportOrbitFunctor α q).Faithful where
  map_injective h := Subtype.ext (congrArg (fun f => f.hom.val) h)

instance transportOrbitFunctor_full (q : TransportOrbit (G:=G) (S:=S)) :
    (transportOrbitFunctor α q).Full where
  map_surjective {x y} f := by
    refine ⟨⟨f.hom.val,fun g hg => f.hom.property g ?_⟩,rfl⟩
    intro he
    apply hg
    apply transportOrbitInclusion_injective q
    rw [map_smul]
    exact he

omit [α.PreservesStar] in
theorem transportOrbitFunctor_obj_bijective (q : TransportOrbit (G:=G) (S:=S)) :
    Function.Bijective (transportOrbitFunctor α q).obj := by
  constructor
  · intro x y h
    cases x with
    | mk x =>
      cases y with
      | mk y =>
        have hx : transportOrbitInclusion q x=transportOrbitInclusion q y :=
          congrArg (fun z => z.obj.point) h
        exact congrArg (fun z => (⟨z⟩ : TransportCategory.Obj α (transportOrbitQuotient q)))
          (transportOrbitInclusion_injective q hx)
  · intro y
    have hy : y.obj.point ∈ q.orbit := MulAction.orbitRel.Quotient.mem_orbit.mpr y.property
    rw [MulAction.orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq'] at hy
    obtain ⟨g,hg⟩ := hy
    refine ⟨⟨(g : G ⧸ MulAction.stabilizer G q.out)⟩,?_⟩
    apply ObjectProperty.FullSubcategory.ext
    exact congrArg (fun z => (⟨z⟩ : TransportCategory.Obj α S)) hg

theorem transportOrbitFunctor_adjoint (q : TransportOrbit (G:=G) (S:=S))
    {x y : TransportCategory.Obj α (transportOrbitQuotient q)} (f : x ⟶ y) :
    (transportOrbitFunctor α q).map ((transportAdjointData α).adj x y f)=
      (componentAdjoint (transportOrbitLabel α) (transportAdjointData α) q).adj
        ((transportOrbitFunctor α q).obj x) ((transportOrbitFunctor α q).obj y)
        ((transportOrbitFunctor α q).map f) := by
  apply ObjectProperty.hom_ext
  exact Subtype.ext rfl

def transportOrbitComponentEquiv (q : TransportOrbit (G:=G) (S:=S)) (n : ℤ) :
    TransportProjectiveL (S:=transportOrbitQuotient q) α n ≃ₗ[ℤ]
      ComponentLGroup (transportOrbitLabel α) (transportAdjointData α) n q :=
  LinearEquiv.ofBijective
    (Novikov.projectiveSymmetricLMap (transportOrbitFunctor α q) (transportAdjointData α)
      (componentAdjoint (transportOrbitLabel α) (transportAdjointData α) q)
      (transportOrbitFunctor_adjoint α q) n).toIntLinearMap
    (projectiveSymmetricLMap_objectBijective (transportOrbitFunctor α q)
      (transportOrbitFunctor_obj_bijective α q) (transportAdjointData α)
      (componentAdjoint (transportOrbitLabel α) (transportAdjointData α) q)
      (transportOrbitFunctor_adjoint α q) n)

omit [α.PreservesStar] in
theorem transportOrbitFunctor_comp (q : TransportOrbit (G:=G) (S:=S)) :
    transportOrbitFunctor α q ⋙ componentInclusionFunctor (transportOrbitLabel α) q =
      TransportCategory.mapObjects (α:=α) (transportOrbitInclusion q) := rfl

theorem transportOrbitComponentEquiv_natural (q : TransportOrbit (G:=G) (S:=S)) (n : ℤ) :
    (componentInclusionLMap (transportOrbitLabel α) (transportAdjointData α) q n).toIntLinearMap.comp
      (transportOrbitComponentEquiv α q n).toLinearMap =
      (transportLMap α (transportOrbitInclusion q) n).toIntLinearMap := by
  apply LinearMap.ext
  intro a
  let F := transportOrbitFunctor α q
  let K := componentInclusionFunctor (transportOrbitLabel α) q
  let d := transportAdjointData (S:=transportOrbitQuotient q) α
  let e := componentAdjoint (transportOrbitLabel α) (transportAdjointData α) q
  let D := transportAdjointData (S:=S) α
  have hF := fun {x y : TransportCategory.Obj α (transportOrbitQuotient q)} (f : x ⟶ y) =>
    transportOrbitFunctor_adjoint α q f
  have hK : ∀ {x y : ComponentCategory (transportOrbitLabel α) q} (f : x ⟶ y),
      K.map (e.adj x y f)=D.adj (K.obj x) (K.obj y) (K.map f) := fun _ => rfl
  change ProjectiveLFunctor.projectiveSymmetricLMap (adjointMapFromFunctor K e D hK).duality n
    (Novikov.projectiveSymmetricLMap F d e hF n a) =
    Novikov.projectiveSymmetricLMap (TransportCategory.mapObjects (α:=α) (transportOrbitInclusion q))
      d D (fun _ => Subtype.ext rfl) n a
  rw [adjointMapFromFunctor_LMap]
  exact DFunLike.congr_fun ((Novikov.projectiveSymmetricLMap_comp d F K e D hF hK n).symm.trans
    (Novikov.projectiveSymmetricLMap_congr d (transportOrbitFunctor_comp α q) D
      (Novikov.compAdjointCompatible d F K e D hF hK) (fun _ => Subtype.ext rfl) n)) a

def transportOrbitIntegralEquiv (n : ℤ) :
    (⨁ q : TransportOrbit (G:=G) (S:=S), TransportProjectiveL (S:=transportOrbitQuotient q) α n) ≃ₗ[ℤ]
      TransportProjectiveL (S:=S) α n :=
  (DirectSum.congrLinearEquiv (fun q => transportOrbitComponentEquiv α q n)).trans
    (componentDirectSumLEquiv (transportOrbitLabel α) (transportOrbitLabel_zero α) (transportAdjointData α) n)

theorem transportOrbitIntegralEquiv_lof (n : ℤ) (q : TransportOrbit (G:=G) (S:=S))
    (a : TransportProjectiveL (S:=transportOrbitQuotient q) α n) :
    transportOrbitIntegralEquiv α n (DirectSum.lof ℤ _ _ q a)=transportLMap α (transportOrbitInclusion q) n a := by
  change componentDirectSumLMap (transportOrbitLabel α) (transportAdjointData α) n
    (DirectSum.lmap (fun q => (transportOrbitComponentEquiv α q n).toLinearMap) (DirectSum.lof ℤ _ _ q a))=_
  rw [DirectSum.lmap_lof]
  exact (componentDirectSumLMap_lof (transportOrbitLabel α) (transportAdjointData α)
    n q (transportOrbitComponentEquiv α q n a)).trans
      (DFunLike.congr_fun (transportOrbitComponentEquiv_natural α q n) a)

def transportOrbitRationalEquiv (n : ℤ) :
    (⨁ q : TransportOrbit (G:=G) (S:=S), ℚ ⊗[ℤ] TransportProjectiveL (S:=transportOrbitQuotient q) α n) ≃ₗ[ℤ]
      ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α n :=
  (TensorProduct.directSumRight ℤ ℤ ℚ _).symm.trans
    (TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (transportOrbitIntegralEquiv α n))

theorem transportOrbitRationalEquiv_lof (n : ℤ) (q : TransportOrbit (G:=G) (S:=S))
    (a : ℚ ⊗[ℤ] TransportProjectiveL (S:=transportOrbitQuotient q) α n) :
    transportOrbitRationalEquiv α n (DirectSum.lof ℤ _ _ q a)=rationalTransportLMap α (transportOrbitInclusion q) n a := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul z x =>
    change TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (transportOrbitIntegralEquiv α n)
      ((TensorProduct.directSumRight ℤ ℤ ℚ _).symm (DirectSum.lof ℤ _ _ q (z ⊗ₜ[ℤ] x)))=_
    have he := TensorProduct.directSumRight_symm_lof_tmul ℤ ℤ
      (M₂ := fun q : TransportOrbit (G:=G) (S:=S) =>
        TransportProjectiveL (S:=transportOrbitQuotient q) α n) z q x
    refine (congrArg (TensorProduct.congr (LinearEquiv.refl ℤ ℚ)
      (transportOrbitIntegralEquiv α n)) he).trans ?_
    rw [TensorProduct.congr_tmul, transportOrbitIntegralEquiv_lof]
    rfl

end Orbits

end Novikov
