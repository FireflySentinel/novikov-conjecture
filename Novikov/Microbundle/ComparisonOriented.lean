module

public import Novikov.Microbundle.Comparison
public import Novikov.TopologicalBordism.Thom.Stabilize

@[expose] public section

noncomputable section

open Set Function Filter Topology CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace Novikov

open Novikov.StableSmoothing Novikov.PontryaginDef

theorem preservesLocalOrientation_of_germ_one {d : ℕ} {X : Type} [TopologicalSpace X]
    [CompactSpace X] (e : FiberHomeomorphism X (Fin d → ℝ))
    (he : FiberGerm.fromFiberHomeomorphism X (Fin d → ℝ) e = 1) (x : X) :
    PreservesLocalOrientation (fiberAt e x) (fiberAt_zero e x) := by
  obtain ⟨δ, hδ, hid⟩ := exists_radius_of_germ_one d e he
  let f : C(Fin d → ℝ, Fin d → ℝ) := ⟨fiberAt e x, (fiberAt e x).continuous⟩
  have hf : PunctureMap f := mapsTo_compl_zero (fiberAt e x) (fiberAt_zero e x)
  refine preservesLocalOrientation_of_localDegree_eq_one _ _ f hf (fun _ => rfl) ?_
  rw [localDegree_eq_of_eqOn_closedBall (g := ContinuousMap.id _) hf (punctureMap_id d)
    (half_pos hδ) fun v hv => ?_, localDegree_id]
  change (e.val (x, v)).2 = v
  rw [hid x v (lt_of_le_of_lt hv (half_lt_self hδ))]

def orientedTopGroup (d : ℕ) : SimplexCategoryᵒᵖ ⥤ GrpCat.{0} where
  obj n := GrpCat.of (orientationPreservingGroup (SimplexWeight n.unop) d)
  map f := GrpCat.ofHom ((singularOrientedFiberHomeomorphisms d).map f).hom
  map_id n := GrpCat.hom_ext (congrArg MonCat.Hom.hom
    ((singularOrientedFiberHomeomorphisms d).map_id n))
  map_comp f g := GrpCat.hom_ext (congrArg MonCat.Hom.hom
    ((singularOrientedFiberHomeomorphisms d).map_comp f g))

def orientedGermSubgroup (d : ℕ) (n : SimplexCategoryᵒᵖ) : Subgroup ((germGroup d).obj n) :=
  (orientationPreservingGroup (SimplexWeight n.unop) d).map ((topToGerm d).app n).hom

theorem map_mem_orientedGermSubgroup (d : ℕ) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (g : orientedGermSubgroup d n) :
    ((germGroup d).map θ).hom g.1 ∈ orientedGermSubgroup d m := by
  obtain ⟨e, he, h⟩ := g.2
  refine ⟨((orientedTopGroup d).map θ).hom ⟨e, he⟩ |>.1,
    (((orientedTopGroup d).map θ).hom ⟨e, he⟩).2, ?_⟩
  rw [← h]
  exact app_map_apply (topToGerm d) θ e

def orientedGermGroup (d : ℕ) : SimplexCategoryᵒᵖ ⥤ GrpCat.{0} where
  obj n := GrpCat.of (orientedGermSubgroup d n)
  map {n m} θ := GrpCat.ofHom ((((germGroup d).map θ).hom.comp
    (orientedGermSubgroup d n).subtype).codRestrict (orientedGermSubgroup d m)
      (map_mem_orientedGermSubgroup d θ))
  map_id n := GrpCat.hom_ext (MonoidHom.ext fun x =>
    Subtype.ext (ConcreteCategory.congr_hom ((germGroup d).map_id n) x.1))
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun x =>
    Subtype.ext (ConcreteCategory.congr_hom ((germGroup d).map_comp f g) x.1))

def orientedToGerm (d : ℕ) : orientedTopGroup d ⟶ orientedGermGroup d where
  app n := GrpCat.ofHom ((((topToGerm d).app n).hom.comp
    (orientationPreservingGroup (SimplexWeight n.unop) d).subtype).codRestrict
      (orientedGermSubgroup d n) fun e => ⟨e.1, e.2, rfl⟩)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun e =>
    Subtype.ext (app_map_apply (topToGerm d) f e.1))

theorem surjective_orientedToGerm (d : ℕ) (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((orientedToGerm d).app n).hom := by
  rintro ⟨g, e, he, h⟩
  exact ⟨⟨e, he⟩, Subtype.ext h⟩

theorem rationallyAcyclic_kernelGroup_orientedToGerm (d : ℕ) :
    RationallyAcyclic (kernelGroup (orientedToGerm d) ⋙ forget GrpCat) := by
  have hk : ∀ (n : SimplexCategoryᵒᵖ) (k : (kernelGroup (topToGerm d)).obj n),
      k.1 ∈ orientationPreservingGroup (SimplexWeight n.unop) d := fun n k x =>
    preservesLocalOrientation_of_germ_one _ k.2 x
  let ψ : (kernelGroup (topToGerm d) ⋙ forget GrpCat) ⟶
      (kernelGroup (orientedToGerm d) ⋙ forget GrpCat) :=
    { app := fun n => TypeCat.ofHom fun k => ⟨⟨k.1, hk n k⟩, Subtype.ext k.2⟩
      naturality := fun _ _ _ => rfl }
  refine rationallyAcyclic_of_bijective ψ (fun n => ?_)
    (rationallyAcyclic_of_contraction (contraction_kernelGroup_topToGerm d))
  constructor
  · intro a b h
    exact Subtype.ext (congrArg (fun z => z.1.1) h)
  · rintro ⟨⟨e, he⟩, h⟩
    exact ⟨⟨e, Subtype.ext_iff.mp h⟩, rfl⟩

abbrev orientedGermClassifyingSimplicialSet (d : ℕ) : SSet.{0} :=
  groupBar (orientedGermGroup d)

def orientedToGermClassifying (d : ℕ) :
    orientedBundleClassifyingSimplicialSet d ⟶ orientedGermClassifyingSimplicialSet d :=
  groupBarMap (orientedToGerm d)

theorem bijective_freeHomologyMap_orientedToGermClassifying (d n : ℕ) :
    Function.Bijective (freeHomologyMap (orientedToGermClassifying d) n) :=
  bijective_groupBarMap_of_surjective (orientedToGerm d) (surjective_orientedToGerm d)
    (rationallyAcyclic_kernelGroup_orientedToGerm d) n

def orientedTopGroup_stabilize (d : ℕ) : orientedTopGroup d ⟶ orientedTopGroup (d + 1) where
  app n := GrpCat.ofHom (orientationPreservingStabilize (SimplexWeight n.unop) d)
  naturality _ _ f := GrpCat.hom_ext (congrArg MonCat.Hom.hom
    ((singularOrientedStabilize d).naturality f))

def orientedGermGroup_stabilize (d : ℕ) : orientedGermGroup d ⟶ orientedGermGroup (d + 1) where
  app n := GrpCat.ofHom ((((germGroup_stabilize d).app n).hom.comp
    (orientedGermSubgroup d n).subtype).codRestrict (orientedGermSubgroup (d + 1) n) fun g => by
      obtain ⟨e, he, h⟩ := g.2
      refine ⟨(orientationPreservingStabilize (SimplexWeight n.unop) d ⟨e, he⟩).1,
        (orientationPreservingStabilize (SimplexWeight n.unop) d ⟨e, he⟩).2, ?_⟩
      change FiberGerm.fromFiberHomeomorphism (SimplexWeight n.unop) (Fin (d + 1) → ℝ)
        (FiberHomeomorphism.realStabilize d e) = FiberGerm.realStabilize d g.1
      rw [← h]
      exact (DFunLike.congr_fun (FiberGerm.realStabilize_fromFiberHomeomorphism
        (X := SimplexWeight n.unop) d) e).symm)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun g =>
    Subtype.ext (ConcreteCategory.congr_hom ((germGroup_stabilize d).naturality f) g.1))

abbrev orientedGermClassifyingStabilize (d : ℕ) :
    orientedGermClassifyingSimplicialSet d ⟶ orientedGermClassifyingSimplicialSet (d + 1) :=
  groupBarMap (orientedGermGroup_stabilize d)

theorem orientedToGermClassifying_stabilize (d : ℕ) :
    orientedClassifyingStabilize d ≫ orientedToGermClassifying (d + 1) =
      orientedToGermClassifying d ≫ orientedGermClassifyingStabilize d := by
  have h : orientedTopGroup_stabilize d ≫ orientedToGerm (d + 1) =
      orientedToGerm d ≫ orientedGermGroup_stabilize d := by
    refine NatTrans.ext (funext fun n => GrpCat.hom_ext (MonoidHom.ext fun e => Subtype.ext ?_))
    change FiberGerm.fromFiberHomeomorphism (SimplexWeight n.unop) (Fin (d + 1) → ℝ)
      (FiberHomeomorphism.realStabilize d e.1) = FiberGerm.realStabilize d
        (FiberGerm.fromFiberHomeomorphism (SimplexWeight n.unop) (Fin d → ℝ) e.1)
    exact (DFunLike.congr_fun (FiberGerm.realStabilize_fromFiberHomeomorphism
      (X := SimplexWeight n.unop) d) e.1).symm
  exact congrArg groupBarMap h

def stableOrientedToGermClassifying :
    colimit (Functor.ofSequence orientedClassifyingStabilize) ⟶
      colimit (Functor.ofSequence orientedGermClassifyingStabilize) :=
  Limits.colimMap (NatTrans.ofSequence (F := Functor.ofSequence orientedClassifyingStabilize)
    (G := Functor.ofSequence orientedGermClassifyingStabilize) orientedToGermClassifying fun d => by
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    exact orientedToGermClassifying_stabilize d)

theorem bijective_freeHomologyMap_stableOrientedToGermClassifying (n : ℕ) :
    Function.Bijective (freeHomologyMap stableOrientedToGermClassifying n) := by
  refine bijective_freeHomologyMap_colimit orientedClassifyingStabilize
    orientedGermClassifyingStabilize (fun d => ?_) (fun d => ?_) orientedToGermClassifying
    stableOrientedToGermClassifying (fun _ => Limits.ι_colimMap _ _) n
    (fun d k => bijective_freeHomologyMap_orientedToGermClassifying d k)
  · refine injective_groupBarMap (orientedTopGroup_stabilize d) fun m a b h => Subtype.ext ?_
    exact injective_realStabilize d (congrArg Subtype.val h)
  · refine injective_groupBarMap (orientedGermGroup_stabilize d) fun m a b h => Subtype.ext ?_
    have h1 := congrArg Subtype.val h
    change ((germGroup_stabilize d).app m).hom a.1 = ((germGroup_stabilize d).app m).hom b.1 at h1
    exact injective_germGroup_stabilize d m h1

end Novikov
