module

public import Novikov.ProjectiveAdjointMap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Preadditive

namespace Novikov.ProjectiveLFunctor

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] {d : AdditiveAdjoint C}

structure CentralProjection (d : AdditiveAdjoint C) where
  component (X : C) : X ⟶ X
  commutes {X Y : C} (f : X ⟶ Y) : component X ≫ f = f ≫ component Y
  idem (X : C) : component X ≫ component X = component X
  selfAdjoint (X : C) : d.adj X X (component X) = component X

namespace CentralProjection

variable (e : CentralProjection d)

def complement : CentralProjection d where
  component X := 𝟙 X - e.component X
  commutes f := by rw [sub_comp,comp_sub,Category.id_comp,Category.comp_id,e.commutes]
  idem X := by
    simp only [sub_comp, comp_sub, Category.id_comp, Category.comp_id, e.idem, sub_self, sub_zero]
  selfAdjoint X := by rw [map_sub,d.adj_id,e.selfAdjoint]

def adjointMap : AdjointMap d d where
  obj := id
  map :=
    { toFun := fun f => f ≫ e.component _
      map_zero' := by simp
      map_add' := by
        intro f g
        simp only [add_comp] }
  map_comp f g := by
    change (f ≫ g) ≫ e.component _ = (f ≫ e.component _) ≫ (g ≫ e.component _)
    simp only [Category.assoc]
    rw [← Category.assoc (e.component _), e.commutes g, Category.assoc g, e.idem]
  map_adj f := by
    change d.adj _ _ f ≫ e.component _ = d.adj _ _ (f ≫ e.component _)
    rw [d.adj_comp,e.selfAdjoint,e.commutes]

theorem compressed_idem_left (P : Karoubi C) :
    P.p ≫ (P.p ≫ e.component P.X) = P.p ≫ e.component P.X := by
  rw [← Category.assoc,P.idem]

theorem compressed_idem_right (P : Karoubi C) :
    (P.p ≫ e.component P.X) ≫ P.p = P.p ≫ e.component P.X := by
  rw [Category.assoc,e.commutes P.p,← Category.assoc,P.idem]

def inclusionComponent (P : Karoubi C) : e.adjointMap.projectiveFunctor.obj P ⟶ P :=
  ⟨P.p ≫ e.component P.X, by
    change (P.p ≫ e.component P.X) ≫ (P.p ≫ e.component P.X) ≫ P.p=P.p ≫ e.component P.X
    rw [e.compressed_idem_right]
    exact ((e.adjointMap.projectiveFunctor).obj P).idem⟩

def projectionComponent (P : Karoubi C) : P ⟶ e.adjointMap.projectiveFunctor.obj P :=
  ⟨P.p ≫ e.component P.X, by
    change P.p ≫ (P.p ≫ e.component P.X) ≫ (P.p ≫ e.component P.X)=P.p ≫ e.component P.X
    rw [← Category.assoc P.p (P.p ≫ e.component P.X), e.compressed_idem_left]
    exact ((e.adjointMap.projectiveFunctor).obj P).idem⟩

def inclusion : e.adjointMap.projectiveFunctor ⟶ 𝟭 (Karoubi C) where
  app := e.inclusionComponent
  naturality {P Q} f := by
    apply Karoubi.hom_ext
    change (f.f ≫ e.component Q.X) ≫ (Q.p ≫ e.component Q.X)=
      (P.p ≫ e.component P.X) ≫ f.f
    calc
      _ = f.f ≫ Q.p ≫ e.component Q.X ≫ e.component Q.X := by
        simp only [Category.assoc]
        rw [← Category.assoc (e.component Q.X), e.commutes Q.p, Category.assoc]
      _ = f.f ≫ e.component Q.X := by
        rw [e.idem, ← Category.assoc f.f, Karoubi.comp_p f]
      _ = _ := by rw [Category.assoc P.p, e.commutes f.f, ← Category.assoc P.p, Karoubi.p_comp f]

def projection : 𝟭 (Karoubi C) ⟶ e.adjointMap.projectiveFunctor where
  app := e.projectionComponent
  naturality {P Q} f := by
    apply Karoubi.hom_ext
    change f.f ≫ Q.p ≫ e.component Q.X = (P.p ≫ e.component P.X) ≫ f.f ≫ e.component Q.X
    rw [← Category.assoc f.f, Karoubi.comp_p f, Category.assoc P.p, ← Category.assoc (e.component P.X),
      e.commutes f.f, Category.assoc f.f, e.idem, ← Category.assoc P.p, Karoubi.p_comp f]

theorem inclusion_projection (P : Karoubi C) :
    e.inclusion.app P ≫ e.projection.app P = 𝟙 (e.adjointMap.projectiveFunctor.obj P) := by
  apply Karoubi.hom_ext
  exact (e.adjointMap.projectiveFunctor.obj P).idem

theorem projection_inclusion (P : Karoubi C) :
    (e.projection.app P ≫ e.inclusion.app P).f = P.p ≫ e.component P.X := by
  exact (e.adjointMap.projectiveFunctor.obj P).idem

theorem inclusion_complementProjection (P : Karoubi C) :
    e.inclusion.app P ≫ e.complement.projection.app P=0 := by
  apply Karoubi.hom_ext
  change (P.p ≫ e.component P.X) ≫ (P.p ≫ (𝟙 P.X - e.component P.X))=0
  rw [← Category.assoc, e.compressed_idem_right, Category.assoc, comp_sub, Category.comp_id, e.idem,
    sub_self]
  simp

theorem complementInclusion_projection (P : Karoubi C) :
    e.complement.inclusion.app P ≫ e.projection.app P=0 := by
  apply Karoubi.hom_ext
  change (P.p ≫ e.complement.component P.X) ≫ (P.p ≫ e.component P.X)=0
  rw [← Category.assoc, e.complement.compressed_idem_right, Category.assoc]
  change P.p ≫ ((𝟙 P.X - e.component P.X) ≫ e.component P.X)=0
  rw [sub_comp, Category.id_comp, e.idem, sub_self]
  simp

theorem components_add (X : C) : e.component X + e.complement.component X=𝟙 X := by
  change e.component X + (𝟙 X-e.component X)=𝟙 X
  abel

theorem totalInclusions (P : Karoubi C) :
    e.projection.app P ≫ e.inclusion.app P + e.complement.projection.app P ≫ e.complement.inclusion.app P=𝟙 P := by
  apply Karoubi.hom_ext
  change (e.projection.app P ≫ e.inclusion.app P).f +
    (e.complement.projection.app P ≫ e.complement.inclusion.app P).f=P.p
  rw [projection_inclusion, projection_inclusion, ← comp_add, e.components_add, Category.comp_id]

theorem inclusion_pairing_f {P Q : Karoubi C} (f : d.projectiveDualObj P ⟶ Q) :
    (d.projectiveAdjoint (e.inclusion.app P) ≫
      mapProjectivePairing e.adjointMap.duality f ≫ e.inclusion.app Q).f = f.f ≫ e.component Q.X := by
  change d.adj _ _ (P.p ≫ e.component P.X) ≫
    (((e.adjointMap.projectiveDualIso _).inv ≫ e.adjointMap.projectiveFunctor.map f).f ≫
      Q.p ≫ e.component Q.X) = f.f ≫ e.component Q.X
  rw [e.adjointMap.projectiveDualIso_pairing_f, d.adj_comp, e.selfAdjoint]
  let P' := d.projectiveDualObj P
  change (e.component P'.X ≫ P'.p) ≫ (f.f ≫ e.component Q.X) ≫ Q.p ≫ e.component Q.X =
    f.f ≫ e.component Q.X
  simp only [Category.assoc]
  rw [← Category.assoc P'.p f.f, Karoubi.p_comp f, ← Category.assoc (e.component P'.X) f.f,
    e.commutes f.f, Category.assoc f.f, ← Category.assoc (e.component Q.X), e.idem,
    ← Category.assoc (e.component Q.X) Q.p, e.commutes Q.p, Category.assoc Q.p, e.idem,
    ← Category.assoc f.f Q.p, Karoubi.comp_p f]

def chainInclusion (X : AdditiveAdjoint.ProjectiveChain (C:=C)) :
    (projectiveChainMapFunctor e.adjointMap.projectiveFunctor).obj X ⟶ X :=
  (e.inclusion.mapHomologicalComplex (ComplexShape.down ℤ)).app X

def chainProjection (X : AdditiveAdjoint.ProjectiveChain (C:=C)) :
    X ⟶ (projectiveChainMapFunctor e.adjointMap.projectiveFunctor).obj X :=
  (e.projection.mapHomologicalComplex (ComplexShape.down ℤ)).app X

theorem pushPairings_sum (X : AdditiveAdjoint.ProjectiveChain (C:=C)) (n : ℤ) (f : d.GradedPairing X n) :
    d.pushPairing (e.chainInclusion X) n (mapGradedPairing e.adjointMap.duality X n f) +
      d.pushPairing (e.complement.chainInclusion X) n (mapGradedPairing e.complement.adjointMap.duality X n f)=f := by
  funext t
  apply Karoubi.hom_ext
  change (d.projectiveAdjoint (e.inclusion.app (X.X t.val.1)) ≫
      mapProjectivePairing e.adjointMap.duality (f t) ≫ e.inclusion.app (X.X t.val.2)).f +
    (d.projectiveAdjoint (e.complement.inclusion.app (X.X t.val.1)) ≫
      mapProjectivePairing e.complement.adjointMap.duality (f t) ≫ e.complement.inclusion.app (X.X t.val.2)).f = (f t).f
  rw [inclusion_pairing_f, inclusion_pairing_f, ← comp_add, e.components_add, Category.comp_id]

theorem pushStructures_sum (X : AdditiveAdjoint.ProjectiveChain (C:=C)) (n : ℤ) (f : d.SymmetricStructure X n) :
    d.addSymmetricStructures
      (d.pushSymmetricStructure (e.chainInclusion X) (mapSymmetricStructure e.adjointMap.duality f))
      (d.pushSymmetricStructure (e.complement.chainInclusion X) (mapSymmetricStructure e.complement.adjointMap.duality f))=f := by
  apply symmetricStructure_eq
  · exact e.pushPairings_sum X n f.leading
  · funext k
    exact e.pushPairings_sum X _ (f.higher k)

theorem poincare_split [Limits.HasFiniteBiproducts C] {n : ℤ} (p : d.SymmetricPoincareComplex n) :
    (mapSymmetricPoincareComplex e.adjointMap.duality p).orthogonalSum d
      (mapSymmetricPoincareComplex e.complement.adjointMap.duality p) p := by
  refine ⟨e.chainInclusion p.chain, e.complement.chainInclusion p.chain,
    e.chainProjection p.chain, e.complement.chainProjection p.chain,?_,?_,?_,?_,?_,?_⟩
  · exact HomologicalComplex.hom_ext _ _ (fun i => e.inclusion_projection (p.chain.X i))
  · exact HomologicalComplex.hom_ext _ _ (fun i => e.complement.inclusion_projection (p.chain.X i))
  · exact HomologicalComplex.hom_ext _ _ (fun i => e.inclusion_complementProjection (p.chain.X i))
  · exact HomologicalComplex.hom_ext _ _ (fun i => e.complementInclusion_projection (p.chain.X i))
  · exact HomologicalComplex.hom_ext _ _ (fun i => e.totalInclusions (p.chain.X i))
  · change d.structureHomotopic
      (d.addSymmetricStructures
        (d.pushSymmetricStructure (e.chainInclusion p.chain) (mapSymmetricStructure e.adjointMap.duality p.structureData))
        (d.pushSymmetricStructure (e.complement.chainInclusion p.chain)
          (mapSymmetricStructure e.complement.adjointMap.duality p.structureData))) p.structureData
    rw [e.pushStructures_sum]
    exact d.structureHomotopic_refl _

theorem projectiveSymmetricLMap_split [Limits.HasFiniteBiproducts C] (n : ℤ) :
    projectiveSymmetricLMap e.adjointMap.duality n + projectiveSymmetricLMap e.complement.adjointMap.duality n =
      AddMonoidHom.id (d.ProjectiveSymmetricL n) := by
  apply d.symmetricLClass_hom_ext
  intro p
  rw [AddMonoidHom.add_apply, AddMonoidHom.id_apply,
    projectiveSymmetricLMap_class, projectiveSymmetricLMap_class]
  exact (d.symmetricLClass_sum _ _ _ (e.poincare_split p)).symm

end CentralProjection

end Novikov.ProjectiveLFunctor
