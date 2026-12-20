module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity

namespace Novikov

universe u

def RealizationRaw (X : SSet.{u}) := Σ n : SimplexCategory, Σ _ : X.obj (op n), StdSimplex ℝ (Fin (n.len + 1))

instance (X : SSet.{u}) : TopologicalSpace (RealizationRaw X) :=
  inferInstanceAs (TopologicalSpace (Σ n : SimplexCategory, Σ _ : X.obj (op n), StdSimplex ℝ (Fin (n.len + 1))))

def realizationRawMk (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n))
    (t : StdSimplex ℝ (Fin (n.len + 1))) : RealizationRaw X := ⟨n,x,t⟩

inductive RealizationRelation (X : SSet.{u}) : RealizationRaw X → RealizationRaw X → Prop
  | step {n m : SimplexCategory} (f : n ⟶ m) (x : X.obj (op m)) (t : StdSimplex ℝ (Fin (n.len + 1))) :
      RealizationRelation X (realizationRawMk X n (X.map f.op x) t) (realizationRawMk X m x (StdSimplex.map f t))

def RealizationModel (X : SSet.{u}) := Quot (RealizationRelation X)

instance (X : SSet.{u}) : TopologicalSpace (RealizationModel X) :=
  inferInstanceAs (TopologicalSpace (Quot (RealizationRelation X)))

def realizationModelMk (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n))
    (t : StdSimplex ℝ (Fin (n.len + 1))) : RealizationModel X := Quot.mk _ (realizationRawMk X n x t)

def realizationModelSimplex (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n)) :
    C(StdSimplex ℝ (Fin (n.len + 1)), RealizationModel X) :=
  ⟨realizationModelMk X n x, continuous_quot_mk.comp (continuous_sigmaMk.comp continuous_sigmaMk)⟩

def realizationModelNat (X : SSet.{u}) : X ⟶ TopCat.toSSet.obj (TopCat.of (RealizationModel X)) where
  app n := TypeCat.ofHom (fun x => ((TopCat.of (RealizationModel X)).toSSetObjEquiv n).symm (realizationModelSimplex X n.unop x))
  naturality {n m} f := by
    ext x
    change ((TopCat.of (RealizationModel X)).toSSetObjEquiv m).symm (realizationModelSimplex X m.unop (X.map f x)) =
      (TopCat.toSSet.obj (TopCat.of (RealizationModel X))).map f (((TopCat.of (RealizationModel X)).toSSetObjEquiv n).symm (realizationModelSimplex X n.unop x))
    apply ((TopCat.of (RealizationModel X)).toSSetObjEquiv m).injective
    ext t
    rw [Equiv.apply_symm_apply]
    change realizationModelSimplex X m.unop (X.map f x) t =
      (TopCat.of (RealizationModel X)).toSSetObjEquiv (op m.unop)
        ((TopCat.toSSet.obj (TopCat.of (RealizationModel X))).map f.unop.op
          (((TopCat.of (RealizationModel X)).toSSetObjEquiv (op n.unop)).symm (realizationModelSimplex X n.unop x))) t
    rw [TopCat.toSSetObjEquiv_naturality_apply,Equiv.apply_symm_apply]
    exact Quot.sound (RealizationRelation.step f.unop x t)

lemma realizationModelNat_app (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n)) :
    (realizationModelNat X).app (op n) x =
      ((TopCat.of (RealizationModel X)).toSSetObjEquiv (op n)).symm (realizationModelSimplex X n x) := rfl

def realizationToModel (X : SSet.{u}) : SSet.toTop.obj X ⟶ TopCat.of (RealizationModel X) :=
  (sSetTopAdj.homEquiv X _).symm (realizationModelNat X)

def realizationActualSimplex (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n)) :
    C(StdSimplex ℝ (Fin (n.len + 1)), SSet.toTop.obj X) :=
  (SSet.toTop.obj X).toSSetObjEquiv (op n) ((sSetTopAdj.unit.app X).app (op n) x)

lemma realizationActualSimplex_naturality (X : SSet.{u}) {n m : SimplexCategory} (f : n ⟶ m)
    (x : X.obj (op m)) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    realizationActualSimplex X n (X.map f.op x) t = realizationActualSimplex X m x (StdSimplex.map f t) := by
  unfold realizationActualSimplex
  have h := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app X).naturality f.op) x
  change (sSetTopAdj.unit.app X).app (op n) (X.map f.op x) =
    (TopCat.toSSet.obj (SSet.toTop.obj X)).map f.op ((sSetTopAdj.unit.app X).app (op m) x) at h
  rw [h]
  exact TopCat.toSSetObjEquiv_naturality_apply f _ t

def realizationFromRaw (X : SSet.{u}) : RealizationRaw X → SSet.toTop.obj X :=
  fun x => realizationActualSimplex X x.1 x.2.1 x.2.2

lemma realizationFromRaw_continuous (X : SSet.{u}) : Continuous (realizationFromRaw X) := by
  change Continuous (fun x : Σ n : SimplexCategory, Σ _ : X.obj (op n), StdSimplex ℝ (Fin (n.len + 1)) => _)
  rw [continuous_sigma_iff]
  intro n
  rw [continuous_sigma_iff]
  intro x
  exact (realizationActualSimplex X n x).continuous

def realizationFromModel (X : SSet.{u}) : TopCat.of (RealizationModel X) ⟶ SSet.toTop.obj X :=
  TopCat.ofHom ⟨Quot.lift (realizationFromRaw X) (by
    intro a b h
    cases h with
    | step f x t => exact realizationActualSimplex_naturality X f x t),
    isQuotientMap_quot_mk.continuous_iff.mpr (realizationFromRaw_continuous X)⟩

lemma realizationToModel_apply (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n))
    (t : StdSimplex ℝ (Fin (n.len + 1))) :
    realizationToModel X (realizationActualSimplex X n x t) = realizationModelMk X n x t := by
  have h := (sSetTopAdj.homEquiv X (TopCat.of (RealizationModel X))).apply_symm_apply (realizationModelNat X)
  change (sSetTopAdj.homEquiv X _) (realizationToModel X) = _ at h
  rw [Adjunction.homEquiv_unit] at h
  have hApp := NatTrans.congr_app h (op n)
  have hh := ConcreteCategory.congr_hom hApp x
  simp only [NatTrans.comp_app,CategoryTheory.comp_apply,realizationModelNat_app] at hh
  calc
    _ = (TopCat.of (RealizationModel X)).toSSetObjEquiv (op n)
        ((TopCat.toSSet.map (realizationToModel X)).app (op n) ((sSetTopAdj.unit.app X).app (op n) x)) t := rfl
    _ = _ := by rw [hh,Equiv.apply_symm_apply]; rfl

lemma realizationFromModel_apply (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n))
    (t : StdSimplex ℝ (Fin (n.len + 1))) :
    realizationFromModel X (realizationModelMk X n x t) = realizationActualSimplex X n x t := rfl

lemma realizationFromModel_toModel (X : SSet.{u}) :
    realizationToModel X ≫ realizationFromModel X = 𝟙 _ := by
  apply (sSetTopAdj.homEquiv X _).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  ext n x
  apply ((SSet.toTop.obj X).toSSetObjEquiv n).injective
  ext t
  change realizationFromModel X (realizationToModel X (realizationActualSimplex X n.unop x t)) = _
  rw [realizationToModel_apply,realizationFromModel_apply]
  rfl

lemma realizationToModel_fromModel (X : SSet.{u}) :
    realizationFromModel X ≫ realizationToModel X = 𝟙 _ := by
  ext y
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective y
  exact realizationToModel_apply X n x t

def realizationModelIso (X : SSet.{u}) : SSet.toTop.obj X ≅ TopCat.of (RealizationModel X) :=
  ⟨realizationToModel X,realizationFromModel X,realizationFromModel_toModel X,realizationToModel_fromModel X⟩

lemma realizationActualSimplex_surjective (X : SSet.{u}) (y : SSet.toTop.obj X) :
    ∃ (n : SimplexCategory) (x : X.obj (op n)) (t : StdSimplex ℝ (Fin (n.len + 1))),
      realizationActualSimplex X n x t = y := by
  obtain ⟨⟨n,x,t⟩,h⟩ := Quot.mk_surjective (realizationToModel X y)
  refine ⟨n,x,t,?_⟩
  change realizationFromModel X (realizationModelMk X n x t) = y
  change realizationModelMk X n x t = realizationToModel X y at h
  rw [h]
  exact ConcreteCategory.congr_hom (realizationFromModel_toModel X) y

end Novikov
