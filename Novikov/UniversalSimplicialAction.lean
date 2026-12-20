module

public import Novikov.UniversalSingularLifting
public import Novikov.EquivariantChainOrbit

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Convexity
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G]

abbrev tupleGroupAction (G : Type u) [Group G] : SimplicialGroupAction G (tupleSimplicial G) where
  action n :=
    { smul := fun g x i => x i * g⁻¹
      one_smul x := by
        funext i
        change x i * (1:G)⁻¹ = x i
        simp
      mul_smul g h x := by
        funext i
        change x i * (g*h)⁻¹ = x i * h⁻¹ * g⁻¹
        simp [mul_assoc] }
  faceEquivariant n g i x := rfl

set_option backward.isDefEq.respectTransparency false in
theorem tupleGroupFreeOrbit (G : Type u) [Group G] :
    FreeSimplicialOrbit (tupleGroupAction G) (tupleToGroupNerve G) where
  surjective n x := ⟨nervePrefix x,tupleToNerveSimplex_nervePrefix x⟩
  equivariant n g x := by
    apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
    intro i hi
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    change (x _ * g⁻¹) * (x _ * g⁻¹)⁻¹ = x _ * (x _)⁻¹
    group
  orbit n x y h := by
    have he (i : Fin (n+1)) : x i * (x 0)⁻¹ = y i * (y 0)⁻¹ :=
      congrArg (fun z : (groupNerve G) _⦋n⦌ => nervePrefix z i) h
    refine ⟨(x 0)⁻¹ * y 0,?_⟩
    funext i
    change y i * ((x 0)⁻¹ * y 0)⁻¹ = x i
    have h' := congrArg (fun g : G => g * x 0) (he i).symm
    simpa [mul_assoc] using h'
  free n x g h he := by
    have hp := congrFun he 0
    change x 0 * g⁻¹ = x 0 * h⁻¹ at hp
    exact inv_injective (mul_left_cancel hp)

abbrev universalSingularSet (G : Type u) := TopCat.toSSet.obj (TopCat.of (UniversalGroupSpace G))

abbrev classifyingModelSingularSet (G : Type u) [Group G] :=
  TopCat.toSSet.obj (TopCat.of (RealizationModel (groupNerve G)))

def universalSingularProjection (G : Type u) [Group G] :
    universalSingularSet G ⟶ classifyingModelSingularSet G :=
  TopCat.toSSet.map (TopCat.ofHom (universalProjectionMap G))

@[simp] lemma universalSingularProjection_continuous (n : ℕ) (s : (universalSingularSet G) _⦋n⦌) :
    (TopCat.of (RealizationModel (groupNerve G))).toSSetObjEquiv (op ⦋n⦌) ((universalSingularProjection G).app _ s) =
      (universalProjectionMap G).comp ((TopCat.of (UniversalGroupSpace G)).toSSetObjEquiv _ s) := rfl

def universalSingularAction (G : Type u) [Group G] : SimplicialGroupAction G (universalSingularSet G) where
  action n :=
    { smul := fun g s => (TopCat.toSSet.map (TopCat.ofHom (universalTranslateMap g))).app _ s
      one_smul s := by
        apply ((TopCat.of (UniversalGroupSpace G)).toSSetObjEquiv (op ⦋n⦌)).injective
        ext t
        change (1:G) • (((TopCat.of (UniversalGroupSpace G)).toSSetObjEquiv _ s) t) = _
        exact one_smul G _
      mul_smul g h s := by
        apply ((TopCat.of (UniversalGroupSpace G)).toSSetObjEquiv (op ⦋n⦌)).injective
        ext t
        change (g*h) • (((TopCat.of (UniversalGroupSpace G)).toSSetObjEquiv _ s) t) =
          g • (h • (((TopCat.of (UniversalGroupSpace G)).toSSetObjEquiv _ s) t))
        exact mul_smul g h _ }
  faceEquivariant n g i x := by
    exact SSet.δ_naturality_apply (TopCat.toSSet.map (TopCat.ofHom (universalTranslateMap g))) i x

@[simp] lemma universalSingularAction_continuous (n : ℕ) (g : G) (s : (universalSingularSet G) _⦋n⦌) :
    (TopCat.of (UniversalGroupSpace G)).toSSetObjEquiv (op ⦋n⦌)
      (@SMul.smul G _ ((universalSingularAction G).action n).toSMul g s) =
      (universalTranslateMap g).comp ((TopCat.of (UniversalGroupSpace G)).toSSetObjEquiv _ s) := rfl

theorem universalSingularFreeOrbit (G : Type u) [Group G] :
    FreeSimplicialOrbit (universalSingularAction G) (universalSingularProjection G) where
  surjective n s := by
    obtain ⟨t,ht⟩ := universalSingularSimplex_exists_lift n ((TopCat.of (RealizationModel (groupNerve G))).toSSetObjEquiv _ s)
    refine ⟨((TopCat.of (UniversalGroupSpace G)).toSSetObjEquiv _).symm t,?_⟩
    apply ((TopCat.of (RealizationModel (groupNerve G))).toSSetObjEquiv _).injective
    rw [universalSingularProjection_continuous,Equiv.apply_symm_apply,ht]
  equivariant n g s := by
    apply ((TopCat.of (RealizationModel (groupNerve G))).toSSetObjEquiv _).injective
    rw [universalSingularProjection_continuous,universalSingularAction_continuous,universalSingularProjection_continuous]
    ext t
    exact universalGroupProjection_smul g _
  orbit n x y h := by
    have h' := congrArg ((TopCat.of (RealizationModel (groupNerve G))).toSSetObjEquiv (op ⦋n⦌)) h
    rw [universalSingularProjection_continuous,universalSingularProjection_continuous] at h'
    obtain ⟨g,hg⟩ := universalSingularSimplex_lift_unique_translate n _ _ h'
    refine ⟨g,?_⟩
    apply ((TopCat.of (UniversalGroupSpace G)).toSSetObjEquiv _).injective
    rw [universalSingularAction_continuous,←hg]
  free n x g h he := by
    have he' := congrArg ((TopCat.of (UniversalGroupSpace G)).toSSetObjEquiv (op ⦋n⦌)) he
    rw [universalSingularAction_continuous,universalSingularAction_continuous] at he'
    have he'' := ContinuousMap.congr_fun he' (StdSimplex.single 0)
    let : IsCancelSMul G (UniversalGroupSpace G) := (universalGroupProjection_isQuotientCoveringMap G).isCancelSMul
    exact IsCancelSMul.right_cancel' g h _ he''

end Novikov
