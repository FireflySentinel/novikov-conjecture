module

public import Novikov.FiniteStageMaps
public import Novikov.FiniteCategoryProjectives
public import Novikov.ProjectiveProductCompatibility
public import Novikov.AdjointMapFromFunctor

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.FiniteCategoryProjectives Novikov.ProjectiveLFunctor Novikov.AdditiveAdjoint
open scoped Classical TensorProduct

namespace Novikov

variable {C : Type} [Category C] [Preadditive C] (d : AdditiveAdjoint C)

local instance finiteFullFintype (s : Finset C) : Fintype (finiteFullSubcategory s) :=
  Fintype.ofEquiv {x // x∈s} ⟨fun x => ⟨x.val,x.property⟩,fun x => ⟨x.obj,x.property⟩,fun _ => rfl,fun _ => rfl⟩

def finiteStageObjectEmbedding {s t : Finset C} (h : s ⊆ t) : finiteFullSubcategory s ↪ finiteFullSubcategory t where
  toFun := (finiteStageTransition h).obj
  inj' := by intro x y e; cases x; cases y; cases e; rfl

def stageGeneratorInclusion {s t : Finset C} (h : s ⊆ t) :
    ((finiteStageTransition h).mapMat_).obj (generator (finiteFullSubcategory s)) ⟶ generator (finiteFullSubcategory t) :=
  fun i j => if e : finiteStageObjectEmbedding h i=j then eqToHom e else 0

set_option backward.isDefEq.respectTransparency false in
theorem stageGeneratorInclusion_adjoint {s t : Finset C} (h : s ⊆ t) :
    (finiteFullAdjoint d t).matrixAdjoint (stageGeneratorInclusion h) =
      (fun j i => if e : j=finiteStageObjectEmbedding h i then eqToHom e else 0) := by
  apply Mat_.hom_ext
  intro j i
  change (finiteFullAdjoint d t).adj (finiteStageObjectEmbedding h i) j
    (if e : finiteStageObjectEmbedding h i=j then eqToHom e else 0)=
    (if e : j=finiteStageObjectEmbedding h i then eqToHom e else 0)
  by_cases e : finiteStageObjectEmbedding h i=j
  · subst j
    simp only [eqToHom_refl]
    change (finiteFullAdjoint d t).adj _ _ (𝟙 _)=𝟙 _
    exact (finiteFullAdjoint d t).adj_id _
  · rw [dite_eq_right e,dite_eq_right (Ne.symm e),map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem stageGeneratorInclusion_isometric {s t : Finset C} (h : s ⊆ t) :
    stageGeneratorInclusion h≫(finiteFullAdjoint d t).matrixAdjoint (stageGeneratorInclusion h)=𝟙 _ := by
  apply Mat_.hom_ext
  intro i j
  change ∑ k, stageGeneratorInclusion h i k≫(finiteFullAdjoint d t).matrixAdjoint (stageGeneratorInclusion h) k j=_
  rw [stageGeneratorInclusion_adjoint]
  by_cases hij : i=j
  · subst j
    rw [Mat_.id_apply_self,Finset.sum_eq_single (finiteStageObjectEmbedding h i)]
    · simp [stageGeneratorInclusion]
    · intro b _ hb
      simp [stageGeneratorInclusion,Ne.symm hb]
    · simp
  · rw [Mat_.id_apply_of_ne _ _ _ hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : finiteStageObjectEmbedding h i=k
    · subst k
      have hk' : (finiteStageObjectEmbedding h i)≠finiteStageObjectEmbedding h j := fun e => hij ((finiteStageObjectEmbedding h).injective e)
      simp [stageGeneratorInclusion,hk']
    · simp [stageGeneratorInclusion,hk]


set_option backward.isDefEq.respectTransparency false in
def stageGeneratorCorner {s t : Finset C} (h : s ⊆ t) :
    GeneratorRing (finiteFullAdjoint d s) →⋆ₙ+* GeneratorRing (finiteFullAdjoint d t) := by
  let F := (finiteStageTransition h).mapMat_
  letI : F.Additive := inferInstanceAs ((finiteStageTransition h).mapMat_).Additive
  let d₀ := finiteFullAdjoint d s
  let d₁ := finiteFullAdjoint d t
  let i := stageGeneratorInclusion h
  let j := d₁.matrixAdjoint i
  have hi : i≫j=𝟙 _ := stageGeneratorInclusion_isometric d h
  exact {
    toFun a := ofGeneratorHom d₁ (j≫F.map (generatorHom d₀ a)≫i)
    map_zero' := by
      change ofGeneratorHom d₁ (j≫F.map 0≫i)=ofGeneratorHom d₁ 0
      congr 1
      rw [F.map_zero,zero_comp,comp_zero]
    map_add' a b := by
      change ofGeneratorHom d₁ (j≫F.map (generatorHom d₀ a+generatorHom d₀ b)≫i)=
        ofGeneratorHom d₁ (j≫F.map (generatorHom d₀ a)≫i+j≫F.map (generatorHom d₀ b)≫i)
      congr 1
      rw [F.map_add,add_comp,comp_add]
    map_mul' a b := by
      change ofGeneratorHom d₁ (j≫F.map (generatorHom d₀ b≫generatorHom d₀ a)≫i)=
        ofGeneratorHom d₁ ((j≫F.map (generatorHom d₀ b)≫i)≫(j≫F.map (generatorHom d₀ a)≫i))
      congr 1
      rw [F.map_comp]
      simp only [Category.assoc]
      rw [← Category.assoc i j,hi,Category.id_comp]
    map_star' a := by
      change ofGeneratorHom d₁ (j≫F.map (d₀.matrixAdjoint (generatorHom d₀ a))≫i)=
        ofGeneratorHom d₁ (d₁.matrixAdjoint (j≫F.map (generatorHom d₀ a)≫i))
      congr 1
      rw [matrixAdjoint_comp,matrixAdjoint_comp,d₁.matrixAdjoint_adj]
      rw [Category.assoc]
      rfl }


set_option backward.isDefEq.respectTransparency false in
theorem stageGeneratorInclusion_point {s t : Finset C} (h : s ⊆ t) (x : finiteFullSubcategory s) :
    ((finiteStageTransition h).mapMat_).map (pointInclusion x)≫stageGeneratorInclusion h =
      pointInclusion (finiteStageObjectEmbedding h x) := by
  apply Mat_.hom_ext
  intro i j
  change ∑ k : finiteFullSubcategory s, (finiteStageTransition h).map ((pointInclusion x) i k)≫stageGeneratorInclusion h k j=_
  rw [Finset.sum_eq_single x]
  · by_cases hj : finiteStageObjectEmbedding h x=j
    · subst j
      simp [pointInclusion,stageGeneratorInclusion]
      change 𝟙 (finiteStageObjectEmbedding h x)≫𝟙 _=𝟙 _
      exact Category.id_comp _
    · simp [pointInclusion,stageGeneratorInclusion,hj]
  · intro k _ hk
    have hz : (pointInclusion x) i k=0 := by simp [pointInclusion,Ne.symm hk]
    change (finiteStageTransition h).map ((pointInclusion x) i k)≫stageGeneratorInclusion h k j=0
    rw [hz,CategoryTheory.Functor.map_zero,zero_comp]
  · simp

set_option backward.isDefEq.respectTransparency false in
theorem stageGeneratorProjection_point {s t : Finset C} (h : s ⊆ t) (x : finiteFullSubcategory s) :
    (finiteFullAdjoint d t).matrixAdjoint (stageGeneratorInclusion h)≫
      ((finiteStageTransition h).mapMat_).map (pointProjection x) =
      pointProjection (finiteStageObjectEmbedding h x) := by
  let d₀ := finiteFullAdjoint d s
  let d₁ := finiteFullAdjoint d t
  let F := finiteStageTransition h
  let I := stageGeneratorInclusion h
  have h₀ := congrArg (fun p => d₁.matrixAdjoint p) (stageGeneratorInclusion_point h x)
  rw [d₁.matrixAdjoint_comp,pointInclusion_adjoint] at h₀
  have he : d₁.matrixAdjoint (F.mapMat_.map (pointInclusion x)) =
      F.mapMat_.map (d₀.matrixAdjoint (pointInclusion x)) := rfl
  rw [he,pointInclusion_adjoint] at h₀
  exact h₀

set_option backward.isDefEq.respectTransparency false in
theorem stageGeneratorCorner_corner {s t : Finset C} (h : s ⊆ t) {x y : finiteFullSubcategory s} (f : x ⟶ y) :
    stageGeneratorCorner d h (corner (finiteFullAdjoint d s) x y f)=
      corner (finiteFullAdjoint d t) (finiteStageObjectEmbedding h x) (finiteStageObjectEmbedding h y) ((finiteStageTransition h).map f) := by
  let d₀ := finiteFullAdjoint d s
  let d₁ := finiteFullAdjoint d t
  let F := finiteStageTransition h
  let I := stageGeneratorInclusion h
  change ofGeneratorHom d₁ (d₁.matrixAdjoint I≫F.mapMat_.map
    (pointProjection x≫pointMap f≫pointInclusion y)≫I)=
    ofGeneratorHom d₁ (pointProjection (finiteStageObjectEmbedding h x)≫pointMap (F.map f)≫pointInclusion (finiteStageObjectEmbedding h y))
  congr 1
  rw [F.mapMat_.map_comp,F.mapMat_.map_comp,← Category.assoc,← Category.assoc,
    stageGeneratorProjection_point]
  simp only [Category.assoc]
  rw [stageGeneratorInclusion_point]
  rfl

end Novikov
