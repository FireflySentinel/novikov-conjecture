module

public import Novikov.FiniteStageGeneratorCorner
public import Novikov.FiniteStageCornerNaturality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.FiniteCategoryProjectives Novikov.ProjectiveLFunctor Novikov.AdditiveAdjoint
open scoped Classical TensorProduct

namespace Novikov

variable {C : Type} [Category C] [Preadditive C] (d : AdditiveAdjoint C)

local instance finiteStageEntryFintype (s : Finset C) : Fintype (finiteFullSubcategory s) :=
  Fintype.ofEquiv {x // x∈s} ⟨fun x => ⟨x.val,x.property⟩,fun x => ⟨x.obj,x.property⟩,fun _ => rfl,fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem stageGeneratorCorner_entry {s t : Finset C} (h : s ⊆ t) (a : GeneratorRing (finiteFullAdjoint d s))
    (i j : finiteFullSubcategory s) :
    generatorHom (finiteFullAdjoint d t) (stageGeneratorCorner d h a) (finiteStageObjectEmbedding h i) (finiteStageObjectEmbedding h j)=
      (finiteStageTransition h).map (generatorHom (finiteFullAdjoint d s) a i j) := by
  let d₀ := finiteFullAdjoint d s
  let d₁ := finiteFullAdjoint d t
  let F := finiteStageTransition h
  let e := finiteStageObjectEmbedding h
  let I := stageGeneratorInclusion h
  let J := d₁.matrixAdjoint I
  change (J≫F.mapMat_.map (generatorHom d₀ a)≫I) (e i) (e j)=_
  dsimp only [J,d₁,I]
  rw [stageGeneratorInclusion_adjoint]
  change ∑ k : finiteFullSubcategory s, (if he : e i=e k then eqToHom he else 0)≫
    (∑ l : finiteFullSubcategory s, F.map (generatorHom d₀ a k l)≫I l (e j))=_
  rw [Finset.sum_eq_single i]
  · have hi : (if he : e i=e i then eqToHom he else (0 : e i ⟶ e i))=𝟙 _ := by simp
    rw [hi,Category.id_comp]
    rw [Finset.sum_eq_single j]
    · have hj : I j (e j)=𝟙 _ := by
        change (if he : e j=e j then eqToHom he else (0 : e j ⟶ e j))=𝟙 _
        simp
      rw [hj]
      change F.map (generatorHom d₀ a i j)≫𝟙 (e j)=F.map (generatorHom d₀ a i j)
      exact Category.comp_id _
    · intro l _ hl
      have hn : e l≠e j := fun he => hl (e.injective he)
      change F.map (generatorHom d₀ a i l)≫(if he : e l=e j then eqToHom he else 0)=0
      rw [dite_eq_right hn,comp_zero]
    · simp
  · intro k _ hk
    have hn : e i≠e k := fun he => hk (e.injective he).symm
    simp [hn]
  · simp

end Novikov
