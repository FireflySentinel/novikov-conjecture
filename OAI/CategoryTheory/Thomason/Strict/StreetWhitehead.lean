module

public import OAI.CategoryTheory.Thomason.Gray.GraySingularPathComparison
public import OAI.CategoryTheory.Thomason.Simplicial.ConstructedExtensionLocalizer
public import OAI.CategoryTheory.Thomason.Simplicial.FiniteRelativeRealizationLifting
public import OAI.CategoryTheory.Thomason.Simplicial.FixedInternalPathMaps
public import OAI.CategoryTheory.Thomason.Simplicial.KanBaseChangeExhaustion
public import OAI.CategoryTheory.Thomason.Simplicial.SingularAcyclicFibers
public import OAI.CategoryTheory.Thomason.Strict.StrictPosetWeakEquivalences

@[expose] public section

namespace OAI

section

namespace Thomason.Construction.SubdivisionBarycentric

open CategoryTheory Convexity PartialOrder

noncomputable section

theorem comparable_face_weights (n : ℕ) (A B : Faces n)
    (h : A ≤ B ∨ B ≤ A) (i j : Fin (n+1))
    (hi : ULift.up i ∈ A.finset) (hj : ULift.up j ∉ A.finset) :
    (face n B).weights j ≤ (face n B).weights i := by
  classical
  rcases h with h | h
  · have hiB : ULift.up i ∈ B.finset := h hi
    rw [face_weight n B i, ite_eq_left hiB, face_weight n B j]
    split_ifs
    · exact le_rfl
    · positivity
  · have hjB : ULift.up j ∉ B.finset := fun hB => hj (h hB)
    rw [face_weight n B j, ite_eq_right hjB]
    exact (face n B).nonneg i

theorem positive_face_strict_cut (n : ℕ)
    (z : SSet.toTop.obj (nerve (Faces n))) (A : Faces n)
    (hA : 0 < (PosetGeometry.coordinates (Faces n) z).weights A)
    (i j : Fin (n+1)) (hi : ULift.up i ∈ A.finset) (hj : ULift.up j ∉ A.finset) :
    (point n z).weights j < (point n z).weights i := by
  classical
  let := Fintype.ofFinite (Faces n)
  have hchain := PosetGeometry.coordinates_chainSupported z
  have hm (B : Faces n) :
      (PosetGeometry.coordinates (Faces n) z).weights B * (face n B).weights j ≤
        (PosetGeometry.coordinates (Faces n) z).weights B * (face n B).weights i := by
    by_cases hB : (PosetGeometry.coordinates (Faces n) z).weights B = 0
    · simp [hB]
    · apply mul_le_mul_of_nonneg_left _ ((PosetGeometry.coordinates (Faces n) z).nonneg B)
      apply comparable_face_weights n A B _ i j hi hj
      exact hchain A (Finsupp.mem_support_iff.mpr (ne_of_gt hA)) B
        (Finsupp.mem_support_iff.mpr hB)
  rw [point_weight, point_weight]
  apply Finset.sum_lt_sum (fun B _ => hm B)
  refine ⟨A, Finset.mem_univ A, ?_⟩
  apply mul_lt_mul_of_pos_left _ hA
  rw [face_weight n A j, ite_eq_right hj]
  exact (face_weight_pos_iff n A i).mpr hi

theorem positive_face_sorted_lower (n : ℕ)
    (z : SSet.toTop.obj (nerve (Faces n))) (A : Faces n)
    (hA : 0 < (PosetGeometry.coordinates (Faces n) z).weights A)
    (σ : Equiv.Perm (Fin (n+1)))
    (hσ : Antitone (fun i => (point n z).weights (σ i))) :
    IsLowerSet {i : Fin (n+1) | ULift.up (σ i) ∈ A.finset} := by
  intro i j hij hj
  by_contra hi
  have hcut := positive_face_strict_cut n z A hA (σ i) (σ j) hj hi
  exact (not_lt_of_ge (hσ hij)) hcut

theorem positive_face_sorted_prefix (n : ℕ)
    (z : SSet.toTop.obj (nerve (Faces n))) (A : Faces n)
    (hA : 0 < (PosetGeometry.coordinates (Faces n) z).weights A)
    (σ : Equiv.Perm (Fin (n+1)))
    (hσ : Antitone (fun i => (point n z).weights (σ i))) :
    ∃ k : Fin (n+1), ∀ i : Fin (n+1), ULift.up (σ i) ∈ A.finset ↔ i ≤ k := by
  classical
  let S := Finset.univ.filter (fun i : Fin (n+1) => ULift.up (σ i) ∈ A.finset)
  have hS : S.Nonempty := by
    obtain ⟨v, hv⟩ := A.nonempty
    refine ⟨σ.symm v.down, ?_⟩
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.apply_symm_apply, ULift.up_down] using hv
  refine ⟨S.max' hS, fun i => ?_⟩
  constructor
  · intro hi
    exact Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  · intro hi
    exact positive_face_sorted_lower n z A hA σ hσ hi
      (Finset.mem_filter.mp (Finset.max'_mem S hS)).2

end

end Thomason.Construction.SubdivisionBarycentric

end

section

namespace Thomason.Construction

open CategoryTheory MonoidalCategory
open SSet.modelCategoryQuillen
open scoped Simplicial

noncomputable section

theorem singular_path_internalHom_weak_iff {X Y : TopCat.{0}} (p : X ⟶ Y) :
    realizationWeakEquivalences ((ihom (Δ[1] : SSet.{0})).map (TopCat.toSSet.map p)) ↔
      IsWeakHomotopyEquivalence p.hom := by
  rw [← realizationWeakEquivalences.arrow_mk_iso_iff (singularPathMapArrowIso p)]
  exact (singular_map_weak_iff (continuousPathMap p)).trans (continuousPathMap_weak_iff p)

theorem weak_map_homotopy_fiber_weak {X Y : TopCat.{0}} (p : X ⟶ Y)
    (hp : IsWeakHomotopyEquivalence p.hom) (y : Y) :
    IsWeakHomotopyEquivalence (ContinuousMap.const
      {z : mappingPathSpace p // (mappingPathProjection p).hom z = y} ()) := by
  let : HomotopicalAlgebra.Fibration (TopCat.toSSet.map (mappingPathProjection p)) :=
    mappingPath_singular_fibration p
  exact singular_fibration_fiber_weak (mappingPathProjection p)
    ((mappingPathProjection_weak_iff p).mpr hp) y

namespace NormalizedSimplexIdentities

theorem streetWeak_iff_singular_realization (h : NormalizedSimplexIdentities)
    {C D : StrictOmegaCategory.{0}} (f : C ⟶ D) :
    h.streetWeakEquivalences f ↔ realizationWeakEquivalences
      (TopCat.toSSet.map (SSet.toTop.map (h.streetNerve.map f))) :=
  (singular_map_weak_iff (SSet.toTop.map (h.streetNerve.map f))).symm

theorem finiteStreetWeak_iff_singular_realization (h : NormalizedSimplexIdentities) (n : ℕ)
    {C D : StrictOmegaCategory.Truncated (n+1)} (f : C ⟶ D) :
    (realizationWeakEquivalences.inverseImage (h.finiteStreetNerve (n+1))) f ↔ realizationWeakEquivalences
      (TopCat.toSSet.map (SSet.toTop.map ((h.finiteStreetNerve (n+1)).map f))) :=
  (singular_map_weak_iff (SSet.toTop.map ((h.finiteStreetNerve (n+1)).map f))).symm

theorem streetWeak_iff_singular_path_internalHom (h : NormalizedSimplexIdentities)
    {C D : StrictOmegaCategory.{0}} (f : C ⟶ D) :
    h.streetWeakEquivalences f ↔ realizationWeakEquivalences
      ((ihom (Δ[1] : SSet.{0})).map
        (TopCat.toSSet.map (SSet.toTop.map (h.streetNerve.map f)))) :=
  (singular_path_internalHom_weak_iff (SSet.toTop.map (h.streetNerve.map f))).symm

end NormalizedSimplexIdentities

end

end Thomason.Construction

end

section

namespace Thomason.Construction.NormalizedSimplexIdentities

open CategoryTheory

noncomputable section

theorem streetWeak_iff_homotopyEquiv (h : NormalizedSimplexIdentities)
    {C D : StrictOmegaCategory.{0}} (f : C ⟶ D) :
    h.streetWeakEquivalences f ↔
      ∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj (h.streetNerve.obj C))
          (SSet.toTop.obj (h.streetNerve.obj D)),
        e.toFun = (SSet.toTop.map (h.streetNerve.map f)).hom :=
  realization_weak_iff_homotopyEquiv (h.streetNerve.map f)

theorem finiteStreetWeak_iff_homotopyEquiv (h : NormalizedSimplexIdentities) (n : ℕ)
    {C D : StrictOmegaCategory.Truncated (n+1)} (f : C ⟶ D) :
    (realizationWeakEquivalences.inverseImage (h.finiteStreetNerve (n+1))) f ↔
      ∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj ((h.finiteStreetNerve (n+1)).obj C))
          (SSet.toTop.obj ((h.finiteStreetNerve (n+1)).obj D)),
        e.toFun = (SSet.toTop.map ((h.finiteStreetNerve (n+1)).map f)).hom :=
  realization_weak_iff_homotopyEquiv ((h.finiteStreetNerve (n+1)).map f)

theorem fullInclusion_streetWeak_deformation (h : NormalizedSimplexIdentities)
    (C : StrictOmegaCategory.{0}) (S : Set C)
    (hw : h.streetWeakEquivalences (C.fullInclusion S)) :
    ∃ r : SSet.toTop.obj (h.streetNerve.obj C) ⟶
        SSet.toTop.obj (h.streetNerve.obj (C.fullOn S)),
      SSet.toTop.map (h.streetNerve.map (C.fullInclusion S)) ≫ r = 𝟙 _ ∧
      Nonempty ((r ≫ SSet.toTop.map (h.streetNerve.map (C.fullInclusion S))).hom.HomotopyRel
        (ContinuousMap.id _)
        (Set.range (SSet.toTop.map (h.streetNerve.map (C.fullInclusion S))).hom)) := by
  apply weak_mono_realization_deformation _ hw

end

end Thomason.Construction.NormalizedSimplexIdentities

end

end OAI
