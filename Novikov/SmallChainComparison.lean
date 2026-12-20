module

public import Novikov.SmallChainComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u v

attribute [local implicit_reducible] ShortComplex.moduleCatLeftHomologyData

lemma shortComplexHomologyClass_eq_iff_boundary (S : ShortComplex (ModuleCat.{u} ℚ))
    (z w : LinearMap.ker S.g.hom) :
    shortComplexHomologyClass S z = shortComplexHomologyClass S w ↔
      ∃ c : S.X₁, S.f c = z.1-w.1 := by
  change S.moduleCatHomologyIso.toLinearEquiv.symm (Submodule.Quotient.mk z) =
      S.moduleCatHomologyIso.toLinearEquiv.symm (Submodule.Quotient.mk w) ↔ _
  rw [S.moduleCatHomologyIso.toLinearEquiv.symm.injective.eq_iff,Submodule.Quotient.eq]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  · rintro ⟨c,hc⟩
    exact ⟨c,Subtype.ext hc⟩

lemma shortComplexHomologyClass_zero_iff_boundary (S : ShortComplex (ModuleCat.{u} ℚ))
    (z : LinearMap.ker S.g.hom) :
    shortComplexHomologyClass S z = 0 ↔ ∃ c : S.X₁, S.f c = z.1 := by
  rw [←map_zero (shortComplexHomologyClass S),shortComplexHomologyClass_eq_iff_boundary]
  simp

theorem shortComplex_quasiIso_of_cycle_lift {S T : ShortComplex (ModuleCat.{u} ℚ)} (f : S ⟶ T)
    (hs : ∀ z : LinearMap.ker T.g.hom, ∃ a : LinearMap.ker S.g.hom, ∃ b : T.X₁,
      T.f b = z.1-(f.τ₂ a.1))
    (hi : ∀ z : LinearMap.ker S.g.hom, (∃ b : T.X₁, T.f b = f.τ₂ z.1) → ∃ a : S.X₁, S.f a = z.1) :
    ShortComplex.QuasiIso f := by
  rw [ShortComplex.quasiIso_iff,ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    have hz (a : S.homology) (ha : (homologyMap f).hom a = 0) : a=0 := by
      obtain ⟨z,rfl⟩ := shortComplexHomologyClass_surjective S a
      rw [shortComplexHomologyClass_natural,shortComplexHomologyClass_zero_iff_boundary] at ha
      exact (shortComplexHomologyClass_zero_iff_boundary S z).mpr (hi z ha)
    apply sub_eq_zero.mp (hz (a-b) (by rw [map_sub]; exact sub_eq_zero.mpr hab))
  · intro a
    obtain ⟨z,rfl⟩ := shortComplexHomologyClass_surjective T a
    obtain ⟨w,b,hb⟩ := hs z
    refine ⟨shortComplexHomologyClass S w,?_⟩
    change (homologyMap f).hom (shortComplexHomologyClass S w) = shortComplexHomologyClass T z
    rw [shortComplexHomologyClass_natural,eq_comm,shortComplexHomologyClass_eq_iff_boundary]
    exact ⟨b,hb⟩

lemma freeSingularSubdivisionIterate_d (X : TopCat.{u}) (n k : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    (freeSimplicialComplex (TopCat.toSSet.obj X)).d n (n-1) (singularSubdivisionIterate X n k c) =
      singularSubdivisionIterate X (n-1) k ((freeSimplicialComplex (TopCat.toSSet.obj X)).d n (n-1) c) := by
  cases n with
  | zero =>
    have he : (freeSimplicialComplex (TopCat.toSSet.obj X)).d 0 0 = 0 :=
      (freeSimplicialComplex (TopCat.toSSet.obj X)).shape _ _ (by simp)
    rw [he]
    change (0 : freeSimplicialChain (TopCat.toSSet.obj X) 0 →ₗ[ℚ] freeSimplicialChain (TopCat.toSSet.obj X) 0)
      (singularSubdivisionIterate X 0 k c) = singularSubdivisionIterate X 0 k
        ((0 : freeSimplicialChain (TopCat.toSSet.obj X) 0 →ₗ[ℚ] freeSimplicialChain (TopCat.toSSet.obj X) 0) c)
    rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  | succ n =>
    rw [Nat.succ_sub_one,freeSimplicialComplex_d]
    exact singularSubdivisionIterate_boundary X n k c

lemma freeSingularSubdivisionCorrection_d_of_cycle (X : TopCat.{u}) (n k : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n)
    (hc : (freeSimplicialComplex (TopCat.toSSet.obj X)).d n (n-1) c = 0) :
    freeSimplicialBoundary (TopCat.toSSet.obj X) n (singularSubdivisionCorrection X n k c) =
      singularSubdivisionIterate X n k c - c := by
  cases n with
  | zero => rw [singularSubdivisionCorrection_zero,map_zero,singularSubdivisionIterate_degree_zero,sub_self]
  | succ n =>
    rw [Nat.succ_sub_one,freeSimplicialComplex_d] at hc
    exact singularSubdivisionCorrection_boundary_of_cycle X n k c hc

variable {X : TopCat.{u}} {ι : Type v}

lemma smallSingularComplex_d_generic (U : ι → Set X) (n : ℕ) (c : smallSingularSubmodule U n) :
    ((smallSingularComplex U).d n (n-1) c).1 =
      (freeSimplicialComplex (TopCat.toSSet.obj X)).d n (n-1) c.1 := by
  cases n with
  | zero =>
    have h₁ : (smallSingularComplex U).d 0 0 = 0 := (smallSingularComplex U).shape _ _ (by simp)
    have h₂ : (freeSimplicialComplex (TopCat.toSSet.obj X)).d 0 0 = 0 :=
      (freeSimplicialComplex (TopCat.toSSet.obj X)).shape _ _ (by simp)
    rw [h₁,h₂]
    change ((0 : smallSingularSubmodule U 0 →ₗ[ℚ] smallSingularSubmodule U 0) c).1 =
      (0 : freeSimplicialChain (TopCat.toSSet.obj X) 0 →ₗ[ℚ] freeSimplicialChain (TopCat.toSSet.obj X) 0) c.1
    rw [LinearMap.zero_apply,LinearMap.zero_apply]
    rfl
  | succ n =>
    rw [Nat.succ_sub_one,smallSingularComplex_d,freeSimplicialComplex_d]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem smallSingularInclusion_quasiIso (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hc : (Set.univ : Set X) ⊆ ⋃ i, U i) : QuasiIso (smallSingularInclusion U) := by
  rw [_root_.quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff' _ (n+1) n (n-1) (by simp) (by cases n <;> simp)]
  apply shortComplex_quasiIso_of_cycle_lift
  · intro z
    let c : freeSimplicialChain (TopCat.toSSet.obj X) n := z.1
    have hz : (freeSimplicialComplex (TopCat.toSSet.obj X)).d n (n-1) c = 0 := z.2
    obtain ⟨K,hK⟩ := singularSubdivisionIterate_small_chain U hU hc n c
    let a : smallSingularSubmodule U n := ⟨singularSubdivisionIterate X n K c,
      (mem_smallSingularSubmodule U n _).mpr (hK K le_rfl)⟩
    have ha : (smallSingularComplex U).d n (n-1) a = 0 := by
      apply Subtype.ext
      rw [smallSingularComplex_d_generic]
      change (freeSimplicialComplex (TopCat.toSSet.obj X)).d n (n-1)
        (singularSubdivisionIterate X n K c) = 0
      rw [freeSingularSubdivisionIterate_d,hz,map_zero]
    refine ⟨⟨a,ha⟩,-singularSubdivisionCorrection X n K c,?_⟩
    change (freeSimplicialComplex (TopCat.toSSet.obj X)).d (n+1) n
      (-singularSubdivisionCorrection X n K c) = c-a.1
    rw [freeSimplicialComplex_d,map_neg]
    change -freeSimplicialBoundary (TopCat.toSSet.obj X) n (singularSubdivisionCorrection X n K c) = c-a.1
    rw [freeSingularSubdivisionCorrection_d_of_cycle X n K c hz]
    change -(singularSubdivisionIterate X n K c-c) = c-singularSubdivisionIterate X n K c
    abel
  · intro z hz
    obtain ⟨c,hc'⟩ := hz
    let a : smallSingularSubmodule U n := z.1
    have hz' : (smallSingularComplex U).d n (n-1) a = 0 := z.2
    have ha : (freeSimplicialComplex (TopCat.toSSet.obj X)).d n (n-1) a.1 = 0 := by
      rw [←smallSingularComplex_d_generic,hz']
      rfl
    change (freeSimplicialComplex (TopCat.toSSet.obj X)).d (n+1) n c = a.1 at hc'
    obtain ⟨K,hK⟩ := singularSubdivisionIterate_small_chain U hU hc (n+1) c
    have hsmall : singularSubdivisionIterate X (n+1) K c - singularSubdivisionCorrection X n K a.1 ∈
        smallSingularSubmodule U (n+1) :=
      Submodule.sub_mem _ ((mem_smallSingularSubmodule U (n+1) _).mpr (hK K le_rfl))
        (singularSubdivisionCorrection_small U n K a.1 a.2)
    refine ⟨⟨_,hsmall⟩,?_⟩
    apply Subtype.ext
    simp only [shortComplexFunctor'_obj_f,smallSingularComplex_d]
    change freeSimplicialBoundary (TopCat.toSSet.obj X) n
      (singularSubdivisionIterate X (n+1) K c - singularSubdivisionCorrection X n K a.1) = a.1
    have hd : freeSimplicialBoundary (TopCat.toSSet.obj X) n c = a.1 := by
      rw [freeSimplicialComplex_d] at hc'
      exact hc'
    rw [map_sub,singularSubdivisionIterate_boundary,freeSingularSubdivisionCorrection_d_of_cycle X n K a.1 ha,hd]
    abel

end Novikov
