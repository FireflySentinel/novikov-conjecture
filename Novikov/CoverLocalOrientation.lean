module

public import Novikov.CoverCompactLift
public import Novikov.CompactSupportCap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Topology
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G] {X : TopCat.{u}} (f : X ⟶ classifyingSpace G)

abbrev coverSheet (a : ClassifyingCover f) :=
  (classifyingCover_isCoveringMap f).isLocalHomeomorph.localInverseAt a

def coverBaseSimplexLiftLocal (a : ClassifyingCover f) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (hs : singularSimplexRange X n s ⊆ (coverSheet f a).source) : coverSimplex f n := by
  let t := X.toSSetObjEquiv (op ⦋n⦌) s
  exact (classifyingCoverTop f).toSSetObjEquiv (op ⦋n⦌) |>.symm
    ⟨(coverSheet f a) ∘ t, (coverSheet f a).continuousOn.comp_continuous t.continuous (fun x=>hs ⟨x,rfl⟩)⟩

theorem coverBaseSimplexLiftLocal_projection (a : ClassifyingCover f) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (hs : singularSimplexRange X n s ⊆ (coverSheet f a).source) :
    (classifyingCoverSingularProjection f).app _ (coverBaseSimplexLiftLocal f a n s hs)=s := by
  apply (X.toSSetObjEquiv (op ⦋n⦌)).injective
  ext t
  change classifyingCoverFirst f ((coverSheet f a) (X.toSSetObjEquiv _ s t)) = X.toSSetObjEquiv _ s t
  exact (classifyingCover_isCoveringMap f).isLocalHomeomorph.apply_localInverseAt_of_mem (hs ⟨t,rfl⟩)

theorem coverBaseSimplexLiftLocal_hit (a : ClassifyingCover f) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) (hs : singularSimplexRange X n s ⊆ (coverSheet f a).source)
    (ha : classifyingCoverFirst f a∈singularSimplexRange X n s) :
    coverSimplexHit f {a} n (coverBaseSimplexLiftLocal f a n s hs) := by
  obtain ⟨t,ht⟩ := ha
  refine ⟨a,⟨t,?_⟩,rfl⟩
  change (coverSheet f a) (X.toSSetObjEquiv _ s t) = a
  rw [ht]
  exact (classifyingCover_isCoveringMap f).isLocalHomeomorph.localInverseAt_apply_self

theorem coverBaseSimplexLiftLocal_unique (a : ClassifyingCover f) (n : ℕ)
    (s : coverSimplex f n)
    (hs : singularSimplexRange X n ((classifyingCoverSingularProjection f).app _ s) ⊆ (coverSheet f a).source)
    (ha : coverSimplexHit f {a} n s) :
    coverBaseSimplexLiftLocal f a n ((classifyingCoverSingularProjection f).app _ s) hs=s := by
  let x := (classifyingCoverSingularProjection f).app _ s
  let t := (classifyingCoverTop f).toSSetObjEquiv (op ⦋n⦌) s
  let u := (classifyingCoverTop f).toSSetObjEquiv (op ⦋n⦌) (coverBaseSimplexLiftLocal f a n x hs)
  obtain ⟨b,⟨v,hv⟩,hb⟩ := ha
  have hb' : b=a := hb
  have tv : t v=a := hv.trans hb'
  have uv : u v=a := by
    change (coverSheet f a) (classifyingCoverFirst f (t v))=a
    rw [tv]
    exact (classifyingCover_isCoveringMap f).isLocalHomeomorph.localInverseAt_apply_self
  have hp : (fun y=>classifyingCoverFirst f (u y)) = fun y=>classifyingCoverFirst f (t y) := by
    funext y
    have he := congrArg (fun w => X.toSSetObjEquiv (op ⦋n⦌) w y)
      (coverBaseSimplexLiftLocal_projection f a n x hs)
    exact he
  have hut := (classifyingCover_isCoveringMap f).eq_of_comp_eq u.continuous t.continuous hp v (uv.trans tv.symm)
  exact ((classifyingCoverTop f).toSSetObjEquiv _).injective (ContinuousMap.ext (fun y=>congrFun hut y))

theorem coverBaseSimplexLiftLocal_range (a : ClassifyingCover f) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) (hs : singularSimplexRange X n s ⊆ (coverSheet f a).source) :
    singularSimplexRange (classifyingCoverTop f) n (coverBaseSimplexLiftLocal f a n s hs) ⊆
      (coverSheet f a).target := by
  rintro _ ⟨v,rfl⟩
  exact (coverSheet f a).map_source (hs ⟨v,rfl⟩)

theorem coverSimplex_hit_face_projection (a : ClassifyingCover f) (n : ℕ)
    (s : coverSimplex f (n+1))
    (hs : singularSimplexRange X (n+1) ((classifyingCoverSingularProjection f).app _ s) ⊆ (coverSheet f a).source)
    (ha : coverSimplexHit f {a} (n+1) s) (i : Fin (n+2))
    (hi : classifyingCoverFirst f a∈singularSimplexRange X n
      ((TopCat.toSSet.obj X).δ i ((classifyingCoverSingularProjection f).app _ s))) :
    coverSimplexHit f {a} n ((classifyingCoverSingular f).δ i s) := by
  have hsheet := coverBaseSimplexLiftLocal_range f a (n+1) ((classifyingCoverSingularProjection f).app _ s) hs
  rw [coverBaseSimplexLiftLocal_unique f a (n+1) s hs ha] at hsheet
  obtain ⟨v,hv⟩ := hi
  let t := (classifyingCoverTop f).toSSetObjEquiv (op ⦋n⦌) ((classifyingCoverSingular f).δ i s)
  have htv : classifyingCoverFirst f (t v)=classifyingCoverFirst f a := by
    rw [← SSet.δ_naturality_apply] at hv
    exact hv
  have htar : t v∈(coverSheet f a).target :=
    hsheet ((singularSimplex_face_range_subset _ n s i) ⟨v,rfl⟩)
  have hv' : t v=a := (classifyingCover_isCoveringMap f).isLocalHomeomorph.injOn_localInverseAt_target
    htar (classifyingCover_isCoveringMap f).isLocalHomeomorph.self_mem_localInverseAt_target htv
  exact ⟨a,⟨v,hv'⟩,rfl⟩

end Novikov
