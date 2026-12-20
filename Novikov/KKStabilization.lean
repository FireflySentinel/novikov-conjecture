module

public import Novikov.KKFixedCorner
public import Bost.Criterion.Haar.RankInclusion
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

@[expose] public section

noncomputable section

open scoped Classical
open ContinuousLinearMap
open CategoryTheory Bost Bost.KK Bost.Criterion Bost.Criterion.Universal
open Bost.Criterion.Haar Bost.Analytic Bost.Statement

namespace Novikov.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (V : GHilbertSpace ℂ G) (X : Obj.{u} ℂ G)


variable {ι : Type*} (b : HilbertBasis ι ℂ V.H)

variable (W : GHilbertSpace ℂ G)
  {κ : Type*} (c : HilbertBasis κ ℂ W.H)
  (f : EquivHom (stabilization V X) (stabilization W X))

local notation "crossedInclusion" =>
  crossedMap (X := stabilization V X) (Y := stabilization W X) f

local instance sourceCrossedStarRing : StarRing (representative (stabilization V X)) :=
  @crossedStarRing (compact (stabilizationModule V X)) G _ (stableCompactCStar V X)
    (compactAction (stabilizationModule V X)) (twistedPreservesStar V X)

local instance targetCrossedStarRing : StarRing (representative (stabilization W X)) :=
  @crossedStarRing (compact (stabilizationModule W X)) G _ (stableCompactCStar W X)
    (compactAction (stabilizationModule W X)) (twistedPreservesStar W X)

theorem inclusion_crossed (p : ι) (q : κ)
    (i : V.H →ₗᵢ[ℂ] W.H) (hi : ∀ g x,i (V.U g x)=W.U g (i x))
    (hf : ∀ x y a b, f.toHom (tensorRank V X x y a b)=tensorRank W X (i x) (i y) a b)
    (h : i (b p)=c q) :
    (crossedInclusion).comp (twistedCorner V X b p) = twistedCorner W X c q := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply CrossedProduct.ext
  intro g
  have hd := intertwine_entry V W X b p c q f i hi hf h g (a g)
  have hb := congrArg f.toHom (twistedCorner_apply V X b p a g)
  have hc := twistedCorner_apply W X c q a g
  have he := hb.trans (hd.trans hc.symm)
  exact he

private theorem bijective_of_corner_comp {A B D : Type*}
    [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
    [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]
    (a : {g : A →⋆ₙₐ[ℂ] B // Function.Bijective (reducedRationalWittMap g)})
    (b : {g : A →⋆ₙₐ[ℂ] D // Function.Bijective (reducedRationalWittMap g)})
    (g : B →⋆ₙₐ[ℂ] D) (h : g.comp a.val = b.val) :
    Function.Bijective (reducedRationalWittMap g) := by
  have hb : Function.Bijective ((reducedRationalWittMap g).comp (reducedRationalWittMap a.val)) := by
    rw [← reducedRationalWittMap_comp, h]
    exact b.property
  refine ⟨?_, Function.Surjective.of_comp hb.2⟩
  intro x y hxy
  obtain ⟨s,rfl⟩ := a.property.2 x
  obtain ⟨t,rfl⟩ := a.property.2 y
  exact congrArg (reducedRationalWittMap a.val) (hb.1 hxy)

theorem F0_inclusion_iso (h : IsCorner V W X f) :
    IsIso ((F0 (G:=G)).map (X:=stabilization V X) (Y:=stabilization W X) f) := by
  obtain ⟨i,hi,hf⟩ := h
  obtain ⟨s,b,p,_⟩ := exists_pointed_basis V
  let W' : GHilbertSpace ℂ G := {W with unit:=i (b p),norm_unit:=by rw [i.norm_map,b.orthonormal.1 p]}
  obtain ⟨t,c,q,hq⟩ := exists_pointed_basis W'
  let c' : HilbertBasis t ℂ W.H := c
  have he := inclusion_crossed V X b W c' f p q i hi hf hq.symm
  have hb := bijective_of_corner_comp (twistedCornerData V X b p) (twistedCornerData W X c' q)
    crossedInclusion he
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact hb

theorem F0_stable : Stable (F0 (G:=G)) :=
  ⟨F0_fixed_iso,fun V W X f h=>F0_inclusion_iso V X W f h⟩

end Novikov.KK
