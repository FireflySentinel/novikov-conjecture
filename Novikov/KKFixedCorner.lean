module

public import Novikov.KKStableMatrix
public import Bost.Criterion.Haar.FixedCorner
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


local notation "M" => hilb (𝕜:=ℂ) X.alg.carrier V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact E
local notation "P" => actionCLM (trivialV V) X
local notation "S" => actionCLM V X
local notation "R" => unitaryCLM V X

variable {ι : Type*} (b : HilbertBasis ι ℂ V.H)

theorem fixedCorner_coeff (hV : ∀ g,V.U g V.unit=V.unit) (p : ι) (hp : b p=V.unit)
    (g : G) (a : X.alg.carrier) :
    (Bost.Criterion.Haar.cornerHom V X hV).toHom a =
      (innerIso V X g).symm ((basisFamily V X b).includeEntry p p a) := by
  have hh := basis_corner V X b hV p hp g a
  have h := congrArg ((innerIso V X g).symm) hh
  exact ((innerIso V X g).symm_apply_apply _).symm.trans h

local instance fixedCrossedStarRing : StarRing (representative (stabilization V X)) :=
  @crossedStarRing K G _ (stableCompactCStar V X) (compactAction E) (twistedPreservesStar V X)

theorem fixedCorner_crossed (hV : ∀ g,V.U g V.unit=V.unit) (p : ι) (hp : b p=V.unit) :
    crossedMap (stabilizationCorner V X hV) = twistedCorner V X b p := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply CrossedProduct.ext
  intro g
  have h := (fixedCorner_coeff V X b hV p hp g (a g)).trans (twistedCorner_apply V X b p a g).symm
  exact h

theorem F0_fixed_iso (hV : ∀ g,V.U g V.unit=V.unit) :
    IsIso ((F0 (G:=G)).map (stabilizationCorner V X hV)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  obtain ⟨s,b,p,hp⟩ := exists_pointed_basis V
  change Function.Bijective (reducedRationalWittMap (crossedMap (stabilizationCorner V X hV)))
  rw [fixedCorner_crossed V X b hV p hp]
  exact (twistedCornerData V X b p).property

end Novikov.KK
