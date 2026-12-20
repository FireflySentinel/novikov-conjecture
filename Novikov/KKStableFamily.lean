module

public import Novikov.KKUntwisting
public import Novikov.KKCrossedMatrix
public import Bost.Criterion.Haar.BasisDensity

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

omit [IsTopologicalGroup G] in
theorem basisFamily_star (i j : ι) (a : X.alg.carrier) :
    star ((basisFamily V X b).includeEntry i j a) =
      (basisFamily V X b).includeEntry j i (star a) := by
  apply Subtype.ext
  apply Subtype.ext
  exact ((M).isAdjoint_star (elementary V X (dir V b i) (dir V b j) a).val).unique
    (elementaryOp_adjoint V X (dir V b i) (dir V b j) a)

def localBasisFamily : Novikov.KK.MatrixFamily ℂ X.alg.carrier K ι where
  includeEntry := (basisFamily V X b).includeEntry
  extract := (basisFamily V X b).extract
  mul := (basisFamily V X b).mul
  orthogonal := (basisFamily V X b).orthogonal
  extract_entry := (basisFamily V X b).extract_entry
  extract_other := (basisFamily V X b).extract_other

omit [IsTopologicalGroup G] in
theorem localBasisFamily_spans : (localBasisFamily V X b).Spans := by
  have h := basisFamily_spans V X b
  exact h

def stabilityFamily : MatrixFamily ℂ (CrossedProduct X.alg.action)
    (CrossedProduct (plainAction V X)) ι := @crossedFamily G X.alg.carrier K ι _
  (coefficientCStar X) (stableCompactCStar V X) X.alg.action (plainAction V X)
  (localBasisFamily V X b) (basisFamily_equivariant V X b)

local instance plainCrossedStarRing : StarRing (CrossedProduct (plainAction V X)) :=
  @crossedStarRing K G _ (stableCompactCStar V X) (plainAction V X) (plainPreservesStar V X)

omit [IsTopologicalGroup G] in
theorem stabilityFamily_star (i j : ι) (a : CrossedProduct X.alg.action) :
    star ((stabilityFamily V X b).includeEntry i j a) =
      (stabilityFamily V X b).includeEntry j i (star a) := by
  have h := @crossedFamily_star G X.alg.carrier K ι _
    (coefficientCStar X) (stableCompactCStar V X) X.alg.action (plainAction V X)
    (localBasisFamily V X b) (basisFamily_equivariant V X b) X.admissible.1
    (plainPreservesStar V X) (basisFamily_star V X b) i j a
  exact h

end Novikov.KK
