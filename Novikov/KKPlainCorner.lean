module

public import Novikov.KKStableFamily
public import Novikov.KKCornerMap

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

set_option backward.isDefEq.respectTransparency false

local notation "M" => hilb (𝕜:=ℂ) X.alg.carrier V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact E
local notation "P" => actionCLM (trivialV V) X
local notation "S" => actionCLM V X
local notation "R" => unitaryCLM V X

variable {ι : Type*} (b : HilbertBasis ι ℂ V.H)

def plainCornerData (p : ι) :=
  @crossedCornerMap G X.alg.carrier K ι _
    (coefficientCStar X) (stableCompactCStar V X) X.alg.action (plainAction V X)
    (localBasisFamily V X b) (basisFamily_equivariant V X b) X.admissible.1
    (plainPreservesStar V X) (basisFamily_star V X b) p (localBasisFamily_spans V X b)

end Novikov.KK
