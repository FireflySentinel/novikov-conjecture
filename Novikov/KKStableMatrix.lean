module

public import Novikov.KKTwistedCorner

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

omit [IsTopologicalGroup G] in
theorem twistedCorner_apply (p : ι) (a : CrossedProduct X.alg.action) (g : G) :
    twistedCorner V X b p a g =
      (innerIso V X g).symm ((basisFamily V X b).includeEntry p p (a g)) := rfl

end Novikov.KK
