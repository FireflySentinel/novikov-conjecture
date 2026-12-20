module

public import Novikov.KKFunctor
public import Novikov.CrossedProduct.ExteriorEquivalence
public import Bost.Criterion.Haar.Inner

@[expose] public section

noncomputable section

open scoped Classical
open ContinuousLinearMap
open CategoryTheory Bost Bost.KK Bost.Criterion Bost.Criterion.Universal
open Bost.Criterion.Haar Bost.Analytic Bost.Statement

namespace Novikov.KK

@[instance_reducible] def crossedStarRing {D H : Type*} [Group H] [NonUnitalCStarAlgebra D]
    (α : IsometricAction ℂ H D) (hα : α.PreservesStar) : StarRing (CrossedProduct α) := by
  letI := hα
  infer_instance

private theorem conjugation_identity {T : Type*} [Semigroup T] (p r s a si pi : T)
    (h₁ : p*r=s) (h₂ : si*r=pi) :
    (s*a*si)*r=p*(r*a)*pi := by
  rw [mul_assoc (s*a) si r,h₂,← h₁,mul_assoc p r a]

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (V : GHilbertSpace ℂ G) (X : Obj.{u} ℂ G)


local notation "M" => hilb (𝕜:=ℂ) X.alg.carrier V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact E
local notation "P" => actionCLM (trivialV V) X
local notation "S" => actionCLM V X
local notation "R" => unitaryCLM V X

instance stableCompactCStar : NonUnitalCStarAlgebra K :=
  coefficientCStar (stabilization V X)

instance twistedPreservesStar : (compactAction E).PreservesStar where
  map_star g a := Subtype.ext (Subtype.ext
    (((E).translate_isAdjoint g ((M).isAdjoint_star a.val)).unique
      ((M).isAdjoint_star ((E).translate g a.val))))

instance plainPreservesStar : (plainAction V X).PreservesStar where
  map_star g a := Subtype.ext (Subtype.ext
    (((stabilizationModule (trivialV V) X).translate_isAdjoint g ((M).isAdjoint_star a.val)).unique
      ((M).isAdjoint_star ((stabilizationModule (trivialV V) X).translate g a.val))))

omit [IsTopologicalGroup G] in
theorem plain_unitary (g : G) : P g * R g = S g := by
  apply ext_tmul
  intro v b
  rw [mul_apply_eq_comp,unitary_tmul,trivial_tmul,actionCLM_tmul]

omit [IsTopologicalGroup G] in
theorem innerIso_star_val (g : G) (a : K) :
    (star (innerIso V X g⁻¹ a)).val.val = R g * (star a).val.val := by
  change (star (a.val * unitaryAdj V X g⁻¹)).val = _
  have hs := star_mul a.val (unitaryAdj V X g⁻¹)
  have hu := (unitaryAdj_star V X g⁻¹).trans (congrArg (unitaryAdj V X) (inv_inv g))
  exact congrArg Subtype.val (hs.trans (congrArg (fun z => z * star a.val) hu))

omit [IsTopologicalGroup G] in
theorem innerIso_star (g : G) (a : K) :
    innerIso V X g (compactAction E g (star a)) =
      plainAction V X g (star (innerIso V X g⁻¹ a)) := by
  have hstar := innerIso_star_val V X g a
  apply Subtype.ext
  apply Subtype.ext
  change (S g * (star a).val.val * S g⁻¹) * R g =
    P g * (star (innerIso V X g⁻¹ a)).val.val * P g⁻¹
  have hu : S g⁻¹ * R g = P g⁻¹ := by
    simpa only [mul_one,unitary_one,one_mul] using unitary_right V X g 1
  exact (conjugation_identity (P g) (R g) (S g) (star a).val.val (S g⁻¹) (P g⁻¹)
    (plain_unitary V X g) hu).trans (congrArg (fun z => P g * z * P g⁻¹) hstar.symm)

def innerExteriorChange : CrossedProduct.ExteriorChange (plainAction V X) (compactAction E) where
  coefficient := innerIso V X
  twisted_mul := inner_product V X

instance stabilizedActionStar : ((stabilization V X : Obj.{u} ℂ G).alg.action).PreservesStar :=
  twistedPreservesStar V X

def innerStarEquiv : CrossedProduct (compactAction E) ≃⋆ₐ[ℂ] CrossedProduct (plainAction V X) :=
  (innerExteriorChange V X).starAlgEquiv (innerIso_star V X)

end Novikov.KK
