module

public import NovikovDefinitions.CrossedProduct

@[expose] public section

noncomputable section

open Bost Filter
open scoped ZeroAtInfty Topology

namespace Novikov

universe u v

variable {G : Type u} [Group G] (H : Subgroup G)

def DiscreteCosets : Type u := G ⧸ H

instance : TopologicalSpace (DiscreteCosets H) := ⊥

instance : DiscreteTopology (DiscreteCosets H) := ⟨rfl⟩

local instance : DecidableEq (DiscreteCosets H) := Classical.decEq _

instance : MulAction G (DiscreteCosets H) := inferInstanceAs (MulAction G (G ⧸ H))

def coset (g : G) : DiscreteCosets H := (g : G ⧸ H)

def representative (q : DiscreteCosets H) : G := by
  classical
  exact if q = coset H 1 then 1 else (show G ⧸ H from q).out

def cocycle (g : G) (q : DiscreteCosets H) : H :=
  ⟨(representative H (g • q))⁻¹ * g * representative H q, by
    have hr (q : DiscreteCosets H) : coset H (representative H q) = q := by
      unfold representative
      split_ifs with h
      · exact h.symm
      · exact QuotientGroup.out_eq' (show G ⧸ H from q)
    rw [mul_assoc]
    apply QuotientGroup.eq.mp
    change coset H (representative H (g • q)) = coset H (g * representative H q)
    change coset H (representative H (g • q)) = g • coset H (representative H q)
    rw [hr,hr]⟩

variable {A : Type v} [NonUnitalCStarAlgebra A]

abbrev InducedAlgebra := C₀(DiscreteCosets H, A)

variable (β : IsometricAction ℂ H A)

def translateInduced (g : G) (f : InducedAlgebra H (A := A)) :
    InducedAlgebra H (A := A) where
  toFun q := β (cocycle H g (g⁻¹ • q)) (f (g⁻¹ • q))
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [β.norm_toMonoidHom]
    have h : Function.Injective (fun q : DiscreteCosets H => g⁻¹ • q) :=
      (MulAction.toPerm g⁻¹).injective
    rw [cocompact_eq_cofinite] at *
    have hf := tendsto_zero_iff_norm_tendsto_zero.mp f.zero_at_infty'
    rw [cocompact_eq_cofinite] at hf
    exact hf.comp h.tendsto_cofinite

def inducedAction : IsometricAction ℂ G (InducedAlgebra H (A := A)) := by
  have h₁ (f : InducedAlgebra H (A := A)) : translateInduced H β 1 f=f := by
    ext q
    change β (cocycle H 1 ((1:G)⁻¹ • q)) (f ((1:G)⁻¹ • q))=f q
    rw [inv_one,one_smul]
    have hc : cocycle H 1 q=1 := by
      apply Subtype.ext
      change (representative H (1 • q))⁻¹ * 1 * representative H q = 1
      rw [one_smul,mul_one,inv_mul_cancel]
    rw [hc]
    change β.toMonoidHom 1 (f q)=f q
    rw [map_one]
    rfl
  have h₂ (g k : G) (f : InducedAlgebra H (A := A)) :
      translateInduced H β (g*k) f=translateInduced H β g (translateInduced H β k f) := by
    have hc (g k : G) (q : DiscreteCosets H) :
        cocycle H (g*k) q = cocycle H g (k • q) * cocycle H k q := by
      apply Subtype.ext
      change (representative H ((g*k) • q))⁻¹ * (g*k) * representative H q =
        ((representative H (g • (k • q)))⁻¹ * g * representative H (k • q)) *
          ((representative H (k • q))⁻¹ * k * representative H q)
      rw [mul_smul]
      group
    ext q
    change β (cocycle H (g*k) ((g*k)⁻¹ • q)) (f ((g*k)⁻¹ • q)) =
      β (cocycle H g (g⁻¹ • q)) (β (cocycle H k (k⁻¹ • (g⁻¹ • q))) (f (k⁻¹ • (g⁻¹ • q))))
    simp only [mul_inv_rev,mul_smul,hc,smul_inv_smul]
    rw [map_mul]
    rfl
  let e (g : G) : InducedAlgebra H (A := A) ≃+* InducedAlgebra H (A := A) :=
    { toFun := translateInduced H β g
      invFun := translateInduced H β g⁻¹
      left_inv f := by rw [← h₂,inv_mul_cancel,h₁]
      right_inv f := by rw [← h₂,mul_inv_cancel,h₁]
      map_mul' f h := by
        ext q
        exact map_mul (β (cocycle H g (g⁻¹ • q))) (f _) (h _)
      map_add' f h := by
        ext q
        exact map_add (β (cocycle H g (g⁻¹ • q))) (f _) (h _) }
  have hn (g : G) (f : InducedAlgebra H (A := A)) :
      ‖translateInduced H β g f‖ ≤ ‖f‖ := by
    apply (BoundedContinuousFunction.norm_le (f := (translateInduced H β g f).toBCF) (norm_nonneg f)).2
    intro q
    change ‖β (cocycle H g (g⁻¹ • q)) (f (g⁻¹ • q))‖ ≤ ‖f‖
    rw [β.norm_toMonoidHom]
    exact f.toBCF.norm_coe_le_norm _
  have he (g : G) (f : InducedAlgebra H (A := A)) : ‖translateInduced H β g f‖=‖f‖ := by
    apply le_antisymm (hn g f)
    have hh := hn g⁻¹ (translateInduced H β g f)
    rwa [← h₂,inv_mul_cancel,h₁] at hh
  exact
    { toMonoidHom :=
        { toFun := e
          map_one' := by
            ext f q
            exact congrArg (fun x : InducedAlgebra H (A := A) => x q) (h₁ f)
          map_mul' g k := by
            ext f q
            exact congrArg (fun x : InducedAlgebra H (A := A) => x q) (h₂ g k f) }
      norm_toMonoidHom := he
      smul_toMonoidHom g c f := by
        ext q
        exact β.smul_toMonoidHom _ _ _ }

def translateInducedEquiv (g : G) :
    InducedAlgebra H (A := A) ≃+* InducedAlgebra H (A := A) :=
  (inducedAction H β).toMonoidHom g

instance [β.PreservesStar] : (inducedAction H β).PreservesStar where
  map_star g f := by
    ext q
    exact IsometricAction.PreservesStar.map_star (α := β) _ _

end Novikov
