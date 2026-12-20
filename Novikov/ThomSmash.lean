module

public import Novikov.GoodSimplex

@[expose] public section

noncomputable section

open Topology

namespace Novikov.ThomSpace

variable {q k : ℕ} {Y Y' T : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace T]

def smash (z : ThomSpace q k PUnit) (y : Y) : ThomSpace q k Y :=
  map (ContinuousMap.const PUnit y) z

theorem map_smash (g : C(Y, Y')) (z : ThomSpace q k PUnit) (y : Y) :
    map g (smash z y) = smash z (g y) := by
  induction z using Quotient.ind with
  | _ a => rcases a with p | u <;> rfl

theorem continuous_smash_comp [LocallyCompactSpace T] (τ : C(T, Y)) :
    Continuous fun p : ThomSpace q k PUnit × T => smash p.1 (τ p.2) := by
  refine (isQuotientMap_quotient_mk' (s := thomSetoid q k PUnit)).continuous_lift_prod_left ?_
  have h₁ : Continuous fun p : (ThomFrame q k × PUnit) × T =>
      (mk (.inl (p.1.1, τ p.2)) : ThomSpace q k Y) :=
    continuous_quotient_mk'.comp (continuous_inl.comp
      ((continuous_fst.comp continuous_fst).prodMk (τ.continuous.comp continuous_snd)))
  have h₂ : Continuous fun _ : Unit × T => (mk (.inr ()) : ThomSpace q k Y) := continuous_const
  refine ((h₁.sumElim h₂).comp (Homeomorph.sumProdDistrib).continuous).congr fun p => ?_
  obtain ⟨a | u, t⟩ := p <;> rfl

def smashSimplex [LocallyCompactSpace T] (s : C(T, ThomSpace q k PUnit × Y)) :
    C(T, ThomSpace q k Y) :=
  ⟨fun x => smash (s x).1 (s x).2,
    (continuous_smash_comp (ContinuousMap.snd.comp s)).comp
      ((continuous_fst.comp s.continuous).prodMk continuous_id)⟩

end Novikov.ThomSpace
