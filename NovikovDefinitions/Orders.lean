module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.List.Lemmas
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Real.Pi.Bounds

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot

@[expose] public section

noncomputable section
open scoped NNReal

namespace Novikov.PathCalculus

abbrev UnitTime := {t : ℝ // -1 ≤ t ∧ t < 0}

structure Path (G : Type*) where
  value : UnitTime → G
  step : ∃ cuts : Finset ℝ, ∀ (s t : UnitTime), (s : ℝ) ≤ t →
    (∀ c ∈ cuts, ¬ ((s : ℝ) < c ∧ c ≤ t)) → value s = value t

variable {G : Type*}

namespace Path

variable [Group G]

def translate (g : G) (p : Path G) : Path G where
  value := fun t => g * p.value t
  step := by
    obtain ⟨cuts, H⟩ := p.step
    exact ⟨cuts, fun s t h h' => congrArg (g * ·) (H s t h h')⟩

def append (p : Path G) (g : G) (u : ℝ≥0) : Path G where
  value := fun t => if h : (t : ℝ) + u < 0 then
    p.value ⟨(t : ℝ) + u, t.property.1.trans (le_add_of_nonneg_right u.property), h⟩
    else g
  step := by
    classical
    obtain ⟨cuts, H⟩ := p.step
    refine ⟨insert (-(u : ℝ)) (cuts.image fun c => c - u), ?_⟩
    intro s t hst hc
    split_ifs with hs ht ht
    · apply H _ _ (by simpa using hst)
      intro c hmc hsep
      exact hc (c - u) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmc))
        ⟨by linarith [hsep.1], by linarith [hsep.2]⟩
    · exact (hc (-(u : ℝ)) (Finset.mem_insert_self _ _) ⟨by linarith, by linarith⟩).elim
    · exact (hs (lt_of_le_of_lt (add_le_add_left hst _) ht)).elim
    · rfl

end Path

inductive Side where
  | x | y
  deriving DecidableEq

structure Interval (G : Type*) where
  side : Side
  length : ℝ≥0
  next : G

structure LabelledInterval (G : Type*) where
  side : Side
  length : ℝ≥0
  label : G

namespace Path

variable [Group G]

def appendOn (p : Path G) (s t : Side) (a : G) (u : ℝ≥0) : Path G :=
  if s = t then p.append a u else p

def concatenate (s : Side) (p : Path G) (l : List (LabelledInterval G)) : Path G :=
  l.foldl (fun q i => q.appendOn s i.side i.label i.length) p

end Path

variable [Group G]

def prefixes (b : G) : List (Interval G) → List (LabelledInterval G)
  | [] => []
  | i :: l => ⟨i.side, i.length, b⟩ :: prefixes (b * i.next) l

def total (b : G) : List (Interval G) → G
  | [] => b
  | i :: l => total (b * i.next) l

def rawX (p : Path G) : List (Interval G) → Path G
  | [] => p
  | i :: l => rawX ((p.appendOn Side.x i.side 1 i.length).translate i.next⁻¹) l

def rawY (b : G) : List (Interval G) → Path G → Path G
  | [], p => p.translate b
  | i :: l, p => ((rawY i.next l p).appendOn Side.y i.side 1 i.length).translate b

end Novikov.PathCalculus
