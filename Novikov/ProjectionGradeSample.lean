module

public import Novikov.ProjectionWeights
public import Novikov.SampleScale
public import Novikov.KernelControl
public import Novikov.SampleParityMatrix

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus.KernelControl

open Bost Cut Sampling MeasureTheory IntegratedWords
open scoped ENNReal Matrix.Norms.Operator

variable {G A : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]
    {p : Matrix d d (CutAlgebra α)} {κ₀ D H T ζ γ c : ℝ} {s N n : ℕ}
    (h : KernelControl p κ₀ D H T ζ γ c s N n)
    {δ : ℝ} (hδ : 0 < δ) [Fintype (RowSample G n hδ)] (τ : Set.Icc (0:ℝ) 1)

local notation "C₀" => h.rows.regular.connection τ
local notation "s₀" => h.rows.position
local notation "wt" => RowIndex.weight (κ₀/12) ζ n (pathVariation dist)
local notation "cell" => (RowSample.cell (G:=G) (n:=n) (hδ:=hδ))
local notation "pt" => RowSample.point
local notation "S" => seriesSample C₀ wt s₀ cell pt p

attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

private theorem sampled_integrable {l : RawSeries}
    (ha : IsAdmissible l) (hs : KernelSyntax D T s l)
    (hn : ∀ m q, q ∈ l m → NormalWord q.word) :
    Integrable (fun x : WordPoint G l => (sampleTerm x C₀ wt p s₀ cell pt).value) (wordMeasure G l) :=
  sampleTerm_integrable C₀ wt s₀ (radius n) cell pt p ha hn (h.rows.regular.invariant τ)
    (pathWeight_measurable (dist : G→G→ℝ) (κ₀/12) ζ n)
    RowSample.cell_measurable RowSample.disjoint
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.absolute hs hn τ).1)

private theorem sample_grade_cons (v : ProjectionPathTime) (g : ParityIndex)
    (b : ProjectionTerm) (L : List ProjectionTerm)
    (hn : NormalProjectionTerms (b::L)) (hs : KernelSyntax D T s (weightedGrade v g (b::L))) :
    S (weightedGrade v g (b::L)) =
      (if b.1 = g then b.2.1 v • S b.2.2.1 else 0) + S (weightedGrade v g L) := by
  rw [weightedGrade] at hs ⊢
  by_cases e : b.1 = g
  · rw [ite_eq_left e] at hs
    rw [ite_eq_left e,ite_eq_left e]
    have hl : KernelSyntax D T s (smulRaw (b.2.1 v) b.2.2.1) :=
      hs.sublist fun m => List.sublist_append_left _ _
    have hr : KernelSyntax D T s (weightedGrade v g L) :=
      hs.sublist fun m => List.sublist_append_right _ _
    have ha : ∀ m q, q ∈ smulRaw (b.2.1 v) b.2.2.1 m → NormalWord q.word := by
      intro m q hq
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
      exact (hn b (List.mem_cons_self ..)).1 m a ha
    have hb := weightedGrade_normal v g (L:=L) (fun z hz => hn z (List.mem_cons_of_mem b hz))
    have hi := h.sampled_integrable hδ τ (smulRaw_admissible _ b.2.2.2) hl ha
    have hj := h.sampled_integrable hδ τ (weightedGrade_admissible v g L) hr hb
    rw [seriesSample_sumRaw _ _ _ _ _ _ hi hj,seriesSample_smulRaw]
  · simp [e]

theorem sample_grade_sum (v : ProjectionPathTime) (L : List ProjectionTerm)
    (hn : NormalProjectionTerms L) (hs : ∀ g, KernelSyntax D T s (weightedGrade v g L))
    (Q : ParityIndex → TransferMatrix α (RowSample G n hδ) d) :
    ∑ g, S (weightedGrade v g L) * Q g =
      ∑ j : Fin L.length, (L[j].2.1 v) • (S L[j].2.2.1 * Q L[j].1) := by
  suffices ∑ g, S (weightedGrade v g L) * Q g =
      (L.map fun b => (b.2.1 v) • (S b.2.2.1 * Q b.1)).sum by
    rw [← List.ofFn_getElem_eq_map,List.sum_ofFn] at this
    exact this
  induction L with
  | nil => simp [weightedGrade,seriesSample_zeroRaw]
  | cons b L ih =>
    have ht : ∀ g, KernelSyntax D T s (weightedGrade v g L) := by
      intro g
      apply (hs g).sublist
      intro m
      rw [weightedGrade]
      split
      · exact List.sublist_append_right _ _
      · exact List.Sublist.refl _
    have he := ih (fun a ha => hn a (List.mem_cons_of_mem _ ha)) ht
    simp_rw [fun g => h.sample_grade_cons hδ τ v g b L hn (hs g),add_mul]
    rw [Finset.sum_add_distrib,he,List.map_cons,List.sum_cons]
    simp [ite_mul,smul_mul_assoc]

end Novikov.PathCalculus.KernelControl
