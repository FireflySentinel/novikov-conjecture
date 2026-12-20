module

public import NovikovDefinitions.KernelControl
public import Novikov.RowKernel
public import Novikov.TimeIntegration

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open MeasureTheory IntegratedWords
open scoped NNReal

variable {m : ℕ} {G : Type*}

def lengthFunctional (l : List (Fin m)) : Times m →ₗ[ℝ] ℝ :=
  (l.map (fun i => LinearMap.proj i)).sum

theorem lengthFunctional_apply (l : List (Fin m)) (u : Times m) :
    lengthFunctional l u = (l.map u).sum := by
  induction l with
  | nil => simp [lengthFunctional]
  | cons i l ih =>
    change (LinearMap.proj i + lengthFunctional l : Times m →ₗ[ℝ] ℝ) u = _
    rw [LinearMap.add_apply,ih,List.map_cons,List.sum_cons]
    rfl

theorem lengthFunctional_ne_one (l : List (Fin m)) : ∀ᵐ u : Times m, (l.map u).sum ≠ 1 := by
  let L := lengthFunctional l
  let S : AffineSubspace ℝ (Times m) :=
    { carrier := {u | L u = 1}
      smul_vsub_vadd_mem' := by
        intro c a b d ha hb hd
        change L a = 1 at ha
        change L b = 1 at hb
        change L d = 1 at hd
        change L (c • (a-b) + d) = 1
        rw [map_add,map_smul,map_sub,ha,hb,hd,sub_self,smul_zero,zero_add] }
  have hS : S ≠ ⊤ := by
    intro h
    have hz : (0 : Times m) ∈ S := by rw [h]; simp
    change L 0 = 1 at hz
    simp at hz
  have hs : ∀ᵐ u : Times m, u ∉ S :=
    ae_iff.mpr (by simpa using Measure.addHaar_affineSubspace volume S hS)
  exact hs.mono fun u hu => by rw [← lengthFunctional_apply]; exact hu

theorem regularTimes_ae (m : ℕ) :
    ∀ᵐ u ∂volume.restrict (orthant m), RegularTimes u := by
  have h₀ : ∀ᵐ u : Times m, ∀ i, u i ≠ 0 :=
    ae_all_iff.mpr (fun i => Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i 0)
  have h₁ : ∀ᵐ u : Times m, ∀ l : List (Fin m), (l.map u).sum ≠ 1 :=
    ae_all_iff.mpr lengthFunctional_ne_one
  filter_upwards [ae_restrict_mem (orthant_measurable m),ae_restrict_of_ae h₀,
      ae_restrict_of_ae h₁] with u hu h₀ h₁
  exact ⟨fun i => (hu i).lt_of_ne (h₀ i).symm,h₁⟩

def WithLengths (u : Times m) (l : List (SingleLetter G)) : Prop :=
  ∀ k t, SingleLetter.interval k t ∈ l → ∃ i, (t:ℝ) = u i

theorem WithLengths.tail {u : Times m} {a : SingleLetter G} {l : List (SingleLetter G)}
    (h : WithLengths u (a::l)) : WithLengths u l :=
  fun k t ht => h k t (List.mem_cons_of_mem _ ht)

theorem WithLengths.elapsed_sum {u : Times m} {l : List (SingleLetter G)} (h : WithLengths u l) :
    ∃ I : List (Fin m), elapsed l = (I.map u).sum := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨I,hI⟩ := ih h.tail
    rw [elapsed,List.map_cons,List.sum_cons]
    change ∃ J, a.duration + elapsed l = (List.map u J).sum
    rw [hI]
    cases a with
    | interval k t =>
      obtain ⟨i,hi⟩ := h k t List.mem_cons_self
      exact ⟨i::I, by simp [SingleLetter.duration,hi]⟩
    | _ => exact ⟨I,by simp [SingleLetter.duration]⟩

theorem WithLengths.no_endpoint {u : Times m} {l : List (SingleLetter G)} (h : WithLengths u l)
    (hu : RegularTimes u) : (-1 : ℝ) ∉ freshCuts l := by
  induction l with
  | nil => simp [freshCuts]
  | cons a l ih =>
    obtain ⟨I,he⟩ := h.elapsed_sum
    have hn : elapsed (a::l) ≠ 1 := he ▸ hu.2 I
    have htail := ih h.tail
    cases a with
    | interval k t =>
      rw [freshCuts,Finset.mem_insert]
      exact fun h' => h'.elim (fun e => hn (neg_injective e.symm)) htail
    | _ => exact htail

theorem WithLengths.positive {u : Times m} {l : List (SingleLetter G)} (h : WithLengths u l)
    (hu : RegularTimes u) : positiveLengths l := by
  intro k t ht
  obtain ⟨i,hi⟩ := h k t ht
  exact (show (0:ℝ) < t from hi ▸ hu.1 i)

theorem SmoothedWord.valid_of_lengths [Group G] (w : SmoothedWord G) {u : Times m}
    (hu : RegularTimes u) (h : WithLengths u w.letters) : w.valid :=
  ⟨h.positive hu,h.no_endpoint hu⟩

def TimedLengths (u : Times m) (w : TimedWord) : Prop :=
  ∀ k s t, TimedOperator.interval k s t ∈ w → ∃ i, (t:ℝ) = u i

private theorem timeAssignment_with_lengths_aux (u : Times m) (hu : u ∈ orthant m)
    (w : OperatorWord) (b : ℕ) (h : b + wordIntervals w ≤ m) :
    TimedLengths u (timeAssignmentAux
      (fun i => if hi : i < m then Real.toNNReal (u ⟨i,hi⟩) else 0) w b) := by
  induction w generalizing b with
  | nil => simp [timeAssignmentAux,TimedLengths]
  | cons a w ih =>
    rcases a with ⟨a,s⟩
    have h' : b + (a.intervalCount + wordIntervals w) ≤ m := h
    cases a <;> simp only [OperatorKind.intervalCount] at h'
    all_goals
      intro k s' t ht
      simp only [timeAssignmentAux,List.mem_cons] at ht
      rcases ht with he|ht
      · cases he
        all_goals exact ⟨⟨b,by omega⟩,by simp only [dite_eq_left (show b < m by omega),Real.coe_toNNReal _ (hu _)]⟩
      · exact ih _ (by omega) k s' t ht

theorem timeAssignment_with_lengths (u : Times m) (hu : u ∈ orthant m)
    (q : IntegratedWord m) : TimedLengths u (timeAssignment q.word u) :=
  timeAssignment_with_lengths_aux u hu q.word 0 (by rw [q.length_eq,zero_add])

end Novikov.PathCalculus
