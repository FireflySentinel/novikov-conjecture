module

public import NovikovDefinitions.KernelEstimates

public import NovikovDefinitions.Transport

public import Novikov.TraceKernel

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped NNReal

variable {G : Type*} [Group G]





def intervalNumber : List (SingleLetter G) → ℕ
  | [] => 0
  | .interval _ _ :: l => intervalNumber l + 1
  | _ :: l => intervalNumber l

def freshCuts : List (SingleLetter G) → Finset ℝ
  | [] => ∅
  | .interval k u :: l => insert (-elapsed (.interval k u :: l)) (freshCuts l)
  | _ :: l => freshCuts l

def positiveLengths (l : List (SingleLetter G)) : Prop :=
  ∀ k u, SingleLetter.interval k u ∈ l → 0 < u

omit [Group G] in
theorem freshCuts_card (l : List (SingleLetter G)) :
    (freshCuts l).card ≤ intervalNumber l := by
  induction l with
  | nil => simp [freshCuts]
  | cons a l ih =>
    cases a with
    | interval k u =>
      rw [intervalNumber,freshCuts]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)
    | _ => exact ih

namespace FullChart

theorem terminal_append (c : FullChart G) (l l' : List (SingleLetter G)) :
    c.terminal (l ++ l') = (c.terminal l).terminal l' := List.foldl_append

theorem terminal_cons (c : FullChart G) (a : SingleLetter G) (l : List (SingleLetter G)) :
    c.terminal (a::l) = (c.next a).terminal l := rfl

theorem terminal_agree (c d : FullChart G) (l : List (SingleLetter G)) (t : UnitTime)
    (h : 0 ≤ (t:ℝ) + elapsed l) :
    (c.terminal l).2.path.value t = (d.terminal l).2.path.value t := by
  induction l using List.reverseRecOn generalizing t with
  | nil =>
    simp only [elapsed,List.map_nil,List.sum_nil,add_zero] at h
    exact t.property.2.not_ge h |>.elim
  | append_singleton l a ih =>
    rw [terminal_append,terminal_append]
    rw [elapsed,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at h
    change 0 ≤ (t:ℝ) + (elapsed l + a.duration) at h
    change ((c.terminal l).next a).2.path.value t = ((d.terminal l).next a).2.path.value t
    cases a with
    | curvature =>
      simp only [SingleLetter.duration,add_zero] at h
      exact ih t h
    | translate g =>
      simp only [SingleLetter.duration,add_zero] at h
      simp only [next, Chart.translate_path, Path.translate]
      rw [ih t h]
    | interval k u =>
      simp only [next,Chart.append_path,Path.append]
      split
      · apply ih
        simp only [SingleLetter.duration] at h
        dsimp only
        linarith
      · rfl

theorem terminal_independent (c d : FullChart G) (l : List (SingleLetter G))
    (h : 1 ≤ elapsed l) : (c.terminal l).2.path = (d.terminal l).2.path := by
  ext t
  exact terminal_agree c d l t (by linarith [t.property.1])

theorem terminal_cut (c : FullChart G) (l : List (SingleLetter G))
    (i : Fin (c.terminal l).1) :
    (c.terminal l).2.cuts i ∈ freshCuts l ∨
      ∃ j, (c.terminal l).2.cuts i = c.2.cuts j - elapsed l := by
  induction l generalizing c with
  | nil => exact Or.inr ⟨i,by simp [terminal, elapsed]⟩
  | cons a l ih =>
    change Fin ((c.next a).terminal l).1 at i
    have h := ih (c.next a) i
    cases a with
    | translate g =>
      simpa only [terminal_cons,freshCuts,elapsed,List.map_cons,List.sum_cons,
        SingleLetter.duration,zero_add,next,Chart.translate] using h
    | curvature =>
      simpa only [terminal_cons,freshCuts,elapsed,List.map_cons,List.sum_cons,
        SingleLetter.duration,zero_add,next] using h
    | interval k u =>
      rcases h with h|⟨j,h⟩
      · exact Or.inl (Finset.mem_insert_of_mem h)
      change Fin (c.1+1) at j
      induction j using Fin.lastCases with
      | last =>
        left
        rw [freshCuts, Finset.mem_insert]
        left
        refine h.trans ?_
        simp only [next, Chart.append, Fin.snoc_last, elapsed, List.map_cons,
          List.sum_cons,SingleLetter.duration]
        ring
      | cast j =>
        right
        refine ⟨j, h.trans ?_⟩
        simp only [next,Chart.append,Fin.snoc_castSucc,elapsed,List.map_cons,
          List.sum_cons,SingleLetter.duration]
        ring

theorem jumps_subset_fresh (c : FullChart G) (l : List (SingleLetter G))
    (ht : 1 ≤ elapsed l) :
    (c.terminal l).2.path.jumps ⊆ freshCuts l := by
  intro t hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Path.jumps_subset
    (c.terminal l).2.path_stepOn hj)
  rcases c.terminal_cut l i with h|⟨j,h⟩
  · exact h
  · linarith [((c.terminal l).2.path.jump_bounds hj).1,c.2.nonpos j]

theorem jumps_card_le (c : FullChart G) (l : List (SingleLetter G))
    (ht : 1 ≤ elapsed l) :
    (c.terminal l).2.path.jumps.card ≤ intervalNumber l :=
  (Finset.card_le_card (c.jumps_subset_fresh l ht)).trans (freshCuts_card l)

def StrictChart (c : FullChart G) : Prop :=
  StrictMono c.2.cuts ∧ ∀ i, c.2.cuts i < 0

theorem StrictChart.append {c : FullChart G} (h : c.StrictChart)
    (k : IntervalKind) (u : ℝ≥0) (hu : 0 < u) :
    (c.next (.interval k u)).StrictChart := by
  change StrictMono (c.2.append 1 u).cuts ∧ ∀ i, (c.2.append 1 u).cuts i < 0
  have hu' : 0 < (u:ℝ) := hu
  constructor
  · intro i j
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact fun hh => (lt_irrefl _ hh).elim
      | cast i =>
        intro _
        simp only [Chart.append,Fin.snoc_castSucc,Fin.snoc_last]
        linarith [h.2 i]
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact fun hh => (not_lt_of_ge (Fin.castSucc_lt_last j).le hh).elim
      | cast i =>
        intro hij
        simp only [Chart.append,Fin.snoc_castSucc]
        exact sub_lt_sub_right (h.1 (show i<j from hij)) _
  · intro i
    induction i using Fin.lastCases with
    | last => simp [Chart.append,hu']
    | cast i =>
      simp only [Chart.append,Fin.snoc_castSucc]
      linarith [h.2 i]

theorem strict_terminal {c : FullChart G} (hc : c.StrictChart) (l : List (SingleLetter G))
    (hp : positiveLengths l) : (c.terminal l).StrictChart := by
  induction l generalizing c with
  | nil => exact hc
  | cons a l ih =>
    rw [terminal_cons]
    apply ih _ (fun k u h => hp k u (List.mem_cons_of_mem _ h))
    cases a with
    | interval k u => exact hc.append k u (hp k u List.mem_cons_self)
    | _ => exact hc

theorem terminal_regular {c : FullChart G} (hc : c.StrictChart) (l : List (SingleLetter G))
    (hp : positiveLengths l) (ht : 1 ≤ elapsed l) (ha : (-1 : ℝ) ∉ freshCuts l) :
    Chart.Regular (c.terminal l).2.cuts := by
  have hs := strict_terminal hc l hp
  refine ⟨hs.1,fun i => ⟨hs.2 i,?_⟩⟩
  intro h
  rcases c.terminal_cut l i with hi|⟨j,hi⟩
  · exact ha (h ▸ hi)
  · linarith [hc.2 j]

end FullChart

namespace RowIndex



omit [Group G] in
theorem strict (i : RowIndex G) : i.full.StrictChart :=
  ⟨i.reduced.1.1,fun j => (i.reduced.1.2 j).2⟩

end RowIndex

end Novikov.PathCalculus
