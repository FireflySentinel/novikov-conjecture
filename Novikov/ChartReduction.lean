module

public import Novikov.RowIndex

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Set

namespace Chart

variable {G : Type*} {n k : ℕ}

def Regular (v : Fin n → ℝ) : Prop :=
  StrictMono v ∧ ∀ i, v i < 0 ∧ v i ≠ -1

def chamber (v : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {w | StrictMono w ∧ ∀ i, w i < 0 ∧ if v i < -1 then w i < -1 else -1 < w i}

theorem chamber_open (v : Fin n → ℝ) : IsOpen (chamber v) := by
  have eq : chamber v =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {w | w i < w j}) ∩
      (⋂ i : Fin n, {w | w i < 0} ∩ {w | if v i < -1 then w i < -1 else -1 < w i}) := by
    ext w
    simp only [chamber, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨fun _ _ hij => h.1 hij,h.2⟩,fun h => ⟨fun i j => h.1 i j,h.2⟩⟩
  rw [eq]
  refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun i => ?_)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)
  · refine IsOpen.inter (isOpen_lt (continuous_apply i) continuous_const) ?_
    by_cases h : v i < -1
    · simp only [ite_eq_left h]
      exact isOpen_lt (continuous_apply i) continuous_const
    · simp only [ite_eq_right h]
      exact isOpen_lt continuous_const (continuous_apply i)

theorem Regular.mem_chamber {v : Fin n → ℝ} (hv : Regular v) : v ∈ chamber v := by
  refine ⟨hv.1,fun i => ⟨(hv.2 i).1,?_⟩⟩
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt (by assumption)) (hv.2 i).2.symm

theorem chamber_time {v w : Fin n → ℝ} (hv : Regular v) (hw : w ∈ chamber v)
    (t : UnitTime) : ∃ s : UnitTime, ∀ i, v i ≤ (s:ℝ) ↔ w i ≤ (t:ℝ) := by
  let J := Finset.univ.filter fun i => w i ≤ (t:ℝ)
  let T := insert (-1) (J.image v)
  have hT : T.Nonempty := ⟨-1,Finset.mem_insert_self _ _⟩
  have hmax : T.max' hT < 0 := by
    rcases Finset.mem_insert.mp (T.max'_mem hT) with h | h
    · rw [h]; norm_num
    · obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
      exact e ▸ (hv.2 i).1
  refine ⟨⟨T.max' hT, Finset.le_max' T _ (Finset.mem_insert_self _ _),hmax⟩,fun i => ?_⟩
  change v i ≤ T.max' hT ↔ _
  constructor
  · intro hi
    rcases Finset.mem_insert.mp (T.max'_mem hT) with h | h
    · have h₁ := (hi.trans_eq h).lt_of_ne (hv.2 i).2
      have hw₁ := (hw.2 i).2
      rw [ite_eq_left h₁] at hw₁
      exact hw₁.le.trans t.property.1
    · obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
      have hij := hv.1.le_iff_le.mp (hi.trans_eq e.symm)
      exact (hw.1.monotone hij).trans (Finset.mem_filter.mp hj).2
  · intro hi
    exact Finset.le_max' T _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)))

theorem cutIndex_agree {v w : Fin n → ℝ} {s t : ℝ} (h : ∀ i, v i ≤ s ↔ w i ≤ t) :
    cutIndex v s = cutIndex w t := by
  apply Fin.ext
  unfold cutIndex
  simp only
  congr 1
  ext i
  simp [h i]

theorem survivor_exists (c : Chart G n) (i : Fin c.path.jumps.card) :
    ∃ j, c.cuts j = (canonical c.path).cuts i := by
  have he := Path.jumps_subset c.path_stepOn (c.path.jumps.orderEmbOfFin_mem rfl i)
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
  exact ⟨j,hj⟩

def survivor (c : Chart G n) (hc : Regular c.cuts) :
    Fin c.path.jumps.card ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => (survivor_exists c i).choose) (fun i j hij => by
    apply hc.1.lt_iff_lt.mp
    rw [(survivor_exists c i).choose_spec,(survivor_exists c j).choose_spec]
    exact (canonical_interior c.path).1 hij)

theorem survivor_eq (c : Chart G n) (hc : Regular c.cuts) (i : Fin c.path.jumps.card) :
    c.cuts (survivor c hc i) = (canonical c.path).cuts i := (survivor_exists c i).choose_spec

def identityEmbedding (n : ℕ) : Fin n ↪o Fin n :=
  OrderEmbedding.ofStrictMono id strictMono_id

def affinePlot (l : Fin (k+1) → G) (e : Fin k ↪o Fin n) : ChartPlot G n where
  cuts := k
  labels := l
  cutMap v := v ∘ e
  smooth := contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ : Fin n => ℝ) (e i))

theorem affinePlot_valid (l : Fin (k+1) → G) (e : Fin k ↪o Fin n) {w : Fin n → ℝ}
    (hw : validCutCoordinates w) : (affinePlot l e).validAt w :=
  ⟨hw.1.comp e.monotone,fun _ => hw.2 _⟩

theorem affinePlot_fderiv (l : Fin (k+1) → G) (e : Fin k ↪o Fin n) (w z : Fin n → ℝ) :
    fderiv ℝ (affinePlot l e).cutMap w z = z ∘ e := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)
  exact DFunLike.congr_fun L.hasFDerivAt.fderiv z

theorem chamber_same_path (c : Chart G n) (hc : Regular c.cuts) (w : Fin n → ℝ)
    (hw : w ∈ chamber c.cuts)
    (hp : (affinePlot c.labels (identityEmbedding n)).validAt w)
    (hq : (affinePlot (canonical c.path).labels (survivor c hc)).validAt w)
    (t : UnitTime) :
    ((affinePlot c.labels (identityEmbedding n)).valueAt w hp).value t =
    ((affinePlot (canonical c.path).labels (survivor c hc)).valueAt w hq).value t := by
  obtain ⟨s,he⟩ := chamber_time hc hw t
  let e := survivor c hc
  have he' : ∀ i, (canonical c.path).cuts i ≤ (s:ℝ) ↔ (w ∘ e) i ≤ (t:ℝ) := by
    intro i
    rw [← survivor_eq c hc i]
    exact he _
  change c.labels (cutIndex w t) = (canonical c.path).labels (cutIndex (w ∘ e) t)
  rw [← cutIndex_agree he, ← cutIndex_agree he']
  exact congrArg (fun p : Path G => p.value s) (canonical_path c.path).symm

theorem reduce_differential [Group G] (f : TestForm G) (c : Chart G n) (hc : Regular c.cuts)
    {r : ℕ} (z : Fin r → Fin n → ℝ) :
    evaluateDifferentialForm (f.charts n c.labels (cutCoordinates c.cuts)) z =
      evaluateDifferentialForm
        (f.charts c.path.jumps.card (canonical c.path).labels
          (cutCoordinates (canonical c.path).cuts))
        (fun j => z j ∘ survivor c hc) := by
  let e := survivor c hc
  let p := affinePlot c.labels (identityEmbedding n)
  let q := affinePlot (canonical c.path).labels e
  have h := f.compatible n p q (chamber c.cuts) (chamber_open _)
    (fun w hw => ⟨affinePlot_valid _ _ ⟨hw.1.monotone,fun i => (hw.2 i).1.le⟩,
      affinePlot_valid _ _ ⟨hw.1.monotone,fun i => (hw.2 i).1.le⟩⟩)
    (fun w hw hp hq t _ _ => chamber_same_path c hc w hw hp hq t)
    c.cuts hc.mem_chamber r z
  have he : c.cuts ∘ e = (canonical c.path).cuts := funext (survivor_eq c hc)
  simp only [p,q, ChartPlot.pullbackValue, affinePlot_fderiv] at h
  change evaluateDifferentialForm (f.charts n c.labels (cutCoordinates c.cuts)) z =
    evaluateDifferentialForm
      (f.charts c.path.jumps.card (canonical c.path).labels (cutCoordinates (c.cuts ∘ e)))
      (fun j => z j ∘ e) at h
  rwa [he] at h

end Chart

end Novikov.PathCalculus
