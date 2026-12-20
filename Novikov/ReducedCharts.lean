module

public import NovikovDefinitions.ReducedCharts

public import NovikovDefinitions.Charts

public import Novikov.PathCore
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

variable {G : Type*}

namespace Path

theorem Jump.mem {p : Path G} {c : ℝ} (hc : p.Jump c) {S : Finset ℝ} (hS : p.StepOn S) :
    c ∈ S := by
  obtain ⟨t,rfl,ht,h⟩ := hc
  by_contra hn
  let P := S.filter (fun x => x < (t : ℝ))
  obtain ⟨s,hs,hs'⟩ : ∃ s : UnitTime, (s : ℝ) < t ∧ ∀ x ∈ P, x ≤ (s : ℝ) := by
    by_cases hp : P.Nonempty
    · let a := P.max' hp
      have ha : a < (t : ℝ) := (Finset.mem_filter.mp (P.max'_mem hp)).2
      have hb : max (-1) a < (t : ℝ) := max_lt ht ha
      exact ⟨⟨max (-1) a, le_max_left _ _, hb.trans t.property.2⟩, hb,
        fun x hx => (Finset.le_max' P x hx).trans (le_max_right _ _)⟩
    · exact ⟨⟨-1, le_rfl, by norm_num⟩, ht, fun x hx => (hp ⟨x,hx⟩).elim⟩
  obtain ⟨r,hsr,hrt,hr⟩ := h s hs
  apply hr
  apply hS r t hrt.le
  rintro x hx ⟨h₁,h₂⟩
  have hxt := lt_of_le_of_ne h₂ (fun e => hn (e ▸ hx))
  exact (not_lt_of_ge ((hs' x (Finset.mem_filter.mpr ⟨hx,hxt⟩)).trans hsr)) h₁

theorem StepOn.erase {p : Path G} {S : Finset ℝ} (h : p.StepOn S)
    {c : ℝ} (hc : ¬p.Jump c) : p.StepOn (S.erase c) := by
  intro x y hxy hno
  by_cases hcut : (x : ℝ) < c ∧ c ≤ (y : ℝ)
  · let t : UnitTime := ⟨c,x.property.1.trans hcut.1.le,hcut.2.trans_lt y.property.2⟩
    have ht : -1 < (t : ℝ) := x.property.1.trans_lt hcut.1
    have hneg : ¬ ∀ s : UnitTime, (s : ℝ) < t →
        ∃ r : UnitTime, (s : ℝ) ≤ r ∧ (r : ℝ) < t ∧ p.value r ≠ p.value t :=
      fun hall => hc ⟨t,rfl,ht,hall⟩
    push Not at hneg
    obtain ⟨s,hst,hlocal⟩ := hneg
    let r : UnitTime := ⟨max (x:ℝ) s, x.property.1.trans (le_max_left _ _),
      max_lt x.property.2 s.property.2⟩
    have hr : (r:ℝ) < c := max_lt hcut.1 hst
    have hxr := h x r (le_max_left _ _) (by
      rintro a ha ⟨h₁,h₂⟩
      exact hno a (Finset.mem_erase.mpr ⟨(h₂.trans_lt hr).ne,ha⟩) ⟨h₁,h₂.trans (hr.le.trans hcut.2)⟩)
    have hty := h t y hcut.2 (by
      rintro a ha ⟨h₁,h₂⟩
      exact hno a (Finset.mem_erase.mpr ⟨h₁.ne',ha⟩) ⟨hcut.1.trans h₁,h₂⟩)
    exact hxr.trans ((hlocal r (le_max_right _ _) hr).trans hty)
  · apply h x y hxy
    intro a ha
    by_cases hac : a = c
    · exact hac.symm ▸ hcut
    · exact hno a (Finset.mem_erase.mpr ⟨hac,ha⟩)

theorem exists_jumps (p : Path G) :
    ∃ S : Finset ℝ, p.StepOn S ∧ ∀ c, c ∈ S ↔ p.Jump c := by
  classical
  obtain ⟨S,hS⟩ := p.step
  let U := S.powerset.filter (fun T => p.StepOn T)
  have hu : S ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hS⟩
  obtain ⟨T,hT,hmin⟩ := Finset.exists_min_image U Finset.card ⟨S,hu⟩
  obtain ⟨hsub,h⟩ := Finset.mem_filter.mp hT
  refine ⟨T,h,fun c => ⟨fun hc => ?_, fun hj => hj.mem h⟩⟩
  by_contra hn
  have he : T.erase c ∈ U := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp hsub)),
      StepOn.erase h hn⟩
  exact (Finset.card_erase_lt_of_mem hc).not_ge (hmin _ he)

theorem stepOn_jumps (p : Path G) : p.StepOn p.jumps := (exists_jumps p).choose_spec.1

@[simp] theorem mem_jumps (p : Path G) {c : ℝ} : c ∈ p.jumps ↔ p.Jump c :=
  (exists_jumps p).choose_spec.2 c

theorem jumps_subset {p : Path G} {S : Finset ℝ} (hS : p.StepOn S) : p.jumps ⊆ S :=
  fun _ hc => ((mem_jumps p).mp hc).mem hS

theorem jump_bounds (p : Path G) {c : ℝ} (hc : c ∈ p.jumps) : -1 < c ∧ c < 0 := by
  obtain ⟨t,rfl,hl,_⟩ := (mem_jumps p).mp hc
  exact ⟨hl,t.property.2⟩

end Path

namespace Chart

variable {n : ℕ} {v : Fin n → ℝ}

theorem cutIndex_initial (h : ∀ i, -1 < v i) : cutIndex v (-1) = 0 := by
  apply Fin.ext
  simp [cutIndex,not_le.mpr, h]

theorem cutIndex_at_cut (h : StrictMono v) (i : Fin n) : cutIndex v (v i) = i.succ := by
  apply Fin.ext
  change (Finset.univ.filter fun j => v j ≤ v i).card = i.val+1
  rw [show (Finset.univ.filter fun j => v j ≤ v i) = Finset.Iic i from by
    ext j; simp [h.le_iff_le]]
  exact Fin.card_Iic _

theorem cutIndex_left (h : StrictMono v) (i : Fin n) {x : ℝ} (hx : x < v i) :
    ∃ s : ℝ, x ≤ s ∧ s < v i ∧ ∀ y : ℝ, s ≤ y → y < v i → cutIndex v y = i.castSucc := by
  obtain ⟨s,hs,hs',hp⟩ : ∃ s : ℝ, x ≤ s ∧ s < v i ∧ ∀ j < i, v j ≤ s := by
    by_cases hz : i.val = 0
    · exact ⟨x,le_rfl,hx,fun j hj => by omega⟩
    · let k : Fin n := ⟨i.val-1,by omega⟩
      have hk : k < i := by change i.val-1 < i.val; omega
      exact ⟨max x (v k),le_max_left _ _,max_lt hx (h hk),
        fun j hj => (h.monotone (show j ≤ k by change j.val ≤ i.val-1; omega)).trans (le_max_right _ _)⟩
  refine ⟨s,hs,hs',?_⟩
  intro y hy hy'
  apply Fin.ext
  change (Finset.univ.filter fun j => v j ≤ y).card = i.val
  rw [show (Finset.univ.filter fun j => v j ≤ y) = Finset.Iio i from by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact ⟨fun hj => h.lt_iff_lt.mp (hj.trans_lt hy'), fun hj => (hp j hj).trans hy⟩]
  exact Fin.card_Iio _

theorem jump_at_cut_iff (c : Chart G n) (h : Interior c.cuts) (i : Fin n) :
    c.path.Jump (c.cuts i) ↔ c.labels i.castSucc ≠ c.labels i.succ := by
  constructor
  · rintro ⟨t,ht,_,hj⟩
    obtain ⟨a,ha,ha',hconst⟩ := cutIndex_left h.1 i (h.2 i).1
    let s : UnitTime := ⟨a,ha,ha'.trans (h.2 i).2⟩
    obtain ⟨r,hsr,hrt,hd⟩ := hj s (show a < (t:ℝ) by rwa [ht])
    change c.labels (cutIndex c.cuts r) ≠ c.labels (cutIndex c.cuts t) at hd
    rw [ht] at hrt hd
    rwa [hconst r hsr hrt, cutIndex_at_cut h.1] at hd
  · intro hd
    let t : UnitTime := ⟨c.cuts i,(h.2 i).1.le,(h.2 i).2⟩
    refine ⟨t,rfl,(h.2 i).1,?_⟩
    intro s hst
    obtain ⟨a,ha,ha',hconst⟩ := cutIndex_left h.1 i hst
    let r : UnitTime := ⟨a,s.property.1.trans ha,ha'.trans (h.2 i).2⟩
    refine ⟨r,ha,ha',?_⟩
    change c.labels (cutIndex c.cuts a) ≠ c.labels (cutIndex c.cuts (c.cuts i))
    rwa [hconst a le_rfl ha', cutIndex_at_cut h.1]

theorem path_stepOn (c : Chart G n) : c.path.StepOn (Finset.univ.image c.cuts) := by
  intro s t hst hno
  change c.labels (cutIndex c.cuts s) = c.labels (cutIndex c.cuts t)
  congr 1
  apply Fin.ext
  change (Finset.univ.filter fun i => c.cuts i ≤ (s : ℝ)).card =
    (Finset.univ.filter fun i => c.cuts i ≤ (t : ℝ)).card
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.trans hst, fun h => le_of_not_gt fun h' =>
    hno _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ⟨h',h⟩⟩

theorem Reduced.jumps {c : Chart G n} (h : c.Reduced) :
    c.path.jumps = Finset.univ.image c.cuts := by
  refine Finset.Subset.antisymm (Path.jumps_subset c.path_stepOn) ?_
  intro t ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  exact (Path.mem_jumps _).mpr ((jump_at_cut_iff c h.1 i).mpr (h.2 i))

theorem Reduced.card_jumps {c : Chart G n} (h : c.Reduced) : c.path.jumps.card = n := by
  rw [h.jumps, Finset.card_image_of_injective _ h.1.1.injective, Finset.card_univ, Fintype.card_fin]

theorem Reduced.cuts_eq {c : Chart G n} (h : c.Reduced) :
    c.cuts = c.path.jumps.orderEmbOfFin h.card_jumps := by
  apply Finset.orderEmbOfFin_unique _ _ h.1.1
  intro i
  rw [h.jumps]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem Reduced.unique {c c' : Chart G n} (h : c.Reduced) (h' : c'.Reduced)
    (e : c.path = c'.path) : c = c' := by
  have hc : c.cuts = c'.cuts := by
    have H := h.cuts_eq
    simp only [e] at H
    exact H.trans h'.cuts_eq.symm
  have hl : c.labels = c'.labels := by
    funext j
    obtain ⟨t,ht⟩ : ∃ t : UnitTime, cutIndex c.cuts t = j := by
      refine Fin.cases ?_ (fun i => ?_) j
      · exact ⟨⟨-1,le_rfl,by norm_num⟩,cutIndex_initial (fun i => (h.1.2 i).1)⟩
      · exact ⟨⟨c.cuts i,(h.1.2 i).1.le,(h.1.2 i).2⟩,cutIndex_at_cut h.1.1 i⟩
    have E : c.labels (cutIndex c.cuts t) = c'.labels (cutIndex c'.cuts t) :=
      congrArg (fun p => Path.value p t) e
    rwa [← hc,ht] at E
  cases c
  cases c'
  simp only at hc hl
  congr

theorem value_of_cutIndex {p : Path G} {s t : UnitTime}
    (h : ∀ a ∈ p.jumps, ∃ i, v i = a)
    (he : cutIndex v s = cutIndex v t) : p.value s = p.value t := by
  wlog hst : (s : ℝ) ≤ t generalizing s t
  · exact (this he.symm (le_of_not_ge hst)).symm
  refine p.stepOn_jumps s t hst ?_
  rintro a ha ⟨hs,ht⟩
  obtain ⟨i,rfl⟩ := h a ha
  have hsub : Finset.univ.filter (fun j => v j ≤ (s:ℝ)) ⊂
      Finset.univ.filter (fun j => v j ≤ (t:ℝ)) := by
    refine ⟨Finset.monotone_filter_right _ (fun _ _ => (·.trans hst)), ?_⟩
    intro hu
    exact hs.not_ge (Finset.mem_filter.mp (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ i,ht⟩))).2
  exact (Finset.card_lt_card hsub).ne (congrArg Fin.val he)

theorem canonical_interior (p : Path G) : Interior (canonical p).cuts :=
  ⟨(p.jumps.orderEmbOfFin rfl).strictMono, fun i => p.jump_bounds (p.jumps.orderEmbOfFin_mem rfl i)⟩

@[simp] theorem canonical_path (p : Path G) : (canonical p).path = p := by
  let v := (canonical p).cuts
  have h : ∀ a ∈ p.jumps, ∃ i, v i = a := by
    intro a ha
    change a ∈ Set.range (p.jumps.orderEmbOfFin rfl)
    rwa [Finset.range_orderEmbOfFin]
  have hv : Interior v := canonical_interior p
  ext t
  change (canonical p).labels (cutIndex v t) = p.value t
  generalize e : cutIndex v t = j
  induction j using Fin.cases with
  | zero =>
    refine value_of_cutIndex (s := ⟨-1,le_rfl,by norm_num⟩) h ?_
    exact (cutIndex_initial (fun i => (hv.2 i).1)).trans e.symm
  | succ i =>
    let s : UnitTime := ⟨v i,(hv.2 i).1.le,(hv.2 i).2⟩
    change p.value s = p.value t
    exact value_of_cutIndex h ((cutIndex_at_cut hv.1 i).trans e.symm)

theorem canonical_reduced (p : Path G) : (canonical p).Reduced := by
  refine ⟨canonical_interior p,fun i => ?_⟩
  apply (jump_at_cut_iff _ (canonical_interior p) i).mp
  rw [canonical_path, ← Path.mem_jumps]
  exact p.jumps.orderEmbOfFin_mem rfl i

end Chart

end Novikov.PathCalculus
