module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere.Framed

variable {N k : ℕ}

abbrev Target (k : ℕ) := OnePoint (Fin k → ℝ)

abbrev StableGroup (N k : ℕ) := π_ N (Target k) OnePoint.infty

def radialWeight (v : Fin k → ℝ) : ℝ := ∑ i, v i ^ 2

theorem continuous_radialWeight : Continuous (radialWeight (k := k)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

theorem one_le_radialWeight {v : Fin k → ℝ} (h : 1 ≤ ‖v‖) : 1 ≤ radialWeight v := by
  by_contra hc
  have h1 : ‖v‖ < 1 := by
    refine (pi_norm_lt_iff one_pos).mpr fun i => ?_
    have h2 : v i ^ 2 ≤ radialWeight v :=
      Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, ← sq_lt_one_iff_abs_lt_one]
    exact h2.trans_lt (not_le.mp hc)
  exact h1.not_ge h

theorem radialWeight_le (v : Fin k → ℝ) : radialWeight v ≤ k * ‖v‖ ^ 2 := by
  have h : ∀ i ∈ Finset.univ, v i ^ 2 ≤ ‖v‖ ^ 2 := fun i _ => by
    have h1 := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at h1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact (Finset.sum_le_sum h).trans (by simp)

def radial (v : Fin k → ℝ) : Target k :=
  if radialWeight v < 1 then (((1 - radialWeight v)⁻¹ • v : Fin k → ℝ) : Target k)
  else OnePoint.infty

theorem radial_of_le {v : Fin k → ℝ} (h : 1 ≤ radialWeight v) : radial v = OnePoint.infty :=
  ite_eq_right h.not_gt

theorem radial_of_lt {v : Fin k → ℝ} (h : radialWeight v < 1) :
    radial v = (((1 - radialWeight v)⁻¹ • v : Fin k → ℝ) : Target k) :=
  ite_eq_left h

theorem continuous_radial : Continuous (radial (k := k)) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : radialWeight v < 1
  · have h : radial =ᶠ[𝓝 v] fun w =>
        (((1 - radialWeight w)⁻¹ • w : Fin k → ℝ) : Target k) := by
      filter_upwards [(isOpen_lt continuous_radialWeight continuous_const).mem_nhds hv] with w hw
      exact radial_of_lt hw
    refine ContinuousAt.congr ?_ h.symm
    have hc : ContinuousAt (fun w : Fin k → ℝ => (1 - radialWeight w)⁻¹ • w) v :=
      ((continuousAt_const.sub continuous_radialWeight.continuousAt).inv₀
        (sub_ne_zero.mpr hv.ne')).smul continuousAt_id
    exact OnePoint.continuous_coe.continuousAt.comp hc
  · have hv' : 1 ≤ radialWeight v := not_lt.mp hv
    rw [ContinuousAt, radial_of_le hv']
    intro s hs
    obtain ⟨t, ⟨htc, htk⟩, hts⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hs
    obtain ⟨R, hR0, hR⟩ := htk.isBounded.exists_pos_norm_le
    set δ : ℝ := (2 * ((k : ℝ) * R ^ 2 + 1))⁻¹ with hδ
    have hk : (0 : ℝ) ≤ (k : ℝ) * R ^ 2 := by positivity
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 / 2 := by
      rw [hδ, one_div]
      exact inv_anti₀ two_pos (by linarith)
    have hev : ∀ᶠ w in 𝓝 v, 1 - δ < radialWeight w :=
      (isOpen_lt continuous_const continuous_radialWeight).mem_nhds
        (lt_of_lt_of_le (sub_lt_self 1 hδ0) hv')
    rw [mem_map]
    filter_upwards [hev] with w hw
    apply hts
    by_cases hw1 : radialWeight w < 1
    · rw [radial_of_lt hw1]
      refine Or.inl ⟨_, fun hmem => ?_, rfl⟩
      have h1 : 0 < 1 - radialWeight w := sub_pos.mpr hw1
      have hn := hR _ hmem
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le, inv_mul_le_iff₀ h1] at hn
      have h2 : ‖w‖ ≤ δ * R := hn.trans (mul_le_mul_of_nonneg_right (by linarith) hR0.le)
      have h3 : radialWeight w ≤ (k : ℝ) * (δ * R) ^ 2 :=
        (radialWeight_le w).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) h2 2) (Nat.cast_nonneg _))
      have h4 : δ * (2 * ((k : ℝ) * R ^ 2 + 1)) = 1 := inv_mul_cancel₀ (by positivity)
      have h5 : (k : ℝ) * (δ * R) ^ 2 = δ * (δ * ((k : ℝ) * R ^ 2)) := by ring
      have h6 : δ * ((k : ℝ) * R ^ 2) ≤ 1 / 2 := by nlinarith
      have h7 : δ * (δ * ((k : ℝ) * R ^ 2)) ≤ 1 / 2 * (1 / 2) :=
        mul_le_mul hδ1 h6 (mul_nonneg hδ0.le hk) (by norm_num)
      linarith
    · rw [radial_of_le (not_lt.mp hw1)]
      exact Or.inr rfl

def cubeInterior (N : ℕ) : Set (Fin N → ℝ) := univ.pi fun _ => Ioo 0 1

theorem isOpen_cubeInterior : IsOpen (cubeInterior N) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

def cubeVal (y : I^ Fin N) : Fin N → ℝ := fun i => (y i : ℝ)

@[fun_prop]
theorem continuous_cubeVal : Continuous (cubeVal (N := N)) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

theorem cubeVal_notMem_cubeInterior {y : I^ Fin N} (hy : y ∈ Cube.boundary (Fin N)) :
    cubeVal y ∉ cubeInterior N := by
  obtain ⟨i, h | h⟩ := hy <;> intro hm
  · have := (hm i (mem_univ i)).1
    simp [cubeVal, h] at this
  · have := (hm i (mem_univ i)).2
    simp [cubeVal, h] at this

structure Datum (N k : ℕ) where
  dom : Set (Fin N → ℝ)
  isOpen_dom : IsOpen dom
  dom_subset : dom ⊆ cubeInterior N
  map : (Fin N → ℝ) → (Fin k → ℝ)
  continuousOn_map : ContinuousOn map dom
  isCompact_zeros : IsCompact {y | y ∈ dom ∧ map y = 0}

namespace Datum

def zeros (D : Datum N k) : Set (Fin N → ℝ) := {y | y ∈ D.dom ∧ D.map y = 0}

theorem zeros_subset_dom (D : Datum N k) : D.zeros ⊆ D.dom := fun _ h => h.1

theorem zeros_subset_cube (D : Datum N k) : D.zeros ⊆ cubeInterior N :=
  D.zeros_subset_dom.trans D.dom_subset

structure Admissible (D : Datum N k) (K : Set (Fin N → ℝ)) (ε : ℝ) : Prop where
  isCompact : IsCompact K
  subset_dom : K ⊆ D.dom
  zeros_subset : D.zeros ⊆ interior K
  pos : 0 < ε
  le_norm : ∀ y ∈ K, y ∉ interior K → ε ≤ ‖D.map y‖

theorem exists_admissible (D : Datum N k) : ∃ K ε, D.Admissible K ε := by
  obtain ⟨K, hK, hzK, hKd⟩ := exists_compact_between D.isCompact_zeros D.isOpen_dom
    D.zeros_subset_dom
  have hc : IsCompact (K \ interior K) := hK.diff isOpen_interior
  have hcont : ContinuousOn (fun y => ‖D.map y‖) (K \ interior K) :=
    (D.continuousOn_map.mono (sdiff_subset.trans hKd)).norm
  rcases (K \ interior K).eq_empty_or_nonempty with he | hne
  · exact ⟨K, 1, hK, hKd, hzK, one_pos, fun y hy h => absurd ⟨hy, h⟩ (he ▸ notMem_empty y)⟩
  · obtain ⟨y₀, hy₀, hmin⟩ := hc.exists_isMinOn hne hcont
    refine ⟨K, ‖D.map y₀‖, hK, hKd, hzK, norm_pos_iff.mpr fun h => ?_,
      fun y hy h => hmin ⟨hy, h⟩⟩
    exact hy₀.2 (hzK ⟨hKd hy₀.1, h⟩)

theorem continuous_clamp {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {f : X → (Fin k → ℝ)} (hf : ContinuousOn f K)
    (hb : ∀ y ∈ K, y ∉ interior K → 1 ≤ radialWeight (f y))
    [∀ y, Decidable (y ∈ K)] :
    Continuous fun y => if y ∈ K then radial (f y) else OnePoint.infty := by
  rw [← continuousOn_univ, ← union_compl_self (interior K)]
  have h1 : ContinuousOn (fun y => if y ∈ K then radial (f y) else OnePoint.infty) K :=
    (continuous_radial.comp_continuousOn hf).congr fun y hy => ite_eq_left hy
  have h2 : ContinuousOn (fun y => if y ∈ K then radial (f y) else OnePoint.infty)
      (interior K)ᶜ := by
    refine (continuousOn_const (c := OnePoint.infty)).congr fun y hy => ?_
    by_cases h : y ∈ K
    · rw [ite_eq_left h, radial_of_le (hb y h hy)]
    · rw [ite_eq_right h]
  have h3 : interior K ∪ (interior K)ᶜ = K ∪ (interior K)ᶜ := by
    refine Subset.antisymm (union_subset_union_left _ interior_subset) fun y _ => ?_
    exact em (y ∈ interior K)
  rw [h3]
  exact h1.union_of_isClosed h2 hK isOpen_interior.isClosed_compl

theorem one_le_weight_inv_smul {v : Fin k → ℝ} {ε : ℝ} (hε : 0 < ε) (h : ε ≤ ‖v‖) :
    1 ≤ radialWeight (ε⁻¹ • v) := by
  refine one_le_radialWeight ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, le_inv_mul_iff₀ hε, mul_one]
  exact h

open Classical in
def collapse (D : Datum N k) (K : Set (Fin N → ℝ)) (ε : ℝ) (y : Fin N → ℝ) : Target k :=
  if y ∈ K then radial (ε⁻¹ • D.map y) else OnePoint.infty

theorem continuous_collapse {D : Datum N k} {K : Set (Fin N → ℝ)} {ε : ℝ}
    (h : D.Admissible K ε) : Continuous (D.collapse K ε) := by
  classical
  exact continuous_clamp h.isCompact.isClosed
    ((D.continuousOn_map.mono h.subset_dom).const_smul ε⁻¹)
    fun y hy hi => one_le_weight_inv_smul h.pos (h.le_norm y hy hi)

def loop (D : Datum N k) {K : Set (Fin N → ℝ)} {ε : ℝ} (h : D.Admissible K ε) :
    Ω^ (Fin N) (Target k) OnePoint.infty :=
  ⟨⟨fun y => D.collapse K ε (cubeVal y), (continuous_collapse h).comp continuous_cubeVal⟩,
    fun y hy => by
      classical
      exact ite_eq_right fun hm => cubeVal_notMem_cubeInterior hy (D.dom_subset (h.subset_dom hm))⟩

@[simp]
theorem loop_apply (D : Datum N k) {K : Set (Fin N → ℝ)} {ε : ℝ} (h : D.Admissible K ε)
    (y : I^ Fin N) : D.loop h y = D.collapse K ε (cubeVal y) := rfl

theorem loop_homotopic_of_le {D : Datum N k} {K : Set (Fin N → ℝ)} {ε δ : ℝ}
    (h : D.Admissible K ε) (h' : D.Admissible K δ) (hle : δ ≤ ε) :
    GenLoop.Homotopic (D.loop h) (D.loop h') := by
  classical
  let e : I → ℝ := fun t => (1 - (t : ℝ)) * ε + (t : ℝ) * δ
  have he : ∀ t, δ ≤ e t ∧ e t ≤ ε := fun t => by
    have h0 := t.2.1
    have h1 := t.2.2
    constructor <;> simp only [e] <;> nlinarith
  have hpos : ∀ t, 0 < e t := fun t => h'.pos.trans_le (he t).1
  have hec : Continuous e := by fun_prop
  have hcont : Continuous fun p : I × (Fin N → ℝ) => D.collapse K (e p.1) p.2 := by
    have hK : IsClosed (univ ×ˢ K : Set (I × (Fin N → ℝ))) :=
      isClosed_univ.prod h.isCompact.isClosed
    have hf : ContinuousOn (fun p : I × (Fin N → ℝ) => (e p.1)⁻¹ • D.map p.2) (univ ×ˢ K) :=
      (((hec.comp continuous_fst).inv₀ fun p => (hpos p.1).ne').continuousOn).smul
        (D.continuousOn_map.comp continuous_snd.continuousOn fun p hp => h.subset_dom hp.2)
    have := continuous_clamp hK hf fun p hp hi => by
      rw [interior_prod_eq, interior_univ] at hi
      exact one_le_weight_inv_smul (hpos _)
        ((he _).2.trans (h.le_norm _ hp.2 fun hm => hi ⟨mem_univ _, hm⟩))
    refine this.congr fun p => ?_
    simp [collapse, mem_prod]
  refine ⟨⟨⟨⟨fun p => D.collapse K (e p.1) (cubeVal p.2),
    hcont.comp (continuous_fst.prodMk (continuous_cubeVal.comp continuous_snd))⟩, ?_, ?_⟩, ?_⟩⟩
  · intro y
    simp [e, loop, collapse]
  · intro y
    simp [e, loop, collapse]
  · intro t y hy
    have hm : cubeVal y ∉ K := fun hm =>
      cubeVal_notMem_cubeInterior hy (D.dom_subset (h.subset_dom hm))
    change D.collapse K (e t) (cubeVal y) = D.collapse K ε (cubeVal y)
    simp [collapse, hm]

theorem admissible_of_le {D : Datum N k} {K : Set (Fin N → ℝ)} {ε δ : ℝ}
    (h : D.Admissible K ε) (hδ : 0 < δ) (hle : δ ≤ ε) : D.Admissible K δ :=
  ⟨h.isCompact, h.subset_dom, h.zeros_subset, hδ, fun y hy hi => hle.trans (h.le_norm y hy hi)⟩

theorem loop_eq_of_subset {D : Datum N k} {K L : Set (Fin N → ℝ)} {ε : ℝ}
    (h : D.Admissible K ε) (h' : D.Admissible L ε) (hsub : L ⊆ K)
    (hb : ∀ y ∈ K, y ∉ interior L → ε ≤ ‖D.map y‖) : D.loop h = D.loop h' := by
  classical
  ext y
  simp only [loop_apply, collapse]
  by_cases hL : cubeVal y ∈ L
  · rw [ite_eq_left hL, ite_eq_left (hsub hL)]
  · rw [ite_eq_right hL]
    split_ifs with hK
    · exact radial_of_le (one_le_weight_inv_smul h.pos
        (hb _ hK fun hi => hL (interior_subset hi)))
    · rfl

theorem loop_homotopic {D : Datum N k} {K L : Set (Fin N → ℝ)} {ε δ : ℝ}
    (h : D.Admissible K ε) (h' : D.Admissible L δ) :
    GenLoop.Homotopic (D.loop h) (D.loop h') := by
  set J := K ∩ L with hJ
  have hJc : IsCompact J := h.isCompact.inter h'.isCompact
  have hzJ : D.zeros ⊆ interior J := by
    rw [hJ, interior_inter]
    exact subset_inter h.zeros_subset h'.zeros_subset
  have hsub : (K ∪ L) \ interior J ⊆ D.dom :=
    sdiff_subset.trans (union_subset h.subset_dom h'.subset_dom)
  have hc : IsCompact ((K ∪ L) \ interior J) :=
    (h.isCompact.union h'.isCompact).diff isOpen_interior
  have hex : ∃ m > 0, ∀ y ∈ (K ∪ L) \ interior J, m ≤ ‖D.map y‖ := by
    rcases ((K ∪ L) \ interior J).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => absurd hy (he ▸ notMem_empty y)⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hc.exists_isMinOn hne (D.continuousOn_map.mono hsub).norm
      exact ⟨‖D.map y₀‖, norm_pos_iff.mpr fun h0 => hy₀.2 (hzJ ⟨hsub hy₀, h0⟩),
        fun y hy => hmin hy⟩
  obtain ⟨m, hm, hmle⟩ := hex
  set η := min (min ε δ) m with hη
  have hηpos : 0 < η := lt_min (lt_min h.pos h'.pos) hm
  have hηε : η ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hηδ : η ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hηm : η ≤ m := min_le_right _ _
  have hK := admissible_of_le h hηpos hηε
  have hL := admissible_of_le h' hηpos hηδ
  have hJa : D.Admissible J η :=
    ⟨hJc, inter_subset_left.trans h.subset_dom, hzJ, hηpos,
      fun y hy hi => hηm.trans (hmle y ⟨Or.inl hy.1, hi⟩)⟩
  have e1 : D.loop hK = D.loop hJa :=
    loop_eq_of_subset hK hJa inter_subset_left fun y hy hi => hηm.trans (hmle y ⟨Or.inl hy, hi⟩)
  have e2 : D.loop hL = D.loop hJa :=
    loop_eq_of_subset hL hJa inter_subset_right fun y hy hi => hηm.trans (hmle y ⟨Or.inr hy, hi⟩)
  refine (loop_homotopic_of_le h hK hηε).trans ?_
  rw [e1, ← e2]
  exact (loop_homotopic_of_le h' hL hηδ).symm

def cls (D : Datum N k) : StableGroup N k :=
  Quotient.mk _ (D.loop D.exists_admissible.choose_spec.choose_spec)

theorem cls_eq {D : Datum N k} {K : Set (Fin N → ℝ)} {ε : ℝ} (h : D.Admissible K ε) :
    D.cls = Quotient.mk _ (D.loop h) :=
  Quotient.sound (loop_homotopic _ h)

theorem cls_eq_of_family (D₀ D₁ : Datum N k) (W : Set ((Fin N → ℝ) × ℝ)) (hW : IsOpen W)
    (G : (Fin N → ℝ) × ℝ → (Fin k → ℝ)) (hG : ContinuousOn G W)
    (hZ : IsCompact {p | p ∈ W ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ G p = 0})
    (hcube : ∀ p ∈ W, p.2 ∈ Icc (0 : ℝ) 1 → G p = 0 → p.1 ∈ cubeInterior N)
    (h₀ : ∀ y, (y, (0 : ℝ)) ∈ W ∧ G (y, 0) = 0 ↔ y ∈ D₀.zeros)
    (h₁ : ∀ y, (y, (1 : ℝ)) ∈ W ∧ G (y, 1) = 0 ↔ y ∈ D₁.zeros)
    (e₀ : ∀ y ∈ D₀.dom, (y, (0 : ℝ)) ∈ W → G (y, 0) = D₀.map y)
    (e₁ : ∀ y ∈ D₁.dom, (y, (1 : ℝ)) ∈ W → G (y, 1) = D₁.map y) : D₀.cls = D₁.cls := by
  classical
  set Z := {p | p ∈ W ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ G p = 0} with hZdef
  let O : Set ((Fin N → ℝ) × ℝ) := W ∩ (cubeInterior N ×ˢ univ) ∩
    ({p | p.2 ≠ 0} ∪ D₀.dom ×ˢ univ) ∩ ({p | p.2 ≠ 1} ∪ D₁.dom ×ˢ univ)
  have hO : IsOpen O :=
    ((hW.inter (isOpen_cubeInterior.prod isOpen_univ)).inter
      ((isOpen_ne.preimage continuous_snd).union (D₀.isOpen_dom.prod isOpen_univ))).inter
        ((isOpen_ne.preimage continuous_snd).union (D₁.isOpen_dom.prod isOpen_univ))
  have hZO : Z ⊆ O := by
    rintro ⟨y, t⟩ ⟨hpW, ht, hG0⟩
    refine ⟨⟨⟨hpW, hcube _ hpW ht hG0, mem_univ _⟩, ?_⟩, ?_⟩
    · by_cases h : t = 0
      · subst h
        exact Or.inr ⟨((h₀ y).1 ⟨hpW, hG0⟩).1, mem_univ _⟩
      · exact Or.inl h
    · by_cases h : t = 1
      · subst h
        exact Or.inr ⟨((h₁ y).1 ⟨hpW, hG0⟩).1, mem_univ _⟩
      · exact Or.inl h
  obtain ⟨K, hK, hZK, hKO⟩ := exists_compact_between hZ hO hZO
  have hKW : K ⊆ W := fun p hp => (hKO hp).1.1.1
  set F := (K \ interior K) ∩ (univ ×ˢ Icc (0 : ℝ) 1) with hF
  have hFc : IsCompact F :=
    (hK.diff isOpen_interior).inter_right (isClosed_univ.prod isClosed_Icc)
  have hex : ∃ ε > 0, ∀ p ∈ F, ε ≤ ‖G p‖ := by
    rcases F.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => absurd hp (he ▸ notMem_empty p)⟩
    · have hFW : F ⊆ W := fun p hp => hKW hp.1.1
      obtain ⟨p₀, hp₀, hmin⟩ := hFc.exists_isMinOn hne (hG.mono hFW).norm
      exact ⟨‖G p₀‖, norm_pos_iff.mpr fun h0 => hp₀.1.2 (hZK ⟨hFW hp₀, hp₀.2.2, h0⟩),
        fun p hp => hmin hp⟩
  obtain ⟨ε, hε, hεle⟩ := hex
  have hslice : ∀ (D : Datum N k) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (∀ y, (y, t) ∈ K → y ∈ D.dom) → (∀ y ∈ D.zeros, (y, t) ∈ Z) →
      (∀ y ∈ D.dom, (y, t) ∈ W → G (y, t) = D.map y) →
      D.Admissible ((fun y => (y, t)) ⁻¹' K) ε := by
    intro D t ht hdom hz he
    have hcompact : IsCompact ((fun y : Fin N → ℝ => (y, t)) ⁻¹' K) := by
      have e : (fun y : Fin N → ℝ => (y, t)) ⁻¹' K = Prod.fst '' (K ∩ Prod.snd ⁻¹' {t}) := by
        ext y
        constructor
        · exact fun h => ⟨(y, t), ⟨h, rfl⟩, rfl⟩
        · rintro ⟨⟨z, s⟩, ⟨h, hs⟩, rfl⟩
          rw [mem_preimage, mem_singleton_iff] at hs
          subst hs
          exact h
      rw [e]
      exact (hK.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst
    have hint : (fun y => (y, t)) ⁻¹' interior K ⊆ interior ((fun y => (y, t)) ⁻¹' K) :=
      preimage_interior_subset_interior_preimage (by fun_prop)
    refine ⟨hcompact, hdom, fun y hy => hint (hZK (hz y hy)), hε,
      fun y hy hi => ?_⟩
    rw [← he y (hdom y hy) (hKW hy)]
    exact hεle _ ⟨⟨hy, fun h => hi (hint h)⟩, mem_univ _, ht⟩
  have a₀ : D₀.Admissible ((fun y => (y, (0 : ℝ))) ⁻¹' K) ε :=
    hslice D₀ 0 (by simp)
      (fun y hy => by
        rcases (hKO hy).1.2 with h | h
        · exact (h rfl).elim
        · exact h.1)
      (fun y hy => ⟨((h₀ y).2 hy).1, by simp, ((h₀ y).2 hy).2⟩) e₀
  have a₁ : D₁.Admissible ((fun y => (y, (1 : ℝ))) ⁻¹' K) ε :=
    hslice D₁ 1 (by simp)
      (fun y hy => by
        rcases (hKO hy).2 with h | h
        · exact (h rfl).elim
        · exact h.1)
      (fun y hy => ⟨((h₁ y).2 hy).1, by simp, ((h₁ y).2 hy).2⟩) e₁
  rw [cls_eq a₀, cls_eq a₁]
  refine Quotient.sound ?_
  let J : Set (I × (Fin N → ℝ)) := (fun p => (p.2, (p.1 : ℝ))) ⁻¹' K
  have hcont : Continuous fun p : I × (Fin N → ℝ) =>
      if p ∈ J then radial (ε⁻¹ • G (p.2, (p.1 : ℝ))) else OnePoint.infty := by
    have hmap : Continuous fun p : I × (Fin N → ℝ) => (p.2, (p.1 : ℝ)) := by fun_prop
    refine continuous_clamp (hK.isClosed.preimage hmap)
      ((hG.comp hmap.continuousOn fun p hp => hKW hp).const_smul ε⁻¹) fun p hp hi => ?_
    exact one_le_weight_inv_smul hε (hεle _
      ⟨⟨hp, fun h => hi (preimage_interior_subset_interior_preimage hmap h)⟩, mem_univ _, p.1.2⟩)
  refine ⟨⟨⟨⟨_, hcont.comp (continuous_fst.prodMk (continuous_cubeVal.comp continuous_snd))⟩,
    ?_, ?_⟩, ?_⟩⟩
  · intro y
    change (if (cubeVal y, (0 : ℝ)) ∈ K then radial (ε⁻¹ • G (cubeVal y, 0))
      else OnePoint.infty) = D₀.collapse _ ε (cubeVal y)
    unfold collapse
    by_cases h : (cubeVal y, (0 : ℝ)) ∈ K
    · rw [ite_eq_left h, ite_eq_left (show cubeVal y ∈ (fun y => (y, (0 : ℝ))) ⁻¹' K from h),
        e₀ _ (a₀.subset_dom h) (hKW h)]
    · rw [ite_eq_right h, ite_eq_right (show cubeVal y ∉ (fun y => (y, (0 : ℝ))) ⁻¹' K from h)]
  · intro y
    change (if (cubeVal y, (1 : ℝ)) ∈ K then radial (ε⁻¹ • G (cubeVal y, 1))
      else OnePoint.infty) = D₁.collapse _ ε (cubeVal y)
    unfold collapse
    by_cases h : (cubeVal y, (1 : ℝ)) ∈ K
    · rw [ite_eq_left h, ite_eq_left (show cubeVal y ∈ (fun y => (y, (1 : ℝ))) ⁻¹' K from h),
        e₁ _ (a₁.subset_dom h) (hKW h)]
    · rw [ite_eq_right h, ite_eq_right (show cubeVal y ∉ (fun y => (y, (1 : ℝ))) ⁻¹' K from h)]
  · intro t y hy
    have h : ∀ s : ℝ, (cubeVal y, s) ∉ K := fun s hm =>
      cubeVal_notMem_cubeInterior hy (hKO hm).1.1.2.1
    change (if (cubeVal y, (t : ℝ)) ∈ K then radial (ε⁻¹ • G (cubeVal y, t))
      else OnePoint.infty) = D₀.collapse _ ε (cubeVal y)
    unfold collapse
    rw [ite_eq_right (h _), ite_eq_right (show cubeVal y ∉ (fun y => (y, (0 : ℝ))) ⁻¹' K from h 0)]

theorem cls_congr {D₀ D₁ : Datum N k} (hz : D₀.zeros = D₁.zeros)
    (h : EqOn D₀.map D₁.map (D₀.dom ∩ D₁.dom)) : D₀.cls = D₁.cls := by
  refine cls_eq_of_family D₀ D₁ ((D₀.dom ∩ D₁.dom) ×ˢ univ)
    ((D₀.isOpen_dom.inter D₁.isOpen_dom).prod isOpen_univ) (fun p => D₀.map p.1)
    (D₀.continuousOn_map.comp continuousOn_fst fun p hp => hp.1.1) ?_ (fun p hp _ _ =>
      D₀.dom_subset hp.1.1) ?_ ?_ (fun _ _ _ => rfl) fun y hy hm => h hm.1
  · have e : {p : (Fin N → ℝ) × ℝ | p ∈ (D₀.dom ∩ D₁.dom) ×ˢ univ ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
        D₀.map p.1 = 0} = D₀.zeros ×ˢ Icc (0 : ℝ) 1 := by
      ext ⟨y, t⟩
      constructor
      · rintro ⟨⟨hd, -⟩, ht, h0⟩
        exact ⟨⟨hd.1, h0⟩, ht⟩
      · rintro ⟨hy, ht⟩
        have hy' : y ∈ D₁.zeros := hz ▸ hy
        exact ⟨⟨⟨hy.1, hy'.1⟩, mem_univ _⟩, ht, hy.2⟩
    rw [e]
    exact D₀.isCompact_zeros.prod isCompact_Icc
  · intro y
    constructor
    · rintro ⟨⟨hd, -⟩, h0⟩
      exact ⟨hd.1, h0⟩
    · intro hy
      have hy' : y ∈ D₁.zeros := hz ▸ hy
      exact ⟨⟨⟨hy.1, hy'.1⟩, mem_univ _⟩, hy.2⟩
  · intro y
    constructor
    · rintro ⟨⟨hd, -⟩, h0⟩
      exact hz ▸ show y ∈ D₀.zeros from ⟨hd.1, h0⟩
    · intro hy
      have hy' : y ∈ D₀.zeros := hz.symm ▸ hy
      exact ⟨⟨⟨hy'.1, hy.1⟩, mem_univ _⟩, hy'.2⟩

structure Motion (N : ℕ) where
  toFun : ℝ → (Fin N → ℝ) → (Fin N → ℝ)
  invFun : ℝ → (Fin N → ℝ) → (Fin N → ℝ)
  continuous_toFun : Continuous fun p : (Fin N → ℝ) × ℝ => toFun p.2 p.1
  continuous_invFun : Continuous fun p : (Fin N → ℝ) × ℝ => invFun p.2 p.1
  left_inv : ∀ t y, invFun t (toFun t y) = y
  right_inv : ∀ t y, toFun t (invFun t y) = y

def Motion.at (Φ : Motion N) (t : ℝ) : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) where
  toFun := Φ.toFun t
  invFun := Φ.invFun t
  left_inv := Φ.left_inv t
  right_inv := Φ.right_inv t
  continuous_toFun := Φ.continuous_toFun.comp (continuous_id.prodMk continuous_const)
  continuous_invFun := Φ.continuous_invFun.comp (continuous_id.prodMk continuous_const)

def transport (D : Datum N k) (h : (Fin N → ℝ) ≃ₜ (Fin N → ℝ))
    (hz : ∀ y ∈ D.zeros, h y ∈ cubeInterior N) : Datum N k where
  dom := h.symm ⁻¹' D.dom ∩ cubeInterior N
  isOpen_dom := (D.isOpen_dom.preimage h.symm.continuous).inter isOpen_cubeInterior
  dom_subset := inter_subset_right
  map y := D.map (h.symm y)
  continuousOn_map := D.continuousOn_map.comp h.symm.continuous.continuousOn fun _ hy => hy.1
  isCompact_zeros := by
    have e : {y | y ∈ h.symm ⁻¹' D.dom ∩ cubeInterior N ∧ D.map (h.symm y) = 0} =
        h '' D.zeros := by
      ext y
      constructor
      · rintro ⟨⟨hd, -⟩, h0⟩
        exact ⟨h.symm y, ⟨hd, h0⟩, h.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨?_, hz x hx⟩, ?_⟩
        · rw [mem_preimage, h.symm_apply_apply]
          exact hx.1
        · rw [h.symm_apply_apply]
          exact hx.2
    rw [e]
    exact D.isCompact_zeros.image h.continuous

theorem transport_zeros (D : Datum N k) (h : (Fin N → ℝ) ≃ₜ (Fin N → ℝ))
    (hz : ∀ y ∈ D.zeros, h y ∈ cubeInterior N) : (D.transport h hz).zeros = h '' D.zeros := by
  ext y
  constructor
  · rintro ⟨⟨hd, -⟩, h0⟩
    exact ⟨h.symm y, ⟨hd, h0⟩, h.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨?_, hz x hx⟩, ?_⟩
    · rw [mem_preimage, h.symm_apply_apply]
      exact hx.1
    · change D.map (h.symm (h x)) = 0
      rw [h.symm_apply_apply]
      exact hx.2

theorem cls_transport (D : Datum N k) (Φ : Motion N) (h0 : ∀ y, Φ.toFun 0 y = y)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ D.zeros, Φ.toFun t y ∈ cubeInterior N) :
    (D.transport (Φ.at 1) fun y hy => show Φ.at 1 y ∈ cubeInterior N from
      hz 1 (by simp) y hy).cls = D.cls := by
  symm
  set D' := D.transport (Φ.at 1) fun y hy => show Φ.at 1 y ∈ cubeInterior N from
      hz 1 (by simp) y hy with hD'
  have hinv0 : ∀ y, Φ.invFun 0 y = y := fun y => by
    conv_lhs => rw [← h0 y]
    exact Φ.left_inv 0 y
  refine cls_eq_of_family D D' ((fun p => Φ.invFun p.2 p.1) ⁻¹' D.dom)
    (D.isOpen_dom.preimage Φ.continuous_invFun) (fun p => D.map (Φ.invFun p.2 p.1))
    (D.continuousOn_map.comp Φ.continuous_invFun.continuousOn fun _ hp => hp) ?_ ?_ ?_ ?_ ?_ ?_
  · have e : {p : (Fin N → ℝ) × ℝ | p ∈ (fun p => Φ.invFun p.2 p.1) ⁻¹' D.dom ∧
        p.2 ∈ Icc (0 : ℝ) 1 ∧ D.map (Φ.invFun p.2 p.1) = 0} =
        (fun q : (Fin N → ℝ) × ℝ => (Φ.toFun q.2 q.1, q.2)) '' (D.zeros ×ˢ Icc (0 : ℝ) 1) := by
      ext ⟨y, t⟩
      constructor
      · rintro ⟨hd, ht, h⟩
        exact ⟨(Φ.invFun t y, t), ⟨⟨hd, h⟩, ht⟩, by simp [Φ.right_inv]⟩
      · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨?_, hs, ?_⟩
        · change Φ.invFun s (Φ.toFun s x) ∈ D.dom
          rw [Φ.left_inv]
          exact hx.1
        · rw [Φ.left_inv]
          exact hx.2
    rw [e]
    exact (D.isCompact_zeros.prod isCompact_Icc).image (Φ.continuous_toFun.prodMk continuous_snd)
  · rintro ⟨y, t⟩ hd ht h
    have := hz t ht (Φ.invFun t y) ⟨hd, h⟩
    rwa [Φ.right_inv] at this
  · intro y
    change Φ.invFun 0 y ∈ D.dom ∧ D.map (Φ.invFun 0 y) = 0 ↔ y ∈ D.zeros
    rw [hinv0]
    rfl
  · intro y
    rw [hD', transport_zeros]
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨Φ.invFun 1 y, ⟨hd, h⟩, Φ.right_inv 1 y⟩
    · rintro ⟨x, hx, rfl⟩
      change Φ.invFun 1 (Φ.toFun 1 x) ∈ D.dom ∧ D.map (Φ.invFun 1 (Φ.toFun 1 x)) = 0
      rw [Φ.left_inv]
      exact hx
  · intro y _ _
    change D.map (Φ.invFun 0 y) = D.map y
    rw [hinv0]
  · intro y _ _
    rfl

end Datum

end Novikov.HomotopySphere.Framed
