module

public import Novikov.StableHomeomorphism.End.Middle.Relative
public import Novikov.StableHomeomorphism.End.Region
public import Novikov.StableHomeomorphism.End.Cut.Handle
public import Novikov.StableHomeomorphism.End.Simply.VanKampen
public import Novikov.StableHomeomorphism.End.Cut.HCobordism
public import Novikov.SmoothCobordism.Fundamental.Realize
public import Novikov.SmoothCobordism.LevelGroup.Basic
public import Novikov.SmoothCobordism.MorseExistence.Existence

@[expose] public section

noncomputable section

open Set Function Topology Metric
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.SmoothCobordism.LevelGroup Novikov.Fibering
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

theorem simplyConnectedSpace_of_reflects {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [PathConnectedSpace A] [SimplyConnectedSpace X] (f : C(A, X)) (h : Reflects f) :
    SimplyConnectedSpace A := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, fun {x y} p q => ?_⟩
  have h1 := h x (p.trans q.symm) (SimplyConnectedSpace.paths_homotopic _ _)
  have h2 := Path.Homotopic.Quotient.eq.2 h1
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h2
  have h3 := congrArg (fun z => z.trans (Path.Homotopic.Quotient.mk q)) h2
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at h3
  exact Path.Homotopic.Quotient.eq.1 h3

theorem subsingleton_homology_one (X : Type u) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [SimplyConnectedSpace X] : Subsingleton (Homology ℤ X 1) := by
  refine Novikov.HomotopySphere.EvenSurgery.subsingleton_homology_of_homotopyGroup 2
    (fun i h0 h2 x => ?_) 0 (by omega)
  obtain rfl : i = 1 := by omega
  exact (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).subsingleton

theorem subsingleton_relative_of_simplyConnected {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [SimplyConnectedSpace X] (A : Set X) [PathConnectedSpace A]
    (i : ℕ) (hi : i ≤ 1) : Subsingleton ((Relative.complex ℤ A).Homology i) := by
  have : Nonempty A := PathConnectedSpace.nonempty
  match i, hi with
  | 0, _ => exact Relative.subsingleton_zero ℤ A
  | 1, _ =>
    have := subsingleton_homology_one X
    exact subsingleton_relative_succ A 0 (fun y => ⟨0, Subsingleton.elim _ _⟩)
      (Homology.injective_map_zero ℤ _)

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

namespace Cut

variable (c d : Cut m W)

theorem exists_collar_interior (hsub : d.side ⊆ interior c.side) :
    ∃ ε > (0 : ℝ), ∀ s, ∀ t ∈ Ioo (-ε) ε, d.map (s, t) ∈ interior c.side := by
  have hn : IsOpen (d.map ⁻¹' interior c.side) :=
    isOpen_interior.preimage d.smooth.isOpenEmbedding.continuous
  have h0 : (univ : Set d.S) ×ˢ ({0} : Set ℝ) ⊆ d.map ⁻¹' interior c.side := by
    rintro ⟨s, t⟩ ⟨-, rfl : t = 0⟩
    exact hsub ((d.mem_side s 0).2 le_rfl)
  obtain ⟨U, V, -, hV, hU, h0V, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hn h0
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  refine ⟨ε, hε, fun s t ht => hUV ⟨hU (mem_univ s), hb ?_⟩⟩
  rw [Real.ball_eq_Ioo]
  simpa using ht

theorem simplyConnectedSpace_region [SimplyConnectedSpace W] [SimplyConnectedSpace c.S]
    [SimplyConnectedSpace d.S] (hsub : d.side ⊆ interior c.side) :
    SimplyConnectedSpace (region c d) := by
  obtain ⟨ε, hε, hcol⟩ := c.exists_collar_interior d hsub
  set U : Set W := c.side ∪ c.bicollar (Ioi (-1)) with hUdef
  have : SimplyConnectedSpace U := (c.simplyConnectedSpace_of_collar).1
  set V₁ : Set W := d.side ∪ d.bicollar (Ioi (-ε)) with hV₁
  set V₂ : Set W := d.coside ∪ d.bicollar (Iio ε) with hV₂
  have hV₁o : IsOpen V₁ := d.isOpen_side_union_bicollar (neg_lt_zero.2 hε)
  have hV₂o : IsOpen V₂ := d.isOpen_coside_union_bicollar hε
  have hV₁U : V₁ ⊆ U := by
    refine union_subset (fun x hx => Or.inl (interior_subset (hsub hx))) ?_
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    refine Or.inl ?_
    by_cases h : t < ε
    · exact interior_subset (hcol s t ⟨ht, h⟩)
    · exact interior_subset (hsub ((d.mem_side s t).2 (hε.le.trans (not_lt.1 h))))
  have hover : V₁ ∩ V₂ = d.bicollar (Ioo (-ε) ε) := by
    ext x
    by_cases h : x ∈ range d.map
    · obtain ⟨⟨s, t⟩, rfl⟩ := h
      simp only [hV₁, hV₂, mem_inter_iff, mem_union, d.mem_side, d.mem_coside, d.map_mem_bicollar,
        mem_Ioi, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1.elim (fun h => by linarith) id, h2.elim (fun h => by linarith) id⟩
      · exact fun h => ⟨Or.inr h.1, Or.inr h.2⟩
    have hn (J : Set ℝ) : x ∉ d.bicollar J := fun ⟨p, _, hp⟩ => h ⟨p, hp⟩
    simp only [hV₁, hV₂, mem_inter_iff, mem_union, hn, or_false, iff_false, not_and]
    intro h1 h2
    obtain ⟨s, rfl⟩ := d.mem_level h1 h2
    exact h ⟨(s, 0), rfl⟩
  have : SimplyConnectedSpace (Ioo (-ε) ε) := by
    have : ContractibleSpace (Ioo (-ε) ε) :=
      (convex_Ioo _ _).contractibleSpace ⟨0, neg_lt_zero.2 hε, hε⟩
    infer_instance
  have : SimplyConnectedSpace (d.S × Ioo (-ε) ε) := simplyConnectedSpace_prod
  have hI : SimplyConnectedSpace (d.bicollar (Ioo (-ε) ε)) := by
    have hf : IsEmbedding fun p : d.S × Ioo (-ε) ε => d.map (p.1, p.2.1) :=
      d.smooth.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
    have hr : range (fun p : d.S × Ioo (-ε) ε => d.map (p.1, p.2.1)) = d.bicollar (Ioo (-ε) ε) := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩, rfl⟩
      · rintro ⟨p, ⟨-, hp⟩, rfl⟩
        exact ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
    exact (hf.toHomeomorph.trans (Homeomorph.setCongr hr)).symm.toHomotopyEquiv.simplyConnectedSpace
  set A : Set U := Subtype.val ⁻¹' V₂ with hA
  set B : Set U := Subtype.val ⁻¹' V₁ with hB
  have hcov : A ∪ B = univ := by
    refine eq_univ_of_forall fun x => ?_
    have h : x.1 ∈ d.side ∪ d.coside := by rw [d.side_union_coside]; trivial
    exact h.symm.imp Or.inl Or.inl
  have hAB : SimplyConnectedSpace (A ∩ B : Set U) := by
    have hs : d.bicollar (Ioo (-ε) ε) ⊆ U := by
      rw [← hover]
      exact inter_subset_left.trans hV₁U
    have he : IsEmbedding fun x : (A ∩ B : Set U) => x.1.1 :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hr : range (fun x : (A ∩ B : Set U) => x.1.1) = d.bicollar (Ioo (-ε) ε) := by
      rw [← hover]
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y.2.2, y.2.1⟩
      · intro hx
        exact ⟨⟨⟨x, hV₁U hx.1⟩, hx.2, hx.1⟩, rfl⟩
    exact (he.toHomeomorph.trans (Homeomorph.setCongr hr)).toHomotopyEquiv.simplyConnectedSpace
  have hAs : SimplyConnectedSpace A :=
    ChapterVI.simplyConnectedSpace_of_cover (hV₂o.preimage continuous_subtype_val)
      (hV₁o.preimage continuous_subtype_val) hcov
  set Q : Set W := U ∩ V₂ with hQ
  have hQs : SimplyConnectedSpace Q := by
    have he : IsEmbedding fun x : A => x.1.1 := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hr : range (fun x : A => x.1.1) = Q := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y.1.2, y.2⟩
      · intro hx
        exact ⟨⟨⟨x, hx.1⟩, hx.2⟩, rfl⟩
    exact (he.toHomeomorph.trans (Homeomorph.setCongr hr)).symm.toHomotopyEquiv.simplyConnectedSpace
  have hmin (y : Q) (s : d.S) (t : ℝ) (h : d.map (s, t) = y.1) (ht : 0 ≤ t) :
      d.slide (fun t => min t 0) y.1 = d.map (s, 0) := by
    rw [← h, d.slide_map]
    simp only [min_eq_right ht]
  have hcont1 : Continuous fun y : Q => d.slide (fun t => min t 0) y.1 := by
    refine d.continuous_slide continuous_subtype_val (g := fun _ t => min t 0)
      (continuous_snd.min continuous_const) (V := d.sideᶜ) d.isClosed.isOpen_compl
      (fun y hy => ?_) (fun y => ?_)
    · refine d.slide_eq_self fun s t h => min_eq_left (le_of_lt (not_le.1 fun h' => hy ?_))
      rw [← h]
      exact (d.mem_side s t).2 h'
    · by_cases h : y.1 ∈ d.side
      · refine Or.inr (y.2.2.elim (fun h' => ?_) fun ⟨p, _, hp⟩ => ⟨p, hp⟩)
        obtain ⟨s, hs⟩ := d.mem_level h h'
        exact ⟨(s, 0), hs⟩
      · exact Or.inl h
  have hr1 (y : Q) : d.slide (fun t => min t 0) y.1 ∈ d.coside ∧
      d.slide (fun t => min t 0) y.1 ∈ U := by
    by_cases h : y.1 ∈ range d.map
    · obtain ⟨⟨s, t⟩, hst⟩ := h
      rw [← hst, d.slide_map]
      refine ⟨(d.mem_coside s _).2 (min_le_right _ _), ?_⟩
      rcases le_total t 0 with ht | ht
      · simp only [min_eq_left ht, hst]
        exact y.2.1
      · simp only [min_eq_right ht]
        exact Or.inl (interior_subset (hsub ((d.mem_side s 0).2 le_rfl)))
    · rw [d.slide_off _ h]
      exact ⟨y.2.2.elim id fun ⟨p, _, hp⟩ => (h ⟨p, hp⟩).elim, y.2.1⟩
  have hcont2 : Continuous fun y : Q => c.slide (fun t => max t 0) (d.slide (fun t => min t 0) y.1) := by
    refine c.continuous_slide hcont1 (g := fun _ t => max t 0)
      (continuous_snd.max continuous_const) (V := interior c.side) isOpen_interior
      (fun y hy => ?_) (fun y => ?_)
    · refine c.slide_eq_self fun s t h => max_eq_left (le_of_lt ((c.mem_interior_side s t).1 ?_))
      rw [h]
      exact hy
    · rcases (hr1 y).2 with h | ⟨p, _, hp⟩
      · by_cases h' : d.slide (fun t => min t 0) y.1 ∈ interior c.side
        · exact Or.inl h'
        · obtain ⟨s, hs⟩ := c.mem_level h h'
          exact Or.inr ⟨(s, 0), hs⟩
      · exact Or.inr ⟨p, hp⟩
  have hr2 (y : Q) : c.slide (fun t => max t 0) (d.slide (fun t => min t 0) y.1) ∈ region c d := by
    obtain ⟨h1, h2⟩ := hr1 y
    generalize d.slide (fun t => min t 0) y.1 = z at h1 h2
    by_cases h : z ∈ range c.map
    · obtain ⟨⟨s, t⟩, rfl⟩ := h
      rw [c.slide_map]
      refine ⟨(c.mem_side s _).2 (le_max_right _ _), ?_⟩
      rcases le_total 0 t with ht | ht
      · simpa only [max_eq_left ht] using h1
      · simp only [max_eq_right ht]
        intro h'
        have := (c.mem_interior_side s 0).1 (hsub (interior_subset h'))
        exact lt_irrefl 0 this
    · rw [c.slide_off _ h]
      exact ⟨h2.elim id fun ⟨p, _, hp⟩ => (h ⟨p, hp⟩).elim, h1⟩
  have hRQ : region c d ⊆ Q := fun x hx => ⟨Or.inl hx.1, Or.inl hx.2⟩
  refine simplyConnectedSpace_of_retract
    ⟨inclusion hRQ, continuous_inclusion hRQ⟩
    ⟨fun y => ⟨_, hr2 y⟩, hcont2.subtype_mk _⟩ fun x => Subtype.ext ?_
  change c.slide (fun t => max t 0) (d.slide (fun t => min t 0) x.1) = x.1
  have h1 : d.slide (fun t => min t 0) x.1 = x.1 := by
    refine d.slide_eq_self fun s t h => min_eq_left ((d.mem_coside s t).1 ?_)
    rw [h]
    exact x.2.2
  rw [h1]
  refine c.slide_eq_self fun s t h => max_eq_left ((c.mem_side s t).1 ?_)
  rw [h]
  exact x.2.1

def regionPoint [IsManifold (closedModel (m + 2)) ∞ W] [T2Space W] [SecondCountableTopology W]
    (hsub : d.side ⊆ interior c.side) (hc : IsCompact (region c d))
    (x : (regionCobordism c d hsub hc).total) : region c d :=
  x

section Level

variable [IsManifold (closedModel (m + 2)) ∞ W] [T2Space W] [SecondCountableTopology W]
  (hsub : d.side ⊆ interior c.side) (hc : IsCompact (region c d))

theorem exists_cut_of_morse [Nonempty d.S] (g : (regionCobordism c d hsub hc).MorseFunction)
    (hreg : ∀ p ∈ g.criticalPoints, g p ≠ 1 / 2) :
    ∃ e : Cut m W, d.side ⊆ interior e.side ∧ e.side ⊆ interior c.side ∧
      (∀ x, x ∈ e.level ↔ ∃ y, (c.regionPoint d hsub hc y).1 = x ∧ g y = 1 / 2) ∧
      ∀ x ∈ c.side, x ∈ e.coside ↔ ∃ y, (c.regionPoint d hsub hc y).1 = x ∧ g y ≤ 1 / 2 := by
  classical
  let := chartedSpace (regionChart c d) (mem_regionChart_source c d hsub)
  have : IsManifold (cobordismModel (m + 1)) ∞ (region c d) :=
    isManifold (regionChart c d) (mem_regionChart_source c d hsub)
  have : CompactSpace (region c d) := isCompact_iff_compactSpace.1 hc
  let gR : region c d → ℝ := g.toFun
  have hgs : ContMDiff (cobordismModel (m + 1)) 𝓘(ℝ) ∞ gR := g.contMDiff
  have hgc : Continuous gR := hgs.continuous
  have hlow (x : region c d) (hx : x.1 ∈ c.level) : gR x = 0 := by
    obtain ⟨s, hs⟩ := hx
    refine (g.eq_zero_iff x).2 ⟨(⟨s, mem_univ _⟩ : (univ : Set c.S)), ?_⟩
    exact Subtype.ext (show c.map (s, 0) = x.1 from hs)
  have hup (x : region c d) (hx : x.1 ∈ d.side) : gR x = 1 := by
    obtain ⟨s, hs⟩ := d.mem_level hx x.2.2
    refine (g.eq_one_iff x).2 ⟨(⟨s, mem_univ _⟩ : (univ : Set d.S)), ?_⟩
    exact Subtype.ext (show d.map (s, 0) = x.1 from hs)
  obtain ⟨s₀⟩ := ‹Nonempty d.S›
  let z₀ : region c d := ⟨d.map (s₀, 0), level_upper_mem c d hsub s₀⟩
  let ρ : W → region c d := fun y => if h : y ∈ region c d then ⟨y, h⟩ else z₀
  have hρ (x : region c d) : ρ x.1 = x := dite_eq_left x.2
  let O₁ : Set W := interior c.side ∩ d.sideᶜ
  have hO₁ : IsOpen O₁ := isOpen_interior.inter d.isClosed.isOpen_compl
  have hO₁R : O₁ ⊆ region c d := fun x hx =>
    ⟨interior_subset hx.1, fun h => hx.2 (interior_subset h)⟩
  have hρval (y : W) (hy : y ∈ O₁) : (ρ y).1 = y := by
    change (dite _ _ _ : region c d).1 = y
    rw [dite_eq_left (hO₁R hy)]
  have hρs : ContMDiffOn (closedModel (m + 2)) (cobordismModel (m + 1)) ∞ ρ O₁ :=
    contMDiffOn_of_val (regionChart c d) (mem_regionChart_source c d hsub)
      (contMDiffOn_id.congr hρval)
  let G : W → ℝ := gR ∘ ρ
  have hGs : ContMDiffOn (closedModel (m + 2)) 𝓘(ℝ) ∞ G O₁ := hgs.comp_contMDiffOn hρs
  let f : W → ℝ := fun y =>
    if y ∈ region c d then signStep (4 * (G y - 1 / 2)) else if y ∈ d.side then 1 else -1
  have hfR (x : region c d) : f x.1 = signStep (4 * (gR x - 1 / 2)) := by
    change ite _ (signStep (4 * (gR (ρ x.1) - 1 / 2))) _ = _
    rw [ite_eq_left x.2, hρ]
  have hfo (y : W) (hy : y ∉ region c d) : f y = if y ∈ d.side then 1 else -1 := ite_eq_right hy
  let Khi : Set W := Subtype.val '' (gR ⁻¹' Ici (1 / 4))
  let Klo : Set W := Subtype.val '' (gR ⁻¹' Iic (3 / 4))
  have hKhi : IsClosed Khi :=
    ((isClosed_Ici.preimage hgc).isCompact.image continuous_subtype_val).isClosed
  have hKlo : IsClosed Klo :=
    ((isClosed_Iic.preimage hgc).isCompact.image continuous_subtype_val).isClosed
  let N : Set W := (d.side ∪ Khi)ᶜ
  let P : Set W := (c.coside ∪ Klo)ᶜ
  have hN : IsOpen N := (d.isClosed.union hKhi).isOpen_compl
  have hP : IsOpen P := (c.isClosed_coside.union hKlo).isOpen_compl
  have hfN (y : W) (hy : y ∈ N) : f y = -1 := by
    by_cases h : y ∈ region c d
    · have h1 : gR ⟨y, h⟩ < 1 / 4 :=
        not_le.1 fun h' => hy (Or.inr ⟨⟨y, h⟩, h', rfl⟩)
      have h2 : 4 * (gR ⟨y, h⟩ - 1 / 2) < -1 := by linarith
      rw [hfR ⟨y, h⟩, signStep_of_one_le_abs (by rw [abs_of_neg (by linarith)]; linarith),
        ite_eq_right (by linarith)]
    · rw [hfo y h, ite_eq_right fun h' => hy (Or.inl h')]
  have hfP (y : W) (hy : y ∈ P) : f y = 1 := by
    by_cases h : y ∈ region c d
    · have h1 : 3 / 4 < gR ⟨y, h⟩ :=
        not_le.1 fun h' => hy (Or.inr ⟨⟨y, h⟩, h', rfl⟩)
      have h2 : 1 < 4 * (gR ⟨y, h⟩ - 1 / 2) := by linarith
      rw [hfR ⟨y, h⟩, signStep_of_one_le_abs (by rw [abs_of_pos (by linarith)]; linarith),
        ite_eq_left (by linarith)]
    · have h1 : y ∈ c.side := by
        by_contra h'
        exact hy (Or.inl fun h'' => h' (interior_subset h''))
      have h2 : y ∈ d.side := by
        by_contra h'
        exact h ⟨h1, fun h'' => h' (interior_subset h'')⟩
      rw [hfo y h, ite_eq_left h2]
  have hcov (y : W) : y ∈ O₁ ∨ y ∈ N ∨ y ∈ P := by
    by_cases h1 : y ∈ interior c.side
    · by_cases h2 : y ∈ d.side
      · refine Or.inr (Or.inr fun h => h.elim (fun h => h h1) ?_)
        rintro ⟨x, hx, rfl⟩
        have := hup x h2
        rw [mem_preimage, this, mem_Iic] at hx
        linarith
      · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr (Or.inl fun h => h.elim (fun h => h1 (hsub h)) ?_)
      rintro ⟨x, hx, rfl⟩
      have := hlow x (c.mem_level x.2.1 h1)
      rw [mem_preimage, this, mem_Ici] at hx
      linarith
  have hfs : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ f := by
    intro y
    rcases hcov y with h | h | h
    · have h1 : ContMDiffOn (closedModel (m + 2)) 𝓘(ℝ) ∞
          (fun z => signStep (4 * (G z - 1 / 2))) O₁ :=
        contDiff_signStep.contMDiff.comp_contMDiffOn
          ((contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn hGs)
      exact (h1.congr fun z hz => ite_eq_left (hO₁R hz)).contMDiffAt (hO₁.mem_nhds h)
    · exact (contMDiff_const (c := (-1 : ℝ))).contMDiffAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hN.mem_nhds h) hfN)
    · exact (contMDiff_const (c := (1 : ℝ))).contMDiffAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hP.mem_nhds h) hfP)
  have hfR0 (y : W) (hy : f y = 0) : ∃ x : region c d, x.1 = y ∧ gR x = 1 / 2 := by
    by_cases h : y ∈ region c d
    · rw [hfR ⟨y, h⟩] at hy
      have := signStep_eq_zero hy
      exact ⟨⟨y, h⟩, rfl, by linarith⟩
    · rw [hfo y h] at hy
      split at hy <;> norm_num at hy
  have hfreg (y : W) (hy : f y = 0) : mfderiv (closedModel (m + 2)) 𝓘(ℝ) f y ≠ 0 := by
    intro hd
    obtain ⟨x, hxy, hx⟩ := hfR0 y hy
    have hyO : y ∈ O₁ := by
      rcases hcov y with h | h | h
      · exact h
      · rw [hfN y h] at hy
        norm_num at hy
      · rw [hfP y h] at hy
        norm_num at hy
    have hGy : G y = 1 / 2 := by
      change gR (ρ y) = 1 / 2
      rw [← hxy, hρ, hx]
    have hGc : ContinuousAt G y := (hGs.continuousOn.continuousAt (hO₁.mem_nhds hyO))
    have hnear : G =ᶠ[𝓝 y] (fun t : ℝ => t / 4 + 1 / 2) ∘ f := by
      have h1 : ∀ᶠ z in 𝓝 y, G z ∈ Ioo (3 / 8 : ℝ) (5 / 8) :=
        hGc.eventually (Ioo_mem_nhds (by rw [hGy]; norm_num) (by rw [hGy]; norm_num))
      filter_upwards [h1, hO₁.mem_nhds hyO] with z hz hzO
      have h2 : |4 * (G z - 1 / 2)| ≤ 1 / 2 :=
        abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
      change G z = f z / 4 + 1 / 2
      rw [show f z = signStep (4 * (G z - 1 / 2)) from ite_eq_left (hO₁R hzO),
        signStep_of_abs_le h2]
      ring
    have hfd : HasMFDerivAt (closedModel (m + 2)) 𝓘(ℝ) f y 0 := by
      rw [← hd]
      exact ((hfs y).mdifferentiableAt (by simp)).hasMFDerivAt
    have haff : DifferentiableAt ℝ (fun t : ℝ => t / 4 + 1 / 2) (f y) := by fun_prop
    have hGd : HasMFDerivAt (closedModel (m + 2)) 𝓘(ℝ) G y 0 := by
      refine ((haff.hasFDerivAt.hasMFDerivAt.comp y hfd).congr_of_eventuallyEq
        hnear).congr_mfderiv ?_
      ext v
      exact map_zero (fderiv ℝ (fun s : ℝ => s / 4 + 1 / 2) (f y))
    have hcomp : G ∘ (Subtype.val : region c d → W) = gR :=
      funext fun z => congrArg gR (hρ z)
    have hval : MDifferentiableAt (cobordismModel (m + 1)) (closedModel (m + 2))
        (Subtype.val : region c d → W) x :=
      ((contMDiff_val (regionChart c d) (mem_regionChart_source c d hsub)) x).mdifferentiableAt
        (by simp)
    have h2 : HasMFDerivAt (cobordismModel (m + 1)) 𝓘(ℝ) gR x 0 := by
      have h3 := (hxy ▸ hGd : HasMFDerivAt (closedModel (m + 2)) 𝓘(ℝ) G x.1 0).comp x
        hval.hasMFDerivAt
      rw [hcomp, ContinuousLinearMap.zero_comp] at h3
      exact h3
    exact hreg x (show IsCriticalPoint (cobordismModel (m + 1)) gR x from h2.mfderiv) hx
  have hcpt : IsCompact (f ⁻¹' {0}) :=
    hc.of_isClosed_subset (isClosed_singleton.preimage hfs.continuous) fun y hy => by
      obtain ⟨x, rfl, -⟩ := hfR0 y hy
      exact x.2
  obtain ⟨e, he⟩ := Cut.exists_of_function hfs hfreg hcpt
  have hint : interior e.side = {y | 0 < f y} := by
    rw [he]
    exact interior_nonneg_of_regular hfs hfreg
  have hlev : e.level = f ⁻¹' {0} := by
    rw [← frontier_nonneg_of_regular hfs hfreg, ← he, e.frontier_side]
    rfl
  have hup' (y : W) (hy : y ∈ d.side) : 0 < f y := by
    by_cases h : y ∈ region c d
    · rw [hfR ⟨y, h⟩, hup ⟨y, h⟩ hy,
        signStep_of_one_le_abs (by rw [abs_of_pos (by norm_num)]; norm_num),
        ite_eq_left (by norm_num)]
      exact one_pos
    · rw [hfo y h, ite_eq_left hy]
      exact one_pos
  refine ⟨e, fun y hy => ?_, fun y hy => ?_, fun y => ?_, fun y hy => ?_⟩
  · rw [hint]
    exact hup' y hy
  · rw [he] at hy
    by_contra h
    have h1 : y ∈ N := by
      rcases hcov y with h' | h' | h'
      · exact (h h'.1).elim
      · exact h'
      · exact (h (by
          by_contra h''
          exact h' (Or.inl h''))).elim
    have h2 : 0 ≤ f y := hy
    rw [hfN y h1] at h2
    norm_num at h2
  · rw [hlev]
    refine ⟨fun h => hfR0 y h, ?_⟩
    rintro ⟨x, rfl, hx⟩
    change f (show region c d from x).1 = 0
    rw [hfR, show gR x = 1 / 2 from hx, sub_self, mul_zero,
      signStep_of_abs_le (by norm_num)]
  · change y ∉ interior e.side ↔ _
    rw [hint]
    change ¬0 < f y ↔ _
    constructor
    · intro h
      have hyR : y ∈ region c d := by
        by_contra h'
        have h1 : y ∈ d.side := by
          by_contra h''
          exact h' ⟨hy, fun h3 => h'' (interior_subset h3)⟩
        exact h (hup' y h1)
      refine ⟨⟨y, hyR⟩, rfl, ?_⟩
      change gR ⟨y, hyR⟩ ≤ 1 / 2
      by_contra h'
      have h1 : 0 < 4 * (gR ⟨y, hyR⟩ - 1 / 2) := by linarith [not_le.1 h']
      refine h ?_
      rw [hfR ⟨y, hyR⟩]
      exact lt_of_le_of_ne ((signStep_nonneg _).2 h1.le) fun e => h1.ne' (signStep_eq_zero e.symm)
    · rintro ⟨x, rfl, hx⟩ h
      change 0 < f (show region c d from x).1 at h
      rw [hfR] at h
      have h1 : 4 * (gR x - 1 / 2) ≤ 0 := by
        have : gR x ≤ 1 / 2 := hx
        linarith
      rcases h1.lt_or_eq with h2 | h2
      · exact absurd ((signStep_nonneg _).1 h.le) (not_le.2 h2)
      · rw [h2, signStep_of_abs_le (by norm_num)] at h
        exact lt_irrefl 0 h

end Level

end Cut

end Novikov.EndCollar
