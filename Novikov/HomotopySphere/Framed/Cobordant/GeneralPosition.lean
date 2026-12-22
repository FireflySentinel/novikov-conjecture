module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff NNReal

namespace Novikov.HomotopySphere.Framed

theorem dimH_image_le_of_contDiffOn_inter {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E → F} {s O : Set E}
    (hs : Convex ℝ s) (hO : IsOpen O) (hΦ : ContDiffOn ℝ 1 Φ (s ∩ O)) :
    dimH (Φ '' (s ∩ O)) ≤ finrank ℝ E := by
  have h : dimH (Φ '' (s ∩ O)) ≤ dimH (s ∩ O) := by
    refine dimH_image_le_of_locally_lipschitzOn fun x hx => ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO x hx.2
    have hsub : s ∩ ball x r ⊆ s ∩ O := inter_subset_inter_right s hball
    obtain ⟨C, u, hu, hf⟩ := ((hΦ.mono hsub) x ⟨hx.1, mem_ball_self hr⟩).exists_lipschitzOnWith
      (hs.inter (convex_ball x r))
    refine ⟨C, u, ?_, hf⟩
    have h1 : 𝓝[s ∩ ball x r] x = 𝓝[s] x :=
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr))
    rw [h1] at hu
    exact nhdsWithin_mono x inter_subset_left hu
  refine h.trans ((dimH_mono (subset_univ _)).trans_eq ?_)
  exact Real.dimH_univ_eq_finrank E

section Perturbation

variable {d q L : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def columnSum (a : Fin L → F) : (Fin L → ℝ) →L[ℝ] F :=
  ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => ℝ) j).smulRight (a j)

omit [FiniteDimensional ℝ F] in
theorem columnSum_apply (a : Fin L → F) (u : Fin L → ℝ) :
    columnSum a u = ∑ j, u j • a j := by
  simp [columnSum]

omit [FiniteDimensional ℝ F] in
theorem norm_columnSum_le (a : Fin L → F) : ‖columnSum a‖ ≤ L * ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [columnSum_apply]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j ∈ Finset.univ, ‖u j • a j‖ ≤ ‖a‖ * ‖u‖ := fun j _ => by
    rw [norm_smul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm a j) (norm_le_pi_norm u j) (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

def solveColumn (j : Fin L) (u : Fin L → ℝ) (w : F)
    (b : {i : Fin L // i ≠ j} → F) : Fin L → F :=
  fun i => if h : i = j then (-(u j)⁻¹) • (w + ∑ l : {l : Fin L // l ≠ j}, u l.1 • b l)
    else b ⟨i, h⟩

omit [FiniteDimensional ℝ F] in
theorem eq_solveColumn {j : Fin L} {u : Fin L → ℝ} {w : F} {a : Fin L → F}
    (hj : u j ≠ 0) (h : w + columnSum a u = 0) : a = solveColumn j u w fun l => a l.1 := by
  funext i
  unfold solveColumn
  split_ifs with hi
  · subst hi
    have hsum : columnSum a u = u i • a i + ∑ l : {l : Fin L // l ≠ i}, u l.1 • a l.1 := by
      rw [columnSum_apply]
      exact Fintype.sum_eq_add_sum_subtype_ne (fun l => u l • a l) i
    have h1 : u i • a i = -(w + ∑ l : {l : Fin L // l ≠ i}, u l.1 • a l.1) := by
      rw [hsum] at h
      exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
    rw [neg_smul, ← smul_neg, ← h1, inv_smul_smul₀ hj]
  · rfl

omit [FiniteDimensional ℝ F] in
theorem contDiffOn_solveColumn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {j : Fin L} {u : X → Fin L → ℝ} {w : X → F}
    {b : X → {i : Fin L // i ≠ j} → F} (hu : ContDiffOn ℝ 1 u s)
    (hw : ContDiffOn ℝ 1 w s) (hb : ContDiffOn ℝ 1 b s) (h0 : ∀ x ∈ s, u x j ≠ 0) :
    ContDiffOn ℝ 1 (fun x => solveColumn j (u x) (w x) (b x)) s := by
  refine contDiffOn_pi.2 fun i => ?_
  unfold solveColumn
  split_ifs with hi
  · refine (((contDiffOn_pi.1 hu j).inv h0).neg).smul (hw.add ?_)
    exact ContDiffOn.sum fun l _ => (contDiffOn_pi.1 hu l.1).smul (contDiffOn_pi.1 hb l)
  · exact contDiffOn_pi.1 hb _

theorem finrank_columns (j : Fin L) :
    finrank ℝ ({i : Fin L // i ≠ j} → F) = (L - 1) * finrank ℝ F := by
  rw [finrank_pi_fintype]
  simp [Fintype.card_subtype_compl]

theorem dimension_lt {j : Fin L} (hq : 2 * d + 1 ≤ q) : 2 * d + (L - 1) * q < L * q := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := j.2; omega⟩
  rw [Nat.add_sub_cancel, add_mul, one_mul]
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem dimH_bad_pairs {s t : Set E} (hs : Convex ℝ s) (ht : Convex ℝ t)
    {f f' : E → F} {g g' : E → Fin L → ℝ} (hf : ContDiffOn ℝ 1 f s)
    (hf' : ContDiffOn ℝ 1 f' t) (hg : ContDiffOn ℝ 1 g s) (hg' : ContDiffOn ℝ 1 g' t)
    (j : Fin L) :
    dimH {a : Fin L → F | ∃ x ∈ s, ∃ y ∈ t, (g x - g' y) j ≠ 0 ∧
      f x - f' y + columnSum a (g x - g' y) = 0} ≤
      (finrank ℝ E + finrank ℝ E + (L - 1) * finrank ℝ F : ℕ) := by
  set S : Set ((E × E) × ({i : Fin L // i ≠ j} → F)) := (s ×ˢ t) ×ˢ univ with hS
  have hSc : Convex ℝ S := (hs.prod ht).prod convex_univ
  have h1 : MapsTo (fun z : (E × E) × ({i : Fin L // i ≠ j} → F) => z.1.1) S s :=
    fun z hz => hz.1.1
  have h2 : MapsTo (fun z : (E × E) × ({i : Fin L // i ≠ j} → F) => z.1.2) S t :=
    fun z hz => hz.1.2
  have p1 : ContDiffOn ℝ 1 (fun z : (E × E) × ({i : Fin L // i ≠ j} → F) => z.1.1) S :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  have p2 : ContDiffOn ℝ 1 (fun z : (E × E) × ({i : Fin L // i ≠ j} → F) => z.1.2) S :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  set u : (E × E) × ({i : Fin L // i ≠ j} → F) → Fin L → ℝ :=
    fun z => g z.1.1 - g' z.1.2 with hu
  have huc : ContDiffOn ℝ 1 u S := (hg.comp p1 h1).sub (hg'.comp p2 h2)
  set O : Set ((E × E) × ({i : Fin L // i ≠ j} → F)) :=
    interior {z | z ∈ S → u z j ≠ 0} with hO
  have hSO : S ∩ O = S ∩ {z | u z j ≠ 0} := by
    ext z
    constructor
    · rintro ⟨hz, hO'⟩
      exact ⟨hz, interior_subset (s := {z | z ∈ S → u z j ≠ 0}) hO' hz⟩
    · rintro ⟨hz, h0⟩
      refine ⟨hz, mem_interior_iff_mem_nhds.2 ?_⟩
      have hc : ContinuousWithinAt (fun z => u z j) S z :=
        ((contDiffOn_pi.1 huc j).continuousOn) z hz
      exact eventually_nhdsWithin_iff.1 (hc.eventually_ne h0)
  set Φ : (E × E) × ({i : Fin L // i ≠ j} → F) → Fin L → F :=
    fun z => solveColumn j (u z) (f z.1.1 - f' z.1.2) z.2 with hΦ
  have hΦc : ContDiffOn ℝ 1 Φ (S ∩ O) := by
    rw [hSO]
    refine contDiffOn_solveColumn (huc.mono inter_subset_left) ?_ contDiff_snd.contDiffOn
      fun z hz => hz.2
    exact ((hf.comp p1 h1).sub (hf'.comp p2 h2)).mono inter_subset_left
  have hsub : {a : Fin L → F | ∃ x ∈ s, ∃ y ∈ t, (g x - g' y) j ≠ 0 ∧
      f x - f' y + columnSum a (g x - g' y) = 0} ⊆ Φ '' (S ∩ O) := by
    rintro a ⟨x, hx, y, hy, h0, h⟩
    refine ⟨((x, y), fun l => a l.1), ?_, ?_⟩
    · rw [hSO]
      exact ⟨⟨⟨hx, hy⟩, mem_univ _⟩, h0⟩
    · exact (eq_solveColumn h0 h).symm
  refine (dimH_mono hsub).trans ((dimH_image_le_of_contDiffOn_inter hSc isOpen_interior
    hΦc).trans_eq ?_)
  rw [finrank_prod, finrank_prod, finrank_columns]

theorem dimH_bad_tangents {s : Set E} (hs : Convex ℝ s) {f : E → E →L[ℝ] F}
    {g : E → E →L[ℝ] (Fin L → ℝ)} (hf : ContDiffOn ℝ 1 f s) (hg : ContDiffOn ℝ 1 g s)
    (j : Fin L) :
    dimH {a : Fin L → F | ∃ x ∈ s, ∃ v : E, g x v j ≠ 0 ∧
      f x v + columnSum a (g x v) = 0} ≤ (finrank ℝ E + finrank ℝ E + (L - 1) * finrank ℝ F : ℕ) := by
  set S : Set ((E × E) × ({i : Fin L // i ≠ j} → F)) := (s ×ˢ univ) ×ˢ univ with hS
  have hSc : Convex ℝ S := (hs.prod convex_univ).prod convex_univ
  have h1 : MapsTo (fun z : (E × E) × ({i : Fin L // i ≠ j} → F) => z.1.1) S s :=
    fun z hz => hz.1.1
  have p1 : ContDiffOn ℝ 1 (fun z : (E × E) × ({i : Fin L // i ≠ j} → F) => z.1.1) S :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  have p2 : ContDiffOn ℝ 1 (fun z : (E × E) × ({i : Fin L // i ≠ j} → F) => z.1.2) S :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  set u : (E × E) × ({i : Fin L // i ≠ j} → F) → Fin L → ℝ :=
    fun z => g z.1.1 z.1.2 with hu
  have huc : ContDiffOn ℝ 1 u S := (hg.comp p1 h1).clm_apply p2
  set O : Set ((E × E) × ({i : Fin L // i ≠ j} → F)) :=
    interior {z | z ∈ S → u z j ≠ 0} with hO
  have hSO : S ∩ O = S ∩ {z | u z j ≠ 0} := by
    ext z
    constructor
    · rintro ⟨hz, hO'⟩
      exact ⟨hz, interior_subset (s := {z | z ∈ S → u z j ≠ 0}) hO' hz⟩
    · rintro ⟨hz, h0⟩
      refine ⟨hz, mem_interior_iff_mem_nhds.2 ?_⟩
      have hc : ContinuousWithinAt (fun z => u z j) S z :=
        ((contDiffOn_pi.1 huc j).continuousOn) z hz
      exact eventually_nhdsWithin_iff.1 (hc.eventually_ne h0)
  set Φ : (E × E) × ({i : Fin L // i ≠ j} → F) → Fin L → F :=
    fun z => solveColumn j (u z) (f z.1.1 z.1.2) z.2 with hΦ
  have hΦc : ContDiffOn ℝ 1 Φ (S ∩ O) := by
    rw [hSO]
    refine contDiffOn_solveColumn (huc.mono inter_subset_left) ?_ contDiff_snd.contDiffOn
      fun z hz => hz.2
    exact ((hf.comp p1 h1).clm_apply p2).mono inter_subset_left
  have hsub : {a : Fin L → F | ∃ x ∈ s, ∃ v : E, g x v j ≠ 0 ∧
      f x v + columnSum a (g x v) = 0} ⊆ Φ '' (S ∩ O) := by
    rintro a ⟨x, hx, v, h0, h⟩
    refine ⟨((x, v), fun l => a l.1), ?_, ?_⟩
    · rw [hSO]
      exact ⟨⟨⟨hx, mem_univ _⟩, mem_univ _⟩, h0⟩
    · exact (eq_solveColumn h0 h).symm
  refine (dimH_mono hsub).trans ((dimH_image_le_of_contDiffOn_inter hSc isOpen_interior
    hΦc).trans_eq ?_)
  rw [finrank_prod, finrank_prod, finrank_columns]

end Perturbation

theorem fderivWithin_comp_mfderiv_extChartAt {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {h : W → G} (hh : ContMDiff I 𝓘(ℝ, G) ∞ h) {x x₀ : W}
    (hx : x ∈ (extChartAt I x₀).source) {s : Set E}
    (hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm s) (hr0 : extChartAt I x₀ x ∈ s)
    (hmem : extChartAt I x₀ ⁻¹' s ∈ 𝓝 x) (w : TangentSpace I x) :
    fderivWithin ℝ (h ∘ (extChartAt I x₀).symm) s (extChartAt I x₀ x)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x w) = mfderiv I 𝓘(ℝ, G) h x w := by
  have h1inf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e := extChartAt I x₀ with he
  have hchart : x ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source I x₀]
    exact hx
  have hd : DifferentiableWithinAt ℝ (h ∘ e.symm) s (e x) :=
    ((contMDiffOn_iff_contDiffOn.1 (hh.comp_contMDiffOn hsymm)) _ hr0).differentiableWithinAt
      h1inf
  have hmd : MDifferentiableAt I 𝓘(ℝ, E) e x :=
    (contMDiffAt_extChartAt' (I := I) (n := ∞) hchart).mdifferentiableAt h1inf
  have heq : h =ᶠ[𝓝 x] (h ∘ e.symm) ∘ e := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with y hy
    rw [comp_apply, comp_apply, e.left_inv hy]
  have hcw := mfderivWithin_comp (I := I) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, G)) x
    (s := e ⁻¹' s) (u := s) (g := h ∘ e.symm) (f := e) hd.mdifferentiableWithinAt
    hmd.mdifferentiableWithinAt Subset.rfl
    ((uniqueMDiffWithinAt_univ I).mono_of_mem_nhdsWithin (by rwa [nhdsWithin_univ]))
  rw [mfderivWithin_of_mem_nhds hmem, mfderivWithin_of_mem_nhds hmem,
    mfderivWithin_eq_fderivWithin] at hcw
  rw [heq.mfderiv_eq, hcw]
  rfl

theorem exists_perturbation {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*}
    [TopologicalSpace W] [CompactSpace W] [ChartedSpace H W] [IsManifold I ∞ W] {L : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : W → F} {g : W → Fin L → ℝ} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, Fin L → ℝ) ∞ g) (hsep : ∀ x y, g x = g y → f x = f y → x = y)
    (himm : ∀ x (v : TangentSpace I x), mfderiv I 𝓘(ℝ, F) f x v = 0 →
      mfderiv I 𝓘(ℝ, Fin L → ℝ) g x v = 0 → v = 0)
    (hq : 2 * finrank ℝ E + 1 ≤ finrank ℝ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : (Fin L → ℝ) →L[ℝ] F, ‖A‖ < ε ∧ Injective (fun x => f x + A (g x)) ∧
      ∀ x (v : TangentSpace I x),
        mfderiv I 𝓘(ℝ, F) (fun y => f y + A (g y)) x v = 0 → v = 0 := by
  have hr : ∀ x : W, ∃ r > (0 : ℝ),
      ball (extChartAt I x x) r ∩ range I ⊆ (extChartAt I x).target := by
    intro x
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
    exact ⟨r, hr, h⟩
  choose r hr0 hr using hr
  set S : W → Set E := fun x => ball (extChartAt I x x) (r x) ∩ range I with hS
  set U : W → Set W := fun x => (extChartAt I x).source ∩ extChartAt I x ⁻¹'
    ball (extChartAt I x x) (r x) with hU
  have hUx : ∀ x, U x ∈ 𝓝 x := fun x =>
    inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ (hr0 x)))
  obtain ⟨t, ht⟩ := finite_cover_nhds hUx
  have hSc : ∀ x, Convex ℝ (S x) := fun x => (convex_ball _ _).inter I.convex_range
  have hSu : ∀ x, UniqueDiffOn ℝ (S x) := fun x => by
    rw [hS]
    change UniqueDiffOn ℝ (ball (extChartAt I x x) (r x) ∩ range I)
    rw [inter_comm]
    exact I.uniqueDiffOn.inter isOpen_ball
  have hsymm : ∀ x, ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I x).symm (S x) := fun x =>
    (contMDiffOn_extChartAt_symm x).mono (hr x)
  have hfc : ∀ x, ContDiffOn ℝ ∞ (f ∘ (extChartAt I x).symm) (S x) := fun x =>
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (hsymm x))
  have hgc : ∀ x, ContDiffOn ℝ ∞ (g ∘ (extChartAt I x).symm) (S x) := fun x =>
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (hsymm x))
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have h1inf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set B₁ : Set (Fin L → F) := ⋃ x ∈ (t : Set W), ⋃ y ∈ (t : Set W), ⋃ j : Fin L,
    {a | ∃ z ∈ S x, ∃ z' ∈ S y,
      ((g ∘ (extChartAt I x).symm) z - (g ∘ (extChartAt I y).symm) z') j ≠ 0 ∧
      (f ∘ (extChartAt I x).symm) z - (f ∘ (extChartAt I y).symm) z' +
        columnSum a ((g ∘ (extChartAt I x).symm) z - (g ∘ (extChartAt I y).symm) z') = 0}
    with hB₁
  set B₂ : Set (Fin L → F) := ⋃ x ∈ (t : Set W), ⋃ j : Fin L,
    {a | ∃ z ∈ S x, ∃ v : E,
      fderivWithin ℝ (g ∘ (extChartAt I x).symm) (S x) z v j ≠ 0 ∧
      fderivWithin ℝ (f ∘ (extChartAt I x).symm) (S x) z v +
        columnSum a (fderivWithin ℝ (g ∘ (extChartAt I x).symm) (S x) z v) = 0} with hB₂
  have hfin : finrank ℝ (Fin L → F) = L * finrank ℝ F := by
    rw [finrank_pi_fintype]
    simp
  have hdim : dimH (B₁ ∪ B₂) < finrank ℝ (Fin L → F) ∨ L = 0 := by
    rcases Nat.eq_zero_or_pos L with hL | hL
    · exact Or.inr hL
    refine Or.inl ?_
    have hbound : dimH (B₁ ∪ B₂) ≤ (finrank ℝ E + finrank ℝ E + (L - 1) * finrank ℝ F : ℕ) := by
      rw [dimH_union]
      refine max_le ?_ ?_
      · rw [hB₁, dimH_bUnion t.countable_toSet]
        refine iSup₂_le fun x _ => ?_
        rw [dimH_bUnion t.countable_toSet]
        refine iSup₂_le fun y _ => ?_
        rw [dimH_iUnion]
        exact iSup_le fun j => dimH_bad_pairs (hSc x) (hSc y) ((hfc x).of_le h1le)
          ((hfc y).of_le h1le) ((hgc x).of_le h1le) ((hgc y).of_le h1le) j
      · rw [hB₂, dimH_bUnion t.countable_toSet]
        refine iSup₂_le fun x _ => ?_
        rw [dimH_iUnion]
        exact iSup_le fun j => dimH_bad_tangents (hSc x)
          ((hfc x).fderivWithin (hSu x) (by simp))
          ((hgc x).fderivWithin (hSu x) (by simp)) j
    refine hbound.trans_lt ?_
    rw [hfin]
    have h := dimension_lt (d := finrank ℝ E) (q := finrank ℝ F) (j := (⟨0, hL⟩ : Fin L)) hq
    rw [two_mul] at h
    exact_mod_cast h
  have hgood : ∃ a : Fin L → F, a ∉ B₁ ∪ B₂ ∧ ‖columnSum a‖ < ε := by
    rcases hdim with hdim | hL
    · have hd := dense_compl_of_dimH_lt_finrank hdim
      obtain ⟨a, ha, haB⟩ := hd.inter_open_nonempty (ball 0 (ε / (L + 1))) isOpen_ball
        ⟨0, mem_ball_self (by positivity)⟩
      refine ⟨a, haB, (norm_columnSum_le a).trans_lt ?_⟩
      rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at ha
      nlinarith [norm_nonneg a]
    · subst hL
      refine ⟨0, ?_, ?_⟩
      · simp [hB₁, hB₂]
      · simpa [columnSum] using hε
  obtain ⟨a, ha, hnorm⟩ := hgood
  refine ⟨columnSum a, hnorm, fun x y hxy => ?_, fun x v hv => ?_⟩
  · have hcov : ∀ w : W, ∃ x ∈ t, w ∈ U x := fun w => by
      have : w ∈ ⋃ x ∈ t, U x := ht ▸ mem_univ w
      simpa only [mem_iUnion, exists_prop] using this
    have hmem : ∀ x w, w ∈ U x → extChartAt I x w ∈ S x ∧
        (extChartAt I x).symm (extChartAt I x w) = w := fun x w hw =>
      ⟨⟨hw.2, mem_range_self _⟩, (extChartAt I x).left_inv hw.1⟩
    obtain ⟨x₀, hx₀, hxU⟩ := hcov x
    obtain ⟨y₀, hy₀, hyU⟩ := hcov y
    obtain ⟨hzx, hlx⟩ := hmem x₀ x hxU
    obtain ⟨hzy, hly⟩ := hmem y₀ y hyU
    have h0 : f x - f y + columnSum a (g x - g y) = 0 := by
      rw [map_sub]
      linear_combination (norm := module) hxy
    by_cases hgxy : g x = g y
    · refine hsep x y hgxy ?_
      rw [hgxy, sub_self, map_zero, add_zero] at h0
      exact sub_eq_zero.1 h0
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hgxy
      refine absurd (Or.inl ?_) ha
      rw [hB₁]
      refine mem_iUnion₂.2 ⟨x₀, hx₀, mem_iUnion₂.2 ⟨y₀, hy₀, mem_iUnion.2 ⟨j, ?_⟩⟩⟩
      refine ⟨_, hzx, _, hzy, ?_, ?_⟩
      · simp only [comp_apply, hlx, hly, Pi.sub_apply]
        exact sub_ne_zero.2 hj
      · simp only [comp_apply, hlx, hly]
        exact h0
  · have hxt : x ∈ ⋃ y ∈ t, U y := ht ▸ mem_univ x
    obtain ⟨x₀, hx₀, hxU⟩ := by simpa only [mem_iUnion, exists_prop] using hxt
    set e := extChartAt I x₀ with he
    have hz : e x ∈ S x₀ := ⟨hxU.2, mem_range_self _⟩
    have hzt : e x ∈ e.target := e.map_source hxU.1
    have hlx : e.symm (e x) = x := e.left_inv hxU.1
    have hchart : x ∈ (chartAt H x₀).source := by
      rw [← extChartAt_source I x₀]
      exact hxU.1
    have hmem : e ⁻¹' S x₀ ∈ 𝓝 x := by
      filter_upwards [(continuousAt_extChartAt' hxU.1).preimage_mem_nhds
        (isOpen_ball.mem_nhds hxU.2)] with y hy
      exact ⟨hy, mem_range_self _⟩
    have hinj : ∀ w : TangentSpace I x, mfderiv I 𝓘(ℝ, E) e x w = 0 → w = 0 := by
      intro w hw
      have h := isInvertible_mfderiv_extChartAt (I := I) (x := x₀) (y := x) hxU.1
      exact h.injective (hw.trans (map_zero _).symm)
    have hsum : ContMDiff I 𝓘(ℝ, F) ∞ fun y => f y + columnSum a (g y) :=
      fun y => (hf y).add (((columnSum a).contMDiff.comp hg) y)
    set v' : E := mfderiv I 𝓘(ℝ, E) e x v with hv'
    have h0 : fderivWithin ℝ (f ∘ e.symm) (S x₀) (e x) v' +
        columnSum a (fderivWithin ℝ (g ∘ e.symm) (S x₀) (e x) v') = 0 := by
      have hdf : DifferentiableWithinAt ℝ (f ∘ e.symm) (S x₀) (e x) :=
        (hfc x₀ _ hz).differentiableWithinAt h1inf
      have hdg : DifferentiableWithinAt ℝ (g ∘ e.symm) (S x₀) (e x) :=
        (hgc x₀ _ hz).differentiableWithinAt h1inf
      have hd : fderivWithin ℝ ((fun y => f y + columnSum a (g y)) ∘ e.symm) (S x₀) (e x) =
          fderivWithin ℝ (f ∘ e.symm) (S x₀) (e x) +
            (columnSum a).comp (fderivWithin ℝ (g ∘ e.symm) (S x₀) (e x)) := by
        have h1 := (columnSum a).hasFDerivAt.comp_hasFDerivWithinAt (e x) hdg.hasFDerivWithinAt
        exact (hdf.hasFDerivWithinAt.add h1).fderivWithin (hSu x₀ _ hz)
      have h := fderivWithin_comp_mfderiv_extChartAt hsum hxU.1 (hsymm x₀) hz hmem v
      rw [hd] at h
      exact h.trans hv
    by_cases hg0 : fderivWithin ℝ (g ∘ e.symm) (S x₀) (e x) v' = 0
    · rw [hg0, map_zero, add_zero] at h0
      refine himm x v ?_ ?_
      · rw [← fderivWithin_comp_mfderiv_extChartAt hf hxU.1 (hsymm x₀) hz hmem v]
        exact h0
      · rw [← fderivWithin_comp_mfderiv_extChartAt hg hxU.1 (hsymm x₀) hz hmem v]
        exact hg0
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hg0
      refine absurd (Or.inr ?_) ha
      rw [hB₂]
      refine mem_iUnion₂.2 ⟨x₀, hx₀, mem_iUnion.2 ⟨j, ?_⟩⟩
      exact ⟨_, hz, v', hj, h0⟩

end Novikov.HomotopySphere.Framed
