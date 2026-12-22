module

public import Novikov.SerreClass.HomotopyMap
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Topology.Homotopy unitInterval

namespace Novikov.Serre

universe u

def interiorCells (N : ℕ) : Set (Fin N → I) := {t | t ∉ Cube.boundary (Fin N)}

theorem isClosed_cubeBoundary (N : ℕ) : IsClosed (Cube.boundary (Fin N)) := by
  have e : Cube.boundary (Fin N) = ⋃ i, ({z | z i = 0} ∪ {z | z i = 1}) := by
    ext z
    simp [Cube.boundary, mem_iUnion]
  rw [e]
  exact isClosed_iUnion_of_finite fun i => (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (continuous_apply i) continuous_const)

theorem isOpen_interiorCells (N : ℕ) : IsOpen (interiorCells N) :=
  (isClosed_cubeBoundary N).isOpen_compl

structure CellFamily (W : Type u) [TopologicalSpace W] where
  Index : Type u
  dim : Index → ℕ
  map : ∀ α, C(Cube.boundary (Fin (dim α)), W)

variable {W : Type u} [TopologicalSpace W] (F : CellFamily W)

inductive Attach (F : CellFamily W) : Type u
  | base (w : W) : Attach F
  | inner (α : F.Index) (t : interiorCells (F.dim α)) : Attach F

open Classical in
def Attach.cell (α : F.Index) (t : Fin (F.dim α) → I) : Attach F :=
  if h : t ∈ Cube.boundary (Fin (F.dim α)) then Attach.base (F.map α ⟨t, h⟩)
  else Attach.inner α ⟨t, h⟩

instance : TopologicalSpace (Attach F) :=
  TopologicalSpace.coinduced ((Attach.base : W → Attach F)) inferInstance ⊔
    ⨆ α, TopologicalSpace.coinduced (Attach.cell F α) inferInstance

theorem Attach.isOpen_iff {U : Set (Attach F)} :
    IsOpen U ↔ IsOpen ((Attach.base : W → Attach F) ⁻¹' U) ∧ ∀ α, IsOpen (Attach.cell F α ⁻¹' U) := by
  exact isOpen_sup.trans (and_congr Iff.rfl isOpen_iSup_iff)

theorem Attach.isClosed_iff {U : Set (Attach F)} :
    IsClosed U ↔ IsClosed ((Attach.base : W → Attach F) ⁻¹' U) ∧ ∀ α, IsClosed (Attach.cell F α ⁻¹' U) := by
  simp only [← isOpen_compl_iff, Attach.isOpen_iff F, preimage_compl]

theorem Attach.continuous_base : Continuous ((Attach.base : W → Attach F)) :=
  continuous_def.mpr fun _ h => ((Attach.isOpen_iff F).mp h).1

theorem Attach.continuous_cell (α : F.Index) : Continuous (Attach.cell F α) :=
  continuous_def.mpr fun _ h => ((Attach.isOpen_iff F).mp h).2 α

theorem Attach.cell_boundary (α : F.Index) (t : Cube.boundary (Fin (F.dim α))) :
    Attach.cell F α t.1 = (Attach.base : W → Attach F) (F.map α t) := by
  unfold Attach.cell
  rw [dite_eq_left t.2]

theorem Attach.cell_interior (α : F.Index) (t : interiorCells (F.dim α)) :
    Attach.cell F α t.1 = Attach.inner α t := by
  unfold Attach.cell
  rw [dite_eq_right t.2]

theorem Attach.base_injective : Function.Injective ((Attach.base : W → Attach F)) := fun _ _ h =>
  Attach.base.inj h

theorem Attach.cell_eq_inner {α β : F.Index} {t : Fin (F.dim α) → I} {s : interiorCells (F.dim β)}
    (h : Attach.cell F α t = Attach.inner β s) : ∃ e : α = β, t = e ▸ s.1 := by
  unfold Attach.cell at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl⟩

theorem Attach.preimage_cell_image (α : F.Index) {S : Set (Fin (F.dim α) → I)}
    (hS : S ⊆ interiorCells (F.dim α)) :
    Attach.cell F α ⁻¹' (Attach.cell F α '' S) = S ∧
      (Attach.base : W → Attach F) ⁻¹' (Attach.cell F α '' S) = ∅ ∧
      ∀ β, β ≠ α → Attach.cell F β ⁻¹' (Attach.cell F α '' S) = ∅ := by
  have inr : ∀ s ∈ S, ∃ h : s ∈ interiorCells (F.dim α),
      Attach.cell F α s = Attach.inner α ⟨s, h⟩ :=
    fun s hs => ⟨hS hs, Attach.cell_interior F α ⟨s, hS hs⟩⟩
  refine ⟨Subset.antisymm ?_ (subset_preimage_image _ _), ?_, fun β hβ => ?_⟩
  · rintro t ⟨s, hs, e⟩
    obtain ⟨h, es⟩ := inr s hs
    rw [es] at e
    obtain ⟨_, et⟩ := Attach.cell_eq_inner F e.symm
    exact et ▸ hs
  · refine eq_empty_iff_forall_notMem.mpr ?_
    rintro w ⟨s, hs, e⟩
    obtain ⟨h, es⟩ := inr s hs
    rw [es] at e
    cases e
  · refine eq_empty_iff_forall_notMem.mpr ?_
    rintro t ⟨s, hs, e⟩
    obtain ⟨h, es⟩ := inr s hs
    rw [es] at e
    obtain ⟨e', -⟩ := Attach.cell_eq_inner F e.symm
    exact hβ e'

theorem Attach.isOpen_cell_image (α : F.Index) {S : Set (Fin (F.dim α) → I)} (hS : IsOpen S)
    (hi : S ⊆ interiorCells (F.dim α)) : IsOpen (Attach.cell F α '' S) := by
  obtain ⟨h1, h2, h3⟩ := Attach.preimage_cell_image F α hi
  refine (Attach.isOpen_iff F).mpr ⟨by rw [h2]; exact isOpen_empty, fun β => ?_⟩
  by_cases h : β = α
  · subst h
    rwa [h1]
  · rw [h3 β h]
    exact isOpen_empty

theorem Attach.isClosed_cell_image (α : F.Index) {S : Set (Fin (F.dim α) → I)} (hS : IsClosed S)
    (hi : S ⊆ interiorCells (F.dim α)) : IsClosed (Attach.cell F α '' S) := by
  obtain ⟨h1, h2, h3⟩ := Attach.preimage_cell_image F α hi
  refine (Attach.isClosed_iff F).mpr ⟨by rw [h2]; exact isClosed_empty, fun β => ?_⟩
  by_cases h : β = α
  · subst h
    rwa [h1]
  · rw [h3 β h]
    exact isClosed_empty

theorem exists_missed_point {m N : ℕ} (h : m < N) (P : (Fin m → ℝ) → (Fin N → ℝ))
    (hP : ContDiff ℝ 1 P) {U : Set (Fin N → ℝ)} (hU : IsOpen U) (ne : U.Nonempty) :
    ∃ p ∈ U, p ∉ range P := by
  have d : Dense (range P)ᶜ := (hP.differentiable one_ne_zero).dense_compl_range_of_finrank_lt_finrank (by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
    exact h)
  obtain ⟨p, hp⟩ := d.inter_open_nonempty U hU ne
  exact ⟨p, hp.1, hp.2⟩

theorem exists_contDiff_approx {m : ℕ} {s : Set (Fin m → ℝ)} (hs : IsCompact s) (f : C(s, ℝ))
    {ε : ℝ} (hε : 0 < ε) : ∃ P : (Fin m → ℝ) → ℝ, ContDiff ℝ 1 P ∧ ∀ x : s, |f x - P x| < ε := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let A : Subalgebra ℝ C(s, ℝ) :=
    { carrier := {g | ∃ P : (Fin m → ℝ) → ℝ, ContDiff ℝ 1 P ∧ ∀ x : s, g x = P x}
      mul_mem' := by
        rintro a b ⟨P, hP, ha⟩ ⟨Q, hQ, hb⟩
        exact ⟨P * Q, hP.mul hQ, fun x => by rw [ContinuousMap.mul_apply, ha, hb]; rfl⟩
      one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
      add_mem' := by
        rintro a b ⟨P, hP, ha⟩ ⟨Q, hQ, hb⟩
        exact ⟨P + Q, hP.add hQ, fun x => by rw [ContinuousMap.add_apply, ha, hb]; rfl⟩
      zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
      algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => rfl⟩ }
  have sep : A.SeparatesPoints := by
    intro x y hxy
    have : ∃ i, x.1 i ≠ y.1 i := by
      by_contra h
      exact hxy (Subtype.ext (funext fun i => not_not.mp (not_exists.mp h i)))
    obtain ⟨i, hi⟩ := this
    let g : C(s, ℝ) := ⟨fun z => z.1 i, (continuous_apply i).comp continuous_subtype_val⟩
    exact ⟨g, ⟨g, ⟨fun z => z i, contDiff_apply ℝ (fun _ : Fin m => ℝ) i, fun _ => rfl⟩, rfl⟩, hi⟩
  have dense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A sep
  have mem : f ∈ closure (A : Set C(s, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, dense]
    trivial
  obtain ⟨g, ⟨P, hP, hg⟩, hd⟩ := Metric.mem_closure_iff.mp mem ε hε
  refine ⟨P, hP, fun x => ?_⟩
  rw [← hg, ← Real.dist_eq]
  exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hd

theorem Attach.isClosedEmbedding_base : IsClosedEmbedding (Attach.base : W → Attach F) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (Attach.continuous_base F)
    (Attach.base_injective F) fun C hC => ?_
  refine (Attach.isClosed_iff F).mpr ⟨?_, fun α => ?_⟩
  · rwa [(Attach.base_injective F).preimage_image]
  · have e : Attach.cell F α ⁻¹' ((Attach.base : W → Attach F) '' C) =
        (Subtype.val : Cube.boundary (Fin (F.dim α)) → (Fin (F.dim α) → I)) '' (F.map α ⁻¹' C) := by
      ext t
      constructor
      · rintro ⟨w, hw, e⟩
        by_cases h : t ∈ Cube.boundary (Fin (F.dim α))
        · rw [Attach.cell_boundary F α ⟨t, h⟩] at e
          refine ⟨⟨t, h⟩, ?_, rfl⟩
          change F.map α ⟨t, h⟩ ∈ C
          rw [← Attach.base_injective F e]
          exact hw
        · rw [Attach.cell_interior F α ⟨t, h⟩] at e
          cases e
      · rintro ⟨s, hs, rfl⟩
        exact ⟨_, hs, (Attach.cell_boundary F α s).symm⟩
    rw [e]
    exact (isClosed_cubeBoundary _).isClosedEmbedding_subtypeVal.isClosedMap _
      (hC.preimage (F.map α).continuous)

theorem Attach.isOpenEmbedding_cell (α : F.Index) :
    IsOpenEmbedding (fun t : interiorCells (F.dim α) => Attach.cell F α t.1) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((Attach.continuous_cell F α).comp continuous_subtype_val) (fun a b h => ?_) fun U hU => ?_
  · change Attach.cell F α a.1 = Attach.cell F α b.1 at h
    rw [Attach.cell_interior F α a, Attach.cell_interior F α b] at h
    cases h
    rfl
  · have e : (fun t : interiorCells (F.dim α) => Attach.cell F α t.1) '' U =
        Attach.cell F α '' (Subtype.val '' U) := (image_image _ _ _).symm
    rw [e]
    refine Attach.isOpen_cell_image F α ((isOpen_interiorCells _).isOpenMap_subtype_val _ hU) ?_
    rintro t ⟨s, -, rfl⟩
    exact s.2

theorem Attach.exists_finite_cells {K : Set (Attach F)} (hK : IsCompact K) :
    {α : F.Index | ∃ t : interiorCells (F.dim α), Attach.cell F α t.1 ∈ K}.Finite := by
  set A := {α : F.Index | ∃ t : interiorCells (F.dim α), Attach.cell F α t.1 ∈ K} with hA
  have pick : ∀ a : A, ∃ t : interiorCells (F.dim a.1), Attach.cell F a.1 t.1 ∈ K := fun a => a.2
  choose t ht using pick
  let pt : A → Attach F := fun a => Attach.cell F a.1 (t a).1
  have inj : Function.Injective pt := by
    intro a b h
    change Attach.cell F a.1 (t a).1 = Attach.cell F b.1 (t b).1 at h
    rw [Attach.cell_interior F b.1 (t b)] at h
    obtain ⟨e, -⟩ := Attach.cell_eq_inner F h
    exact Subtype.ext e
  have closed : ∀ S : Set (Attach F), S ⊆ range pt → IsClosed S := by
    intro S hS
    refine (Attach.isClosed_iff F).mpr ⟨?_, fun β => ?_⟩
    · have e : (Attach.base : W → Attach F) ⁻¹' S = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun w hw => ?_
        obtain ⟨a, ha⟩ := hS hw
        change Attach.cell F a.1 (t a).1 = _ at ha
        rw [Attach.cell_interior F a.1 (t a)] at ha
        cases ha
      rw [e]
      exact isClosed_empty
    · have : (Attach.cell F β ⁻¹' S).Subsingleton := by
        intro x hx y hy
        have key : ∀ z, Attach.cell F β z ∈ S → ∃ a : A, ∃ e : β = a.1, z = e ▸ (t a).1 := by
          intro z hz
          obtain ⟨a, ha⟩ := hS hz
          change Attach.cell F a.1 (t a).1 = _ at ha
          rw [Attach.cell_interior F a.1 (t a)] at ha
          obtain ⟨e, ez⟩ := Attach.cell_eq_inner F ha.symm
          exact ⟨a, e, ez⟩
        obtain ⟨a, ea, xa⟩ := key x hx
        obtain ⟨b, eb, yb⟩ := key y hy
        have : a = b := Subtype.ext (ea.symm.trans eb)
        subst this
        rw [xa, yb]
      exact this.finite.isClosed
  have cl : IsClosed (range pt) := closed _ Subset.rfl
  have comp : IsCompact (range pt) := hK.of_isClosed_subset cl (by
    rintro _ ⟨a, rfl⟩
    exact ht a)
  have disc : DiscreteTopology (range pt) :=
    discreteTopology_iff_forall_isClosed.mpr fun S => by
      have h := closed (Subtype.val '' S) (by
        rintro _ ⟨x, -, rfl⟩
        exact x.2)
      have := h.preimage (continuous_subtype_val (p := fun x => x ∈ range pt))
      rwa [preimage_image_eq _ Subtype.val_injective] at this
  have : CompactSpace (range pt) := isCompact_iff_compactSpace.mp comp
  have : Finite (range pt) := finite_of_compact_of_discrete
  have : Finite A := Finite.of_injective (fun a => (⟨pt a, mem_range_self a⟩ : range pt))
    fun a b h => inj (congrArg Subtype.val h)
  exact Set.toFinite A

theorem exists_pushHomotopy {N : ℕ} (p : Fin N → I) (hp : ∀ i, 0 < (p i : ℝ) ∧ (p i : ℝ) < 1)
    (hN : 0 < N) :
    ∃ R : C(I × {q : Fin N → I // q ≠ p}, Fin N → I),
      (∀ q, R (0, q) = q.1) ∧ (∀ q, R (1, q) ∈ Cube.boundary (Fin N)) ∧
      ∀ s q, q.1 ∈ Cube.boundary (Fin N) → R (s, q) = q.1 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let c : (Fin N → I) → Fin N → ℝ := fun q i =>
    max (((q i : ℝ) - p i) / (1 - p i)) (((p i : ℝ) - q i) / p i)
  have c1 : ∀ q i, c q i ≤ 1 := by
    intro q i
    refine max_le ?_ ?_
    · rw [div_le_one (by linarith [(hp i).2])]
      linarith [(q i).2.2]
    · rw [div_le_one (hp i).1]
      linarith [(q i).2.1]
  have cb : ∀ q i, -|c q i| ≤ c q i := fun q i => neg_abs_le _
  let ρ : (Fin N → I) → ℝ := fun q => Finset.univ.sup' Finset.univ_nonempty (c q)
  have ρ1 : ∀ q, ρ q ≤ 1 := fun q => Finset.sup'_le _ _ fun i _ => c1 q i
  have ρc : ∀ q i, c q i ≤ ρ q := fun q i => Finset.le_sup' (c q) (Finset.mem_univ i)
  have ρpos : ∀ q, q ≠ p → 0 < ρ q := by
    intro q hq
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
    have : (q i : ℝ) ≠ p i := fun h => hi (Subtype.ext h)
    refine lt_of_lt_of_le ?_ (ρc q i)
    rcases lt_or_gt_of_ne this with h | h
    · exact lt_max_of_lt_right (div_pos (by linarith) (hp i).1)
    · exact lt_max_of_lt_left (div_pos (by linarith) (by linarith [(hp i).2]))
  have ccont : ∀ i, Continuous fun q => c q i := fun i => by
    have h : Continuous fun q : Fin N → I => (q i : ℝ) :=
      continuous_subtype_val.comp (continuous_apply i)
    exact ((h.sub continuous_const).div_const _).max ((continuous_const.sub h).div_const _)
  have ρcont : Continuous ρ := Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => ccont i
  let den : I × {q : Fin N → I // q ≠ p} → ℝ := fun w => (1 - (w.1 : ℝ)) + w.1 * ρ w.2.1
  have denpos : ∀ w, 0 < den w := by
    intro w
    have h := ρpos w.2.1 w.2.2
    have s0 := w.1.2.1
    have s1 := w.1.2.2
    change 0 < (1 - (w.1 : ℝ)) + w.1 * ρ w.2.1
    nlinarith [ρ1 w.2.1]
  have denρ : ∀ w, ρ w.2.1 ≤ den w := by
    intro w
    change ρ w.2.1 ≤ (1 - (w.1 : ℝ)) + w.1 * ρ w.2.1
    nlinarith [ρ1 w.2.1, w.1.2.1, w.1.2.2]
  let v : I × {q : Fin N → I // q ≠ p} → Fin N → ℝ := fun w i =>
    p i + ((w.2.1 i : ℝ) - p i) / den w
  have vI : ∀ w i, v w i ∈ Icc (0 : ℝ) 1 := by
    intro w i
    have d := denpos w
    have h1 : ((w.2.1 i : ℝ) - p i) / (1 - p i) ≤ den w :=
      le_trans (le_trans (le_max_left _ _) (ρc _ i)) (denρ w)
    have h2 : ((p i : ℝ) - w.2.1 i) / p i ≤ den w :=
      le_trans (le_trans (le_max_right _ _) (ρc _ i)) (denρ w)
    rw [div_le_iff₀ (by linarith [(hp i).2])] at h1
    rw [div_le_iff₀ (hp i).1] at h2
    have u1 : ((w.2.1 i : ℝ) - p i) / den w ≤ 1 - p i := by
      rw [div_le_iff₀ d]
      linarith
    have u2 : -(p i : ℝ) ≤ ((w.2.1 i : ℝ) - p i) / den w := by
      rw [le_div_iff₀ d]
      linarith
    change 0 ≤ (p i : ℝ) + ((w.2.1 i : ℝ) - p i) / den w ∧
      (p i : ℝ) + ((w.2.1 i : ℝ) - p i) / den w ≤ 1
    constructor <;> linarith
  have denc : Continuous den := by
    have s : Continuous fun w : I × {q : Fin N → I // q ≠ p} => (w.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact (continuous_const.sub s).add
      (s.mul (ρcont.comp (continuous_subtype_val.comp continuous_snd)))
  have vc : ∀ i, Continuous fun w => v w i := fun i => by
    have h : Continuous fun w : I × {q : Fin N → I // q ≠ p} => (w.2.1 i : ℝ) :=
      continuous_subtype_val.comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_snd))
    exact continuous_const.add ((h.sub continuous_const).div denc fun w => (denpos w).ne')
  refine ⟨⟨fun w i => ⟨v w i, vI w i⟩, continuous_pi fun i => (vc i).subtype_mk _⟩,
    fun q => funext fun i => Subtype.ext ?_, fun q => ?_, fun s q hq => funext fun i =>
      Subtype.ext ?_⟩
  · change (p i : ℝ) + ((q.1 i : ℝ) - p i) / ((1 - 0) + 0 * ρ q.1) = q.1 i
    rw [sub_zero, zero_mul, add_zero, div_one]
    ring
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (c q.1)
    have ep : den (1, q) = ρ q.1 := by
      change (1 - (1 : ℝ)) + 1 * ρ q.1 = ρ q.1
      ring
    have pos := ρpos q.1 q.2
    have hi' : ρ q.1 = c q.1 i := hi
    refine ⟨i, ?_⟩
    rcases max_choice (((q.1 i : ℝ) - p i) / (1 - p i)) (((p i : ℝ) - q.1 i) / p i) with h | h
    · right
      refine Subtype.ext ?_
      change (p i : ℝ) + ((q.1 i : ℝ) - p i) / den (1, q) = 1
      have e : ρ q.1 = ((q.1 i : ℝ) - p i) / (1 - p i) := hi'.trans h
      have ne : (q.1 i : ℝ) - p i ≠ 0 := by
        intro z
        rw [z, zero_div] at e
        exact pos.ne' e
      have p1 : (1 : ℝ) - p i ≠ 0 := by linarith [(hp i).2]
      rw [ep, e]
      field_simp
      ring
    · left
      refine Subtype.ext ?_
      change (p i : ℝ) + ((q.1 i : ℝ) - p i) / den (1, q) = 0
      have e : ρ q.1 = ((p i : ℝ) - q.1 i) / p i := hi'.trans h
      have ne : (p i : ℝ) - q.1 i ≠ 0 := by
        intro z
        rw [z, zero_div] at e
        exact pos.ne' e
      have p0 : (p i : ℝ) ≠ 0 := (hp i).1.ne'
      have ne' : (q.1 i : ℝ) - p i ≠ 0 := fun z => ne (by linarith)
      rw [ep, e]
      field_simp
      ring
  · have ρq : ρ q.1 = 1 := by
      refine le_antisymm (ρ1 _) ?_
      obtain ⟨j, hj⟩ := hq
      refine le_trans ?_ (ρc q.1 j)
      rcases hj with h | h
      · refine le_max_of_le_right ?_
        rw [h]
        change (1 : ℝ) ≤ ((p j : ℝ) - 0) / p j
        rw [sub_zero, div_self (hp j).1.ne']
      · refine le_max_of_le_left ?_
        rw [h]
        change (1 : ℝ) ≤ (1 - (p j : ℝ)) / (1 - p j)
        rw [div_self (by linarith [(hp j).2])]
    have e : den (s, q) = 1 := by
      change (1 - (s : ℝ)) + s * ρ q.1 = 1
      rw [ρq]
      ring
    change (p i : ℝ) + ((q.1 i : ℝ) - p i) / den (s, q) = q.1 i
    rw [e, div_one]
    ring

theorem Attach.exists_cellPush (α : F.Index) (p : interiorCells (F.dim α)) (hN : 0 < F.dim α) :
    ∃ D : C(I × {y : Attach F // y ≠ Attach.cell F α p.1}, Attach F),
      (∀ y, D (0, y) = y.1) ∧
      (∀ y, (∀ t : interiorCells (F.dim α), D (1, y) ≠ Attach.cell F α t.1)) ∧
      (∀ s y, (∀ t : interiorCells (F.dim α), y.1 ≠ Attach.cell F α t.1) → D (s, y) = y.1) ∧
      ∀ s y, D (s, y) = y.1 ∨ ∃ t : Fin (F.dim α) → I, D (s, y) = Attach.cell F α t := by
  classical
  have pint : ∀ i, 0 < (p.1 i : ℝ) ∧ (p.1 i : ℝ) < 1 := by
    intro i
    have h0 : p.1 i ≠ 0 := fun h => p.2 ⟨i, Or.inl h⟩
    have h1 : p.1 i ≠ 1 := fun h => p.2 ⟨i, Or.inr h⟩
    exact ⟨lt_of_le_of_ne (p.1 i).2.1 fun h => h0 (Subtype.ext h.symm),
      lt_of_le_of_ne (p.1 i).2.2 fun h => h1 (Subtype.ext h)⟩
  obtain ⟨R, R0, R1, Rb⟩ := exists_pushHomotopy p.1 pint hN
  have ne_of : ∀ t : Fin (F.dim α) → I, Attach.cell F α t ≠ Attach.cell F α p.1 → t ≠ p.1 :=
    fun t h e => h (by rw [e])
  let move : I → Attach F → Attach F := fun s y =>
    match y with
    | .base w => .base w
    | .inner β t =>
      if h : ∃ e : β = α, (e ▸ t.1) ≠ p.1 then
        Attach.cell F α (R (s, ⟨h.choose ▸ t.1, h.choose_spec⟩))
      else .inner β t
  have move_cell : ∀ (s : I) (t : Fin (F.dim α) → I) (h : t ≠ p.1),
      move s (Attach.cell F α t) = Attach.cell F α (R (s, ⟨t, h⟩)) := by
    intro s t h
    by_cases hb : t ∈ Cube.boundary (Fin (F.dim α))
    · have e : R (s, ⟨t, h⟩) = t := Rb s ⟨t, h⟩ hb
      rw [e, Attach.cell_boundary F α ⟨t, hb⟩]
    · rw [Attach.cell_interior F α ⟨t, hb⟩]
      have hex : ∃ e : α = α, (e ▸ t) ≠ p.1 := ⟨rfl, h⟩
      change (if h : ∃ e : α = α, (e ▸ t) ≠ p.1 then
        Attach.cell F α (R (s, ⟨h.choose ▸ t, h.choose_spec⟩)) else _) = _
      rw [dite_eq_left hex]
  have move_other : ∀ (s : I) (y : Attach F),
      (∀ t : interiorCells (F.dim α), y ≠ Attach.cell F α t.1) → move s y = y := by
    intro s y hy
    cases y with
    | base w => rfl
    | inner β t =>
      change (if h : ∃ e : β = α, (e ▸ t.1) ≠ p.1 then _ else _) = _
      rw [dite_eq_right]
      rintro ⟨e, -⟩
      subst e
      exact hy t (Attach.cell_interior F β t).symm
  have cont : Continuous fun w : I × {y : Attach F // y ≠ Attach.cell F α p.1} =>
      move w.1 w.2.1 := by
    refine continuous_def.mpr fun V hV => isOpen_iff_mem_nhds.mpr fun w hw => ?_
    obtain ⟨s0, y0, hy0⟩ := w
    change move s0 y0 ∈ V at hw
    by_cases hc : ∃ t : interiorCells (F.dim α), y0 = Attach.cell F α t.1
    · obtain ⟨t0, ht0⟩ := hc
      have t0p : t0.1 ≠ p.1 := ne_of _ (ht0 ▸ hy0)
      let O : Set (I × (Fin (F.dim α) → I)) :=
        {q | q.2 ≠ p.1 ∧ ∀ h : q.2 ≠ p.1, Attach.cell F α (R (q.1, ⟨q.2, h⟩)) ∈ V}
      have Oopen : IsOpen O := by
        have c : Continuous fun q : I × {t : Fin (F.dim α) → I // t ≠ p.1} =>
            Attach.cell F α (R q) := (Attach.continuous_cell F α).comp R.continuous
        have emb : IsOpenEmbedding (Prod.map id (Subtype.val :
            {t : Fin (F.dim α) → I // t ≠ p.1} → _) : I × _ → I × (Fin (F.dim α) → I)) :=
          IsOpenEmbedding.id.prodMap (isOpen_ne.isOpenEmbedding_subtypeVal)
        have e : O = Prod.map id Subtype.val '' ((fun q => Attach.cell F α (R q)) ⁻¹' V) := by
          ext q
          constructor
          · rintro ⟨h, hq⟩
            exact ⟨(q.1, ⟨q.2, h⟩), hq h, rfl⟩
          · rintro ⟨⟨a, b, hb⟩, hq, rfl⟩
            exact ⟨hb, fun _ => hq⟩
        rw [e]
        exact emb.isOpenMap _ (hV.preimage c)
      have mem : (s0, t0.1) ∈ O := by
        refine ⟨t0p, fun h => ?_⟩
        rw [ht0, move_cell s0 t0.1 h] at hw
        exact hw
      obtain ⟨A, B, hA, hB, sA, tB, AB⟩ := isOpen_prod_iff.mp Oopen s0 t0.1 mem
      let B' := Attach.cell F α '' (B ∩ interiorCells (F.dim α))
      have B'o : IsOpen B' := Attach.isOpen_cell_image F α (hB.inter (isOpen_interiorCells _))
        inter_subset_right
      have y0B : y0 ∈ B' := ⟨t0.1, ⟨tB, t0.2⟩, ht0.symm⟩
      refine mem_of_superset (prod_mem_nhds (hA.mem_nhds sA)
        (continuous_subtype_val.continuousAt.preimage_mem_nhds (B'o.mem_nhds y0B))) ?_
      rintro ⟨s, y, hy⟩ ⟨hs, t, ⟨htB, hti⟩, et⟩
      change move s y ∈ V
      have tp : t ≠ p.1 := ne_of _ (et ▸ hy)
      change Attach.cell F α t = y at et
      rw [← et, move_cell s t tp]
      exact (AB (mk_mem_prod hs htB)).2 tp
    · have hy0' : ∀ t : interiorCells (F.dim α), y0 ≠ Attach.cell F α t.1 :=
        fun t h => hc ⟨t, h⟩
      rw [move_other s0 y0 hy0'] at hw
      let G : Set (Fin (F.dim α) → I) :=
        {t | t ≠ p.1 ∧ ∀ (s : I) (h : t ≠ p.1), Attach.cell F α (R (s, ⟨t, h⟩)) ∈ V}
      have Gopen : IsOpen G := by
        have c : Continuous fun q : I × {t : Fin (F.dim α) → I // t ≠ p.1} =>
            Attach.cell F α (R q) := (Attach.continuous_cell F α).comp R.continuous
        have emb : IsOpenEmbedding (Subtype.val : {t : Fin (F.dim α) → I // t ≠ p.1} → _) :=
          isOpen_ne.isOpenEmbedding_subtypeVal
        have o : IsOpen {t : {t : Fin (F.dim α) → I // t ≠ p.1} |
            ∀ s : I, Attach.cell F α (R (s, t)) ∈ V} := by
          refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
          have tube : (univ : Set I) ×ˢ ({t} : Set _) ⊆ (fun q => Attach.cell F α (R q)) ⁻¹' V := by
            rintro ⟨a, b⟩ ⟨-, hb⟩
            obtain rfl : b = t := hb
            exact ht a
          obtain ⟨A, B, -, hB, hA, tB, AB⟩ := generalized_tube_lemma isCompact_univ
            isCompact_singleton (hV.preimage c) tube
          exact mem_of_superset (hB.mem_nhds (tB rfl)) fun t' ht' s =>
            AB (mk_mem_prod (hA (mem_univ s)) ht')
        have e : G = Subtype.val '' {t : {t : Fin (F.dim α) → I // t ≠ p.1} |
            ∀ s : I, Attach.cell F α (R (s, t)) ∈ V} := by
          ext t
          constructor
          · rintro ⟨h, ht⟩
            exact ⟨⟨t, h⟩, fun s => ht s h, rfl⟩
          · rintro ⟨⟨b, hb⟩, ht, rfl⟩
            exact ⟨hb, fun s _ => ht s⟩
        rw [e]
        exact emb.isOpenMap _ o
      have Gb : ∀ t ∈ Cube.boundary (Fin (F.dim α)), Attach.cell F α t ∈ V → t ∈ G := by
        intro t ht tV
        have tp : t ≠ p.1 := fun e => p.2 (e ▸ ht)
        refine ⟨tp, fun s h => ?_⟩
        rw [Rb s ⟨t, h⟩ ht]
        exact tV
      have GV : ∀ t ∈ G, Attach.cell F α t ∈ V := by
        rintro t ⟨tp, h⟩
        have := h 0 tp
        rwa [R0] at this
      let V' : Set (Attach F) :=
        (V \ Attach.cell F α '' interiorCells (F.dim α)) ∪
          Attach.cell F α '' (G ∩ interiorCells (F.dim α))
      have notint : ∀ y : Attach F, y ∈ Attach.cell F α '' interiorCells (F.dim α) ↔
          ∃ t : interiorCells (F.dim α), y = Attach.cell F α t.1 := by
        intro y
        constructor
        · rintro ⟨t, ht, e⟩
          exact ⟨⟨t, ht⟩, e.symm⟩
        · rintro ⟨t, e⟩
          exact ⟨t.1, t.2, e.symm⟩
      have nb : ∀ w, (Attach.base w : Attach F) ∉ Attach.cell F α '' interiorCells (F.dim α) := by
        intro w h
        obtain ⟨t, e⟩ := (notint _).mp h
        rw [Attach.cell_interior F α t] at e
        cases e
      have preint := Attach.preimage_cell_image F α (S := interiorCells (F.dim α)) Subset.rfl
      have preG := Attach.preimage_cell_image F α (S := G ∩ interiorCells (F.dim α))
        inter_subset_right
      have V'o : IsOpen V' := by
        refine (Attach.isOpen_iff F).mpr ⟨?_, fun β => ?_⟩
        · have e : (Attach.base : W → Attach F) ⁻¹' V' =
              (Attach.base : W → Attach F) ⁻¹' V := by
            simp only [V', preimage_union, preimage_sdiff, preint.2.1, preG.2.1, sdiff_empty,
              union_empty]
          rw [e]
          exact hV.preimage (Attach.continuous_base F)
        · by_cases hβ : β = α
          · subst hβ
            have e : Attach.cell F β ⁻¹' V' = G := by
              simp only [V', preimage_union, preimage_sdiff, preint.1, preG.1]
              ext t
              constructor
              · rintro (⟨tV, ti⟩ | ⟨tG, -⟩)
                · exact Gb t (not_not.mp ti) tV
                · exact tG
              · intro tG
                by_cases ti : t ∈ interiorCells (F.dim β)
                · exact Or.inr ⟨tG, ti⟩
                · exact Or.inl ⟨GV t tG, ti⟩
            rw [e]
            exact Gopen
          · have e : Attach.cell F β ⁻¹' V' = Attach.cell F β ⁻¹' V := by
              simp only [V', preimage_union, preimage_sdiff, preint.2.2 β hβ, preG.2.2 β hβ,
                sdiff_empty, union_empty]
            rw [e]
            exact hV.preimage (Attach.continuous_cell F β)
      have y0V' : y0 ∈ V' := Or.inl ⟨hw, fun h => hc ((notint _).mp h)⟩
      refine mem_of_superset (prod_mem_nhds univ_mem
        (continuous_subtype_val.continuousAt.preimage_mem_nhds (V'o.mem_nhds y0V'))) ?_
      rintro ⟨s, y, hy⟩ ⟨-, yV'⟩
      change move s y ∈ V
      rcases yV' with ⟨yV, yn⟩ | ⟨t, ⟨tG, ti⟩, et⟩
      · rw [move_other s y fun t h => yn ((notint _).mpr ⟨t, h⟩)]
        exact yV
      · change Attach.cell F α t = y at et
        have tp : t ≠ p.1 := tG.1
        rw [← et, move_cell s t tp]
        exact tG.2 s tp
  refine ⟨⟨fun w => move w.1 w.2.1, cont⟩, fun y => ?_, fun y t => ?_, fun s y h => move_other s _ h,
    fun s y => ?_⟩
  · change move 0 y.1 = y.1
    by_cases hc : ∃ t : interiorCells (F.dim α), y.1 = Attach.cell F α t.1
    · obtain ⟨t, ht⟩ := hc
      have tp : t.1 ≠ p.1 := ne_of _ (ht ▸ y.2)
      rw [ht, move_cell 0 t.1 tp, R0]
    · exact move_other 0 _ fun t h => hc ⟨t, h⟩
  · change move 1 y.1 ≠ Attach.cell F α t.1
    by_cases hc : ∃ t : interiorCells (F.dim α), y.1 = Attach.cell F α t.1
    · obtain ⟨t', ht⟩ := hc
      have tp : t'.1 ≠ p.1 := ne_of _ (ht ▸ y.2)
      rw [ht, move_cell 1 t'.1 tp, Attach.cell_boundary F α ⟨_, R1 ⟨t'.1, tp⟩⟩,
        Attach.cell_interior F α t]
      exact fun h => by cases h
    · rw [move_other 1 _ fun t h => hc ⟨t, h⟩]
      exact fun h => hc ⟨t, h⟩
  · change move s y.1 = y.1 ∨ ∃ t : Fin (F.dim α) → I, move s y.1 = Attach.cell F α t
    by_cases hc : ∃ t : interiorCells (F.dim α), y.1 = Attach.cell F α t.1
    · obtain ⟨t, ht⟩ := hc
      have tp : t.1 ≠ p.1 := ne_of _ (ht ▸ y.2)
      exact Or.inr ⟨_, by rw [ht, move_cell s t.1 tp]⟩
    · exact Or.inl (move_other s _ fun t h => hc ⟨t, h⟩)

end Novikov.Serre
