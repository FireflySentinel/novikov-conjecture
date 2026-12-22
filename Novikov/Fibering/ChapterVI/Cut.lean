module

public import Novikov.Fibering.ChapterVI.AdaptedChart

@[expose] public section

noncomputable section

open Set Function Topology Filter
open Novikov.SmoothCobordism Novikov.HomotopySphere Novikov.Fibering.ChapterII
open scoped Manifold ContDiff

namespace Novikov.Fibering.ChapterVI

universe u

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 2))}
  {B : CompactManifold.{u} (closedModel (k + 1))} {β : BoundaryParametrization B M}
  {g : C(M, Circle)} (hg : RegularAtOne β g)

def adaptedChart (m : {m : M // g m = 1}) :
    OpenPartialHomeomorph M (ManifoldHalfSpace (k + 2)) :=
  (exists_adapted_chart hg.smooth m.1 m.2 (hg.regular m.1 m.2)
    (fun b hb => hg.regular_boundary b (hb ▸ m.2))).choose

theorem adaptedChart_mem (m : {m : M // g m = 1}) :
    adaptedChart hg m ∈ IsManifold.maximalAtlas (manifoldModel (k + 2)) ∞ M :=
  (exists_adapted_chart hg.smooth m.1 m.2 (hg.regular m.1 m.2)
    (fun b hb => hg.regular_boundary b (hb ▸ m.2))).choose_spec.1

theorem mem_adaptedChart_source (m : {m : M // g m = 1}) : m.1 ∈ (adaptedChart hg m).source :=
  (exists_adapted_chart hg.smooth m.1 m.2 (hg.regular m.1 m.2)
    (fun b hb => hg.regular_boundary b (hb ▸ m.2))).choose_spec.2.1

theorem adaptedChart_source_subset (m : {m : M // g m = 1}) :
    (adaptedChart hg m).source ⊆ angleDomain g 1 :=
  (exists_adapted_chart hg.smooth m.1 m.2 (hg.regular m.1 m.2)
    (fun b hb => hg.regular_boundary b (hb ▸ m.2))).choose_spec.2.2.1

theorem adaptedChart_last (m : {m : M // g m = 1}) {y : M} (hy : y ∈ (adaptedChart hg m).source) :
    (adaptedChart hg m y).1 (Fin.last (k + 1)) = angle g 1 y :=
  (exists_adapted_chart hg.smooth m.1 m.2 (hg.regular m.1 m.2)
    (fun b hb => hg.regular_boundary b (hb ▸ m.2))).choose_spec.2.2.2.1 y hy

theorem mem_boundary_iff_adaptedChart (m : {m : M // g m = 1}) {y : M}
    (hy : y ∈ (adaptedChart hg m).source) :
    y ∈ (manifoldModel (k + 2)).boundary M ↔ (adaptedChart hg m y).1 0 = 0 :=
  (exists_adapted_chart hg.smooth m.1 m.2 (hg.regular m.1 m.2)
    (fun b hb => hg.regular_boundary b (hb ▸ m.2))).choose_spec.2.2.2.2 y hy

def snocZero (u : ManifoldHalfSpace (k + 1)) : ManifoldHalfSpace (k + 2) :=
  ⟨Fin.snoc u.1 0, fun i hi => by
    obtain rfl : i = Fin.castSucc 0 := Fin.ext hi
    rw [Fin.snoc_castSucc]
    exact u.2 0 rfl⟩

def initHalf (x : ManifoldHalfSpace (k + 2)) : ManifoldHalfSpace (k + 1) :=
  ⟨Fin.init x.1, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact x.2 0 rfl⟩

theorem continuous_snocZero : Continuous (snocZero (k := k)) :=
  IsInducing.subtypeVal.continuous_iff.2 (continuous_pi fun i => by
    change Continuous fun u : ManifoldHalfSpace (k + 1) => Fin.snoc (α := fun _ => ℝ) u.1 0 i
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact continuous_const
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (continuous_apply i).comp continuous_subtype_val)

theorem continuous_initHalf : Continuous (initHalf (k := k)) :=
  IsInducing.subtypeVal.continuous_iff.2 (continuous_pi fun i =>
    (continuous_apply i.castSucc).comp continuous_subtype_val)

theorem initHalf_snocZero (u : ManifoldHalfSpace (k + 1)) : initHalf (snocZero u) = u :=
  Subtype.ext (Fin.init_snoc (α := fun _ => ℝ) 0 u.1)

theorem snocZero_initHalf (x : ManifoldHalfSpace (k + 2)) (h : x.1 (Fin.last (k + 1)) = 0) :
    snocZero (initHalf x) = x :=
  Subtype.ext <| by
    change Fin.snoc (Fin.init x.1) 0 = x.1
    have e := Fin.snoc_init_self x.1
    rwa [h] at e

theorem snocZero_last (u : ManifoldHalfSpace (k + 1)) :
    (snocZero u).1 (Fin.last (k + 1)) = 0 :=
  Fin.snoc_last (α := fun _ => ℝ) 0 u.1

theorem eq_one_iff_last (m : {m : M // g m = 1}) {y : M} (hy : y ∈ (adaptedChart hg m).source) :
    g y = 1 ↔ (adaptedChart hg m y).1 (Fin.last (k + 1)) = 0 := by
  rw [adaptedChart_last hg m hy, eq_one_iff_angle_eq_zero]

theorem isClosed_fibre (g : C(M, Circle)) : IsClosed {m : M | g m = 1} :=
  isClosed_singleton.preimage g.continuous

theorem apply_adaptedChart_symm_snocZero (m : {m : M // g m = 1}) {u : ManifoldHalfSpace (k + 1)}
    (hu : snocZero u ∈ (adaptedChart hg m).target) :
    g ((adaptedChart hg m).symm (snocZero u)) = 1 := by
  rw [eq_one_iff_last hg m ((adaptedChart hg m).map_target hu),
    (adaptedChart hg m).right_inv hu, snocZero_last]

theorem snocZero_initHalf_adaptedChart (m y : {m : M // g m = 1})
    (hy : y.1 ∈ (adaptedChart hg m).source) :
    snocZero (initHalf (adaptedChart hg m y.1)) = adaptedChart hg m y.1 :=
  snocZero_initHalf _ ((eq_one_iff_last hg m hy).1 y.2)

def fibreInv (m : {m : M // g m = 1}) (u : ManifoldHalfSpace (k + 1)) : {m : M // g m = 1} := by
  classical
  exact if h : g ((adaptedChart hg m).symm (snocZero u)) = 1 then ⟨_, h⟩ else m

theorem fibreInv_val (m : {m : M // g m = 1}) {u : ManifoldHalfSpace (k + 1)}
    (hu : snocZero u ∈ (adaptedChart hg m).target) :
    (fibreInv hg m u).1 = (adaptedChart hg m).symm (snocZero u) := by
  classical
  rw [fibreInv, dite_eq_left (apply_adaptedChart_symm_snocZero hg m hu)]

def fibreChart (m : {m : M // g m = 1}) :
    OpenPartialHomeomorph {m : M // g m = 1} (ManifoldHalfSpace (k + 1)) where
  toFun y := initHalf (adaptedChart hg m y.1)
  invFun := fibreInv hg m
  source := Subtype.val ⁻¹' (adaptedChart hg m).source
  target := snocZero ⁻¹' (adaptedChart hg m).target
  map_source' y hy := by
    change snocZero (initHalf (adaptedChart hg m y.1)) ∈ (adaptedChart hg m).target
    rw [snocZero_initHalf_adaptedChart hg m y hy]
    exact (adaptedChart hg m).map_source hy
  map_target' u hu := by
    change (fibreInv hg m u).1 ∈ (adaptedChart hg m).source
    rw [fibreInv_val hg m hu]
    exact (adaptedChart hg m).map_target hu
  left_inv' y hy := by
    have hu : snocZero (initHalf (adaptedChart hg m y.1)) ∈ (adaptedChart hg m).target := by
      rw [snocZero_initHalf_adaptedChart hg m y hy]
      exact (adaptedChart hg m).map_source hy
    refine Subtype.ext ?_
    rw [fibreInv_val hg m hu, snocZero_initHalf_adaptedChart hg m y hy,
      (adaptedChart hg m).left_inv hy]
  right_inv' u hu := by
    rw [fibreInv_val hg m hu, (adaptedChart hg m).right_inv hu, initHalf_snocZero]
  open_source := (adaptedChart hg m).open_source.preimage continuous_subtype_val
  open_target := (adaptedChart hg m).open_target.preimage continuous_snocZero
  continuousOn_toFun := continuous_initHalf.comp_continuousOn
    ((adaptedChart hg m).continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
  continuousOn_invFun := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine ((adaptedChart hg m).continuousOn_symm.comp continuous_snocZero.continuousOn
      fun _ h => h).congr fun u hu => ?_
    exact fibreInv_val hg m hu

theorem fibreChart_symm_val (m : {m : M // g m = 1}) {u : ManifoldHalfSpace (k + 1)}
    (hu : u ∈ (fibreChart hg m).target) :
    ((fibreChart hg m).symm u).1 = (adaptedChart hg m).symm (snocZero u) :=
  fibreInv_val hg m hu

@[implicit_reducible]
def fibreChartedSpace : ChartedSpace (ManifoldHalfSpace (k + 1)) {m : M // g m = 1} where
  atlas := range (fibreChart hg)
  chartAt := fibreChart hg
  mem_chart_source m := mem_adaptedChart_source hg m
  chart_mem_atlas := mem_range_self

def snocZeroL : (Fin (k + 1) → ℝ) → (Fin (k + 2) → ℝ) := fun u => Fin.snoc u 0

def initL : (Fin (k + 2) → ℝ) → (Fin (k + 1) → ℝ) := Fin.init

theorem contDiff_snocZeroL : ContDiff ℝ ∞ (snocZeroL (k := k)) := by
  refine contDiff_pi.2 fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa [snocZeroL] using contDiff_const
  | cast i => simpa [snocZeroL] using contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ) i

theorem contDiff_initL : ContDiff ℝ ∞ (initL (k := k)) :=
  contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ : Fin (k + 2) => ℝ) i.castSucc

theorem manifoldModel_symm_snoc {u : Fin (k + 1) → ℝ} (hu : u ∈ range (manifoldModel (k + 1))) :
    (manifoldModel (k + 2)).symm (snocZeroL u) =
      snocZero ((manifoldModel (k + 1)).symm u) := by
  obtain ⟨x, rfl⟩ := hu
  rw [(manifoldModel (k + 1)).left_inv]
  exact (manifoldModel (k + 2)).left_inv (snocZero x)

theorem isManifold_fibre :
    let := fibreChartedSpace hg
    IsManifold (manifoldModel (k + 1)) ∞ {m : M // g m = 1} := by
  let := fibreChartedSpace hg
  refine isManifold_of_contDiffOn (manifoldModel (k + 1)) ∞ _ ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  set I := manifoldModel (k + 1)
  set J := manifoldModel (k + 2)
  have h1 : ContDiffOn ℝ ∞ (J.extendCoordChange (adaptedChart hg x) (adaptedChart hg y))
      (J.extendCoordChange (adaptedChart hg x) (adaptedChart hg y)).source :=
    ModelWithCorners.contDiffOn_extendCoordChange (adaptedChart_mem hg x) (adaptedChart_mem hg y)
  have hsub : ∀ u ∈ I.symm ⁻¹' ((fibreChart hg x).symm ≫ₕ fibreChart hg y).source ∩ range I,
      snocZeroL u ∈ (J.extendCoordChange (adaptedChart hg x) (adaptedChart hg y)).source ∧
        I (fibreChart hg y ((fibreChart hg x).symm (I.symm u))) =
          initL (J.extendCoordChange (adaptedChart hg x) (adaptedChart hg y) (snocZeroL u)) := by
    intro u hu
    have ht : I.symm u ∈ (fibreChart hg x).target := hu.1.1
    have hs : ((fibreChart hg x).symm (I.symm u)).1 ∈ (adaptedChart hg y).source := hu.1.2
    have hv := fibreChart_symm_val hg x ht
    have hsn : J.symm (snocZeroL u) = snocZero (I.symm u) := manifoldModel_symm_snoc hu.2
    have hmem : snocZeroL u ∈ range J := by
      obtain ⟨z, hz⟩ := hu.2
      refine ⟨snocZero z, ?_⟩
      rw [← hz]
      rfl
    refine ⟨?_, ?_⟩
    · rw [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
        PartialEquiv.symm_source]
      refine ⟨?_, ?_⟩
      · rw [OpenPartialHomeomorph.extend_target]
        exact ⟨show J.symm (snocZeroL u) ∈ (adaptedChart hg x).target from hsn ▸ ht, hmem⟩
      · change (adaptedChart hg x).symm (J.symm (snocZeroL u)) ∈
          ((adaptedChart hg y).extend J).source
        rw [OpenPartialHomeomorph.extend_source, hsn, ← hv]
        exact hs
    · change Fin.init (adaptedChart hg y ((fibreChart hg x).symm (I.symm u)).1).1 =
        Fin.init (adaptedChart hg y ((adaptedChart hg x).symm (J.symm (snocZeroL u)))).1
      rw [hv, hsn]
  refine (contDiff_initL.comp_contDiffOn
    (h1.comp contDiff_snocZeroL.contDiffOn fun u hu => (hsub u hu).1)).congr fun u hu => ?_
  exact (hsub u hu).2

theorem compactSpace_fibre (g : C(M, Circle)) : CompactSpace {m : M // g m = 1} :=
  isCompact_iff_compactSpace.1 (isClosed_fibre g).isCompact

def fibre : CompactManifold.{u} (manifoldModel (k + 1)) :=
  letI := fibreChartedSpace hg
  haveI := isManifold_fibre hg
  haveI := compactSpace_fibre g
  haveI : SecondCountableTopology {m : M // g m = 1} :=
    TopologicalSpace.Subtype.secondCountableTopology _
  { carrier := {m : M // g m = 1} }

def cutSet (g : C(M, Circle)) : Set (M × ℝ) :=
  {z | Circle.exp z.2 = g z.1 ∧ z.2 ∈ Icc (0 : ℝ) (2 * Real.pi)}

abbrev Cut (g : C(M, Circle)) : Type u := cutSet g

theorem isCompact_cutSet : IsCompact (cutSet g) := by
  have h : cutSet g = (univ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ∩
      {z : M × ℝ | Circle.exp z.2 = g z.1} :=
    Set.ext fun z => ⟨fun h => ⟨⟨mem_univ _, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [h]
  exact (isCompact_univ.prod isCompact_Icc).inter_right
    (isClosed_eq (Circle.exp.continuous.comp continuous_snd) (g.continuous.comp continuous_fst))

instance : CompactSpace (Cut g) := isCompact_iff_compactSpace.1 isCompact_cutSet

structure CutData (g : C(M, Circle)) where
  e : OpenPartialHomeomorph M (ManifoldHalfSpace (k + 2))
  mem : e ∈ IsManifold.maximalAtlas (manifoldModel (k + 2)) ∞ M
  dom : Set M
  isOpen_dom : IsOpen dom
  time : M → ℝ
  continuousOn_time : ContinuousOn time dom
  sign : ℝ
  sign_mul_sign : sign * sign = 1
  shift : ℝ
  exp_time : ∀ m ∈ e.source, m ∈ dom → Circle.exp (time m) = g m
  time_mem_iff : ∀ m ∈ e.source, m ∈ dom →
    (time m ∈ Icc (0 : ℝ) (2 * Real.pi) ↔ 0 ≤ sign * (e m).1 (Fin.last (k + 1)) + shift)
  base : Cut g

def collar (s c : ℝ) (x : Fin (k + 2) → ℝ) :
    (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
  (Fin.init x, EuclideanSpace.single 0 (s * x (Fin.last (k + 1)) + c))

def uncollar (s c : ℝ) (v : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :
    Fin (k + 2) → ℝ :=
  Fin.snoc v.1 (s * (v.2 0 - c))

theorem uncollar_collar {s : ℝ} (hs : s * s = 1) (c : ℝ) (x : Fin (k + 2) → ℝ) :
    uncollar s c (collar s c x) = x := by
  have h : s * ((EuclideanSpace.single (0 : Fin 1) (s * x (Fin.last (k + 1)) + c)) 0 - c) =
      x (Fin.last (k + 1)) := by
    rw [PiLp.single_eq_same, add_sub_cancel_right, ← mul_assoc, hs, one_mul]
  change Fin.snoc (Fin.init x) (s * ((EuclideanSpace.single (0 : Fin 1)
    (s * x (Fin.last (k + 1)) + c)) 0 - c)) = x
  rw [h, Fin.snoc_init_self]

theorem collar_uncollar {s : ℝ} (hs : s * s = 1) (c : ℝ)
    (v : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) : collar s c (uncollar s c v) = v := by
  refine Prod.ext (Fin.init_snoc (α := fun _ => ℝ) _ v.1) (PiLp.ext fun i => ?_)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change (EuclideanSpace.single (0 : Fin 1) (s * uncollar s c v (Fin.last (k + 1)) + c)) 0 = v.2 0
  rw [PiLp.single_eq_same, uncollar, Fin.snoc_last, ← mul_assoc, hs, one_mul, sub_add_cancel]

theorem contDiff_collar (s c : ℝ) : ContDiff ℝ ∞ (collar (k := k) s c) := by
  refine contDiff_initL.prodMk ?_
  have h : ContDiff ℝ ∞ fun x : Fin (k + 2) → ℝ => s * x (Fin.last (k + 1)) + c :=
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin (k + 2) => ℝ) _)).add contDiff_const
  refine contDiff_euclidean.2 fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simpa using h

theorem contDiff_uncollar (s c : ℝ) : ContDiff ℝ ∞ (uncollar (k := k) s c) := by
  refine contDiff_pi.2 fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    have h : ContDiff ℝ ∞ fun v : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) =>
        s * (v.2 0 - c) :=
      contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp
        contDiff_snd).sub contDiff_const)
    simpa [uncollar] using h
  | cast i =>
    have h : ContDiff ℝ ∞ fun v : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) => v.1 i :=
      (contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ) i).comp contDiff_fst
    simpa [uncollar] using h

theorem collar_mem_range {s c : ℝ} {x : Fin (k + 2) → ℝ} (h0 : 0 ≤ x 0)
    (h : 0 ≤ s * x (Fin.last (k + 1)) + c) :
    collar s c x ∈ range (cobordismModel (k + 1)) := by
  refine ⟨(⟨Fin.init x, fun i hi => ?_⟩, ⟨EuclideanSpace.single 0 (s * x (Fin.last (k + 1)) + c),
    by simpa using h⟩), rfl⟩
  obtain rfl : i = 0 := Fin.ext hi
  exact h0

theorem cobordismModel_range_iff (v : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :
    v ∈ range (cobordismModel (k + 1)) ↔ 0 ≤ v.1 0 ∧ 0 ≤ v.2 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1.2 0 rfl, y.2.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(⟨v.1, fun i hi => ?_⟩, ⟨v.2, h2⟩), rfl⟩
    obtain rfl : i = 0 := Fin.ext hi
    exact h1

theorem uncollar_zero (s c : ℝ) (v : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :
    uncollar s c v 0 = v.1 0 :=
  Fin.snoc_castSucc (α := fun _ => ℝ) (s * (v.2 0 - c)) v.1 0

namespace CutData

variable (d : CutData (k := k) g)

def coord (y : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) :
    ManifoldHalfSpace (k + 2) :=
  (manifoldModel (k + 2)).symm (uncollar d.sign d.shift (cobordismModel (k + 1) y))

theorem model_coord (y : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) :
    manifoldModel (k + 2) (d.coord y) =
      uncollar d.sign d.shift (cobordismModel (k + 1) y) := by
  refine (manifoldModel (k + 2)).right_inv ((mem_range_manifoldModel _).2 ?_)
  rw [uncollar_zero]
  exact ((cobordismModel_range_iff _).1 (mem_range_self y)).1

theorem continuous_coord : Continuous d.coord :=
  (manifoldModel (k + 2)).continuous_symm.comp
    ((contDiff_uncollar d.sign d.shift).continuous.comp (cobordismModel (k + 1)).continuous)

theorem eq_time {w : Cut g} (h₁ : w.1.1 ∈ d.e.source) (h₂ : w.1.1 ∈ d.dom)
    (h : |w.1.2 - d.time w.1.1| < Real.pi) : w.1.2 = d.time w.1.1 := by
  have he : Circle.exp w.1.2 = Circle.exp (d.time w.1.1) := by
    rw [w.2.1, d.exp_time _ h₁ h₂]
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
  have h1 : |(n : ℝ) * (2 * Real.pi)| < Real.pi := by
    rwa [hn, add_sub_cancel_left] at h
  have hpi := Real.pi_pos
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at h1
  have h2 : |(n : ℝ)| < 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon)
      (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    linarith
  have h3 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 this
  rw [hn, h3, Int.cast_zero, zero_mul, add_zero]

theorem mem_cut {y : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)}
    (h₁ : d.coord y ∈ d.e.target) (h₂ : d.e.symm (d.coord y) ∈ d.dom) :
    (d.e.symm (d.coord y), d.time (d.e.symm (d.coord y))) ∈ cutSet g := by
  have hs := d.e.map_target h₁
  refine ⟨d.exp_time _ hs h₂, (d.time_mem_iff _ hs h₂).2 ?_⟩
  rw [d.e.right_inv h₁]
  have h : (d.coord y).1 = uncollar d.sign d.shift (cobordismModel (k + 1) y) := d.model_coord y
  rw [h, uncollar, Fin.snoc_last, ← mul_assoc, d.sign_mul_sign, one_mul, sub_add_cancel]
  exact ((cobordismModel_range_iff _).1 (mem_range_self y)).2

def toY (w : Cut g) : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) :=
  (cobordismModel (k + 1)).symm (collar d.sign d.shift (manifoldModel (k + 2) (d.e w.1.1)))

def source : Set (Cut g) :=
  {w | w.1.1 ∈ d.e.source ∧ w.1.1 ∈ d.dom ∧ |w.1.2 - d.time w.1.1| < Real.pi}

theorem model_toY {w : Cut g} (hw : w ∈ d.source) :
    cobordismModel (k + 1) (d.toY w) =
      collar d.sign d.shift (manifoldModel (k + 2) (d.e w.1.1)) := by
  refine (cobordismModel (k + 1)).right_inv (collar_mem_range ((d.e w.1.1).2 0 rfl) ?_)
  refine (d.time_mem_iff _ hw.1 hw.2.1).1 ?_
  rw [← d.eq_time hw.1 hw.2.1 hw.2.2]
  exact w.2.2

theorem coord_toY {w : Cut g} (hw : w ∈ d.source) : d.coord (d.toY w) = d.e w.1.1 := by
  rw [coord, d.model_toY hw, uncollar_collar d.sign_mul_sign, (manifoldModel (k + 2)).left_inv]

theorem isOpen_source : IsOpen d.source := by
  have h1 : IsOpen {w : Cut g | w.1.1 ∈ d.e.source ∩ d.dom} :=
    (d.e.open_source.inter d.isOpen_dom).preimage
      (continuous_fst.comp continuous_subtype_val)
  have h2 : ContinuousOn (fun w : Cut g => |w.1.2 - d.time w.1.1|)
      {w : Cut g | w.1.1 ∈ d.e.source ∩ d.dom} :=
    ((continuous_snd.comp continuous_subtype_val).continuousOn.sub
      (d.continuousOn_time.comp (continuous_fst.comp continuous_subtype_val).continuousOn
        fun _ h => h.2)).abs
  have e : d.source = {w : Cut g | w.1.1 ∈ d.e.source ∩ d.dom} ∩
      (fun w : Cut g => |w.1.2 - d.time w.1.1|) ⁻¹' Iio Real.pi :=
    Set.ext fun w => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  exact h2.isOpen_inter_preimage h1 isOpen_Iio

def target : Set (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) :=
  d.coord ⁻¹' (d.e.target ∩ d.e.symm ⁻¹' d.dom)

theorem isOpen_target : IsOpen d.target :=
  (d.e.isOpen_inter_preimage_symm d.isOpen_dom).preimage d.continuous_coord

def inv (y : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) : Cut g := by
  classical
  exact if h : (d.e.symm (d.coord y), d.time (d.e.symm (d.coord y))) ∈ cutSet g then ⟨_, h⟩
    else d.base

theorem inv_val {y : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)}
    (hy : y ∈ d.target) :
    (d.inv y).1 = (d.e.symm (d.coord y), d.time (d.e.symm (d.coord y))) := by
  classical
  rw [inv, dite_eq_left (d.mem_cut hy.1 hy.2)]

def chart : OpenPartialHomeomorph (Cut g)
    (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) where
  toFun := d.toY
  invFun := d.inv
  source := d.source
  target := d.target
  map_source' w hw := by
    change d.coord (d.toY w) ∈ d.e.target ∩ d.e.symm ⁻¹' d.dom
    rw [d.coord_toY hw]
    refine ⟨d.e.map_source hw.1, ?_⟩
    change d.e.symm (d.e w.1.1) ∈ d.dom
    rw [d.e.left_inv hw.1]
    exact hw.2.1
  map_target' y hy := by
    have h := d.inv_val hy
    refine ⟨?_, ?_, ?_⟩
    · rw [h]
      exact d.e.map_target hy.1
    · rw [h]
      exact hy.2
    · rw [h]
      change |d.time _ - d.time _| < Real.pi
      rw [sub_self, abs_zero]
      exact Real.pi_pos
  left_inv' w hw := by
    have hy : d.toY w ∈ d.target := by
      change d.coord (d.toY w) ∈ d.e.target ∩ d.e.symm ⁻¹' d.dom
      rw [d.coord_toY hw]
      refine ⟨d.e.map_source hw.1, ?_⟩
      change d.e.symm (d.e w.1.1) ∈ d.dom
      rw [d.e.left_inv hw.1]
      exact hw.2.1
    refine Subtype.ext ?_
    rw [d.inv_val hy, d.coord_toY hw, d.e.left_inv hw.1,
      ← d.eq_time hw.1 hw.2.1 hw.2.2]
  right_inv' y hy := by
    have h := d.inv_val hy
    have h1 : (d.inv y).1.1 = d.e.symm (d.coord y) := congrArg Prod.fst h
    change (cobordismModel (k + 1)).symm (collar d.sign d.shift
      (manifoldModel (k + 2) (d.e (d.inv y).1.1))) = y
    rw [h1, d.e.right_inv hy.1, d.model_coord, collar_uncollar d.sign_mul_sign,
      (cobordismModel (k + 1)).left_inv]
  open_source := d.isOpen_source
  open_target := d.isOpen_target
  continuousOn_toFun := by
    refine (cobordismModel (k + 1)).continuous_symm.comp_continuousOn
      ((contDiff_collar d.sign d.shift).continuous.comp_continuousOn
        ((manifoldModel (k + 2)).continuous.comp_continuousOn
          (d.e.continuousOn.comp (continuous_fst.comp continuous_subtype_val).continuousOn
            fun w hw => hw.1)))
  continuousOn_invFun := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have h1 : ContinuousOn (fun y => d.e.symm (d.coord y)) d.target :=
      d.e.continuousOn_symm.comp d.continuous_coord.continuousOn fun y hy => hy.1
    refine (h1.prodMk (d.continuousOn_time.comp h1 fun y hy => hy.2)).congr fun y hy => ?_
    exact d.inv_val hy

theorem transition (d₁ d₂ : CutData (k := k) g) :
    ContDiffOn ℝ ∞
      (cobordismModel (k + 1) ∘ (d₁.chart.symm ≫ₕ d₂.chart) ∘ (cobordismModel (k + 1)).symm)
      ((cobordismModel (k + 1)).symm ⁻¹' (d₁.chart.symm ≫ₕ d₂.chart).source ∩
        range (cobordismModel (k + 1))) := by
  set I := cobordismModel (k + 1)
  set J := manifoldModel (k + 2)
  set χ := J.extendCoordChange d₁.e d₂.e with hχ
  have h1 : ContDiffOn ℝ ∞ χ χ.source :=
    ModelWithCorners.contDiffOn_extendCoordChange d₁.mem d₂.mem
  have hsub : ∀ u ∈ I.symm ⁻¹' (d₁.chart.symm ≫ₕ d₂.chart).source ∩ range I,
      uncollar d₁.sign d₁.shift u ∈ χ.source ∧
        I (d₂.chart (d₁.chart.symm (I.symm u))) =
          collar d₂.sign d₂.shift (χ (uncollar d₁.sign d₁.shift u)) := by
    intro u hu
    have ht : I.symm u ∈ d₁.target := hu.1.1
    have hs : d₁.inv (I.symm u) ∈ d₂.source := hu.1.2
    have hIu : I (I.symm u) = u := I.right_inv hu.2
    have hco : d₁.coord (I.symm u) = J.symm (uncollar d₁.sign d₁.shift u) := by
      change J.symm (uncollar d₁.sign d₁.shift (I (I.symm u))) = _
      rw [hIu]
    have hv : (d₁.inv (I.symm u)).1.1 = d₁.e.symm (J.symm (uncollar d₁.sign d₁.shift u)) := by
      rw [d₁.inv_val ht, hco]
    have hmem : uncollar d₁.sign d₁.shift u ∈ range J := by
      refine (mem_range_manifoldModel _).2 ?_
      rw [uncollar_zero]
      exact ((cobordismModel_range_iff u).1 hu.2).1
    refine ⟨?_, ?_⟩
    · rw [hχ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
        PartialEquiv.symm_source]
      refine ⟨?_, ?_⟩
      · rw [OpenPartialHomeomorph.extend_target]
        exact ⟨show J.symm (uncollar d₁.sign d₁.shift u) ∈ d₁.e.target from hco ▸ ht.1, hmem⟩
      · change d₁.e.symm (J.symm (uncollar d₁.sign d₁.shift u)) ∈ (d₂.e.extend J).source
        rw [OpenPartialHomeomorph.extend_source, ← hv]
        exact hs.1
    · change I (d₂.toY (d₁.inv (I.symm u))) = _
      rw [d₂.model_toY hs, hv]
      rfl
  refine ((contDiff_collar d₂.sign d₂.shift).comp_contDiffOn
    (h1.comp (contDiff_uncollar d₁.sign d₁.shift).contDiffOn fun u hu => (hsub u hu).1)).congr
      fun u hu => ?_
  exact (hsub u hu).2

end CutData

end Novikov.Fibering.ChapterVI
