module

public import Novikov.HomotopySphere.Framed.RegularLevel
public import Novikov.SmoothStructure.Product.Local
public import Novikov.SmoothStructure.Product.Glue
public import Novikov.WallSurgery.Tori.Normal.LevelManifold

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.Framed.RegularLevel

variable {m n k : ℕ} (R : RegularLevel m n k)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

theorem contMDiff_of_val {f : N → R.Carrier}
    (hf : ContMDiff J 𝓘(ℝ, Fin m → ℝ) ∞ (fun x => (f x).1)) :
    ContMDiff J (manifoldModel (n + 1)) ∞ f := by
  intro x
  have fc : Continuous f := hf.continuous.subtype_mk fun x => (f x).2
  refine contMDiffAt_iff_target.2 ⟨fc.continuousAt, ?_⟩
  set p := f x with hpx
  set c := R.chartData p with hc
  set e := R.halfChart c p with he
  have hp : p ∈ e.source := R.mem_chartData p
  have a : ContMDiffAt J 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (fun y => (c.toFun (f y).1).1) x := by
    have g : ContDiffAt ℝ ∞ (fun z => (c.toFun z).1) p.1 :=
      (c.contDiffOn_toFun.contDiffAt (c.isOpen_source.mem_nhds hp)).fst
    have h := g.contMDiffAt.comp x (hf x)
    exact h
  refine a.congr_of_eventuallyEq ?_
  filter_upwards [fc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)] with y hy
  exact R.halfChart_apply (p := p) hy

end Novikov.HomotopySphere.Framed.RegularLevel

namespace Novikov.HandleDomain

open HomotopySphere.Framed

variable (k j q : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def coords : (Fin (k + finrank ℝ F) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) × F :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_fin_fun, finrank_prod, finrank_euclideanSpace_fin])

structure Constraint where
  dim_eq : k + finrank ℝ F = q + 1 + j
  map : F → (Fin j → ℝ)
  contDiff : ContDiff ℝ ∞ map
  isCompact : IsCompact {y | map y = 0}
  surjective : ∀ y, map y = 0 → Surjective (fderiv ℝ map y)

variable {k j q F} (C : Constraint k j q F)

def level : RegularLevel (k + finrank ℝ F) q j where
  dom := univ
  isOpen_dom := isOpen_univ
  map p := C.map (coords k F p).2
  height p := 1 - ‖(coords k F p).1‖ ^ 2
  contDiffOn_map := (C.contDiff.comp (contDiff_snd.comp (coords k F).contDiff)).contDiffOn
  contDiffOn_height := (contDiff_const.sub
    ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp (coords k F).contDiff))).contDiffOn
  dim_eq := C.dim_eq
  isCompact := by
    have e : {p : Fin (k + finrank ℝ F) → ℝ | p ∈ (univ : Set _) ∧ C.map (coords k F p).2 = 0 ∧
        0 ≤ 1 - ‖(coords k F p).1‖ ^ 2} =
        (coords k F).symm '' (closedBall 0 1 ×ˢ {y | C.map y = 0}) := by
      ext p
      constructor
      · rintro ⟨-, h1, h2⟩
        refine ⟨coords k F p, ⟨mem_closedBall_zero_iff.2 ?_, h1⟩,
          (coords k F).symm_apply_apply p⟩
        nlinarith [norm_nonneg (coords k F p).1]
      · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
        rw [mem_closedBall_zero_iff] at h1
        refine ⟨mem_univ _, ?_, ?_⟩
        · rw [(coords k F).apply_symm_apply]
          exact h2
        · rw [(coords k F).apply_symm_apply]
          nlinarith [norm_nonneg z.1]
    rw [e]
    exact ((isCompact_closedBall _ _).prod C.isCompact).image (coords k F).symm.continuous
  surjective_fderiv p _ h0 _ := by
    have d : HasFDerivAt (fun p => C.map (coords k F p).2)
        ((fderiv ℝ C.map (coords k F p).2).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (coords k F : (Fin (k + finrank ℝ F) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) × F))) p :=
      (C.contDiff.differentiable (by simp) _).hasFDerivAt.comp p
        (((ContinuousLinearMap.snd ℝ _ _).comp
          (coords k F : (Fin (k + finrank ℝ F) → ℝ) →L[ℝ]
            EuclideanSpace ℝ (Fin k) × F)).hasFDerivAt)
    rw [d.fderiv]
    intro w
    obtain ⟨v, hv⟩ := C.surjective _ h0 w
    refine ⟨(coords k F).symm (0, v), ?_⟩
    simp [hv]
  surjective_boundary p _ h0 hh := by
    set L : (Fin (k + finrank ℝ F) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) × F :=
      (coords k F : (Fin (k + finrank ℝ F) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) × F) with hL
    have d : HasFDerivAt (fun p => C.map (coords k F p).2)
        ((fderiv ℝ C.map (coords k F p).2).comp ((ContinuousLinearMap.snd ℝ _ _).comp L)) p :=
      (C.contDiff.differentiable (by simp) _).hasFDerivAt.comp p
        (((ContinuousLinearMap.snd ℝ _ _).comp L).hasFDerivAt)
    have d' : HasFDerivAt (fun p => 1 - ‖(coords k F p).1‖ ^ 2)
        (-((2 • innerSL ℝ (coords k F p).1).comp ((ContinuousLinearMap.fst ℝ _ _).comp L))) p :=
      (((hasStrictFDerivAt_norm_sq (coords k F p).1).hasFDerivAt).comp p
        (((ContinuousLinearMap.fst ℝ _ _).comp L).hasFDerivAt)).const_sub 1
    rw [d.fderiv, d'.fderiv]
    rintro ⟨w, h⟩
    obtain ⟨v, hv⟩ := C.surjective _ h0 w
    have n1 : ‖(coords k F p).1‖ ^ 2 = 1 := by linarith
    refine ⟨(coords k F).symm ((-(h / 2)) • (coords k F p).1, v), Prod.ext ?_ ?_⟩
    · simp [hL, hv]
    · simp [hL, real_inner_smul_right, n1]
      ring

abbrev Carrier := (level C).Carrier

def first (p : Carrier C) : EuclideanSpace ℝ (Fin k) := (coords k F p.1).1

def second (p : Carrier C) : F := (coords k F p.1).2

theorem map_second (p : Carrier C) : C.map (second C p) = 0 := p.2.2.1

theorem norm_first_le (p : Carrier C) : ‖first C p‖ ≤ 1 := by
  have h : 0 ≤ 1 - ‖first C p‖ ^ 2 := p.2.2.2
  nlinarith [norm_nonneg (first C p)]

def point (x : EuclideanSpace ℝ (Fin k)) (y : F) (hx : ‖x‖ ≤ 1) (hy : C.map y = 0) :
    Carrier C :=
  ⟨(coords k F).symm (x, y), mem_univ _, by
    change C.map (coords k F ((coords k F).symm (x, y))).2 = 0
    rw [(coords k F).apply_symm_apply]
    exact hy, by
    change 0 ≤ 1 - ‖(coords k F ((coords k F).symm (x, y))).1‖ ^ 2
    rw [(coords k F).apply_symm_apply]
    nlinarith [norm_nonneg x]⟩

theorem first_point {x : EuclideanSpace ℝ (Fin k)} {y : F} (hx : ‖x‖ ≤ 1) (hy : C.map y = 0) :
    first C (point C x y hx hy) = x :=
  congrArg Prod.fst ((coords k F).apply_symm_apply (x, y))

theorem second_point {x : EuclideanSpace ℝ (Fin k)} {y : F} (hx : ‖x‖ ≤ 1) (hy : C.map y = 0) :
    second C (point C x y hx hy) = y :=
  congrArg Prod.snd ((coords k F).apply_symm_apply (x, y))

theorem ext_first_second {p p' : Carrier C} (h1 : first C p = first C p')
    (h2 : second C p = second C p') : p = p' :=
  Subtype.ext ((coords k F).injective (Prod.ext h1 h2))

theorem continuous_first : Continuous (first C) :=
  continuous_fst.comp ((coords k F).continuous.comp continuous_subtype_val)

theorem continuous_second : Continuous (second C) :=
  continuous_snd.comp ((coords k F).continuous.comp continuous_subtype_val)

theorem contMDiff_first :
    ContMDiff (manifoldModel (q + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (first C) :=
  (contDiff_fst.comp (coords k F).contDiff).contMDiff.comp (level C).contMDiff_val

theorem contMDiff_second : ContMDiff (manifoldModel (q + 1)) 𝓘(ℝ, F) ∞ (second C) :=
  (contDiff_snd.comp (coords k F).contDiff).contMDiff.comp (level C).contMDiff_val

theorem contMDiff_of_first_second {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {f : N → Carrier C}
    (h1 : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (fun x => first C (f x)))
    (h2 : ContMDiff J 𝓘(ℝ, F) ∞ (fun x => second C (f x))) :
    ContMDiff J (manifoldModel (q + 1)) ∞ f := by
  refine (level C).contMDiff_of_val ?_
  have h := (coords k F).symm.contDiff.contMDiff.comp (h1.prodMk_space h2)
  refine h.congr fun x => ?_
  exact ((coords k F).symm_apply_apply _).symm

theorem mem_boundary_iff (p : Carrier C) :
    p ∈ (manifoldModel (q + 1)).boundary (Carrier C) ↔ ‖first C p‖ = 1 := by
  rw [(level C).isBoundaryPoint_iff]
  change 1 - ‖first C p‖ ^ 2 = 0 ↔ _
  constructor
  · intro h
    nlinarith [norm_nonneg (first C p)]
  · intro h
    rw [h]
    ring

end Novikov.HandleDomain
