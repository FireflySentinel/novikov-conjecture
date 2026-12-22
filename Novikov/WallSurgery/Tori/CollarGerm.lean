module

public import Novikov.WallSurgery.Tori.Tools
public import Novikov.SmoothStructure.Handle.CollarUniqueness
public import Novikov.StableHomeomorphism.Torus
public import Novikov.TopologicalBordism.Charts

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open Collaring (Time time atTime CollarEmbedding CollarIsotopy)

variable {j k n : ℕ}

def collarBoundary (y : StructureRep k n) : Set y.manifold :=
  y.collar.toFun '' {a | (a.1.2.2 : ℝ) = 0}

def expFirst (m : ℕ) (v : Fin m → ℝ) : Fin m → ℝ :=
  fun i => if i.val = 0 then Real.exp (v i) else v i

def logFirst (m : ℕ) (v : Fin m → ℝ) : Fin m → ℝ :=
  fun i => if i.val = 0 then Real.log (v i) else v i

theorem contDiff_expFirst (m : ℕ) : ContDiff ℝ ∞ (expFirst m) := by
  refine contDiff_pi.2 fun i => ?_
  by_cases h : i.val = 0
  · simp only [expFirst, ite_eq_left h]
    exact Real.contDiff_exp.comp (contDiff_pi.1 contDiff_id i)
  · simp only [expFirst, ite_eq_right h]
    exact contDiff_pi.1 contDiff_id i

theorem contDiffOn_logFirst (m : ℕ) :
    ContDiffOn ℝ ∞ (logFirst m) {v | ∀ i : Fin m, i.val = 0 → 0 < v i} := by
  refine contDiffOn_pi.2 fun i => ?_
  by_cases h : i.val = 0
  · simp only [logFirst, ite_eq_left h]
    exact ((contDiff_pi.1 contDiff_id i).contDiffOn).log fun v hv => (hv i h).ne'
  · simp only [logFirst, ite_eq_right h]
    exact (contDiff_pi.1 contDiff_id i).contDiffOn

def CollarBase (j n : ℕ) := HandleSphere (j + 1) × Torus n

instance : TopologicalSpace (CollarBase j n) :=
  inferInstanceAs (TopologicalSpace (HandleSphere (j + 1) × Torus n))

instance : T2Space (CollarBase j n) := inferInstanceAs (T2Space (HandleSphere (j + 1) × Torus n))

instance : CompactSpace (CollarBase j n) :=
  inferInstanceAs (CompactSpace (HandleSphere (j + 1) × Torus n))

abbrev CollarBaseCoordinates (j n : ℕ) := EuclideanSpace ℝ (Fin (j + 1 - 1)) × (Fin n → ℝ)

abbrev collarBaseProductModel (j n : ℕ) := (𝓡 (j + 1 - 1)).prod 𝓘(ℝ, Fin n → ℝ)

def collarBaseLinear (j n : ℕ) : CollarBaseCoordinates j n ≃L[ℝ] (Fin (j + n) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1))) (Fin n → ℝ))
    (CollarBase j n) :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1))) (Fin n → ℝ))
    (HandleSphere (j + 1) × Torus n))

instance : IsManifold (collarBaseProductModel j n) ∞ (CollarBase j n) :=
  inferInstanceAs (IsManifold (collarBaseProductModel j n) ∞ (HandleSphere (j + 1) × Torus n))

instance : ChartedSpace (ManifoldHalfSpace (j + n)) (CollarBase j n) :=
  boundarylessCharts (H := ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1))) (Fin n → ℝ))
    (show ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1))) (Fin n → ℝ) ≃ₜ (Fin (j + n) → ℝ) from
      (collarBaseLinear j n).toHomeomorph)

instance : IsManifold (manifoldModel (j + n)) ∞ (CollarBase j n) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨x, rfl⟩ := he
  obtain ⟨x', rfl⟩ := he'
  set c := chartAt (ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1))) (Fin n → ℝ)) x with hc
  set c' := chartAt (ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1))) (Fin n → ℝ)) x' with hc'
  let τ : CollarBaseCoordinates j n → CollarBaseCoordinates j n := c.symm.trans c'
  let S : Set (CollarBaseCoordinates j n) := (c.symm.trans c').source
  have change : ContDiffOn ℝ ∞ τ S := by
    have h := (contDiffGroupoid ∞ (collarBaseProductModel j n)).compatible
      (chart_mem_atlas _ x : c ∈ atlas _ (CollarBase j n))
      (chart_mem_atlas _ x' : c' ∈ atlas _ (CollarBase j n))
    have h' := h.1
    simp only [contDiffPregroupoid] at h'
    exact h'.mono fun z hz => ⟨hz, ⟨z, rfl⟩⟩
  let L := collarBaseLinear j n
  have positive : ∀ w : Fin (j + n) → ℝ,
      w ∈ (manifoldModel (j + n)).symm ⁻¹' (halfSpaceChart (j + n)).target ∩
        range (manifoldModel (j + n)) → ∀ i : Fin (j + n), i.val = 0 → 0 < w i := by
    rintro _ ⟨h, ⟨v, rfl⟩⟩ i hi
    rw [mem_preimage, (manifoldModel (j + n)).left_inv] at h
    exact h i hi
  have smooth : ContDiffOn ℝ ∞ (fun w => expFirst (j + n) (L (τ (L.symm (logFirst (j + n) w)))))
      ({w | ∀ i : Fin (j + n), i.val = 0 → 0 < w i} ∩
        (fun w => L.symm (logFirst (j + n) w)) ⁻¹' S) := by
    refine (contDiff_expFirst _).comp_contDiffOn (L.contDiff.comp_contDiffOn ?_)
    exact change.comp ((L.symm.contDiff.comp_contDiffOn (contDiffOn_logFirst _)).mono
      inter_subset_left) fun w hw => hw.2
  have value : ∀ w : Fin (j + n) → ℝ, (∀ i : Fin (j + n), i.val = 0 → 0 < w i) →
      ((manifoldModel (j + n)).symm w).val = w := by
    intro w hw
    have h : (⟨w, fun i hi => (hw i hi).le⟩ : ManifoldHalfSpace (j + n))
        = (manifoldModel (j + n)).symm w :=
      ((manifoldModel (j + n)).left_inv ⟨w, fun i hi => (hw i hi).le⟩).symm
    exact (congrArg Subtype.val h).symm
  have point : ∀ w : Fin (j + n) → ℝ, (∀ i : Fin (j + n), i.val = 0 → 0 < w i) →
      (halfSpaceChart (j + n)).symm ((manifoldModel (j + n)).symm w) = logFirst (j + n) w := by
    intro w hw
    funext i
    change (if i.val = 0 then Real.log (((manifoldModel (j + n)).symm w).val i)
      else ((manifoldModel (j + n)).symm w).val i) = _
    rw [value w hw]
    rfl
  refine (smooth.mono fun w hw => ?_).congr fun w hw => ?_
  · have p := positive w ⟨hw.1.1.1, hw.2⟩
    refine ⟨p, ?_⟩
    have h := hw.1
    change L.symm (logFirst (j + n) w) ∈ S
    rw [← point w p]
    exact ⟨h.1.2, h.2.1⟩
  · have p := positive w ⟨hw.1.1.1, hw.2⟩
    change _ = expFirst (j + n) (L (c' (c.symm (L.symm (logFirst (j + n) w)))))
    rw [← point w p]
    rfl

def collarBaseDiffeo (j n : ℕ) :
    CollarBase j n ≃ₘ⟮collarBaseProductModel j n, manifoldModel (j + n)⟯ CollarBase j n where
  toEquiv := Equiv.refl _
  contMDiff_toFun x := by
    refine contMDiffAt_iff.2 ⟨continuousAt_id, ?_⟩
    set c := chartAt (ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1))) (Fin n → ℝ)) x with hc
    have h : (fun z => expFirst (j + n) (collarBaseLinear j n z))
        =ᶠ[𝓝[range (collarBaseProductModel j n)] (extChartAt (collarBaseProductModel j n) x x)]
          (extChartAt (manifoldModel (j + n)) x ∘ id ∘
            (extChartAt (collarBaseProductModel j n) x).symm) := by
      have m : ∀ᶠ z : CollarBaseCoordinates j n in 𝓝 (c x), z ∈ c.target :=
        c.open_target.mem_nhds (c.map_source (mem_chart_source _ x))
      filter_upwards [nhdsWithin_le_nhds m] with z hz
      change _ = expFirst (j + n) (collarBaseLinear j n (c (c.symm z)))
      rw [c.right_inv hz]
    refine ((contDiff_expFirst _).comp (collarBaseLinear j n).contDiff).contDiffWithinAt
      |>.congr_of_eventuallyEq h.symm ?_
    change expFirst (j + n) (collarBaseLinear j n (c (c.symm (c x))))
      = expFirst (j + n) (collarBaseLinear j n (c x))
    rw [c.left_inv (mem_chart_source _ x)]
  contMDiff_invFun x := by
    refine contMDiffAt_iff.2 ⟨continuousAt_id, ?_⟩
    set c := chartAt (ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1))) (Fin n → ℝ)) x with hc
    set z₀ := extChartAt (manifoldModel (j + n)) x x with hz₀
    have e₀ : z₀ = expFirst (j + n) (collarBaseLinear j n (c x)) := rfl
    have positive : ∀ i : Fin (j + n), i.val = 0 → 0 < z₀ i := fun i hi => by
      rw [e₀, expFirst, ite_eq_left hi]
      exact Real.exp_pos _
    have logexp : ∀ v, logFirst (j + n) (expFirst (j + n) v) = v := fun v => by
      funext i
      by_cases hi : i.val = 0 <;> simp [logFirst, expFirst, hi]
    have o : IsOpen {v : Fin (j + n) → ℝ | ∀ i : Fin (j + n), i.val = 0 → 0 < v i} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
        isOpen_lt continuous_const (continuous_apply i)
    have smooth : ContDiffAt ℝ ∞
        (fun z => (collarBaseLinear j n).symm (logFirst (j + n) z)) z₀ :=
      (collarBaseLinear j n).symm.contDiff.contDiffAt.comp _
        ((contDiffOn_logFirst _).contDiffAt (o.mem_nhds positive))
    have back : (collarBaseLinear j n).symm (logFirst (j + n) z₀) = c x := by
      rw [e₀, logexp, ContinuousLinearEquiv.symm_apply_apply]
    have h : (fun z => (collarBaseLinear j n).symm (logFirst (j + n) z))
        =ᶠ[𝓝[range (manifoldModel (j + n))] z₀]
          (extChartAt (collarBaseProductModel j n) x ∘ id ∘
            (extChartAt (manifoldModel (j + n)) x).symm) := by
      have m : ∀ᶠ z in 𝓝 z₀, (collarBaseLinear j n).symm (logFirst (j + n) z) ∈ c.target ∧
          ∀ i : Fin (j + n), i.val = 0 → 0 < z i :=
        (smooth.continuousAt.eventually_mem (c.open_target.mem_nhds
          (back ▸ c.map_source (mem_chart_source _ x)))).and (o.mem_nhds positive)
      filter_upwards [nhdsWithin_le_nhds m, self_mem_nhdsWithin] with z hz ⟨v, hv⟩
      have value : (manifoldModel (j + n)).symm z = v := by
        rw [← hv]
        exact (manifoldModel (j + n)).left_inv v
      have point : (halfSpaceChart (j + n)).symm ((manifoldModel (j + n)).symm z)
          = logFirst (j + n) z := by
        rw [value, ← hv]
        rfl
      change _ = c (c.symm ((collarBaseLinear j n).symm
        ((halfSpaceChart (j + n)).symm ((manifoldModel (j + n)).symm z))))
      rw [point, c.right_inv hz.1]
    refine smooth.contDiffWithinAt.congr_of_eventuallyEq h.symm
      (h.symm.eq_of_nhdsWithin ?_)
    exact mem_range_self _

theorem contMDiff_torusMk : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (torusMk (n := n)) := by
  intro t
  set a : Fin n → ℝ := fun i => t i - 1 / 2 with ha
  have m : _root_.Novikov.torusChart a ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ (UnitAddTorus (Fin n)) :=
    IsManifold.subset_maximalAtlas (mem_range_self a)
  have ht : t ∈ (_root_.Novikov.torusChart a).target := by
    intro i _
    change t i ∈ Ioo (a i) (a i + 1)
    simp only [ha]
    constructor <;> linarith
  exact (contMDiffOn_symm_of_mem_maximalAtlas m).contMDiffAt
    ((_root_.Novikov.torusChart a).open_target.mem_nhds ht)

def collarProjection (a : HandleSphere (j + 1) × (Fin n → ℝ) × unitInterval) :
    CollarBase j n × Time :=
  (collarBaseDiffeo j n (a.1, torusMk a.2.1), atTime a.2.2)

theorem contMDiff_collarProjection :
    ContMDiff (collarModel (j + 1) n) (Collaring.collarModel (j + n)) ∞
      (collarProjection (j := j) (n := n)) := by
  have base : ContMDiff (collarModel (j + 1) n) (collarBaseProductModel j n) ∞
      (fun a : HandleSphere (j + 1) × (Fin n → ℝ) × unitInterval =>
        ((a.1, torusMk a.2.1) : HandleSphere (j + 1) × Torus n)) :=
    contMDiff_fst.prodMk (contMDiff_torusMk.comp (contMDiff_fst.comp contMDiff_snd))
  have height : ContMDiff (collarModel (j + 1) n) (𝓡∂ 1) ∞
      fun a : HandleSphere (j + 1) × (Fin n → ℝ) × unitInterval => atTime a.2.2 :=
    Collaring.contMDiffOn_atTime.comp_contMDiff
      (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd)) fun a => a.2.2.2.1
  exact ((collarBaseDiffeo j n).contMDiff.comp base).prodMk height

theorem collarProjection_eq_iff (a b : HandleSphere (j + 1) × (Fin n → ℝ) × unitInterval) :
    collarProjection a = collarProjection b ↔
      a.1 = b.1 ∧ torusMk a.2.1 = torusMk b.2.1 ∧ a.2.2 = b.2.2 := by
  constructor
  · intro h
    have h₁ : ((a.1, torusMk a.2.1) : HandleSphere (j + 1) × Torus n) = (b.1, torusMk b.2.1) :=
      (collarBaseDiffeo j n).injective (congrArg Prod.fst h)
    have h₂ := congrArg (fun z : CollarBase j n × Time => time z.2) h
    simp only [collarProjection, Collaring.time_atTime_of_nonneg a.2.2.2.1,
      Collaring.time_atTime_of_nonneg b.2.2.2.1] at h₂
    exact ⟨(Prod.ext_iff.1 h₁).1, (Prod.ext_iff.1 h₁).2, Subtype.ext h₂⟩
  · rintro ⟨h₁, h₂, h₃⟩
    unfold collarProjection
    rw [h₁, h₂, h₃]

def collarLift (z : CollarBase j n × Time) : collarDomain (j + 1) n ⊤ :=
  ⟨(((collarBaseDiffeo j n).symm z.1).1,
    fun i => (AddCircle.equivIco (1 : ℝ) 0 (((collarBaseDiffeo j n).symm z.1).2 i) : ℝ),
    projIcc 0 1 zero_le_one (if time z.2 < 1 then time z.2 else 0)), trivial, by
    have h : (if time z.2 < 1 then time z.2 else 0) < 1 := by
      split_ifs with h
      exacts [h, one_pos]
    have h₀ : 0 ≤ if time z.2 < 1 then time z.2 else 0 := by
      split_ifs
      exacts [Collaring.time_nonneg _, le_rfl]
    change (projIcc (0 : ℝ) 1 zero_le_one (if time z.2 < 1 then time z.2 else 0) : ℝ) < 1
    rw [projIcc_of_mem zero_le_one ⟨h₀, h.le⟩]
    exact h⟩

theorem collarProjection_lift {z : CollarBase j n × Time} (h : time z.2 < 1) :
    collarProjection (collarLift z).1 = z := by
  have torus : torusMk (collarLift z).1.2.1 = ((collarBaseDiffeo j n).symm z.1).2 :=
    funext fun i => (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply _
  have height : ((collarLift z).1.2.2 : ℝ) = time z.2 := by
    change (projIcc (0 : ℝ) 1 zero_le_one (if time z.2 < 1 then time z.2 else 0) : ℝ) = _
    rw [ite_eq_left h, projIcc_of_mem zero_le_one ⟨Collaring.time_nonneg _, h.le⟩]
  refine Prod.ext ?_ ?_
  · change collarBaseDiffeo j n (_, torusMk (collarLift z).1.2.1) = z.1
    rw [torus]
    exact (collarBaseDiffeo j n).apply_symm_apply _
  · change atTime ((collarLift z).1.2.2 : ℝ) = z.2
    rw [height, Collaring.atTime_time]

theorem time_collarProjection (a : collarDomain (j + 1) n ⊤) :
    time (collarProjection a.1 : CollarBase j n × Time).2 = a.1.2.2 :=
  Collaring.time_atTime_of_nonneg a.1.2.2.2.1

variable (y : StructureRep (j + 1) n)

def collarChart (z : CollarBase j n × Time) : y.manifold := y.collar.toFun (collarLift z)

theorem collarChart_projection (a : collarDomain (j + 1) n ⊤) :
    collarChart y (collarProjection a.1) = y.collar.toFun a := by
  have h : time (collarProjection a.1 : CollarBase j n × Time).2 < 1 := by
    rw [time_collarProjection]
    exact a.2.2
  exact (y.collar.eq_iff _ _).2
    ((collarProjection_eq_iff _ _).1 (collarProjection_lift h))

open Classical in
def collarInverse (q : y.manifold) : CollarBase j n × Time :=
  if h : q ∈ range y.collar.toFun then collarProjection h.choose.1
  else (collarBaseDiffeo j n (⟨EuclideanSpace.single 0 1, by simp⟩, torusMk 0), atTime 0)

theorem collarInverse_collar (a : collarDomain (j + 1) n ⊤) :
    collarInverse y (y.collar.toFun a) = collarProjection a.1 := by
  have h : y.collar.toFun a ∈ range y.collar.toFun := mem_range_self a
  refine (dite_eq_left h).trans ?_
  exact (collarProjection_eq_iff _ _).2 ((y.collar.eq_iff _ _).1 h.choose_spec)

theorem collarInverse_chart {z : CollarBase j n × Time} (h : time z.2 < 1) :
    collarInverse y (collarChart y z) = z := by
  rw [collarChart, collarInverse_collar, collarProjection_lift h]

theorem collarChart_mem_range (z : CollarBase j n × Time) :
    collarChart y z ∈ range y.collar.toFun :=
  mem_range_self _

theorem collarChart_inverse {q : y.manifold} (h : q ∈ range y.collar.toFun) :
    time (collarInverse y q).2 < 1 ∧ collarChart y (collarInverse y q) = q := by
  obtain ⟨a, rfl⟩ := h
  rw [collarInverse_collar, collarChart_projection, time_collarProjection]
  exact ⟨a.2.2, rfl⟩

theorem isOpen_range_collar : IsOpen (range y.collar.toFun) :=
  y.collar.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range

theorem contMDiffOn_collarChart :
    ContMDiffOn (Collaring.collarModel (j + n)) (manifoldModel (j + 1 + n)) ∞
      (collarChart y) {z | time z.2 < 1} := by
  intro z₀ h₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  set a : Fin n → ℝ := fun i => (collarLift z₀).1.2.1 i - 1 / 2 with ha
  let σ : CollarBase j n × Time → HandleSphere (j + 1) × (Fin n → ℝ) × unitInterval := fun z =>
    (((collarBaseDiffeo j n).symm z.1).1, _root_.Novikov.torusChart a ((collarBaseDiffeo j n).symm z.1).2,
      projIcc 0 1 zero_le_one (time z.2))
  have torus₀ : torusMk (collarLift z₀).1.2.1 = ((collarBaseDiffeo j n).symm z₀.1).2 :=
    funext fun i => (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply _
  have target : (collarLift z₀).1.2.1 ∈ (_root_.Novikov.torusChart a).target := by
    intro i _
    change (collarLift z₀).1.2.1 i ∈ Ioo (a i) (a i + 1)
    simp only [ha]
    constructor <;> linarith
  have source₀ : ((collarBaseDiffeo j n).symm z₀.1).2 ∈ (_root_.Novikov.torusChart a).source := by
    rw [← torus₀]
    exact (_root_.Novikov.torusChart a).map_target target
  set U : Set (CollarBase j n × Time) :=
    {z | ((collarBaseDiffeo j n).symm z.1).2 ∈ (_root_.Novikov.torusChart a).source ∧ time z.2 < 1} with hU
  have base : Continuous fun z : CollarBase j n × Time => (collarBaseDiffeo j n).symm z.1 :=
    (collarBaseDiffeo j n).symm.continuous.comp continuous_fst
  have Uo : IsOpen U := ((_root_.Novikov.torusChart a).open_source.preimage
    (continuous_snd.comp base)).inter
      (isOpen_lt (Collaring.continuous_time.comp continuous_snd) continuous_const)
  have U₀ : z₀ ∈ U := ⟨source₀, h₀⟩
  have m : _root_.Novikov.torusChart a ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ (UnitAddTorus (Fin n)) :=
    IsManifold.subset_maximalAtlas (mem_range_self a)
  have pair : ContMDiff (Collaring.collarModel (j + n)) (collarBaseProductModel j n) ∞
      fun z : CollarBase j n × Time => (collarBaseDiffeo j n).symm z.1 :=
    (collarBaseDiffeo j n).symm.contMDiff.comp contMDiff_fst
  have sphere : ContMDiff (Collaring.collarModel (j + n)) (𝓡 (j + 1 - 1)) ∞
      fun z : CollarBase j n × Time => ((collarBaseDiffeo j n).symm z.1).1 :=
    (contMDiff_fst (I := 𝓡 (j + 1 - 1)) (J := 𝓘(ℝ, Fin n → ℝ))
      (M := HandleSphere (j + 1)) (N := Torus n)).comp pair
  have angle : ContMDiff (Collaring.collarModel (j + n)) 𝓘(ℝ, Fin n → ℝ) ∞
      fun z : CollarBase j n × Time => ((collarBaseDiffeo j n).symm z.1).2 :=
    (contMDiff_snd (I := 𝓡 (j + 1 - 1)) (J := 𝓘(ℝ, Fin n → ℝ))
      (M := HandleSphere (j + 1)) (N := Torus n)).comp pair
  have height : ContMDiffOn (Collaring.collarModel (j + n)) (𝓡∂ 1) ∞
      (fun z : CollarBase j n × Time => projIcc (0 : ℝ) 1 zero_le_one (time z.2)) U :=
    contMDiffOn_projIcc.comp (Collaring.contMDiff_time.comp contMDiff_snd).contMDiffOn
      fun z hz => ⟨Collaring.time_nonneg _, hz.2.le⟩
  have σs : ContMDiffOn (Collaring.collarModel (j + n)) (collarModel (j + 1) n) ∞ σ U :=
    sphere.contMDiffOn.prodMk (((contMDiffOn_of_mem_maximalAtlas m).comp angle.contMDiffOn
      fun z hz => hz.1).prodMk height)
  have right : ∀ z ∈ U, collarProjection (σ z) = z := by
    intro z hz
    have e₁ : torusMk (_root_.Novikov.torusChart a ((collarBaseDiffeo j n).symm z.1).2)
        = ((collarBaseDiffeo j n).symm z.1).2 :=
      (_root_.Novikov.torusChart a).left_inv hz.1
    have e₂ : ((projIcc (0 : ℝ) 1 zero_le_one (time z.2) : unitInterval) : ℝ) = time z.2 := by
      rw [projIcc_of_mem zero_le_one ⟨Collaring.time_nonneg _, hz.2.le⟩]
    refine Prod.ext ?_ ?_
    · change collarBaseDiffeo j n (_, torusMk (_root_.Novikov.torusChart a
        ((collarBaseDiffeo j n).symm z.1).2)) = z.1
      rw [e₁]
      exact (collarBaseDiffeo j n).apply_symm_apply _
    · change atTime ((projIcc (0 : ℝ) 1 zero_le_one (time z.2) : unitInterval) : ℝ) = z.2
      rw [e₂, Collaring.atTime_time]
  have below : (σ z₀).2.2.1 < 1 := by
    change ((projIcc (0 : ℝ) 1 zero_le_one (time z₀.2) : unitInterval) : ℝ) < 1
    rw [projIcc_of_mem zero_le_one ⟨Collaring.time_nonneg _, le_of_lt h₀⟩]
    exact h₀
  let b : collarDomain (j + 1) n ⊤ := ⟨σ z₀, trivial, below⟩
  have h := isLocalDiffeomorphAt_opensVal (I := collarModel (j + 1) n)
    (collarDomain (j + 1) n ⊤) b
  have σa : ContMDiffAt (Collaring.collarModel (j + n)) (collarModel (j + 1) n) ∞ σ z₀ :=
    σs.contMDiffAt (Uo.mem_nhds U₀)
  have lifted := h.contMDiffAt_localInverse.comp z₀ σa
  refine ((y.collar.isLocalDiffeomorph.contMDiff.contMDiffAt).comp z₀
    lifted).congr_of_eventuallyEq ?_
  have inverse : ∀ᶠ z in 𝓝 z₀, (h.localInverse (σ z)).1 = σ z :=
    σa.continuousAt.eventually h.localInverse_eventuallyEq_right
  filter_upwards [inverse, Uo.mem_nhds U₀] with z hz hzU
  change collarChart y z = y.collar.toFun (h.localInverse (σ z))
  rw [← collarChart_projection, hz, right z hzU]

theorem contMDiffOn_collarInverse :
    ContMDiffOn (manifoldModel (j + 1 + n)) (Collaring.collarModel (j + n)) ∞
      (collarInverse y) (range y.collar.toFun) := by
  rintro _ ⟨a, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have h := y.collar.isLocalDiffeomorph a
  have s : ContMDiff (collarModel (j + 1) n) (Collaring.collarModel (j + n)) ∞
      fun b : collarDomain (j + 1) n ⊤ => collarProjection (j := j) (n := n) b.1 :=
    contMDiff_collarProjection.comp contMDiff_subtype_val
  refine (s.contMDiffAt.comp _ h.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with q hq
  change y.collar.toFun (h.localInverse q) = q at hq
  change collarInverse y q = collarProjection (h.localInverse q).1
  rw [← collarInverse_collar y, hq]

variable {y} {Φ Ψ : CollarBase j n × Time → CollarBase j n × Time}

open Classical in
def collarTransport (y : StructureRep (j + 1) n)
    (Φ : CollarBase j n × Time → CollarBase j n × Time) (q : y.manifold) : y.manifold :=
  if q ∈ range y.collar.toFun then collarChart y (Φ (collarInverse y q)) else q

theorem time_lt_of_fixed (hΦ : ∀ z, 1 / 4 ≤ time z.2 → Φ z = z) (inj : Injective Φ)
    {z : CollarBase j n × Time} (h : time z.2 < 1) : time (Φ z).2 < 1 := by
  by_cases hz : 1 / 4 ≤ time z.2
  · rwa [hΦ z hz]
  by_contra hc
  have h₁ : 1 / 4 ≤ time (Φ z).2 := le_trans (by norm_num) (not_lt.1 hc)
  have e : Φ z = z := inj (hΦ _ h₁)
  rw [e] at hc
  exact hc h

theorem collarTransport_chart {z : CollarBase j n × Time} (h : time z.2 < 1) :
    collarTransport y Φ (collarChart y z) = collarChart y (Φ z) := by
  refine (ite_eq_left (collarChart_mem_range y z)).trans ?_
  rw [collarInverse_chart y h]

theorem collarTransport_cancel (hΦ : ∀ z, 1 / 4 ≤ time z.2 → Φ z = z) (inj : Injective Φ)
    (left : LeftInverse Ψ Φ) : LeftInverse (collarTransport y Ψ) (collarTransport y Φ) := by
  intro q
  by_cases h : q ∈ range y.collar.toFun
  · obtain ⟨ht, hq⟩ := collarChart_inverse y h
    rw [← hq, collarTransport_chart ht, collarTransport_chart (time_lt_of_fixed hΦ inj ht), left]
  · have e : ∀ u : CollarBase j n × Time → CollarBase j n × Time,
        collarTransport y u q = q := fun u => ite_eq_right h
    rw [e, e]

theorem collarTransport_of_norm_lt (hΦ : ∀ z, 1 / 4 ≤ time z.2 → Φ z = z) {q : y.manifold}
    (hq : ‖((y.map q).1 : EuclideanSpace ℝ (Fin (j + 1)))‖ < 5 / 8) :
    collarTransport y Φ q = q := by
  by_cases h : q ∈ range y.collar.toFun
  · obtain ⟨a, rfl⟩ := h
    have e : ‖((y.map (y.collar.toFun a)).1 : EuclideanSpace ℝ (Fin (j + 1)))‖ =
        1 - (a.1.2.2 : ℝ) / 2 := by rw [y.collar.map_toFun, norm_collarPoint]
    have ha : time (collarProjection a.1 : CollarBase j n × Time).2 < 1 := by
      rw [time_collarProjection]
      exact a.2.2
    rw [← collarChart_projection, collarTransport_chart ha, hΦ]
    rw [time_collarProjection]
    linarith
  · exact ite_eq_right h

theorem isOpen_norm_lt (y : StructureRep (j + 1) n) :
    IsOpen {p : y.manifold | ‖((y.map p).1 : EuclideanSpace ℝ (Fin (j + 1)))‖ < 5 / 8} :=
  isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp
    (continuous_fst.comp y.map.continuous))) continuous_const

theorem mem_range_collar_of_le_norm {q : y.manifold}
    (h : 5 / 8 ≤ ‖((y.map q).1 : EuclideanSpace ℝ (Fin (j + 1)))‖) :
    q ∈ range y.collar.toFun :=
  exists_collar_eq y (lt_of_lt_of_le (by norm_num) h)

theorem contMDiff_collarTransport
    (s : ContMDiff (Collaring.collarModel (j + n)) (Collaring.collarModel (j + n)) ∞ Φ)
    (hΦ : ∀ z, 1 / 4 ≤ time z.2 → Φ z = z) (inj : Injective Φ) :
    ContMDiff (manifoldModel (j + 1 + n)) (manifoldModel (j + 1 + n)) ∞
      (collarTransport y Φ) := by
  intro q
  rcases lt_or_ge ‖((y.map q).1 : EuclideanSpace ℝ (Fin (j + 1)))‖ (5 / 8) with hq | hq
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_norm_lt y).mem_nhds hq] with p hp
    exact collarTransport_of_norm_lt hΦ hp
  have h := mem_range_collar_of_le_norm hq
  have o : IsOpen {z : CollarBase j n × Time | time z.2 < 1} :=
    isOpen_lt (Collaring.continuous_time.comp continuous_snd) continuous_const
  have c : ContMDiffOn (manifoldModel (j + 1 + n)) (manifoldModel (j + 1 + n)) ∞
      (fun p => collarChart y (Φ (collarInverse y p))) (range y.collar.toFun) :=
    (contMDiffOn_collarChart y).comp (s.comp_contMDiffOn (contMDiffOn_collarInverse y))
      fun p hp => time_lt_of_fixed hΦ inj (collarChart_inverse y hp).1
  refine (c.contMDiffAt ((isOpen_range_collar y).mem_nhds h)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_range_collar y).mem_nhds h] with p hp
  exact ite_eq_left hp

theorem continuous_collarTransport {X : Type*} [TopologicalSpace X]
    (Θ : X → CollarBase j n × Time → CollarBase j n × Time)
    (s : Continuous fun p : X × CollarBase j n × Time => Θ p.1 p.2)
    (hΘ : ∀ x z, 1 / 4 ≤ time z.2 → Θ x z = z) (inj : ∀ x, Injective (Θ x)) :
    Continuous fun p : X × y.manifold => collarTransport y (Θ p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨x, q⟩ => ?_
  rcases lt_or_ge ‖((y.map q).1 : EuclideanSpace ℝ (Fin (j + 1)))‖ (5 / 8) with hq | hq
  · refine continuous_snd.continuousAt.congr ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_norm_lt y).mem_nhds hq)] with p hp
    exact (collarTransport_of_norm_lt (hΘ p.1) hp).symm
  have h := mem_range_collar_of_le_norm hq
  have o : IsOpen (Prod.snd ⁻¹' range y.collar.toFun : Set (X × y.manifold)) :=
    (isOpen_range_collar y).preimage continuous_snd
  have inner : ContinuousOn (fun p : X × y.manifold => (p.1, collarInverse y p.2))
      (Prod.snd ⁻¹' range y.collar.toFun) :=
    continuous_fst.continuousOn.prodMk ((contMDiffOn_collarInverse y).continuousOn.comp
      continuous_snd.continuousOn fun _ hp => hp)
  have c : ContinuousOn (fun p : X × y.manifold =>
      collarChart y (Θ p.1 (collarInverse y p.2))) (Prod.snd ⁻¹' range y.collar.toFun) :=
    (contMDiffOn_collarChart y).continuousOn.comp (s.comp_continuousOn inner)
      fun p hp => time_lt_of_fixed (hΘ p.1) (inj p.1) (collarChart_inverse y hp).1
  refine (c.continuousAt (o.mem_nhds h)).congr ?_
  filter_upwards [o.mem_nhds h] with p hp
  exact (ite_eq_left hp).symm

theorem exists_diffeomorph_collar_germ_succ {y y' : StructureRep (j + 1) n}
    (G : y.manifold ≃ₘ⟮manifoldModel (j + 1 + n), manifoldModel (j + 1 + n)⟯ y'.manifold)
    (hG : ∀ a : collarDomain (j + 1) n ⊤, (a.1.2.2 : ℝ) = 0 →
      G (y.collar.toFun a) = y'.collar.toFun a) :
    ∃ D : y.manifold ≃ₘ⟮manifoldModel (j + 1 + n), manifoldModel (j + 1 + n)⟯ y'.manifold,
      (∃ δ > (0 : ℝ), ∀ a : collarDomain (j + 1) n ⊤, (a.1.2.2 : ℝ) ≤ δ →
        D (y.collar.toFun a) = y'.collar.toFun a) ∧
        (⟨D, D.continuous⟩ : C(y.manifold, y'.manifold)).HomotopicRel ⟨G, G.continuous⟩
          (collarBoundary y) := by
  have o : IsOpen {z : CollarBase j n × Time | time z.2 < 1} :=
    isOpen_lt (Collaring.continuous_time.comp continuous_snd) continuous_const
  have zero : ∀ x : CollarBase j n, ∃ a : collarDomain (j + 1) n ⊤,
      (a.1.2.2 : ℝ) = 0 ∧ collarProjection a.1 = (x, atTime 0) := by
    intro x
    have h : time ((x, atTime 0) : CollarBase j n × Time).2 < 1 := by
      rw [Collaring.time_atTime_of_nonneg le_rfl]
      exact one_pos
    refine ⟨collarLift (x, atTime 0), ?_, collarProjection_lift h⟩
    rw [← time_collarProjection, collarProjection_lift h]
    exact Collaring.time_atTime_of_nonneg le_rfl
  have germ : ∀ x : CollarBase j n, G (collarChart y (x, atTime 0)) =
      collarChart y' (x, atTime 0) := by
    intro x
    obtain ⟨a, ha, e⟩ := zero x
    rw [← e, collarChart_projection, collarChart_projection, hG a ha]
  let κ : CollarEmbedding (j + n) (CollarBase j n) :=
    { toFun := fun z => collarInverse y' (G (collarChart y z))
      invFun := fun w => collarInverse y (G.symm (collarChart y' w))
      source := {z | time z.2 < 1} ∩ (fun z => G (collarChart y z)) ⁻¹' range y'.collar.toFun
      target := {w | time w.2 < 1} ∩ (fun w => G.symm (collarChart y' w)) ⁻¹' range y.collar.toFun
      map_source' := fun z hz => by
        obtain ⟨ht, hq⟩ := collarChart_inverse y' hz.2
        refine ⟨ht, ?_⟩
        change G.symm (collarChart y' (collarInverse y' (G (collarChart y z))))
          ∈ range y.collar.toFun
        rw [hq, G.symm_apply_apply]
        exact collarChart_mem_range y z
      map_target' := fun w hw => by
        obtain ⟨ht, hq⟩ := collarChart_inverse y hw.2
        refine ⟨ht, ?_⟩
        change G (collarChart y (collarInverse y (G.symm (collarChart y' w))))
          ∈ range y'.collar.toFun
        rw [hq, G.apply_symm_apply]
        exact collarChart_mem_range y' w
      left_inv' := fun z hz => by
        rw [(collarChart_inverse y' hz.2).2, G.symm_apply_apply, collarInverse_chart y hz.1]
      right_inv' := fun w hw => by
        rw [(collarChart_inverse y hw.2).2, G.apply_symm_apply, collarInverse_chart y' hw.1]
      open_source := (G.continuous.comp_continuousOn
        (contMDiffOn_collarChart y).continuousOn).isOpen_inter_preimage o
          (isOpen_range_collar y')
      open_target := (G.symm.continuous.comp_continuousOn
        (contMDiffOn_collarChart y').continuousOn).isOpen_inter_preimage o
          (isOpen_range_collar y)
      contMDiffOn_toFun := (contMDiffOn_collarInverse y').comp
        (G.contMDiff.comp_contMDiffOn ((contMDiffOn_collarChart y).mono inter_subset_left))
        fun z hz => hz.2
      contMDiffOn_invFun := (contMDiffOn_collarInverse y).comp
        (G.symm.contMDiff.comp_contMDiffOn ((contMDiffOn_collarChart y').mono inter_subset_left))
        fun w hw => hw.2
      zero_mem := fun x => by
        refine ⟨?_, ?_⟩
        · change time (atTime 0) < 1
          rw [Collaring.time_atTime_of_nonneg le_rfl]
          exact one_pos
        · change G (collarChart y (x, atTime 0)) ∈ range y'.collar.toFun
          rw [germ]
          exact collarChart_mem_range y' _
      map_zero := fun x => by
        rw [germ, collarInverse_chart]
        change time (atTime 0) < 1
        rw [Collaring.time_atTime_of_nonneg le_rfl]
        exact one_pos }
  obtain ⟨H, W, Wo, W0, Wk, far, -, -, -, fixed⟩ := Collaring.exists_collar_isotopy κ
    (C := ∅) isClosed_empty (O := ∅) isOpen_empty (fun x hx => hx.elim) (fun z hz => hz.elim)
    (N := univ) isOpen_univ (fun _ => trivial) (δ := fun _ => 1 / 4) continuous_const
    (fun _ => by norm_num) (B := ∅) (fun x hx => hx.elim)
  have sa : ∀ l w, H.slice l w = (H.toDiffeomorph (l, w)).2 := fun _ _ => rfl
  have still : ∀ l z, 1 / 4 ≤ time z.2 → H.slice l z = z := fun l z hz => by
    rw [sa, far l z hz]
  have still' : ∀ l z, 1 / 4 ≤ time z.2 → (H.slice l).symm z = z := fun l z hz => by
    conv_lhs => rw [← still l z hz]
    exact (H.slice l).symm_apply_apply z
  let E : ℝ → y'.manifold ≃ₘ⟮manifoldModel (j + 1 + n), manifoldModel (j + 1 + n)⟯ y'.manifold :=
    fun l =>
      { toEquiv := ⟨collarTransport y' (H.slice l), collarTransport y' (H.slice l).symm,
          collarTransport_cancel (still l) (H.slice l).injective (H.slice l).symm_apply_apply,
          collarTransport_cancel (still' l) (H.slice l).symm.injective
            (H.slice l).apply_symm_apply⟩
        contMDiff_toFun := contMDiff_collarTransport (H.slice l).contMDiff (still l)
          (H.slice l).injective
        contMDiff_invFun := contMDiff_collarTransport (H.slice l).symm.contMDiff (still' l)
          (H.slice l).symm.injective }
  have near : ∃ δ > (0 : ℝ), ∀ x : CollarBase j n, ∀ s ∈ Icc (0 : ℝ) δ, (x, atTime s) ∈ W := by
    have c : Continuous fun q : CollarBase j n × ℝ => (q.1, atTime q.2) :=
      continuous_fst.prodMk (Collaring.continuous_atTime.comp continuous_snd)
    obtain ⟨u, v, -, vo, hu, hv, huv⟩ := generalized_tube_lemma
      (isCompact_univ (X := CollarBase j n)) (isCompact_singleton (x := (0 : ℝ)))
      (Wo.preimage c) (fun q hq => by
        have h : q.2 = 0 := hq.2
        change (q.1, atTime q.2) ∈ W
        rw [h]
        exact W0 _)
    obtain ⟨e, he, hev⟩ := Metric.isOpen_iff.1 vo 0 (hv rfl)
    refine ⟨e / 2, half_pos he, fun x s hs => ?_⟩
    have hs' : s ∈ v := by
      refine hev ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (half_lt_self he)
    have m : (x, s) ∈ u ×ˢ v := ⟨hu (mem_univ x), hs'⟩
    exact huv m
  obtain ⟨δ, δ0, hδ⟩ := near
  refine ⟨G.trans (E 1).symm, ⟨δ, δ0, fun a ha => ?_⟩, ?_⟩
  · set z : CollarBase j n × Time := collarProjection a.1 with hz
    have zW : z ∈ W := hδ _ _ ⟨a.1.2.2.2.1, ha⟩
    have zt : time z.2 < 1 := by
      rw [hz, time_collarProjection]
      exact a.2.2
    obtain ⟨zs, zk⟩ := Wk z zW
    have image : G (y.collar.toFun a) = E 1 (y'.collar.toFun a) := by
      change _ = collarTransport y' (H.slice 1) (y'.collar.toFun a)
      rw [← collarChart_projection y, ← collarChart_projection y', ← hz,
        collarTransport_chart zt, sa, zk]
      exact (collarChart_inverse y' zs.2).2.symm
    change (E 1).symm (G (y.collar.toFun a)) = _
    rw [image, (E 1).symm_apply_apply]
  refine ContinuousMap.HomotopicRel.symm ⟨{
    toFun := fun p => (E p.1).symm (G p.2)
    continuous_toFun := ?_
    map_zero_left := fun q => ?_
    map_one_left := fun _ => rfl
    prop' := fun t q hq => ?_ }⟩
  · have c : Continuous fun p : unitInterval × CollarBase j n × Time =>
        (H.slice (p.1 : ℝ)).symm p.2 := by
      change Continuous fun p : unitInterval × CollarBase j n × Time =>
        (H.toDiffeomorph.symm ((p.1 : ℝ), p.2)).2
      exact continuous_snd.comp (H.toDiffeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    exact (continuous_collarTransport (y := y') (fun t : unitInterval => (H.slice (t : ℝ)).symm) c
      (fun t => still' _) fun t => (H.slice (t : ℝ)).symm.injective).comp
        (continuous_fst.prodMk (G.continuous.comp continuous_snd))
  · have e : ∀ w, H.slice 0 w = w := fun w => by
      rw [sa]
      exact congrArg Prod.snd (H.zero_apply w)
    have id : (H.slice 0 : CollarBase j n × Time → CollarBase j n × Time) = fun w => w := funext e
    have still₀ : E 0 (G q) = G q := by
      change collarTransport y' (H.slice 0) (G q) = G q
      rw [id]
      by_cases h : G q ∈ range y'.collar.toFun
      · exact (ite_eq_left h).trans (collarChart_inverse y' h).2
      · exact ite_eq_right h
    change (E 0).symm (G q) = G q
    conv_lhs => rw [← still₀]
    exact (E 0).symm_apply_apply _
  · obtain ⟨a, ha, rfl⟩ := hq
    change (a.1.2.2 : ℝ) = 0 at ha
    have e : (collarProjection a.1 : CollarBase j n × Time)
        = ((collarProjection a.1 : CollarBase j n × Time).1, atTime 0) :=
      Prod.ext rfl (congrArg atTime ha)
    have fix : H.slice (t : ℝ) (collarProjection a.1) = collarProjection a.1 := by
      rw [sa, e, fixed]
    have zt : time (collarProjection a.1 : CollarBase j n × Time).2 < 1 := by
      rw [time_collarProjection]
      exact a.2.2
    have image : E t (y'.collar.toFun a) = y'.collar.toFun a := by
      change collarTransport y' (H.slice (t : ℝ)) (y'.collar.toFun a) = _
      rw [← collarChart_projection y', collarTransport_chart zt, fix]
    change (E t).symm (G (y.collar.toFun a)) = G (y.collar.toFun a)
    rw [hG a ha]
    conv_lhs => rw [← image]
    exact (E t).symm_apply_apply _

theorem exists_diffeomorph_collar_germ {y y' : StructureRep k n}
    (G : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y'.manifold)
    (hG : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) = 0 →
      G (y.collar.toFun a) = y'.collar.toFun a) :
    ∃ D : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y'.manifold,
      (∃ δ > (0 : ℝ), ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ δ →
        D (y.collar.toFun a) = y'.collar.toFun a) ∧
        (⟨D, D.continuous⟩ : C(y.manifold, y'.manifold)).HomotopicRel ⟨G, G.continuous⟩
          (collarBoundary y) := by
  cases k with
  | zero =>
    exact ⟨G, ⟨1, one_pos, fun a _ => isEmptyElim a.1.1⟩, ContinuousMap.HomotopicRel.refl _⟩
  | succ j => exact exists_diffeomorph_collar_germ_succ G hG

end Novikov.WallSurgery.Tori
