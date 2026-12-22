module

public import Novikov.SmoothStructure.Concordance.Corner
public import Novikov.SmoothStructure.VectorSmooth
public import Novikov.SmoothStructure.Concordance.Model
public import Novikov.SmoothStructure.Concordance.Boundaryless
public import Novikov.SmoothStructure.Product.Extension
public import Novikov.SmoothStructure.Product.Local
public import Novikov.SmoothCobordism.MorseExistence.Quadrant
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov.Concordance

open DiffStructure

abbrev slabModel (n : ℕ) := (manifoldModel (n + 1)).prod (𝓡∂ 1)

abbrev SlabSpace (n : ℕ) := (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)

def halfline : DiffStructure (𝓡∂ 1) Collaring.Time := ofChartedSpace _ _

variable {n : ℕ}

def timeCoord (n : ℕ) : SlabSpace n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)

def spaceCoord (n : ℕ) : SlabSpace n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin (n + 1))).comp (ContinuousLinearMap.fst ℝ _ _)

def spaceFace (n : ℕ) : Faces Unit (SlabSpace n) where
  coord _ := spaceCoord n
  axis _ := (Pi.single 0 1, 0)
  self _ := by
    change (Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 1) 0 = 1
    exact Pi.single_eq_same _ _
  other i j h := (h (Subsingleton.elim i j)).elim

def timeFace (n : ℕ) : Faces Unit (SlabSpace n) where
  coord _ := timeCoord n
  axis _ := (0, EuclideanSpace.single 0 1)
  self _ := by
    change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
    simp
  other i j h := (h (Subsingleton.elim i j)).elim

theorem range_slabModel :
    range (slabModel n) = {v : SlabSpace n | 0 ≤ spaceCoord n v ∧ 0 ≤ timeCoord n v} := by
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.1.2 0 rfl, p.2.2⟩
  · have a : v.1 ∈ range (manifoldModel (n + 1)) := by
      rw [SmoothCobordism.MorseExistence.range_manifoldModel]
      exact (show 0 ≤ v.1 0 from hv.1)
    have b : v.2 ∈ range (𝓡∂ 1) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hv.2
    obtain ⟨x, hx⟩ := a
    obtain ⟨t, ht⟩ := b
    exact ⟨(x, t), Prod.ext hx ht⟩

theorem convex_range_slabModel : Convex ℝ (range (slabModel n)) := (slabModel n).convex_range

theorem mem_frontier_slab {v : SlabSpace n} (hv : v ∈ range (slabModel n)) :
    v ∈ frontier (range (slabModel n)) ↔ spaceCoord n v = 0 ∨ timeCoord n v = 0 := by
  rw [(slabModel n).isClosed_range.frontier_eq]
  have m := hv
  rw [range_slabModel] at m
  constructor
  · rintro ⟨-, ni⟩
    by_contra c
    rw [not_or] at c
    refine ni (interior_maximal (t := {w : SlabSpace n | 0 < spaceCoord n w ∧
      0 < timeCoord n w}) (fun w hw => ?_) ((isOpen_lt continuous_const
      (spaceCoord n).continuous).inter (isOpen_lt continuous_const (timeCoord n).continuous))
      ⟨lt_of_le_of_ne m.1 (Ne.symm c.1), lt_of_le_of_ne m.2 (Ne.symm c.2)⟩)
    rw [range_slabModel]
    exact ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  · intro h
    refine ⟨hv, fun hi => ?_⟩
    obtain ⟨r, r0, sub⟩ := Metric.isOpen_iff.1 isOpen_interior v hi
    have key : ∀ (L : SlabSpace n →L[ℝ] ℝ) (a : SlabSpace n), L a = 1 → L v = 0 → ‖a‖ ≤ 1 →
        (∀ w ∈ range (slabModel n), 0 ≤ L w) → False := by
      intro L a La Lv na nonneg
      have q : v - (r / 2) • a ∈ ball v r := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left na (show 0 ≤ r / 2 by positivity)
        linarith
      have := nonneg _ (interior_subset (sub q))
      rw [map_sub, map_smul, La, Lv, smul_eq_mul, mul_one, zero_sub] at this
      linarith
    rcases h with h | h
    · refine key (spaceCoord n) ((spaceFace n).axis ()) ((spaceFace n).self ()) h ?_ fun w hw => ?_
      · change ‖((Pi.single 0 1, 0) : SlabSpace n)‖ ≤ 1
        rw [Prod.norm_mk, norm_zero, Pi.norm_single, norm_one]
        exact max_le le_rfl zero_le_one
      · rw [range_slabModel] at hw
        exact hw.1
    · refine key (timeCoord n) ((timeFace n).axis ()) ((timeFace n).self ()) h ?_ fun w hw => ?_
      · change ‖((0, EuclideanSpace.single 0 1) : SlabSpace n)‖ ≤ 1
        rw [Prod.norm_mk, norm_zero, PiLp.norm_single, norm_one]
        exact max_le zero_le_one le_rfl
      · rw [range_slabModel] at hw
        exact hw.2

def swapVector (n : ℕ) : SlabSpace n ≃L[ℝ] SlabSpace n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (Function.update v.1 0 (v.2 0), EuclideanSpace.single 0 (v.1 0))
      invFun := fun v => (Function.update v.1 0 (v.2 0), EuclideanSpace.single 0 (v.1 0))
      map_add' := fun v w => by
        refine Prod.ext (funext fun i => ?_) ?_
        · by_cases h : i = 0
          · subst h
            simp
          · simp [h]
        · ext i
          have : i = 0 := Subsingleton.elim _ _
          subst this
          simp
      map_smul' := fun c v => by
        refine Prod.ext (funext fun i => ?_) ?_
        · by_cases h : i = 0
          · subst h
            simp
          · simp [h]
        · ext i
          have : i = 0 := Subsingleton.elim _ _
          subst this
          simp
      left_inv := fun v => by
        refine Prod.ext (funext fun i => ?_) ?_
        · by_cases h : i = 0
          · subst h
            simp
          · simp [h]
        · ext i
          have : i = 0 := Subsingleton.elim _ _
          subst this
          simp
      right_inv := fun v => by
        refine Prod.ext (funext fun i => ?_) ?_
        · by_cases h : i = 0
          · subst h
            simp
          · simp [h]
        · ext i
          have : i = 0 := Subsingleton.elim _ _
          subst this
          simp }

theorem swapVector_range {v : SlabSpace n} (h : v ∈ range (slabModel n)) :
    swapVector n v ∈ range (slabModel n) := by
  rw [range_slabModel] at h ⊢
  refine ⟨?_, ?_⟩
  · change 0 ≤ Function.update v.1 0 (v.2 0) 0
    rw [Function.update_self]
    exact h.2
  · change 0 ≤ (EuclideanSpace.single (0 : Fin 1) (v.1 0)) 0
    have e : (EuclideanSpace.single (0 : Fin 1) (v.1 0)) 0 = v.1 0 := by simp
    rw [e]
    exact h.1

def swapBase (n : ℕ) : ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1) ≃ₜ
    ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1) where
  toFun p := (slabModel n).symm (swapVector n (slabModel n p))
  invFun p := (slabModel n).symm ((swapVector n).symm (slabModel n p))
  left_inv p := by
    have m := swapVector_range (mem_range_self (f := slabModel n) p)
    change (slabModel n).symm ((swapVector n).symm (slabModel n
      ((slabModel n).symm (swapVector n (slabModel n p))))) = p
    rw [(slabModel n).right_inv m, (swapVector n).symm_apply_apply, (slabModel n).left_inv]
  right_inv p := by
    have m : (swapVector n).symm (slabModel n p) ∈ range (slabModel n) :=
      swapVector_range (mem_range_self (f := slabModel n) p)
    change (slabModel n).symm (swapVector n (slabModel n
      ((slabModel n).symm ((swapVector n).symm (slabModel n p))))) = p
    rw [(slabModel n).right_inv m, (swapVector n).apply_symm_apply, (slabModel n).left_inv]
  continuous_toFun := (slabModel n).continuous_symm.comp
    ((swapVector n).continuous.comp (slabModel n).continuous)
  continuous_invFun := (slabModel n).continuous_symm.comp
    ((swapVector n).symm.continuous.comp (slabModel n).continuous)

def swapEquiv (n : ℕ) : ModelEquiv (slabModel n) (slabModel n) where
  base := swapBase n
  linear := swapVector n
  comm p := (slabModel n).right_inv (swapVector_range (mem_range_self p))

theorem swap_mem_atlas {X : Type*} [TopologicalSpace X] (Θ : DiffStructure (slabModel n) X)
    {e : OpenPartialHomeomorph X (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))}
    (he : e ∈ Θ.atlas) : e.transHomeomorph (swapBase n) ∈ Θ.atlas := by
  have sw : (swapBase n).toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ (slabModel n) := by
    have k : ∀ L : SlabSpace n ≃L[ℝ] SlabSpace n,
        (∀ v ∈ range (slabModel n), L v ∈ range (slabModel n)) →
        ContDiffOn ℝ ∞ (slabModel n ∘ (fun p => (slabModel n).symm (L (slabModel n p)))
          ∘ (slabModel n).symm) (range (slabModel n)) := by
      intro L hL
      refine L.contDiff.contDiffOn.congr fun v hv => ?_
      change slabModel n ((slabModel n).symm (L (slabModel n ((slabModel n).symm v)))) = L v
      rw [(slabModel n).right_inv hv, (slabModel n).right_inv (hL v hv)]
    refine ⟨?_, ?_⟩
    · exact (k (swapVector n) fun v hv => swapVector_range hv).mono inter_subset_right
    · exact (k (swapVector n).symm fun v hv => swapVector_range hv).mono inter_subset_right
  refine Θ.maximal _ fun a ha => ?_
  have m := (contDiffGroupoid ∞ (slabModel n)).trans
    ((contDiffGroupoid ∞ (slabModel n)).symm sw) (Θ.compatible e he a ha)
  refine (contDiffGroupoid ∞ (slabModel n)).mem_of_eqOnSource m ⟨?_, fun y _ => rfl⟩
  ext y
  change ((swapBase n).symm y ∈ e.target ∧ e.symm ((swapBase n).symm y) ∈ a.source) ↔
    y ∈ univ ∧ ((swapBase n).symm y ∈ e.target ∧ e.symm ((swapBase n).symm y) ∈ a.source)
  simp

theorem restr_mem_atlas {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] {I : ModelWithCorners ℝ E H}
    (Θ : DiffStructure I X) {e : OpenPartialHomeomorph X H} (he : e ∈ Θ.atlas) {s : Set X}
    (hs : IsOpen s) : e.restr s ∈ Θ.atlas := by
  refine Θ.maximal _ fun a ha => ?_
  have o : IsOpen (e.target ∩ e.symm ⁻¹' s) := e.isOpen_inter_preimage_symm hs
  refine (contDiffGroupoid ∞ I).mem_of_eqOnSource
    (closedUnderRestriction' (Θ.compatible e he a ha) o) ⟨?_, fun y _ => rfl⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ o]
  ext y
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.restr_target, hs.interior_eq, mem_inter_iff, mem_preimage]
  change ((y ∈ e.target ∧ e.symm y ∈ s) ∧ e.symm y ∈ a.source)
    ↔ (y ∈ e.target ∧ e.symm y ∈ a.source) ∧ y ∈ e.target ∧ e.symm y ∈ s
  tauto

theorem derivative_pos {X : Type*} [TopologicalSpace X] (Θ : DiffStructure (slabModel n) X)
    {e d : OpenPartialHomeomorph X (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))}
    (he : e ∈ Θ.atlas) (hd : d ∈ Θ.atlas) {z : X} (hz : z ∈ e.source) (hz' : z ∈ d.source)
    (κ : SlabSpace n →L[ℝ] ℝ) (κ0 : κ ≠ 0) (κpos : ∀ v ∈ range (slabModel n), 0 ≤ κ v)
    (face : ∀ p ∈ e.source, p ∈ d.source → spaceCoord n (e.extend (slabModel n) p) = 0 →
      κ (d.extend (slabModel n) p) = 0)
    (h0 : spaceCoord n (e.extend (slabModel n) z) = 0) :
    ∃ L : SlabSpace n →L[ℝ] ℝ,
      HasFDerivWithinAt (fun v => κ (d.extend (slabModel n) ((e.extend (slabModel n)).symm v))) L
        (range (slabModel n)) (e.extend (slabModel n) z) ∧
      (∀ w, spaceCoord n w = 0 → L w = 0) ∧ 0 < L ((spaceFace n).axis ()) := by
  have key : e ∈ (let _ := Θ.chartedSpace; IsManifold.maximalAtlas (slabModel n) ∞ X) ∧
      d ∈ (let _ := Θ.chartedSpace; IsManifold.maximalAtlas (slabModel n) ∞ X) := by
    let _ := Θ.chartedSpace
    have := Θ.isManifold
    exact ⟨IsManifold.subset_maximalAtlas he, IsManifold.subset_maximalAtlas hd⟩
  let _ := Θ.chartedSpace
  have := Θ.isManifold
  obtain ⟨me, md⟩ := key
  set K := slabModel n with hK
  set v₀ := e.extend K z with hv₀
  have vr : v₀ ∈ range K := ⟨e z, rfl⟩
  have vz : (e.extend K).symm v₀ = z := e.extend_left_inv hz
  set T : SlabSpace n → SlabSpace n := ⇑(K.extendCoordChange e d) with hT
  set S : Set (SlabSpace n) := (K.extendCoordChange e d).source with hS
  have v0S : v₀ ∈ S := by
    rw [hS, ← OpenPartialHomeomorph.extend_image_source_inter]
    exact mem_image_of_mem _ ⟨hz, hz'⟩
  have mS : S ∈ 𝓝[range K] v₀ := K.extendCoordChange_source_mem_nhdsWithin v0S
  have dT : ContDiffOn ℝ ∞ T S := K.contDiffOn_extendCoordChange me md
  have T0 : T v₀ = d.extend K z := by
    change d.extend K ((e.extend K).symm v₀) = _
    rw [vz]
  set A := fderivWithin ℝ T S v₀ with hA
  have hTd : HasFDerivWithinAt T A (range K) v₀ :=
    (((dT v₀ v0S).differentiableWithinAt (by simp)).hasFDerivWithinAt).mono_of_mem_nhdsWithin mS
  have inv : A.IsInvertible := K.isInvertible_fderivWithin_extendCoordChange (by simp) me md v0S
  have Asur : Surjective A := by
    obtain ⟨M, hM⟩ := inv
    rw [← hM]
    exact M.surjective
  have maps : ∀ᶠ v in 𝓝[range K] v₀, T v ∈ range K := Eventually.of_forall fun v => ⟨_, rfl⟩
  set L := κ.comp A with hL
  have hL' : HasFDerivWithinAt (fun v => κ (T v)) L (range K) v₀ :=
    κ.hasFDerivAt.comp_hasFDerivWithinAt v₀ hTd
  have G0 : κ (T v₀) = 0 := by
    rw [T0]
    exact face z hz hz' h0
  have tv : 0 ≤ timeCoord n v₀ := by
    have m := vr
    rw [hK, range_slabModel] at m
    exact m.2
  have vline : ∀ w : SlabSpace n, 0 ≤ spaceCoord n w → 0 ≤ timeCoord n w →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), v₀ + t • w ∈ range K := by
    intro w hw hw'
    filter_upwards [self_mem_nhdsWithin] with t t0
    rw [hK, range_slabModel]
    refine ⟨?_, ?_⟩
    · rw [map_add, map_smul, h0, zero_add, smul_eq_mul]
      exact mul_nonneg (le_of_lt t0) hw
    · rw [map_add, map_smul, smul_eq_mul]
      exact add_nonneg tv (mul_nonneg (le_of_lt t0) hw')
  have slope : ∀ w : SlabSpace n, 0 ≤ spaceCoord n w → 0 ≤ timeCoord n w →
      Tendsto (fun t : ℝ => t⁻¹ * κ (T (v₀ + t • w))) (𝓝[>] 0) (𝓝 (L w)) := by
    intro w hw hw'
    have line : Tendsto (fun t : ℝ => v₀ + t • w) (𝓝[>] 0) (𝓝[range K] v₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, vline w hw hw'⟩
      have k : Continuous fun t : ℝ => v₀ + t • w := by fun_prop
      have := k.tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have d1 : HasDerivWithinAt (fun t : ℝ => v₀ + t • w) w {t | v₀ + t • w ∈ range K} 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v₀
      rw [one_smul] at this
      exact this.hasDerivWithinAt
    have d2 : HasDerivWithinAt (fun t : ℝ => κ (T (v₀ + t • w))) (L w)
        {t | v₀ + t • w ∈ range K} 0 := by
      have h' : HasFDerivWithinAt (fun v => κ (T v)) L (range K) (v₀ + (0 : ℝ) • w) := by
        rwa [zero_smul, add_zero]
      exact HasFDerivWithinAt.comp_hasDerivWithinAt (l := fun v => κ (T v))
        (f := fun t : ℝ => v₀ + t • w) 0 h' d1 fun t ht => ht
    rw [hasDerivWithinAt_iff_tendsto_slope] at d2
    have le : 𝓝[>] (0 : ℝ) ≤ 𝓝[{t | v₀ + t • w ∈ range K} \ {0}] 0 := by
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
      filter_upwards [vline w hw hw', self_mem_nhdsWithin] with t ht t0
      exact ⟨ht, ne_of_gt t0⟩
    refine (d2.mono_left le).congr fun t => ?_
    rw [slope_def_module, sub_zero, zero_smul, add_zero, G0, sub_zero, smul_eq_mul]
  have tangent : ∀ w, spaceCoord n w = 0 → L w = 0 := by
    intro w hw
    have zero : ∀ u : SlabSpace n, spaceCoord n u = 0 → 0 ≤ timeCoord n u → L u = 0 := by
      intro u hu hu'
      refine tendsto_nhds_unique (slope u hu.ge hu') (tendsto_const_nhds.congr' ?_)
      have line : Tendsto (fun t : ℝ => v₀ + t • u) (𝓝[>] 0) (𝓝[range K] v₀) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, vline u hu.ge hu'⟩
        have k : Continuous fun t : ℝ => v₀ + t • u := by fun_prop
        have := k.tendsto 0
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      filter_upwards [line.eventually mS, vline u hu.ge hu'] with t ht hr
      have h1 : v₀ + t • u ∈ (e.extend K).target := ht.1
      have h2 : (e.extend K).symm (v₀ + t • u) ∈ d.source := by
        have := ht.2
        rwa [mem_preimage, d.extend_source] at this
      have h3 : (e.extend K).symm (v₀ + t • u) ∈ e.source := by
        have := (e.extend K).map_target h1
        rwa [e.extend_source] at this
      have f := face _ h3 h2 (by
        rw [(e.extend K).right_inv h1, map_add, map_smul, h0, hu, smul_zero, add_zero])
      change (0 : ℝ) = t⁻¹ * κ (d.extend K ((e.extend K).symm (v₀ + t • u)))
      rw [f, mul_zero]
    set a := (timeFace n).axis () with ha
    have a1 : timeCoord n a = 1 := (timeFace n).self ()
    have a0 : spaceCoord n a = 0 := by
      change (0 : Fin (n + 1) → ℝ) 0 = 0
      rfl
    have La : L a = 0 := zero a a0 (by rw [a1]; exact zero_le_one)
    have k := zero (w + |timeCoord n w| • a) (by rw [map_add, map_smul, hw, a0, smul_zero, add_zero])
      (by
        rw [map_add, map_smul, a1, smul_eq_mul, mul_one]
        linarith [neg_le_abs (timeCoord n w)])
    rw [map_add, map_smul, La, smul_zero, add_zero] at k
    exact k
  refine ⟨L, hL', tangent, ?_⟩
  have a0 : spaceCoord n ((spaceFace n).axis ()) = 1 := (spaceFace n).self ()
  have a0' : 0 ≤ timeCoord n ((spaceFace n).axis ()) := by
    change (0 : ℝ) ≤ (0 : EuclideanSpace ℝ (Fin 1)) 0
    exact le_rfl
  have nonneg : 0 ≤ L ((spaceFace n).axis ()) := by
    refine ge_of_tendsto (slope _ (a0 ▸ zero_le_one) a0') ?_
    filter_upwards [(vline _ (a0 ▸ zero_le_one) a0'), self_mem_nhdsWithin,
      (show Tendsto (fun t : ℝ => v₀ + t • (spaceFace n).axis ()) (𝓝[>] 0) (𝓝[range K] v₀) from by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, vline _ (a0 ▸ zero_le_one) a0'⟩
        have k : Continuous fun t : ℝ => v₀ + t • (spaceFace n).axis () := by fun_prop
        have := k.tendsto 0
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds).eventually maps] with t _ t0 m
    exact mul_nonneg (inv_nonneg.2 (le_of_lt t0)) (κpos _ m)
  refine lt_of_le_of_ne nonneg fun zero => κ0 ?_
  have Lz : L = 0 := by
    refine ContinuousLinearMap.ext fun w => ?_
    have s := tangent (w - spaceCoord n w • (spaceFace n).axis ()) (by
      rw [map_sub, map_smul, a0, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, ← zero, smul_zero, sub_zero] at s
    exact s
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨u, hu⟩ := Asur w
  change κ w = 0
  rw [← hu]
  exact congrArg (fun M : SlabSpace n →L[ℝ] ℝ => M u) Lz

def interiorModel (n : ℕ) :
    ModelTransfer (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) where
  toFun v := v.1
  invFun v := (manifoldModel (n + 1)).symm v
  source := {v | 0 < v.1 0}
  target := {w | 0 < w 0}
  map_source' _ h := h
  map_target' w h := by
    have e : ((manifoldModel (n + 1)).symm w).1 = w := by
      refine (manifoldModel (n + 1)).right_inv ?_
      rw [SmoothCobordism.MorseExistence.range_manifoldModel]
      exact le_of_lt (show 0 < w 0 from h)
    change 0 < ((manifoldModel (n + 1)).symm w).1 0
    rw [e]
    exact h
  left_inv' v _ := (manifoldModel (n + 1)).left_inv v
  right_inv' w h := by
    refine (manifoldModel (n + 1)).right_inv ?_
    rw [SmoothCobordism.MorseExistence.range_manifoldModel]
    exact le_of_lt (show 0 < w 0 from h)
  open_source := isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
  open_target := isOpen_lt continuous_const (continuous_apply 0)
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := (manifoldModel (n + 1)).continuous_symm.continuousOn
  smooth := ((manifoldModel (n + 1)).contMDiff (n := ∞)).contMDiffOn
  smooth_symm := ((manifoldModel (n + 1)).contMDiffOn_symm (n := ∞)).mono fun w h => by
    rw [SmoothCobordism.MorseExistence.range_manifoldModel]
    exact le_of_lt (show 0 < w 0 from h)

section Collar

variable {M : Type*} [MetricSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]

theorem interior_pos (hb : (manifoldModel (n + 1)).boundary M = ∅)
    {c : OpenPartialHomeomorph M (ManifoldHalfSpace (n + 1))} {x : M} (hx : x ∈ c.source) :
    0 < (c x).1 0 := by
  refine ((c x).2 0 rfl).lt_of_ne fun h => ?_
  have nb : x ∉ (manifoldModel (n + 1)).boundary M := by
    rw [hb]
    exact fun k => k
  refine nb ((mem_boundary_iff_of_chart hx).2 ?_)
  by_contra k
  have m : manifoldModel (n + 1) (c x) ∈ interior (range (manifoldModel (n + 1))) := by
    rw [(manifoldModel (n + 1)).isClosed_range.frontier_eq] at k
    exact not_not.1 fun j => k ⟨mem_range_self _, j⟩
  obtain ⟨r, r0, sub⟩ := Metric.isOpen_iff.1 isOpen_interior _ m
  have q : manifoldModel (n + 1) (c x) - Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 (r / 2)
      ∈ ball (manifoldModel (n + 1) (c x)) r := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Pi.norm_single,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have p := interior_subset (sub q)
  rw [SmoothCobordism.MorseExistence.range_manifoldModel] at p
  change 0 ≤ (c x).1 0 - (Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 (r / 2)) 0 at p
  rw [Pi.single_eq_same, ← h] at p
  linarith

theorem exists_face_chart (hb : (manifoldModel (n + 1)).boundary M = ∅)
    (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ∅ interval.boundary) (y : M) :
    ∃ e ∈ Θ.atlas, (y, (1 : unitInterval)) ∈ e.source ∧ ∀ p ∈ e.source,
      (spaceCoord n (e.extend (slabModel n) p) = 0 ↔ p.2 = 1) ∧
      0 < timeCoord n (e.extend (slabModel n) p) := by
  set z : M × unitInterval := (y, 1) with hz
  have bd : ∀ (e : OpenPartialHomeomorph (M × unitInterval)
      (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))) (p : M × unitInterval),
      p ∈ e.source → ((p.2 = 0 ∨ p.2 = 1) ↔
        spaceCoord n (e.extend (slabModel n) p) = 0 ∨
          timeCoord n (e.extend (slabModel n) p) = 0) := by
    intro e p hp
    have a : p ∈ (slabModel n).boundary (M × unitInterval) ↔ (p.2 = 0 ∨ p.2 = 1) := by
      rw [ModelWithCorners.boundary_prod, hb, boundary_Icc]
      constructor
      · rintro (h | h)
        · exact h.2
        · exact h.1.elim
      · exact fun h => Or.inl ⟨mem_univ _, h⟩
    rw [← a, mem_boundary_iff_of_chart hp]
    exact mem_frontier_slab (mem_range_self (e p))
  obtain ⟨a, ha, za⟩ := Θ.cover z
  have nc : ¬(spaceCoord n (a.extend (slabModel n) z) = 0 ∧
      timeCoord n (a.extend (slabModel n) z) = 0) := by
    rintro ⟨h1, h2⟩
    have k := hc a ha z za
    have f1 : manifoldModel (n + 1) (a z).1 ∈ frontier (range (manifoldModel (n + 1))) := by
      rw [(manifoldModel (n + 1)).isClosed_range.frontier_eq]
      refine ⟨mem_range_self _, fun hi => ?_⟩
      obtain ⟨r, r0, sub⟩ := Metric.isOpen_iff.1 isOpen_interior _ hi
      have q : manifoldModel (n + 1) (a z).1 - Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 (r / 2)
          ∈ ball (manifoldModel (n + 1) (a z).1) r := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Pi.norm_single,
          Real.norm_of_nonneg (by positivity)]
        linarith
      have p := interior_subset (sub q)
      rw [SmoothCobordism.MorseExistence.range_manifoldModel] at p
      change 0 ≤ (a z).1.1 0 - (Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 (r / 2)) 0 at p
      have h1' : (a z).1.1 0 = 0 := h1
      rw [Pi.single_eq_same, h1'] at p
      linarith
    have f2 : (𝓡∂ 1) (a z).2 ∈ frontier (range (𝓡∂ 1)) := by
      rw [frontier_range_modelWithCornersEuclideanHalfSpace]
      exact h2.symm
    exact (k.1 ⟨f1, f2⟩).1
  have one : ∃ e ∈ Θ.atlas, z ∈ e.source ∧ spaceCoord n (e.extend (slabModel n) z) = 0 ∧
      0 < timeCoord n (e.extend (slabModel n) z) := by
    have r := mem_range_self (f := slabModel n) (a z)
    rw [range_slabModel] at r
    rcases (bd a z za).1 (Or.inr rfl) with h | h
    · exact ⟨a, ha, za, h, lt_of_le_of_ne r.2 fun k => nc ⟨h, k.symm⟩⟩
    · have pos : 0 < spaceCoord n (a.extend (slabModel n) z) :=
        lt_of_le_of_ne r.1 fun k => nc ⟨k.symm, h⟩
      refine ⟨a.transHomeomorph (swapBase n), swap_mem_atlas Θ ha, za, ?_⟩
      have v : (a.transHomeomorph (swapBase n)).extend (slabModel n) z
          = swapVector n (a.extend (slabModel n) z) :=
        (slabModel n).right_inv (swapVector_range (mem_range_self _))
      rw [v]
      refine ⟨?_, ?_⟩
      · change Function.update (a.extend (slabModel n) z).1 0
          ((a.extend (slabModel n) z).2 0) 0 = 0
        rw [Function.update_self]
        exact h
      · change 0 < (EuclideanSpace.single (0 : Fin 1) ((a.extend (slabModel n) z).1 0)) 0
        have k : (EuclideanSpace.single (0 : Fin 1) ((a.extend (slabModel n) z).1 0)) 0
            = (a.extend (slabModel n) z).1 0 := by simp
        rw [k]
        exact pos
  obtain ⟨e, he, ze, e0, et⟩ := one
  set O : Set (M × unitInterval) := e.source ∩ (e.extend (slabModel n)) ⁻¹'
    {v | 0 < timeCoord n v} ∩ {p | (1 / 2 : ℝ) < p.2} with hO
  have Oo : IsOpen O := by
    refine IsOpen.inter ?_ (isOpen_lt continuous_const
      (continuous_subtype_val.comp continuous_snd))
    have c : ContinuousOn (e.extend (slabModel n)) e.source := by
      have := e.continuousOn_extend (I := slabModel n)
      rwa [e.extend_source] at this
    exact c.isOpen_inter_preimage e.open_source
      (isOpen_lt continuous_const (timeCoord n).continuous)
  have zO : z ∈ O := ⟨⟨ze, et⟩, show (1 / 2 : ℝ) < 1 by norm_num⟩
  refine ⟨e.restr O, restr_mem_atlas Θ he Oo, ?_, fun p hp => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ Oo]
    exact ⟨ze, zO⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ Oo] at hp
  have t : 0 < timeCoord n (e.extend (slabModel n) p) := hp.2.1.2
  have h2 : (1 / 2 : ℝ) < p.2 := hp.2.2
  refine ⟨?_, t⟩
  change spaceCoord n (e.extend (slabModel n) p) = 0 ↔ p.2 = 1
  constructor
  · intro h
    rcases (bd e p hp.1).2 (Or.inl h) with k | k
    · rw [k] at h2
      exact absurd h2 (by norm_num)
    · exact k
  · intro h
    rcases (bd e p hp.1).1 (Or.inr h) with k | k
    · exact k
    · exact absurd k t.ne'

theorem mem_atlas_of_restrict_eq {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] {I : ModelWithCorners ℝ E H}
    {σ τ : DiffStructure I X} {S : Opens X} (h : σ.restrict S = τ.restrict S)
    {e : OpenPartialHomeomorph X H} (he : e ∈ τ.atlas) (hS : e.source ⊆ S) : e ∈ σ.atlas := by
  cases isEmpty_or_nonempty S with
  | inl k =>
    refine σ.maximal e fun a _ => ?_
    have src : e.source = ∅ := eq_empty_of_forall_notMem fun x hx => k.false ⟨x, hS hx⟩
    have emp : (e.symm.trans a).source = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have m := e.map_target hy.1
      rw [src] at m
      exact m
    refine (contDiffGroupoid ∞ I).mem_iff_of_eqOnSource
      (e' := OpenPartialHomeomorph.ofSet ∅ isOpen_empty)
      ⟨by rw [emp]; rfl, fun y hy => (by rw [emp] at hy; exact hy.elim)⟩ |>.2 ?_
    exact ofSet_mem_contDiffGroupoid isOpen_empty
  | inr k =>
  have : Nonempty S := k
  have v : IsOpenEmbedding (Subtype.val : S → X) := S.isOpen.isOpenEmbedding_subtypeVal
  set g := v.toOpenPartialHomeomorph (Subtype.val : S → X) with hg
  have m : g.trans e ∈ (σ.restrict S).atlas := h ▸ τ.mem_atlas_comap v he
  rw [DiffStructure.restrict, mem_atlas_comap_iff, ← hg] at m
  refine mem_atlas_of_eqOnSource σ m ⟨?_, fun y hy => ?_⟩
  · refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · have t : y ∈ (g.symm).source := by simpa [hg] using hS hy
      refine ⟨t, ?_⟩
      have r : g (g.symm y) = y := g.right_inv t
      refine ⟨by simp [hg], ?_⟩
      change g (g.symm y) ∈ e.source
      rwa [r]
    · have t : y ∈ (g.symm).source := hy.1
      have r : g (g.symm y) = y := g.right_inv t
      have m' : g (g.symm y) ∈ e.source := hy.2.2
      rwa [r] at m'
  · have t : y ∈ (g.symm).source := by simpa [hg] using hS hy
    have r : g (g.symm y) = y := g.right_inv t
    change e y = e (g (g.symm y))
    rw [r]

def flipTime (u : Collaring.Time) : unitInterval := projIcc 0 1 zero_le_one (1 - Collaring.time u)

def faceProjection (n : ℕ) : SlabSpace n →L[ℝ] (Fin (n + 1) → ℝ) :=
  (ContinuousLinearMap.pi fun i => Fin.lastCases (motive := fun _ => SlabSpace n →L[ℝ] ℝ)
    (timeCoord n)
    (fun j => (ContinuousLinearMap.proj j.succ).comp (ContinuousLinearMap.fst ℝ _ _)) i)

theorem faceProjection_injective {v : SlabSpace n} (h : faceProjection n v = 0)
    (h0 : spaceCoord n v = 0) : v = 0 := by
  have a : timeCoord n v = 0 := by
    have := congrFun h (Fin.last n)
    simpa [faceProjection] using this
  have b : ∀ j : Fin n, v.1 j.succ = 0 := fun j => by
    have := congrFun h j.castSucc
    simpa [faceProjection] using this
  refine Prod.ext (funext fun i => ?_) ?_
  · induction i using Fin.cases with
    | zero => exact h0
    | succ j => exact b j
  · ext i
    have : i = 0 := Subsingleton.elim _ _
    subst this
    exact a

theorem exists_face_section (hb : (manifoldModel (n + 1)).boundary M = ∅)
    (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (α : DiffStructure (manifoldModel (n + 1)) M) (hα : α.IsSliceOf Θ 1) (y : M)
    {e : OpenPartialHomeomorph (M × unitInterval)
      (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))}
    (he : e ∈ Θ.atlas) (hy : (y, (1 : unitInterval)) ∈ e.source)
    (hf : ∀ p ∈ e.source, (spaceCoord n (e.extend (slabModel n) p) = 0 ↔ p.2 = 1) ∧
      0 < timeCoord n (e.extend (slabModel n) p)) :
    ∃ V : Set (M × unitInterval), IsOpen V ∧ (y, 1) ∈ V ∧
      ∃ π : M × unitInterval → M, Θ.SmoothOn α π V ∧ ∀ p ∈ V, p.2 = 1 → π p = p.1 := by
  obtain ⟨c, hc, yc⟩ := α.cover y
  let J := manifoldModel (n + 1)
  let K := slabModel n
  let ζ : M → M × unitInterval := fun y => (y, 1)
  have hJ : J = manifoldModel (n + 1) := rfl
  have keys : (let _ := α.chartedSpace; c ∈ IsManifold.maximalAtlas J ∞ M) ∧
      (let _ := Θ.chartedSpace; e ∈ IsManifold.maximalAtlas K ∞ (M × unitInterval)) := by
    constructor
    · let _ := α.chartedSpace
      have := α.isManifold
      exact IsManifold.subset_maximalAtlas hc
    · let _ := Θ.chartedSpace
      have := Θ.isManifold
      exact IsManifold.subset_maximalAtlas he
  set v₀ := J (c y) with hv₀
  have v0pos : 0 < v₀ 0 := interior_pos hb yc
  have ζs : α.Smooth Θ ζ := hα.1
  set gm : (Fin (n + 1) → ℝ) → SlabSpace n :=
    fun v => e.extend K (ζ (c.symm (J.symm v))) with hgm
  set D : Set (Fin (n + 1) → ℝ) := {v | 0 < v 0} ∩ J.symm ⁻¹' (c.target ∩
    c.symm ⁻¹' (ζ ⁻¹' e.source)) with hD
  have ζc : Continuous ζ := continuous_id.prodMk continuous_const
  have Do : IsOpen D := (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((c.isOpen_inter_preimage_symm (e.open_source.preimage ζc)).preimage J.continuous_symm)
  have back : J.symm v₀ = c y := J.left_inv _
  have v0D : v₀ ∈ D := by
    refine ⟨v0pos, ?_, ?_⟩
    · rw [back]
      exact c.map_source yc
    · change ζ (c.symm (J.symm v₀)) ∈ e.source
      rw [back, c.left_inv yc]
      exact hy
  have inr : ∀ v : Fin (n + 1) → ℝ, 0 < v 0 → J (J.symm v) = v := by
    intro v hv
    refine J.right_inv ?_
    rw [hJ, SmoothCobordism.MorseExistence.range_manifoldModel]
    exact le_of_lt hv
  have gms : ContDiffOn ℝ ∞ gm D := by
    intro v hv
    refine ContDiffAt.contDiffWithinAt ?_
    have a : ContMDiffAt J K ∞ (e ∘ ζ ∘ c.symm) (J.symm v) := by
      have := Smooth.chartRep ζs hc he (x := c.symm (J.symm v)) (c.map_target hv.2.1) hv.2.2
      rwa [c.right_inv hv.2.1] at this
    have b : ContMDiffOn J K ∞ (e ∘ ζ ∘ c.symm) (c.target ∩ c.symm ⁻¹' (ζ ⁻¹' e.source)) := by
      intro w hw
      have := Smooth.chartRep ζs hc he (x := c.symm w) (c.map_target hw.1) hw.2
      rw [c.right_inv hw.1] at this
      exact this.contMDiffWithinAt
    have d := contDiffOn_model b
    have nb : J.symm ⁻¹' (c.target ∩ c.symm ⁻¹' (ζ ⁻¹' e.source)) ∩ range J ∈ 𝓝 v := by
      have o : D ⊆ J.symm ⁻¹' (c.target ∩ c.symm ⁻¹' (ζ ⁻¹' e.source)) ∩ range J := by
        intro w hw
        refine ⟨hw.2, ?_⟩
        rw [hJ, SmoothCobordism.MorseExistence.range_manifoldModel]
        exact le_of_lt (show 0 < w 0 from hw.1)
      exact mem_of_superset (Do.mem_nhds hv) o
    exact d.contDiffAt nb
  have zero : ∀ v ∈ D, spaceCoord n (gm v) = 0 := by
    intro v hv
    exact (hf _ hv.2.2).1.2 rfl
  have dinj : Injective (fderiv ℝ gm v₀) := by
    have a : ContDiffAt ℝ ∞ gm v₀ := gms.contDiffAt (Do.mem_nhds v0D)
    have hgm' : HasFDerivAt gm (fderiv ℝ gm v₀) v₀ :=
      (a.differentiableAt (by simp)).hasFDerivAt
    let _ := α.chartedSpace
    have := α.isManifold
    let _ := Θ.chartedSpace
    have := Θ.isManifold
    have ce : c.MDifferentiable J J :=
      ⟨(contMDiffOn_of_mem_maximalAtlas keys.1).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas keys.1).mdifferentiableOn (by simp)⟩
    have ee : e.MDifferentiable K K :=
      ⟨(contMDiffOn_of_mem_maximalAtlas keys.2).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas keys.2).mdifferentiableOn (by simp)⟩
    have h1 : HasMFDerivAt J 𝓘(ℝ, Fin (n + 1) → ℝ) (J ∘ c) y
        ((mfderiv J 𝓘(ℝ, Fin (n + 1) → ℝ) J (c y)).comp (mfderiv J J c y)) :=
      ((J.contMDiff (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
        ((ce.mdifferentiableAt yc).hasMFDerivAt)
    have h2 : HasMFDerivAt J 𝓘(ℝ, SlabSpace n) (gm ∘ (J ∘ c)) y
        (((fderiv ℝ gm v₀ : (Fin (n + 1) → ℝ) →L[ℝ] SlabSpace n)).comp
          ((mfderiv J 𝓘(ℝ, Fin (n + 1) → ℝ) J (c y)).comp (mfderiv J J c y))) := by
      have k : HasMFDerivAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, SlabSpace n) gm ((J ∘ c) y)
          (fderiv ℝ gm v₀) := hgm'.hasMFDerivAt
      exact k.comp y h1
    have zm : MDifferentiableAt J K ζ y := (ζs.contMDiffAt).mdifferentiableAt (by simp)
    have h3 : HasMFDerivAt J 𝓘(ℝ, SlabSpace n) ((K ∘ e) ∘ ζ) y
        (((mfderiv K 𝓘(ℝ, SlabSpace n) K (e (ζ y))).comp (mfderiv K K e (ζ y))).comp
          (mfderiv J K ζ y)) :=
      (((K.contMDiff (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (ζ y)
        ((ee.mdifferentiableAt hy).hasMFDerivAt)).comp y zm.hasMFDerivAt
    have eq : (gm ∘ (J ∘ c)) =ᶠ[𝓝 y] ((K ∘ e) ∘ ζ) := by
      filter_upwards [c.open_source.mem_nhds yc] with w hw
      change e.extend K (ζ (c.symm (J.symm (J (c w))))) = K (e (ζ w))
      rw [J.left_inv, c.left_inv hw]
      rfl
    have u := h2.mfderiv.symm.trans (eq.mfderiv_eq.trans h3.mfderiv)
    have i3 : Injective (mfderiv K 𝓘(ℝ, SlabSpace n) K (e (ζ y))) := by
      have k : HasMFDerivAt K 𝓘(ℝ, SlabSpace n) K (e (ζ y))
          (ContinuousLinearMap.id ℝ (SlabSpace n)) := by
        refine ⟨K.continuousAt, ?_⟩
        have r : HasFDerivWithinAt (fun v : SlabSpace n => v) (ContinuousLinearMap.id ℝ _)
            (range K) (K (e (ζ y))) := hasFDerivWithinAt_id _ _
        refine (r.congr_of_eventuallyEq ?_ ?_).mono ?_
        · filter_upwards [self_mem_nhdsWithin] with v hv
          change K (K.symm v) = v
          exact K.right_inv hv
        · change K (K.symm (K (e (ζ y)))) = K (e (ζ y))
          rw [K.left_inv]
        · simp [mfld_simps]
      rw [k.mfderiv]
      exact injective_id
    have inj : Injective (mfderiv J 𝓘(ℝ, SlabSpace n) ((K ∘ e) ∘ ζ) y) := by
      rw [h3.mfderiv]
      have i2 := ee.mfderiv_injective hy
      have i1 := hα.2 y
      intro a b h
      exact i1 (i2 (i3 h))
    have inj2 : Injective (((fderiv ℝ gm v₀ : (Fin (n + 1) → ℝ) →L[ℝ] SlabSpace n)).comp
        ((mfderiv J 𝓘(ℝ, Fin (n + 1) → ℝ) J (c y)).comp (mfderiv J J c y))) := by
      rw [← h2.mfderiv, eq.mfderiv_eq]
      exact inj
    have sur : Surjective ((mfderiv J 𝓘(ℝ, Fin (n + 1) → ℝ) J (c y)).comp
        (mfderiv J J c y)) := by
      have k : Injective ((mfderiv J 𝓘(ℝ, Fin (n + 1) → ℝ) J (c y)).comp (mfderiv J J c y)) :=
        fun a b h => inj2 (congrArg (fderiv ℝ gm v₀) h)
      exact LinearMap.surjective_of_injective
        (f := ((show (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) from
          (mfderiv J 𝓘(ℝ, Fin (n + 1) → ℝ) J (c y)).comp (mfderiv J J c y)) :
          (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ))) k
    intro a b h
    obtain ⟨a', ha⟩ := sur a
    obtain ⟨b', hb'⟩ := sur b
    subst ha
    subst hb'
    exact congrArg _ (inj2 h)
  set G : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun v => faceProjection n (gm v) with hG
  have Gs : ContDiffOn ℝ ∞ G D := (faceProjection n).contDiff.comp_contDiffOn gms
  have Ga : ContDiffAt ℝ ∞ G v₀ := Gs.contDiffAt (Do.mem_nhds v0D)
  have Gd : HasFDerivAt G ((faceProjection n).comp (fderiv ℝ gm v₀)) v₀ :=
    (faceProjection n).hasFDerivAt.comp v₀
      (((gms.contDiffAt (Do.mem_nhds v0D)).differentiableAt (by simp)).hasFDerivAt)
  have Ginj : Injective ((faceProjection n).comp (fderiv ℝ gm v₀)) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => dinj ?_
    rw [map_zero]
    refine faceProjection_injective hw ?_
    have z1 : HasFDerivAt (fun v => spaceCoord n (gm v))
        ((spaceCoord n).comp (fderiv ℝ gm v₀)) v₀ :=
      (spaceCoord n).hasFDerivAt.comp v₀
        (((gms.contDiffAt (Do.mem_nhds v0D)).differentiableAt (by simp)).hasFDerivAt)
    have z2 : HasFDerivAt (fun v => spaceCoord n (gm v))
        (0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) v₀ := by
      refine (hasFDerivAt_const (0 : ℝ) v₀).congr_of_eventuallyEq ?_
      filter_upwards [Do.mem_nhds v0D] with v hv
      exact zero v hv
    exact congrArg (fun L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => L w) (z1.unique z2)
  set Ge := (LinearEquiv.ofInjectiveEndo
    (((faceProjection n).comp (fderiv ℝ gm v₀) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) :
      (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) Ginj).toContinuousLinearEquiv with hGe
  have Gd' : HasFDerivAt G (Ge : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) v₀ := by
    have k : (Ge : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
        = (faceProjection n).comp (fderiv ℝ gm v₀) := ContinuousLinearMap.ext fun _ => rfl
    rw [k]
    exact Gd
  set φ := (Ga.hasStrictFDerivAt' Gd' (by simp)).toOpenPartialHomeomorph G with hφ
  have φs : v₀ ∈ φ.source := (Ga.hasStrictFDerivAt' Gd' (by simp)).mem_toOpenPartialHomeomorph_source
  have φG : (φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) = G := rfl
  set D' : Set (Fin (n + 1) → ℝ) := D ∩ fderiv ℝ G ⁻¹' {L | Injective L} with hD'
  have D'o : IsOpen D' := by
    have c : ContinuousOn (fderiv ℝ G) D := Gs.continuousOn_fderiv_of_isOpen Do (by simp)
    exact c.isOpen_inter_preimage Do ContinuousLinearMap.isOpen_injective
  have v0D' : v₀ ∈ D' := by
    refine ⟨v0D, ?_⟩
    change Injective (fderiv ℝ G v₀)
    rw [Gd.fderiv]
    exact Ginj
  set T' : Set (Fin (n + 1) → ℝ) := φ.target ∩ φ.symm ⁻¹' (φ.source ∩ D') with hT'
  have T'o : IsOpen T' := φ.isOpen_inter_preimage_symm (φ.open_source.inter D'o)
  have T'0 : G v₀ ∈ T' := by
    refine ⟨φ.map_source φs, ?_⟩
    change φ.symm (φ v₀) ∈ φ.source ∩ D'
    rw [φ.left_inv φs]
    exact ⟨φs, v0D'⟩
  have T's : ContDiffOn ℝ ∞ φ.symm T' := by
    refine contDiffOn_of_rightInverse (f := G) (s := D') D'o.uniqueDiffOn T'o.uniqueDiffOn
      (Gs.mono inter_subset_left) (φ.continuousOn_symm.mono inter_subset_left)
      (fun w hw => hw.2.2) (fun w hw => φ.right_inv hw.1) fun w hw => ?_
    set L := (LinearEquiv.ofInjectiveEndo
      ((fderiv ℝ G (φ.symm w) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) :
        (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) hw.2.2.2).toContinuousLinearEquiv with hL
    refine ⟨L, ?_⟩
    rw [fderivWithin_of_isOpen D'o hw.2.2]
    exact ContinuousLinearMap.ext fun _ => rfl
  set F : M × unitInterval → (Fin (n + 1) → ℝ) := fun p => faceProjection n (e.extend K p) with hF
  have Fy : F (y, 1) = G v₀ := by
    change faceProjection n (e.extend K (y, 1))
      = faceProjection n (e.extend K (ζ (c.symm (J.symm v₀))))
    rw [back, c.left_inv yc]
  have Fc : ContinuousOn F e.source := by
    refine (faceProjection n).continuous.comp_continuousOn ?_
    have := e.continuousOn_extend (I := K)
    rwa [e.extend_source] at this
  set good : Set (Fin (n + 1) → ℝ) := T' ∩ (φ.target ∩ φ.symm ⁻¹' D) with hgood
  have goodo : IsOpen good := T'o.inter (φ.isOpen_inter_preimage_symm Do)
  have φy : φ v₀ = G v₀ := rfl
  have Gv0 : G v₀ ∈ good := by
    refine ⟨T'0, φy ▸ φ.map_source φs, ?_⟩
    change φ.symm (G v₀) ∈ D
    rw [← φy, φ.left_inv φs]
    exact v0D
  set W0 : Set (M × unitInterval) := {p | p.2 = 1 → p.1 ∈ c.source ∧ J (c p.1) ∈ φ.source} with hW0
  have W0n : W0 ∈ 𝓝 (y, (1 : unitInterval)) := by
    have a : ∀ᶠ x in 𝓝 y, x ∈ c.source ∧ J (c x) ∈ φ.source := by
      have b : ContinuousAt (fun x => J (c x)) y :=
        J.continuous.continuousAt.comp (c.continuousAt yc)
      filter_upwards [c.open_source.mem_nhds yc,
        b.preimage_mem_nhds (φ.open_source.mem_nhds φs)] with x h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds a] with p hp _ using hp
  obtain ⟨W1, W1sub, W1o, yW1⟩ := _root_.mem_nhds_iff.1 W0n
  set V : Set (M × unitInterval) := (e.source ∩ F ⁻¹' good) ∩ W1 with hV
  have Vo : IsOpen V := (Fc.isOpen_inter_preimage e.open_source goodo).inter W1o
  have yV : (y, (1 : unitInterval)) ∈ V := ⟨⟨hy, by
    change F (y, 1) ∈ good
    rw [Fy]
    exact Gv0⟩, yW1⟩
  set π : M × unitInterval → M := fun p => c.symm (J.symm (φ.symm (F p))) with hπ
  refine ⟨V, Vo, yV, π, ?_, fun p hp h1 => ?_⟩
  · let _ := α.chartedSpace
    have := α.isManifold
    let _ := Θ.chartedSpace
    have := Θ.isManifold
    change ContMDiffOn K J ∞ π V
    have a : ContMDiffOn K 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ F V := by
      have b : ContMDiffOn K 𝓘(ℝ, SlabSpace n) ∞ (e.extend K) e.source :=
        (K.contMDiff (n := ∞)).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas keys.2)
      exact ((faceProjection n).contDiff.contMDiff.comp_contMDiffOn b).mono fun p hp => hp.1.1
    have b : ContDiffOn ℝ ∞ φ.symm good := T's.mono inter_subset_left
    have c1 : ContMDiffOn K 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (φ.symm ∘ F) V :=
      b.contMDiffOn.comp a fun p hp => hp.1.2
    have d : ContMDiffOn 𝓘(ℝ, Fin (n + 1) → ℝ) J ∞ (c.symm ∘ J.symm)
        {v | 0 < v 0 ∧ J.symm v ∈ c.target} := by
      refine (contMDiffOn_symm_of_mem_maximalAtlas keys.1).comp
        ((J.contMDiffOn_symm (n := ∞)).mono fun v hv => ?_) fun v hv => hv.2
      rw [hJ, SmoothCobordism.MorseExistence.range_manifoldModel]
      exact le_of_lt (show 0 < v 0 from hv.1)
    exact d.comp c1 fun p hp => ⟨(hp.1.2.2.2).1, (hp.1.2.2.2).2.1⟩
  · have w := W1sub hp.2 h1
    change c.symm (J.symm (φ.symm (F p))) = p.1
    have pe : p = (p.1, 1) := Prod.ext rfl h1
    have q : F p = G (J (c p.1)) := by
      change faceProjection n (e.extend K p)
        = faceProjection n (e.extend K (ζ (c.symm (J.symm (J (c p.1))))))
      rw [J.left_inv, c.left_inv w.1]
      change _ = faceProjection n (e.extend K (p.1, 1))
      rw [← pe]
    rw [q, show φ.symm (G (J (c p.1))) = J (c p.1) from φ.left_inv w.2, J.left_inv,
      c.left_inv w.1]

theorem mfderiv_model (K : ModelWithCorners ℝ (SlabSpace n)
    (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)))
    (p : ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) :
    HasMFDerivAt K 𝓘(ℝ, SlabSpace n) K p (ContinuousLinearMap.id ℝ (SlabSpace n)) := by
  refine ⟨K.continuousAt, ?_⟩
  have r : HasFDerivWithinAt (fun v : SlabSpace n => v) (ContinuousLinearMap.id ℝ _)
      (range K) (K p) := hasFDerivWithinAt_id _ _
  refine (r.congr_of_eventuallyEq ?_ ?_).mono ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv
    change K (K.symm v) = v
    exact K.right_inv hv
  · change K (K.symm (K p)) = K p
    rw [K.left_inv]
  · simp [mfld_simps]

theorem injective_mfderiv_of_charts {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    (Θ : DiffStructure (slabModel n) X) (η : DiffStructure (slabModel n) N) (Φ : X → N)
    {e : OpenPartialHomeomorph X (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))}
    {d : OpenPartialHomeomorph N (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))}
    (he : e ∈ Θ.atlas) (hd : d ∈ η.atlas) {z : X} (hz : z ∈ e.source) (hΦz : Φ z ∈ d.source)
    {W : Set X} (Wo : IsOpen W) (Φs : Θ.SmoothOn η Φ W) (zW : z ∈ W)
    (Ψ : SlabSpace n → SlabSpace n) {D : SlabSpace n →L[ℝ] SlabSpace n}
    (dv : HasFDerivWithinAt Ψ D (range (slabModel n)) (e.extend (slabModel n) z))
    (inj : Injective D)
    (eq : (d.extend (slabModel n) ∘ Φ) =ᶠ[𝓝 z] (Ψ ∘ e.extend (slabModel n))) :
    letI := Θ.chartedSpace
    letI := η.chartedSpace
    Injective (mfderiv (slabModel n) (slabModel n) Φ z) := by
  let K := slabModel n
  let _ := Θ.chartedSpace
  have := Θ.isManifold
  let _ := η.chartedSpace
  have := η.isManifold
  have me : e ∈ IsManifold.maximalAtlas K ∞ X := IsManifold.subset_maximalAtlas he
  have md : d ∈ IsManifold.maximalAtlas K ∞ N := IsManifold.subset_maximalAtlas hd
  have ee : e.MDifferentiable K K :=
    ⟨(contMDiffOn_of_mem_maximalAtlas me).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas me).mdifferentiableOn (by simp)⟩
  have dd : d.MDifferentiable K K :=
    ⟨(contMDiffOn_of_mem_maximalAtlas md).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas md).mdifferentiableOn (by simp)⟩
  have Φd : MDifferentiableAt K K Φ z := by
    have k : ContMDiffOn K K ∞ Φ W := Φs
    exact (k.contMDiffAt (Wo.mem_nhds zW)).mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt K 𝓘(ℝ, SlabSpace n) (d.extend K) (Φ z)
      ((ContinuousLinearMap.id ℝ (SlabSpace n)).comp (mfderiv K K d (Φ z))) :=
    (mfderiv_model K (d (Φ z))).comp (Φ z) (dd.mdifferentiableAt hΦz).hasMFDerivAt
  have h2 := h1.comp z Φd.hasMFDerivAt
  have h3 : HasMFDerivAt K 𝓘(ℝ, SlabSpace n) (e.extend K) z
      ((ContinuousLinearMap.id ℝ (SlabSpace n)).comp (mfderiv K K e z)) :=
    (mfderiv_model K (e z)).comp z (ee.mdifferentiableAt hz).hasMFDerivAt
  have h4 : HasMFDerivWithinAt 𝓘(ℝ, SlabSpace n) 𝓘(ℝ, SlabSpace n) Ψ (range K)
      (e.extend K z) D := dv.hasMFDerivWithinAt
  have h5 := HasMFDerivWithinAt.comp (s := univ) z h4 h3.hasMFDerivWithinAt
    (fun _ _ => mem_range_self _)
  have u := h2.mfderiv.symm.trans (eq.mfderiv_eq.trans (hasMFDerivWithinAt_univ.1 h5).mfderiv)
  have i3 := ee.mfderiv_injective hz
  intro a b h
  refine i3 (inj ?_)
  have q := congrArg (fun L => L a) u
  have q' := congrArg (fun L => L b) u
  change mfderiv K K d (Φ z) (mfderiv K K Φ z a) = D (mfderiv K K e z a) at q
  change mfderiv K K d (Φ z) (mfderiv K K Φ z b) = D (mfderiv K K e z b) at q'
  rw [← q, ← q', h]

theorem exists_local_collar_nhds (hb : (manifoldModel (n + 1)).boundary M = ∅)
    (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (α : DiffStructure (manifoldModel (n + 1)) M) (hα : α.IsSliceOf Θ 1) (y : M)
    {e : OpenPartialHomeomorph (M × unitInterval)
      (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))}
    (he : e ∈ Θ.atlas) (hy : (y, (1 : unitInterval)) ∈ e.source)
    (hf : ∀ p ∈ e.source, (spaceCoord n (e.extend (slabModel n) p) = 0 ↔ p.2 = 1) ∧
      0 < timeCoord n (e.extend (slabModel n) p))
    (Φ : M × unitInterval → M × Collaring.Time) {W : Set (M × unitInterval)} (Wo : IsOpen W)
    (yW : (y, (1 : unitInterval)) ∈ W) (Φs : Θ.SmoothOn (α.prod halfline) Φ W)
    (P1 : ∀ p : M × unitInterval, Collaring.time (Φ p).2 = 0 ↔ p.2 = 1)
    (P2 : ∀ p : M × unitInterval, p.2 = 1 → (Φ p).1 = p.1)
    (P3 : ∃ L : SlabSpace n →L[ℝ] ℝ,
      HasFDerivWithinAt (fun v => Collaring.time (Φ ((e.extend (slabModel n)).symm v)).2) L
        (range (slabModel n)) (e.extend (slabModel n) (y, 1)) ∧
      (∀ w, spaceCoord n w = 0 → L w = 0) ∧ 0 < L ((spaceFace n).axis ())) :
    ∃ V : Set (M × unitInterval), IsOpen V ∧ (y, 1) ∈ V ∧ Θ.SmoothOn (α.prod halfline) Φ V ∧
      InjOn Φ V ∧ (∀ O' ⊆ V, IsOpen O' → IsOpen (Φ '' O')) ∧
      ∀ z ∈ V, letI := Θ.chartedSpace; letI := (α.prod halfline).chartedSpace
        Injective (mfderiv (slabModel n) (slabModel n) Φ z) := by
  classical
  obtain ⟨c, hc, yc⟩ := α.cover y
  set d := c.prod (OpenPartialHomeomorph.refl Collaring.Time) with hd
  have rfl_mem : OpenPartialHomeomorph.refl Collaring.Time ∈ halfline.atlas := by
    change _ ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ Collaring.Time
    exact IsManifold.subset_maximalAtlas (by simp)
  have dm : d ∈ (α.prod halfline).atlas := prod_mem_atlas α halfline hc rfl_mem
  have keys : (let _ := α.chartedSpace; c ∈ IsManifold.maximalAtlas (manifoldModel (n + 1)) ∞ M) ∧
      (let _ := Θ.chartedSpace; e ∈ IsManifold.maximalAtlas (slabModel n) ∞ (M × unitInterval)) ∧
      (let _ := (α.prod halfline).chartedSpace
       d ∈ IsManifold.maximalAtlas (slabModel n) ∞ (M × Collaring.Time)) := by
    refine ⟨?_, ?_, ?_⟩
    · let _ := α.chartedSpace
      have := α.isManifold
      exact IsManifold.subset_maximalAtlas hc
    · let _ := Θ.chartedSpace
      have := Θ.isManifold
      exact IsManifold.subset_maximalAtlas he
    · let _ := (α.prod halfline).chartedSpace
      have := (α.prod halfline).isManifold
      exact IsManifold.subset_maximalAtlas dm
  let K := slabModel n
  let J := manifoldModel (n + 1)
  set z₀ : M × unitInterval := (y, 1) with hz₀
  set v₀ := e.extend K z₀ with hv₀
  set Ψ : SlabSpace n → SlabSpace n := fun v => d.extend K (Φ ((e.extend K).symm v)) with hΨ
  have Φc : ContinuousOn Φ W := by
    let _ := Θ.chartedSpace
    let _ := (α.prod halfline).chartedSpace
    exact ContMDiffOn.continuousOn (I := K) (I' := K) (n := ∞) Φs
  have Φz : Φ z₀ = (y, 0) := by
    refine Prod.ext (P2 z₀ rfl) ?_
    have k : Collaring.time (Φ z₀).2 = 0 := (P1 z₀).2 rfl
    change (Φ z₀).2 = 0
    rw [← Collaring.atTime_time (Φ z₀).2, k]
    exact Collaring.atTime_time (0 : Collaring.Time)
  set N : Set (M × unitInterval) := e.source ∩ (W ∩ Φ ⁻¹' d.source) with hN
  have No : IsOpen N := e.open_source.inter (Φc.isOpen_inter_preimage Wo d.open_source)
  have zN : z₀ ∈ N := by
    refine ⟨hy, yW, ?_⟩
    change Φ z₀ ∈ d.source
    rw [Φz]
    exact ⟨yc, mem_univ _⟩
  have vz : (e.extend K).symm v₀ = z₀ := e.extend_left_inv hy
  have v0r : v₀ ∈ range K := mem_range_self _
  have v0t : 0 < timeCoord n v₀ := (hf z₀ hy).2
  have v0s : spaceCoord n v₀ = 0 := (hf z₀ hy).1.2 rfl
  have pre : (e.extend K).target ∩ (e.extend K).symm ⁻¹' N ∈ 𝓝[range K] v₀ := by
    refine inter_mem (e.extend_target_mem_nhdsWithin hy) ?_
    exact mem_nhdsWithin_of_mem_nhds (e.extend_preimage_mem_nhds (I := K) hy (No.mem_nhds zN))
  obtain ⟨r0, r00, sub0⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem pre (mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const (timeCoord n).continuous).mem_nhds v0t)))
  set B0 : Set (SlabSpace n) := ball v₀ r0 ∩ range K with hB0
  have B0c : Convex ℝ B0 := (convex_ball _ _).inter convex_range_slabModel
  have B0u : UniqueDiffOn ℝ B0 := by
    have := K.uniqueDiffOn.inter (isOpen_ball (x := v₀) (ε := r0))
    rwa [inter_comm] at this
  have v0B : v₀ ∈ B0 := ⟨mem_ball_self r00, v0r⟩
  have data : ∀ v ∈ B0, v ∈ (e.extend K).target ∧ (e.extend K).symm v ∈ N ∧
      0 < timeCoord n v ∧ e.extend K ((e.extend K).symm v) = v := by
    intro v hv
    have m := sub0 hv
    exact ⟨m.1.1, m.1.2, m.2, (e.extend K).right_inv m.1.1⟩
  have Ψs : ContDiffOn ℝ ∞ Ψ B0 := by
    let _ := Θ.chartedSpace
    have := Θ.isManifold
    let _ := (α.prod halfline).chartedSpace
    have := (α.prod halfline).isManifold
    refine contMDiffOn_iff_contDiffOn.1 ?_
    have a : ContMDiffOn 𝓘(ℝ, SlabSpace n) K ∞ (e.extend K).symm B0 := by
      refine (contMDiffOn_extend_symm keys.2.1).mono fun v hv => ?_
      have m := (data v hv).1
      rwa [e.extend_target'] at m
    have b : ContMDiffOn K K ∞ Φ N := by
      have k : ContMDiffOn K K ∞ Φ W := Φs
      exact k.mono fun p hp => hp.2.1
    have c' : ContMDiffOn K 𝓘(ℝ, SlabSpace n) ∞ (d.extend K) d.source :=
      (K.contMDiff (n := ∞)).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas keys.2.2)
    exact c'.comp (b.comp a fun v hv => (data v hv).2.1) fun v hv => (data v hv).2.1.2.2
  have Ψt : ∀ v, timeCoord n (Ψ v) = Collaring.time (Φ ((e.extend K).symm v)).2 := fun v => rfl
  have faces : ∀ v ∈ B0, 0 ≤ timeCoord n (Ψ v) ∧
      (timeCoord n (Ψ v) = 0 ↔ spaceCoord n v = 0) := by
    intro v hv
    have dv := data v hv
    refine ⟨Collaring.time_nonneg _, ?_⟩
    rw [Ψt, P1, ← (hf _ dv.2.1.1).1, dv.2.2.2]
  set D := fderivWithin ℝ Ψ B0 v₀ with hD
  have Dd : HasFDerivWithinAt Ψ D B0 v₀ :=
    ((Ψs v₀ v0B).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have B0n : B0 ∈ 𝓝[range K] v₀ := by
    rw [hB0, inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ r00)
  have Dd' : HasFDerivWithinAt Ψ D (range K) v₀ := Dd.mono_of_mem_nhdsWithin B0n
  set ζ : M → M × unitInterval := fun y => (y, 1) with hζ
  set a₀ := J (c y) with ha₀
  have a0pos : 0 < a₀ 0 := interior_pos hb yc
  set gm : (Fin (n + 1) → ℝ) → SlabSpace n :=
    fun a => e.extend K (ζ (c.symm (J.symm a))) with hgm
  have back : J.symm a₀ = c y := J.left_inv _
  have gmd : DifferentiableAt ℝ gm a₀ := by
    have ζs : α.Smooth Θ ζ := hα.1
    set S : Set (ManifoldHalfSpace (n + 1)) := c.target ∩ c.symm ⁻¹' (ζ ⁻¹' e.source) with hS
    have ζc : Continuous ζ := continuous_id.prodMk continuous_const
    have So : IsOpen S := c.isOpen_inter_preimage_symm (e.open_source.preimage ζc)
    have yS : c y ∈ S := by
      refine ⟨c.map_source yc, ?_⟩
      change ζ (c.symm (c y)) ∈ e.source
      rw [c.left_inv yc]
      exact hy
    have b : ContMDiffOn J K ∞ (e ∘ ζ ∘ c.symm) S := by
      intro w hw
      have := Smooth.chartRep ζs hc he (x := c.symm w) (c.map_target hw.1) hw.2
      rw [c.right_inv hw.1] at this
      exact this.contMDiffWithinAt
    have b' := contDiffOn_model b
    have n' : J.symm ⁻¹' S ∩ range J ∈ 𝓝 a₀ := by
      refine inter_mem ?_ ?_
      · refine J.continuous_symm.continuousAt.preimage_mem_nhds ?_
        rw [back]
        exact So.mem_nhds yS
      · refine mem_of_superset ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds a0pos)
          fun w hw => ?_
        change w ∈ range (manifoldModel (n + 1))
        rw [SmoothCobordism.MorseExistence.range_manifoldModel]
        exact le_of_lt (show 0 < w 0 from hw)
    exact (b'.contDiffAt n').differentiableAt (by simp)
  have onface : ∀ v ∈ B0, spaceCoord n v = 0 →
      (Φ ((e.extend K).symm v)).1 ∈ c.source → gm ((Ψ v).1) = v := by
    intro v hv h0 _
    have dv := data v hv
    have p1 : ((e.extend K).symm v).2 = 1 := (hf _ dv.2.1.1).1.1 (by rw [dv.2.2.2]; exact h0)
    have first : (Φ ((e.extend K).symm v)).1 = ((e.extend K).symm v).1 := P2 _ p1
    have src : ((e.extend K).symm v).1 ∈ c.source := first ▸ dv.2.1.2.2.1
    change e.extend K (ζ (c.symm (J.symm (J (c (Φ ((e.extend K).symm v)).1))))) = v
    rw [J.left_inv, first, c.left_inv src]
    have pe : ζ ((e.extend K).symm v).1 = (e.extend K).symm v := Prod.ext rfl p1.symm
    rw [pe, dv.2.2.2]
  have Dinj : Injective D := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨L, Ld, Lt, La⟩ := P3
    have eqL : L = (timeCoord n).comp D := by
      have k : HasFDerivWithinAt (fun v => Collaring.time (Φ ((e.extend K).symm v)).2)
          ((timeCoord n).comp D) (range K) v₀ :=
        (timeCoord n).hasFDerivAt.comp_hasFDerivWithinAt v₀ Dd'
      exact (K.uniqueDiffOn v₀ v0r).eq Ld k
    have Lw : L w = 0 := by
      rw [eqL]
      change timeCoord n (D w) = 0
      rw [hw, map_zero]
    have a1 : spaceCoord n ((spaceFace n).axis ()) = 1 := (spaceFace n).self ()
    have w0 : spaceCoord n w = 0 := by
      have k := Lt (w - spaceCoord n w • (spaceFace n).axis ()) (by
        rw [map_sub, map_smul, a1, smul_eq_mul, mul_one, sub_self])
      rw [map_sub, map_smul, Lw, zero_sub, neg_eq_zero, smul_eq_mul] at k
      exact (mul_eq_zero.1 k).resolve_right La.ne'
    have line : HasDerivAt (fun t : ℝ => v₀ + t • w) w 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v₀
      rwa [one_smul] at this
    have lc : Tendsto (fun t : ℝ => v₀ + t • w) (𝓝 0) (𝓝 v₀) := by
      have := line.continuousAt.tendsto
      rwa [zero_smul, add_zero] at this
    have near : ∀ᶠ t : ℝ in 𝓝 0, v₀ + t • w ∈ B0 ∧ spaceCoord n (v₀ + t • w) = 0 := by
      have tpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < timeCoord n (v₀ + t • w) :=
        ((timeCoord n).continuous.continuousAt.tendsto.comp lc).eventually_const_lt v0t
      filter_upwards [lc.eventually (ball_mem_nhds v₀ r00), tpos] with t tb tt
      have s0 : spaceCoord n (v₀ + t • w) = 0 := by
        rw [map_add, map_smul, v0s, w0, smul_zero, add_zero]
      refine ⟨⟨tb, ?_⟩, s0⟩
      change v₀ + t • w ∈ range (slabModel n)
      rw [range_slabModel]
      exact ⟨s0.ge, tt.le⟩
    have lw : Tendsto (fun t : ℝ => v₀ + t • w) (𝓝 0) (𝓝[B0] v₀) :=
      tendsto_nhdsWithin_iff.2 ⟨lc, near.mono fun t ht => ht.1⟩
    have v0c : (Φ ((e.extend K).symm v₀)).1 ∈ c.source := by
      rw [vz, Φz]
      exact yc
    have Ψ0 : (Ψ v₀).1 = a₀ := by
      change J (c (Φ ((e.extend K).symm v₀)).1) = J (c y)
      rw [vz, Φz]
    have d1 : HasDerivAt (fun t : ℝ => Ψ (v₀ + t • w)) (D w) 0 := by
      have k : HasDerivWithinAt (fun t : ℝ => Ψ (v₀ + t • w)) (D w) {t | v₀ + t • w ∈ B0} 0 := by
        have Dd0 : HasFDerivWithinAt Ψ D B0 (v₀ + (0 : ℝ) • w) := by rwa [zero_smul, add_zero]
        exact HasFDerivWithinAt.comp_hasDerivWithinAt (l := Ψ) (f := fun t : ℝ => v₀ + t • w) 0
          Dd0 line.hasDerivWithinAt fun t ht => ht
      exact k.hasDerivAt (near.mono fun t ht => ht.1)
    have d2 : HasDerivAt (fun t : ℝ => gm ((Ψ (v₀ + t • w)).1))
        (fderiv ℝ gm a₀ ((D w).1)) 0 := by
      have k := gmd.hasFDerivAt
      have at0 : (Ψ (v₀ + (0 : ℝ) • w)).1 = a₀ := by rw [zero_smul, add_zero, Ψ0]
      rw [← at0] at k
      have q := k.comp_hasDerivAt (0 : ℝ) d1.fst
      rwa [at0] at q
    have d3 : HasDerivAt (fun t : ℝ => gm ((Ψ (v₀ + t • w)).1)) w 0 := by
      refine line.congr_of_eventuallyEq ?_
      have ev : ∀ᶠ t : ℝ in 𝓝 0, (Φ ((e.extend K).symm (v₀ + t • w))).1 ∈ c.source := by
        have k : ContinuousWithinAt (fun v => Φ ((e.extend K).symm v)) B0 v₀ := by
          have a : ContinuousWithinAt (e.extend K).symm B0 v₀ :=
            (e.continuousAt_extend_symm (I := K) hy |> fun h => by
              have h' : ContinuousAt (e.extend K).symm v₀ := h
              exact h'.continuousWithinAt)
          have b : ContinuousAt Φ ((e.extend K).symm v₀) := by
            rw [vz]
            exact Φc.continuousAt (Wo.mem_nhds yW)
          exact b.comp_continuousWithinAt a
        have m : ∀ᶠ v in 𝓝[B0] v₀, (Φ ((e.extend K).symm v)).1 ∈ c.source :=
          (continuous_fst.continuousAt.comp_continuousWithinAt k).preimage_mem_nhdsWithin
            (c.open_source.mem_nhds v0c)
        exact lw.eventually m
      filter_upwards [near, ev] with t ht hs
      exact onface _ ht.1 ht.2 hs
    have eq := d2.unique d3
    have first : (D w).1 = 0 := by rw [hw]; rfl
    rw [first, map_zero] at eq
    exact eq.symm
  have v0i : v₀ ∈ B0 := v0B
  obtain ⟨r1, r10, inj1⟩ := exists_injOn_of_fderivWithin B0c B0u Ψs v0B Dinj
  have Dopen : ∀ᶠ v in 𝓝[B0] v₀, Injective (fderivWithin ℝ Ψ B0 v) := by
    have cd : ContinuousOn (fderivWithin ℝ Ψ B0) B0 := Ψs.continuousOn_fderivWithin B0u (by simp)
    exact (cd v₀ v0B).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds Dinj)
  obtain ⟨r2, r20, inj2⟩ := Metric.mem_nhdsWithin_iff.1 Dopen
  set ρ := min r0 (min r1 r2) with hρ
  have ρ0 : 0 < ρ := lt_min r00 (lt_min r10 r20)
  have B1 : ∀ v ∈ ball v₀ ρ ∩ range K, v ∈ B0 := fun v hv =>
    ⟨ball_subset_ball (min_le_left _ _) hv.1, hv.2⟩
  set V : Set (M × unitInterval) := N ∩ (e.extend K) ⁻¹' ball v₀ ρ with hV
  have ec : ContinuousOn (e.extend K) e.source := by
    have := e.continuousOn_extend (I := K)
    rwa [e.extend_source] at this
  have Vo : IsOpen V := by
    have k : ContinuousOn (e.extend K) N := ec.mono inter_subset_left
    exact k.isOpen_inter_preimage No isOpen_ball
  have zV : z₀ ∈ V := ⟨zN, mem_ball_self ρ0⟩
  have vdata : ∀ z ∈ V, e.extend K z ∈ ball v₀ ρ ∩ range K ∧ (e.extend K).symm (e.extend K z) = z ∧
      Ψ (e.extend K z) = d.extend K (Φ z) := by
    intro z hz
    have l : (e.extend K).symm (e.extend K z) = z := e.extend_left_inv hz.1.1
    exact ⟨⟨hz.2, mem_range_self _⟩, l, by rw [hΨ]; exact congrArg (d.extend K ∘ Φ) l⟩
  refine ⟨V, Vo, zV, ?_, ?_, ?_, ?_⟩
  · let _ := Θ.chartedSpace
    let _ := (α.prod halfline).chartedSpace
    have k : ContMDiffOn K K ∞ Φ W := Φs
    exact k.mono fun p hp => hp.1.2.1
  · intro a ha b hb' eq
    have va := vdata a ha
    have vb := vdata b hb'
    have m : ∀ v ∈ ball v₀ ρ ∩ range K, v ∈ ball v₀ r1 ∩ B0 := fun v hv =>
      ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hv.1, B1 v hv⟩
    have q := inj1 (m _ va.1) (m _ vb.1) (by rw [va.2.2, vb.2.2, eq])
    rw [← va.2.1, ← vb.2.1, q]
  · intro O' sub Oo
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have zV' := sub hz
    have vz' := vdata z zV'
    set v := e.extend K z with hv
    have img : e.extend K '' O' ∈ 𝓝[range K] v := by
      rw [← e.map_extend_nhds (I := K) zV'.1.1]
      exact image_mem_map (Oo.mem_nhds hz)
    obtain ⟨s, s0, ssub⟩ := Metric.mem_nhdsWithin_iff.1 img
    have vt : 0 < timeCoord n v := (data v (B1 v vz'.1)).2.2.1
    set S : Finset Unit := if spaceCoord n v = 0 then {()} else ∅ with hS
    set O2 : Set (SlabSpace n) := ball v s ∩ ball v₀ ρ ∩ {u | 0 < timeCoord n u} ∩
      {u | spaceCoord n v = 0 ∨ 0 < spaceCoord n u} with hO2
    have O2o : IsOpen O2 := by
      refine ((isOpen_ball.inter isOpen_ball).inter
        (isOpen_lt continuous_const (timeCoord n).continuous)).inter ?_
      by_cases h : spaceCoord n v = 0
      · have e' : {u : SlabSpace n | spaceCoord n v = 0 ∨ 0 < spaceCoord n u} = univ :=
          eq_univ_of_forall fun u => Or.inl h
        rw [e']
        exact isOpen_univ
      · have e' : {u : SlabSpace n | spaceCoord n v = 0 ∨ 0 < spaceCoord n u}
            = {u | 0 < spaceCoord n u} := by
          ext u
          exact ⟨fun k => k.resolve_left h, fun k => Or.inr k⟩
        rw [e']
        exact isOpen_lt continuous_const (spaceCoord n).continuous
    have vs : 0 ≤ spaceCoord n v := by
      have m := vz'.1.2
      change v ∈ range (slabModel n) at m
      rw [range_slabModel] at m
      exact m.1
    have vO : v ∈ O2 := by
      refine ⟨⟨⟨mem_ball_self s0, vz'.1.1⟩, vt⟩, ?_⟩
      rcases vs.lt_or_eq with h | h
      · exact Or.inr h
      · exact Or.inl h.symm
    have sub2 : ∀ u ∈ O2 ∩ (spaceFace n).corner S, u ∈ ball v₀ ρ ∩ range K ∧ u ∈ ball v s := by
      intro u hu
      refine ⟨⟨hu.1.1.1.2, ?_⟩, hu.1.1.1.1⟩
      change u ∈ range (slabModel n)
      rw [range_slabModel]
      refine ⟨?_, le_of_lt hu.1.1.2⟩
      by_cases h : spaceCoord n v = 0
      · exact hu.2 () (by rw [hS, ite_eq_left h]; exact Finset.mem_singleton_self _)
      · exact le_of_lt (hu.1.2.resolve_left h)
    have O2B : ∀ u ∈ O2 ∩ (spaceFace n).corner S, u ∈ B0 := fun u hu => B1 u (sub2 u hu).1
    have key := Faces.image_mem_nhdsWithin (spaceFace n) (timeFace n) rfl S Ψ O2o vO
      (fun i hi => by
        by_cases h : spaceCoord n v = 0
        · exact h
        · rw [hS, ite_eq_right h] at hi
          exact absurd hi (Finset.notMem_empty _))
      (Ψs.continuousOn.mono O2B)
      (fun a ha b hb' eq => by
        have m : ∀ u ∈ O2 ∩ (spaceFace n).corner S, u ∈ ball v₀ r1 ∩ B0 := fun u hu =>
          ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (sub2 u hu).1.1, O2B u hu⟩
        exact inj1 (m a ha) (m b hb') eq)
      (fun u hu i _ => faces u (O2B u hu))
    have le : range K ⊆ (timeFace n).corner S := by
      intro u hu i _
      change u ∈ range (slabModel n) at hu
      rw [range_slabModel] at hu
      exact hu.2
    have key' : Ψ '' (O2 ∩ (spaceFace n).corner S) ∈ 𝓝[range K] (Ψ v) :=
      nhdsWithin_mono _ le key
    have dz : Φ z ∈ d.source := zV'.1.2.2
    have Ψv : Ψ v = d.extend K (Φ z) := vz'.2.2
    rw [← d.map_extend_symm_nhdsWithin_range (I := K) dz]
    refine mem_map.2 (mem_of_superset (?_ : Ψ '' (O2 ∩ (spaceFace n).corner S) ∈ 𝓝[range K]
      (d.extend K (Φ z))) ?_)
    · rwa [← Ψv]
    rintro _ ⟨u, hu, rfl⟩
    have m := sub2 u hu
    obtain ⟨z', hz', ez⟩ := ssub ⟨m.2, m.1.2⟩
    have z'V := sub hz'
    have q := (vdata z' z'V).2.2
    rw [ez] at q
    refine ⟨z', hz', ?_⟩
    rw [q, d.extend_left_inv z'V.1.2.2]
  · intro z hz
    have vz' := vdata z hz
    set v := e.extend K z with hv
    have vB := B1 v vz'.1
    have inj : Injective (fderivWithin ℝ Ψ B0 v) :=
      inj2 ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) vz'.1.1, vB⟩
    have vn : B0 ∈ 𝓝[range K] v := by
      have b : ball v₀ r0 ∈ 𝓝 v :=
        isOpen_ball.mem_nhds (ball_subset_ball (min_le_left _ _) vz'.1.1)
      rw [hB0, inter_comm]
      exact inter_mem_nhdsWithin _ b
    have dv : HasFDerivWithinAt Ψ (fderivWithin ℝ Ψ B0 v) (range K) v :=
      (((Ψs v vB).differentiableWithinAt (by simp)).hasFDerivWithinAt).mono_of_mem_nhdsWithin vn
    have eq : (d.extend K ∘ Φ) =ᶠ[𝓝 z] (Ψ ∘ e.extend K) := by
      filter_upwards [Vo.mem_nhds hz] with w hw
      exact (vdata w hw).2.2.symm
    exact injective_mfderiv_of_charts Θ (α.prod halfline) Φ he dm hz.1.1 hz.1.2.2 Wo Φs hz.1.2.1
      Ψ dv inj eq

theorem exists_face_collar [SigmaCompactSpace M]
    (hb : (manifoldModel (n + 1)).boundary M = ∅)
    (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ∅ interval.boundary)
    (α : DiffStructure (manifoldModel (n + 1)) M) (hα : α.IsSliceOf Θ 1)
    (P : Opens (M × unitInterval)) (eP : Θ.restrict P = (α.prod interval).restrict P)
    {C : Set M} (hC : IsClosed C) (hCP : C ×ˢ ({1} : Set unitInterval) ⊆ (P : Set (M × unitInterval))) :
    ∃ (f : M × Collaring.Time → M × unitInterval) (U : Set (M × Collaring.Time)), IsOpen U ∧
      (∀ x, (x, Collaring.atTime 0) ∈ U) ∧ IsOpenEmbedding (U.domRestrict f) ∧
      (∀ x, f (x, Collaring.atTime 0) = (x, 1)) ∧ (α.prod halfline).SmoothOn Θ f U ∧
      IsOpen (f '' U) ∧ (∃ g : M × unitInterval → M × Collaring.Time,
        Θ.SmoothOn (α.prod halfline) g (f '' U) ∧ ∀ p ∈ U, g (f p) = p) ∧
      ∀ x ∈ C, ∀ᶠ p in 𝓝 (x, Collaring.atTime 0), f p = (p.1, flipTime p.2) := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hM =>
    refine ⟨fun p => (hM.false p.1).elim, ∅, isOpen_empty, fun x => (hM.false x).elim, ?_,
      fun x => (hM.false x).elim, ?_, ?_, ⟨fun p => (hM.false p.1).elim, ?_,
      fun p hp => hp.elim⟩, fun x => (hM.false x).elim⟩
    · exact IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_of_const fun a _ => a.2.elim) (fun a _ _ => a.2.elim) (fun s _ => by
          have : s = ∅ := eq_empty_of_forall_notMem fun a _ => a.2.elim
          rw [this, image_empty]
          exact isOpen_empty)
    · let _ := (α.prod halfline).chartedSpace
      let _ := Θ.chartedSpace
      exact fun x hx => hx.elim
    · rw [image_empty]
      exact isOpen_empty
    · let _ := (α.prod halfline).chartedSpace
      let _ := Θ.chartedSpace
      rw [image_empty]
      exact fun x hx => hx.elim
  | inr hM =>
  have cov : ∀ x : M, ∃ e ∈ α.atlas, x ∈ e.source ∧ e x ∈ (interiorModel n).source := by
    intro x
    obtain ⟨e, he, hx⟩ := α.cover x
    exact ⟨e, he, hx, interior_pos hb hx⟩
  set α' := α.transport (interiorModel n) cov with hα'
  have : SecondCountableTopology (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace (n + 1)) M
  obtain ⟨q, emb, Wρ, ρr, es, Wo, eW, ρs, ρe⟩ :
      ∃ (q : ℕ) (emb : M → EuclideanSpace ℝ (Fin q)) (Wρ : Set (EuclideanSpace ℝ (Fin q)))
        (ρr : EuclideanSpace ℝ (Fin q) → M),
        α.Smooth (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))) emb ∧
        IsOpen Wρ ∧ range emb ⊆ Wρ ∧
        (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))).SmoothOn α ρr Wρ
        ∧ ∀ x, ρr (emb x) = x := by
    have back := (smooth_transport α (interiorModel n) cov).2
    have forth := (smooth_transport α (interiorModel n) cov).1
    rw [← hα'] at back forth
    let _ : ChartedSpace (Fin (n + 1) → ℝ) M := α'.chartedSpace
    have : IsManifold (SmoothCobordism.closedModel (n + 1)) ∞ M := α'.isManifold
    obtain ⟨q, emb, es, inv⟩ := Collaring.exists_embedding_with_local_inverses (n := n + 1)
      (B := M)
    obtain ⟨Wρ, ρr, Wo, eW, ρs, ρe⟩ := Collaring.exists_retraction_of_local_inverses es inv
    set τ := ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)) with hτ
    have a : α'.Smooth τ emb := by
      refine (smooth_vector_iff α' emb).2 ?_
      exact es
    have b : τ.SmoothOn α' ρr Wρ := by
      refine (smoothOn_iff_restrict τ α' ρr ⟨Wρ, Wo⟩).2 ?_
      have v : (τ.restrict ⟨Wρ, Wo⟩).Smooth τ Subtype.val :=
        τ.smooth_comap Wo.isOpenEmbedding_subtypeVal
      have v' := (smooth_vector_iff (τ.restrict ⟨Wρ, Wo⟩) _).1 v
      let _ := (τ.restrict ⟨Wρ, Wo⟩).chartedSpace
      change ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
        (ρr ∘ (Subtype.val : (⟨Wρ, Wo⟩ : Opens _) → _))
      exact ρs.comp_contMDiff v' fun y => y.2
    refine ⟨q, emb, Wρ, ρr, a.comp forth, Wo, eW, ?_, ρe⟩
    have c : α'.SmoothOn α id univ := Smooth.smoothOn back univ
    exact SmoothOn.trans (γ := α) (g := id) b c (mapsTo_univ _ _)
  have c1 : IsClosed (C ×ˢ ({1} : Set unitInterval)) := hC.prod isClosed_singleton
  obtain ⟨O, Oo, CO, OP⟩ := normal_exists_closure_subset c1 P.isOpen hCP
  have tcont : Continuous fun p : M × unitInterval => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  choose E Eat E1 Ef using exists_face_chart hb Θ hc
  set ζ : M → M × unitInterval := fun y => (y, 1) with hζ
  have tP : Θ.SmoothOn Windowblind.lineStructure (fun p => 1 - (p.2 : ℝ)) P := by
    have a : Θ.SmoothOn (α.prod interval) id P := smoothOn_id_of_restrict_eq eP
    have b : (α.prod interval).Smooth Windowblind.lineStructure fun p => 1 - (p.2 : ℝ) := by
      have k := smooth_interval_val.comp (smooth_snd α interval)
      refine (smooth_vector_iff _ _).2 ?_
      have k' := (smooth_vector_iff _ _).1 k
      let _ := (α.prod interval).chartedSpace
      exact contMDiff_const.sub k'
    have c : (α.prod interval).SmoothOn Windowblind.lineStructure
        (fun p => 1 - (p.2 : ℝ)) univ := Smooth.smoothOn b univ
    exact SmoothOn.trans (f := id) (g := fun p : M × unitInterval => 1 - (p.2 : ℝ)) a c
      (mapsTo_univ _ _)
  have section_ : ∀ y : M, ∃ V : Set (M × unitInterval), IsOpen V ∧ (y, 1) ∈ V ∧
      ∃ π : M × unitInterval → M, Θ.SmoothOn α π V ∧ ∀ p ∈ V, p.2 = 1 → π p = p.1 :=
    fun y => exists_face_section hb Θ α hα y (Eat y) (E1 y) (Ef y)
  obtain ⟨rt, rts, rtv⟩ : ∃ g : M × unitInterval → EuclideanSpace ℝ (Fin q),
      Θ.Smooth (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))) g ∧
      ∀ p, p.2 = 1 ∨ p ∈ closure O → g p = emb p.1 := by
    let _ := Θ.chartedSpace
    have := Θ.isManifold
    obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (slabModel n)
      (M := M × unitInterval) (n := (⊤ : ℕ∞)) (F := EuclideanSpace ℝ (Fin q))
      (t := fun p => {v | p.2 = 1 ∨ p ∈ closure O → v = emb p.1})
      (fun p => by
        by_cases h : p.2 = 1 ∨ p ∈ closure O
        · have e : {v : EuclideanSpace ℝ (Fin q) | p.2 = 1 ∨ p ∈ closure O → v = emb p.1}
              = {emb p.1} := by
            ext v
            exact ⟨fun k => k h, fun k _ => k⟩
          rw [e]
          exact convex_singleton _
        · have e : {v : EuclideanSpace ℝ (Fin q) | p.2 = 1 ∨ p ∈ closure O → v = emb p.1}
              = univ := eq_univ_of_forall fun v k => (h k).elim
          rw [e]
          exact convex_univ)
      (fun p => by
        by_cases hp : p ∈ P
        · refine ⟨P, P.isOpen.mem_nhds hp, fun y => emb y.1, ?_, fun y _ _ => rfl⟩
          have a : Θ.SmoothOn (α.prod interval) id P := smoothOn_id_of_restrict_eq eP
          have b := es.comp (smooth_fst α interval)
          have c : (α.prod interval).SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q))
              (EuclideanSpace ℝ (Fin q))) (emb ∘ Prod.fst) univ := Smooth.smoothOn b univ
          exact contMDiffOn_vector_of_smoothOn Θ _ _ P.isOpen (SmoothOn.trans (f := id)
            (g := emb ∘ Prod.fst) a c (mapsTo_univ _ _))
        have pO : p ∉ closure O := fun k => hp (OP k)
        by_cases h1 : p.2 = 1
        · obtain ⟨V, Vo, yV, π, πs, πe⟩ := section_ p.1
          have pe : p = (p.1, 1) := Prod.ext rfl h1
          refine ⟨V ∩ (closure O)ᶜ, (Vo.inter isClosed_closure.isOpen_compl).mem_nhds
            ⟨pe.symm ▸ yV, pO⟩, fun y => emb (π y), ?_, fun y hy k => ?_⟩
          · have c : α.SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q))
                (EuclideanSpace ℝ (Fin q))) emb univ := Smooth.smoothOn es univ
            exact contMDiffOn_vector_of_smoothOn Θ _ _
              (Vo.inter isClosed_closure.isOpen_compl) (SmoothOn.trans (f := π) (g := emb)
              (πs.restrictSet inter_subset_left) c (mapsTo_univ _ _))
          · rcases k with k | k
            · change emb (π y) = emb y.1
              rw [πe y hy.1 k]
            · exact (hy.2 k).elim
        refine ⟨{y | (y.2 : ℝ) < 1} ∩ (closure O)ᶜ,
          ((isOpen_lt tcont continuous_const).inter isClosed_closure.isOpen_compl).mem_nhds
            ⟨lt_of_le_of_ne p.2.2.2 fun k => h1 (Subtype.ext k), pO⟩,
          fun _ => 0, contMDiffOn_const, fun y hy k => ?_⟩
        rcases k with k | k
        · have := hy.1
          change (y.2 : ℝ) < 1 at this
          rw [k] at this
          exact absurd this (lt_irrefl _)
        · exact (hy.2 k).elim)
    exact ⟨g, (smooth_vector_iff Θ _).2 g.contMDiff, hg⟩
  let Ob : M ⊕ Bool → Set (M × unitInterval) := Sum.elim (fun y => (E y).source ∩ (closure O)ᶜ)
    (fun b => cond b ({p | (p.2 : ℝ) < 1} ∩ (closure O)ᶜ) P)
  let k : M ⊕ Bool → M × unitInterval → ℝ := Sum.elim
    (fun y p => spaceCoord n ((E y).extend (slabModel n) p))
    (fun b p => cond b 1 (1 - (p.2 : ℝ)))
  have Obo : ∀ i, IsOpen (Ob i) := by
    rintro (y | b)
    · exact (E y).open_source.inter isClosed_closure.isOpen_compl
    cases b
    · exact P.isOpen
    · exact (isOpen_lt tcont continuous_const).inter isClosed_closure.isOpen_compl
  have Obc : univ ⊆ ⋃ i, Ob i := by
    intro p _
    by_cases hp : p ∈ closure O
    · exact mem_iUnion.2 ⟨.inr false, OP hp⟩
    by_cases h1 : p.2 = 1
    · have pe : p = (p.1, 1) := Prod.ext rfl h1
      refine mem_iUnion.2 ⟨.inl p.1, ?_, hp⟩
      have m := E1 p.1
      rwa [← pe] at m
    exact mem_iUnion.2 ⟨.inr true,
      lt_of_le_of_ne p.2.2.2 fun j => h1 (Subtype.ext j), hp⟩
  have kpos : ∀ i p, p ∈ Ob i → 0 ≤ k i p ∧ (k i p = 0 ↔ p.2 = 1) := by
    rintro (y | b) p hp
    · have m := mem_range_self (f := slabModel n) (E y p)
      rw [range_slabModel] at m
      exact ⟨m.1, (Ef y p hp.1).1⟩
    cases b
    · change 0 ≤ 1 - (p.2 : ℝ) ∧ (1 - (p.2 : ℝ) = 0 ↔ p.2 = 1)
      refine ⟨sub_nonneg.2 p.2.2.2, ⟨fun h => Subtype.ext (by
        change (p.2 : ℝ) = 1
        linarith), fun h => by rw [h]; exact sub_self _⟩⟩
    · change 0 ≤ (1 : ℝ) ∧ ((1 : ℝ) = 0 ↔ p.2 = 1)
      refine ⟨zero_le_one, ⟨fun h => (one_ne_zero h).elim, fun h => ?_⟩⟩
      have := hp.1
      change (p.2 : ℝ) < 1 at this
      rw [h] at this
      exact absurd this (lt_irrefl _)
  obtain ⟨ρ, ρsub, hf, hfs, hfsum⟩ : ∃ (ρ : M × unitInterval → M ⊕ Bool → ℝ)
      (_ : ∀ i p, ρ p i ≠ 0 → p ∈ Ob i) (hf : M × unitInterval → ℝ),
      Θ.Smooth Windowblind.lineStructure hf ∧
      ((∀ p, hf p = ∑ᶠ i, ρ p i * k i p) ∧ (∀ p i, 0 ≤ ρ p i) ∧ (∀ p, ∑ᶠ i, ρ p i = 1) ∧
        (∀ p, (support (ρ p)).Finite) ∧
        ∀ z : M × unitInterval, ∃ s : Finset (M ⊕ Bool), (∀ i ∈ s, z ∈ Ob i) ∧
          (∀ᶠ p in 𝓝 z, (∀ i ∉ s, ρ p i = 0) ∧ (∀ i ∈ s, p ∈ Ob i)) ∧
          ∀ i ∈ s, letI := Θ.chartedSpace
            ContMDiffAt (slabModel n) 𝓘(ℝ, ℝ) ∞ (fun p => ρ p i) z) := by
    let _ := Θ.chartedSpace
    have := Θ.isManifold
    obtain ⟨σρ, hsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (slabModel n)
      (M := M × unitInterval) isClosed_univ Ob Obo Obc
    have ks : ∀ i, ∀ p ∈ Ob i, ContMDiffAt (slabModel n) 𝓘(ℝ, ℝ) ∞ (k i) p := by
      rintro (y | b) p hp
      · have me : E y ∈ IsManifold.maximalAtlas (slabModel n) ∞ (M × unitInterval) :=
          IsManifold.subset_maximalAtlas (Eat y)
        have a : ContMDiffAt (slabModel n) 𝓘(ℝ, SlabSpace n) ∞
            ((E y).extend (slabModel n)) p :=
          (slabModel n).contMDiff.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas me hp.1)
        exact ((spaceCoord n).contDiff.contMDiff.contMDiffAt).comp p a
      cases b
      · have b : ContMDiffOn (slabModel n) 𝓘(ℝ, ℝ) ∞
            (fun p : M × unitInterval => 1 - (p.2 : ℝ)) P :=
          contMDiffOn_vector_of_smoothOn Θ _ _ P.isOpen tP
        exact b.contMDiffAt (P.isOpen.mem_nhds hp)
      · exact contMDiffAt_const
    refine ⟨fun p i => σρ i p, fun i p h => hsub i (subset_tsupport _ h),
      fun p => ∑ᶠ i, σρ i p • k i p, ?_, fun p => rfl, fun p i => σρ.nonneg i p,
      fun p => σρ.sum_eq_one (mem_univ p), fun p => ?_, fun z => ?_⟩
    · refine (smooth_vector_iff Θ _).2 ?_
      exact σρ.contMDiff_finsum_smul fun i x hx => ks i x (hsub i hx)
    · exact σρ.locallyFinite.point_finite p
    · refine ⟨σρ.fintsupport z, fun i hi => ?_, ?_, fun i _ => ?_⟩
      · exact hsub i ((σρ.mem_fintsupport_iff z i).1 hi)
      · have a := σρ.eventually_finsupport_subset z
        have b : ∀ᶠ p in 𝓝 z, ∀ i ∈ σρ.fintsupport z, p ∈ Ob i := by
          refine (eventually_all_finset _).2 fun i hi => ?_
          exact (Obo i).mem_nhds (hsub i ((σρ.mem_fintsupport_iff z i).1 hi))
        filter_upwards [a, b] with p ha hb'
        refine ⟨fun i hi => ?_, hb'⟩
        by_contra h
        exact hi (ha ((σρ.mem_finsupport p).2 h))
      · exact ((σρ i).contMDiff.of_le le_rfl).contMDiffAt
  obtain ⟨hsum, ρ0, ρ1, ρfin, ρloc⟩ := hfsum
  have term0 : ∀ p i, p.2 = 1 → ρ p i * k i p = 0 := by
    intro p i h
    by_cases hr : ρ p i = 0
    · rw [hr, zero_mul]
    rw [(kpos i p (ρsub i p hr)).2.2 h, mul_zero]
  have hface : ∀ p : M × unitInterval, p.2 = 1 → hf p = 0 := by
    intro p h
    rw [hsum]
    exact finsum_eq_zero_of_forall_eq_zero fun i => term0 p i h
  have hnonneg : ∀ p, 0 ≤ hf p := by
    intro p
    rw [hsum]
    refine finsum_nonneg fun i => ?_
    by_cases hr : ρ p i = 0
    · rw [hr, zero_mul]
    exact mul_nonneg (ρ0 p i) (kpos i p (ρsub i p hr)).1
  have hpos : ∀ p : M × unitInterval, p.2 ≠ 1 → 0 < hf p := by
    intro p h
    rw [hsum]
    obtain ⟨i, hi⟩ : ∃ i, ρ p i ≠ 0 := by
      by_contra c
      push Not at c
      have := ρ1 p
      rw [finsum_eq_zero_of_forall_eq_zero c] at this
      exact zero_ne_one this
    have m := kpos i p (ρsub i p hi)
    have t : 0 < ρ p i * k i p := mul_pos (lt_of_le_of_ne (ρ0 p i) (Ne.symm hi))
      (lt_of_le_of_ne m.1 fun c => h (m.2.1 c.symm))
    have fin : (support fun j => ρ p j * k j p).Finite :=
      (ρfin p).subset fun j hj => left_ne_zero_of_mul hj
    refine lt_of_lt_of_le t (single_le_finsum i fin fun j => ?_)
    by_cases hr : ρ p j = 0
    · rw [hr, zero_mul]
    exact mul_nonneg (ρ0 p j) (kpos j p (ρsub j p hr)).1
  have hO : ∀ p ∈ closure O, hf p = 1 - (p.2 : ℝ) := by
    intro p hp
    have only : ∀ i, ρ p i ≠ 0 → i = .inr false := by
      intro i hi
      have m := ρsub i p hi
      rcases i with y | b
      · exact (m.2 hp).elim
      cases b
      · rfl
      · exact (m.2 hp).elim
    have one : ρ p (.inr false) = 1 := by
      have := ρ1 p
      rwa [finsum_eq_single _ (Sum.inr false) fun i hi => by
        by_contra c
        exact hi (only i c)] at this
    rw [hsum, finsum_eq_single _ (Sum.inr false) fun i hi => by
      by_cases c : ρ p i = 0
      · rw [c, zero_mul]
      exact (hi (only i c)).elim, one, one_mul]
    rfl
  set r : M × unitInterval → M := fun p => ρr (rt p) with hr
  set Φ : M × unitInterval → M × Collaring.Time := fun p => (r p, Collaring.atTime (hf p)) with hΦ
  set W : Set (M × unitInterval) := rt ⁻¹' Wρ with hW
  have Wopen : IsOpen W := Wo.preimage rts.continuous
  have rface : ∀ p : M × unitInterval, p.2 = 1 ∨ p ∈ closure O → p ∈ W ∧ r p = p.1 := by
    intro p hp
    have e := rtv p hp
    refine ⟨?_, ?_⟩
    · change rt p ∈ Wρ
      rw [e]
      exact eW (mem_range_self _)
    · change ρr (rt p) = p.1
      rw [e, ρe]
  have rs : Θ.SmoothOn α r W := by
    have a : Θ.SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin q))) rt W := Smooth.smoothOn rts W
    exact SmoothOn.trans a ρs fun p hp => hp
  have hs' : Θ.Smooth halfline fun p => Collaring.atTime (hf p) := by
    refine smooth_into_charted ?_
    have a := (smooth_vector_iff Θ _).1 hfs
    let _ := Θ.chartedSpace
    exact Collaring.contMDiffOn_atTime.comp_contMDiff a hnonneg
  have Φs : Θ.SmoothOn (α.prod halfline) Φ W := by
    refine (smoothOn_iff_restrict Θ _ Φ ⟨W, Wopen⟩).2 ?_
    have a := (smoothOn_iff_restrict Θ α r ⟨W, Wopen⟩).1 rs
    have v : (Θ.restrict ⟨W, Wopen⟩).Smooth Θ Subtype.val :=
      Θ.smooth_comap Wopen.isOpenEmbedding_subtypeVal
    exact a.prodMk (hs'.comp v)
  have Φζ : ∀ y, Φ (ζ y) = (y, 0) := by
    intro y
    refine Prod.ext (rface (ζ y) (Or.inl rfl)).2 ?_
    change Collaring.atTime (hf (ζ y)) = 0
    rw [hface _ rfl]
    exact Collaring.atTime_time (0 : Collaring.Time)
  have loc : ∀ y, ∃ V : Set (M × unitInterval), IsOpen V ∧ ζ y ∈ V ∧
      Θ.SmoothOn (α.prod halfline) Φ V ∧ InjOn Φ V ∧
      (∀ O' ⊆ V, IsOpen O' → IsOpen (Φ '' O')) ∧
      ∀ z ∈ V, letI := Θ.chartedSpace; letI := (α.prod halfline).chartedSpace
        Injective (mfderiv (slabModel n) (slabModel n) Φ z) := by
    intro y
    refine exists_local_collar_nhds hb Θ α hα y (Eat y) (E1 y) (Ef y) Φ Wopen
      (rface (ζ y) (Or.inl rfl)).1 Φs (fun p => ?_) (fun p hp => ?_) ?_
    · have t : Collaring.time (Φ p).2 = hf p := Collaring.time_atTime_of_nonneg (hnonneg p)
      rw [t]
      refine ⟨fun h => ?_, fun h => hface p h⟩
      by_contra k
      exact (hpos p k).ne' h
    · exact (rface p (Or.inl hp)).2
    let z₀ : M × unitInterval := (y, 1)
    let e := E y
    let K := slabModel n
    let v₀ := e.extend K z₀
    have e0 : (e.extend K).symm v₀ = z₀ := e.extend_left_inv (E1 y)
    have H : (fun v => Collaring.time (Φ ((e.extend K).symm v)).2)
        = fun v => hf ((e.extend K).symm v) :=
      funext fun v => Collaring.time_atTime_of_nonneg (hnonneg _)
    rw [H]
    obtain ⟨s, sz, sn, sd⟩ := ρloc z₀
    have keys : (let _ := Θ.chartedSpace; e ∈ IsManifold.maximalAtlas K ∞ (M × unitInterval)) := by
      let _ := Θ.chartedSpace
      have := Θ.isManifold
      exact IsManifold.subset_maximalAtlas (Eat y)
    have vr : v₀ ∈ range K := mem_range_self _
    have symmc : ContinuousWithinAt (e.extend K).symm (range K) v₀ :=
      (e.continuousAt_extend_symm (I := K) (E1 y)).continuousWithinAt
    have tn : Tendsto (e.extend K).symm (𝓝[range K] v₀) (𝓝 z₀) := by
      have k := symmc.tendsto
      rwa [e0] at k
    have rd : ∀ i ∈ s, DifferentiableWithinAt ℝ (fun v => ρ ((e.extend K).symm v) i)
        (range K) v₀ := by
      intro i hi
      let _ := Θ.chartedSpace
      have := Θ.isManifold
      have a : ContMDiffWithinAt 𝓘(ℝ, SlabSpace n) K ∞ (e.extend K).symm (range K) v₀ := by
        have b := contMDiffOn_extend_symm (I := K) (n := ∞) keys
        have m : v₀ ∈ K '' e.target := ⟨e z₀, e.map_source (E1 y), rfl⟩
        have o : K '' e.target ∈ 𝓝[range K] v₀ := by
          rw [← e.extend_target']
          exact e.extend_target_mem_nhdsWithin (E1 y)
        exact (b v₀ m).mono_of_mem_nhdsWithin o
      have c : ContMDiffAt K 𝓘(ℝ, ℝ) ∞ (fun p => ρ p i) ((e.extend K).symm v₀) := by
        rw [e0]
        exact sd i hi
      have d := c.comp_contMDiffWithinAt v₀ a
      exact (contMDiffWithinAt_iff_contDiffWithinAt.1 d).differentiableWithinAt (by simp)
    have each : ∀ i ∈ s, ∃ L : SlabSpace n →L[ℝ] ℝ,
        HasFDerivWithinAt (fun v => k i ((e.extend K).symm v)) L (range K) v₀ ∧
        (∀ w, spaceCoord n w = 0 → L w = 0) ∧ 0 < L ((spaceFace n).axis ()) := by
      intro i hi
      have zi := sz i hi
      obtain ⟨d, dA, zd, κ, κ0, κp, fc, keq⟩ : ∃ d ∈ Θ.atlas, z₀ ∈ d.source ∧
          ∃ κ : SlabSpace n →L[ℝ] ℝ, κ ≠ 0 ∧ (∀ v ∈ range K, 0 ≤ κ v) ∧
          (∀ p ∈ e.source, p ∈ d.source → spaceCoord n (e.extend K p) = 0 →
            κ (d.extend K p) = 0) ∧ ∀ p ∈ d.source, k i p = κ (d.extend K p) := by
        rcases i with y' | b
        · refine ⟨E y', Eat y', zi.1, spaceCoord n, fun c => ?_, fun v hv => ?_,
            fun p hp hp' h => ?_, fun p _ => rfl⟩
          · have a1 : spaceCoord n ((spaceFace n).axis ()) = 1 := (spaceFace n).self ()
            rw [c] at a1
            exact zero_ne_one a1
          · change v ∈ range (slabModel n) at hv
            rw [range_slabModel] at hv
            exact hv.1
          · exact ((Ef y' p hp').1).2 (((Ef y p hp).1).1 h)
        cases b
        · obtain ⟨a, ha, ya⟩ := α.cover y
          have right : IccRightChart (0 : ℝ) 1 ∈ interval.atlas := by
            change _ ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ unitInterval
            refine IsManifold.subset_maximalAtlas ?_
            have h := chart_mem_atlas (EuclideanHalfSpace 1) (1 : unitInterval)
            have q : chartAt (EuclideanHalfSpace 1) (1 : unitInterval) = IccRightChart 0 1 := by
              rw [Icc_chartedSpaceChartAt]
              exact ite_eq_right (show ¬((1 : unitInterval) : ℝ) < 1 by norm_num)
            rwa [q] at h
          set S : Set (M × unitInterval) := P ∩ {p | (1 / 2 : ℝ) < p.2} with hS
          have So : IsOpen S := P.isOpen.inter (isOpen_lt continuous_const tcont)
          set d := (a.prod (IccRightChart (0 : ℝ) 1)).restr S with hd
          have dm : d ∈ (α.prod interval).atlas :=
            restr_mem_atlas _ (prod_mem_atlas α interval ha right) So
          have src : d.source = (a.prod (IccRightChart (0 : ℝ) 1)).source ∩ S :=
            OpenPartialHomeomorph.restr_source' _ _ So
          have dΘ : d ∈ Θ.atlas := by
            refine mem_atlas_of_restrict_eq eP dm ?_
            rw [src]
            exact fun p hp => hp.2.1
          have zP : z₀ ∈ (P : Set (M × unitInterval)) := zi
          have zd : z₀ ∈ d.source := by
            rw [src]
            refine ⟨⟨ya, ?_⟩, zP, show (1 / 2 : ℝ) < 1 by norm_num⟩
            change (0 : ℝ) < 1
            exact zero_lt_one
          have val : ∀ p ∈ d.source, timeCoord n (d.extend K p) = 1 - (p.2 : ℝ) := by
            intro p _
            change (IccRightChart (0 : ℝ) 1 p.2).1 0 = 1 - (p.2 : ℝ)
            rfl
          refine ⟨d, dΘ, zd, timeCoord n, fun c => ?_, fun v hv => ?_, fun p hp hp' h => ?_,
            fun p hp => ?_⟩
          · have a1 : timeCoord n ((timeFace n).axis ()) = 1 := (timeFace n).self ()
            rw [c] at a1
            exact zero_ne_one a1
          · change v ∈ range (slabModel n) at hv
            rw [range_slabModel] at hv
            exact hv.2
          · rw [val p hp', ((Ef y p hp).1).1 h]
            exact sub_self _
          · rw [val p hp]
            rfl
        · have := zi.1
          change ((1 : unitInterval) : ℝ) < 1 at this
          exact absurd this (lt_irrefl _)
      obtain ⟨L, Ld, Lt, La⟩ := derivative_pos Θ (Eat y) dA (E1 y) zd κ κ0 κp fc
        ((Ef y z₀ (E1 y)).1.2 rfl)
      refine ⟨L, Ld.congr_of_eventuallyEq ?_ ?_, Lt, La⟩
      · filter_upwards [tn.eventually (d.open_source.mem_nhds zd)] with v hv
        exact keq _ hv
      · change k i ((e.extend K).symm v₀) = κ (d.extend K ((e.extend K).symm v₀))
        rw [e0]
        exact keq _ zd
    choose! L Ld Lt La using each
    have zero : ∀ i ∈ s, k i z₀ = 0 := fun i hi => (kpos i z₀ (sz i hi)).2.2 rfl
    have sumd : HasFDerivWithinAt
        (fun v => ∑ i ∈ s, ρ ((e.extend K).symm v) i * k i ((e.extend K).symm v))
        (∑ i ∈ s, ρ z₀ i • L i) (range K) v₀ := by
      refine HasFDerivWithinAt.fun_sum fun i hi => ?_
      have a := (rd i hi).hasFDerivWithinAt
      have b := a.mul (Ld i hi)
      have c : ρ ((e.extend K).symm v₀) i • L i + k i ((e.extend K).symm v₀) •
          fderivWithin ℝ (fun v => ρ ((e.extend K).symm v) i) (range K) v₀ = ρ z₀ i • L i := by
        rw [e0, zero i hi, zero_smul, add_zero]
      exact c ▸ b
    have total : ∑ i ∈ s, ρ z₀ i = 1 := by
      have a := ρ1 z₀
      have out : ∀ i ∉ s, ρ z₀ i = 0 := fun i hi => (sn.self_of_nhds).1 i hi
      rwa [finsum_eq_sum_of_support_subset _ (show support (ρ z₀) ⊆ ↑s from fun i hi => by
        by_contra c
        exact hi (out i c))] at a
    refine ⟨∑ i ∈ s, ρ z₀ i • L i, sumd.congr_of_eventuallyEq ?_ ?_, fun w hw => ?_, ?_⟩
    · filter_upwards [tn.eventually sn] with v hv
      rw [hsum, finsum_eq_sum_of_support_subset _ (show support
        (fun i => ρ ((e.extend K).symm v) i * k i ((e.extend K).symm v)) ⊆ ↑s from fun i hi => by
          by_contra c
          exact hi (by
            change ρ ((e.extend K).symm v) i * k i ((e.extend K).symm v) = 0
            rw [hv.1 i c, zero_mul]))]
    · rw [e0, hface z₀ rfl]
      exact (Finset.sum_eq_zero fun i hi => by rw [zero i hi, mul_zero]).symm
    · rw [sum_apply]
      exact Finset.sum_eq_zero fun i hi => by
        rw [smul_apply, Lt i hi w hw, smul_zero]
    · rw [sum_apply]
      obtain ⟨i, hi, pos⟩ : ∃ i ∈ s, 0 < ρ z₀ i := by
        by_contra c
        push Not at c
        have : ∑ i ∈ s, ρ z₀ i ≤ 0 := Finset.sum_nonpos c
        linarith
      refine Finset.sum_pos' (fun j hj => ?_) ⟨i, hi, ?_⟩
      · rw [smul_apply, smul_eq_mul]
        exact mul_nonneg (ρ0 _ _) (La j hj).le
      · rw [smul_apply, smul_eq_mul]
        exact mul_pos pos (La i hi)
  have ζc : Continuous ζ := continuous_id.prodMk continuous_const
  obtain ⟨f, U, Uo, U0, femb, f0, fs, gs, gf, fU⟩ :=
    exists_collaring_of_retraction Θ (α.prod halfline) Φ ζ ζc Φζ loc
  have z0 : Collaring.atTime 0 = 0 := Collaring.atTime_time (0 : Collaring.Time)
  refine ⟨f, U, Uo, fun x => z0.symm ▸ U0 x, femb, fun x => by rw [z0]; exact f0 x, fs, fU,
    ⟨Φ, gs, gf⟩, fun x hx => ?_⟩
  have xO : ((x, 1) : M × unitInterval) ∈ O := CO ⟨hx, rfl⟩
  set g : M × Collaring.Time → M × unitInterval := fun p => (p.1, flipTime p.2) with hg
  have gc : Continuous g := by
    refine continuous_fst.prodMk (continuous_projIcc.comp ?_)
    exact continuous_const.sub (Collaring.continuous_time.comp continuous_snd)
  have g0 : g (x, 0) = (x, 1) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change (projIcc (0 : ℝ) 1 zero_le_one (1 - Collaring.time (0 : Collaring.Time)) : ℝ) = 1
    have t0 : Collaring.time (0 : Collaring.Time) = 0 := rfl
    rw [t0, sub_zero, projIcc_right]
  have fx : f (x, 0) = (x, 1) := f0 x
  have t1 : Tendsto g (𝓝 (x, 0)) (𝓝 (x, 1)) := g0 ▸ gc.tendsto (x, 0)
  have e1 : ∀ᶠ p in 𝓝 (x, (0 : Collaring.Time)), g p ∈ O ∧ g p ∈ f '' U := by
    refine (t1.eventually (Oo.mem_nhds xO)).and (t1.eventually (fU.mem_nhds ?_))
    exact ⟨(x, 0), U0 x, fx⟩
  have e2 : ∀ᶠ p in 𝓝 (x, (0 : Collaring.Time)), Collaring.time p.2 < 1 :=
    (Collaring.continuous_time.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
      (by
        change Collaring.time (0 : Collaring.Time) < 1
        exact zero_lt_one)
  rw [z0]
  filter_upwards [e1, e2] with p hp h2
  obtain ⟨q, hq, e⟩ := hp.2
  have pc : g p ∈ closure O := subset_closure hp.1
  have t : ((g p).2 : ℝ) = 1 - Collaring.time p.2 := by
    have n := Collaring.time_nonneg p.2
    change (projIcc (0 : ℝ) 1 zero_le_one (1 - Collaring.time p.2) : ℝ) = _
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  have v : Φ (g p) = p := by
    refine Prod.ext (rface _ (Or.inr pc)).2 ?_
    change Collaring.atTime (hf (g p)) = p.2
    rw [hO _ pc, t, sub_sub_cancel, Collaring.atTime_time]
  have : q = p := by rw [← gf q hq, e, v]
  rw [this] at e
  exact e

end Collar

end Novikov.Concordance
