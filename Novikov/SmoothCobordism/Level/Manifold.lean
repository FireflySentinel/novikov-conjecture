module

public import Novikov.SmoothCobordism.MorseExistence.SideChart
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Novikov.SmoothCobordism.Extension

@[expose] public section

noncomputable section

open Set Function Filter Topology Module Metric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Level

universe u

open MorseExistence

theorem exists_adapted_coordinates {k : ℕ} (s δ : Model k →L[ℝ] ℝ)
    (h : Surjective (s.toLinearMap.prod δ.toLinearMap)) :
    ∃ Q : Model k →L[ℝ] (Fin k → ℝ), ∀ v, s v = 0 → δ v = 0 → Q v = 0 → v = 0 := by
  set K := LinearMap.ker (s.toLinearMap.prod δ.toLinearMap) with hK
  have hdim : finrank ℝ K = finrank ℝ (Fin k → ℝ) := by
    have := (s.toLinearMap.prod δ.toLinearMap).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr h, finrank_top, finrank_model, finrank_prod, finrank_self,
      ← hK] at this
    rw [finrank_pi, Fintype.card_fin]
    omega
  set Q0 := LinearEquiv.ofFinrankEq K (Fin k → ℝ) hdim
  obtain ⟨π, hπ⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  refine ⟨(Q0.toLinearMap.comp π).toContinuousLinearMap, fun v hs hδ hQ => ?_⟩
  have hv : v ∈ K := by simp [hK, hs, hδ]
  have h1 : π v = ⟨v, hv⟩ := LinearMap.congr_fun hπ ⟨v, hv⟩
  change Q0 (π v) = 0 at hQ
  rw [h1, LinearEquiv.map_eq_zero_iff] at hQ
  exact congrArg Subtype.val hQ

def normalForm (n : ℕ) (i : Fin 2) :
    ((Fin (n + 2) → ℝ) × ℝ) ≃ₗ[ℝ] Model (n + 1) where
  toFun p := (Fin.cons (if i = 0 then p.1 0 else p.1 1) (update (Fin.tail p.1) 0 p.2),
    EuclideanSpace.single 0 (if i = 0 then p.1 1 else p.1 0))
  invFun q := (Fin.cons (if i = 0 then q.1 0 else q.2 0)
    (update (Fin.tail q.1) 0 (if i = 0 then q.2 0 else q.1 0)), Fin.tail q.1 0)
  map_add' p q := by
    refine Prod.ext (funext fun j => ?_) (PiLp.ext fun j => ?_)
    · refine Fin.cases ?_ (fun l => ?_) j
      · fin_cases i <;> rfl
      · change update (Fin.tail (p.1 + q.1)) 0 (p.2 + q.2) l =
          update (Fin.tail p.1) 0 p.2 l + update (Fin.tail q.1) 0 q.2 l
        rcases eq_or_ne l 0 with rfl | hl
        · simp
        · simp [hl, Fin.tail]
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      fin_cases i <;> simp
  map_smul' a p := by
    refine Prod.ext (funext fun j => ?_) (PiLp.ext fun j => ?_)
    · refine Fin.cases ?_ (fun l => ?_) j
      · fin_cases i <;> rfl
      · change update (Fin.tail (a • p.1)) 0 (a * p.2) l = a * update (Fin.tail p.1) 0 p.2 l
        rcases eq_or_ne l 0 with rfl | hl
        · simp
        · simp [hl, Fin.tail]
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      fin_cases i <;> simp
  left_inv p := by
    have h1 : p.1 1 = Fin.tail (α := fun _ => ℝ) p.1 0 := rfl
    refine Prod.ext (funext fun j => ?_) ?_
    · refine Fin.cases ?_ (fun l => ?_) j
      · fin_cases i <;> simp
      · change update (Fin.tail (Fin.cons _ (update (Fin.tail p.1) 0 p.2) : Fin (n + 2) → ℝ)) 0 _
          l = p.1 l.succ
        rw [Fin.tail_cons, update_idem]
        have h2 : (if i = 0 then
            (EuclideanSpace.single (0 : Fin 1) (if i = 0 then p.1 1 else p.1 0)) 0
            else (Fin.cons (if i = 0 then p.1 0 else p.1 1) (update (Fin.tail p.1) 0 p.2) :
              Fin (n + 2) → ℝ) 0) = Fin.tail p.1 0 := by
          fin_cases i <;> simp [h1]
        rw [h2, update_eq_self]
        rfl
    · change Fin.tail (Fin.cons (α := fun _ => ℝ) (if i = 0 then p.1 0 else p.1 1)
          (update (Fin.tail p.1) 0 p.2)) 0 = p.2
      rw [Fin.tail_cons, update_self]
  right_inv q := by
    refine Prod.ext (funext fun j => ?_) (PiLp.ext fun j => ?_)
    · refine Fin.cases ?_ (fun l => ?_) j
      · fin_cases i
        · rfl
        · change Fin.cons (α := fun _ => ℝ) (q.2 0) (update (Fin.tail q.1) 0 (q.1 0))
            (1 : Fin (n + 2)) = q.1 0
          rw [show (1 : Fin (n + 2)) = Fin.succ 0 from rfl, Fin.cons_succ, update_self]
      · change update (Fin.tail (α := fun _ => ℝ)
          (Fin.cons (α := fun _ => ℝ) (if i = 0 then q.1 0 else q.2 0)
            (update (Fin.tail q.1) 0 (if i = 0 then q.2 0 else q.1 0)))) 0
          (Fin.tail (α := fun _ => ℝ) q.1 0) l = q.1 l.succ
        rw [Fin.tail_cons, update_idem, update_eq_self]
        rfl
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      fin_cases i
      · change (EuclideanSpace.single (0 : Fin 1)
          ((Fin.cons (q.1 0) (update (Fin.tail q.1) 0 (q.2 0)) : Fin (n + 2) → ℝ) 1)) 0 = q.2 0
        rw [PiLp.single_eq_same, show (1 : Fin (n + 2)) = Fin.succ 0 from rfl, Fin.cons_succ,
          update_self]
      · change (EuclideanSpace.single (0 : Fin 1) (q.2 0)) 0 = q.2 0
        rw [PiLp.single_eq_same]

theorem coord_normalForm (n : ℕ) (i : Fin 2) (u : Fin (n + 2) → ℝ) (τ : ℝ) :
    coord (n + 1) i (normalForm n i (u, τ)) = u 0 ∧
      coord (n + 1) i.rev (normalForm n i (u, τ)) = u 1 := by
  fin_cases i <;> simp [normalForm, coord]

theorem mem_range_normalForm (n : ℕ) (i : Fin 2) (u : Fin (n + 2) → ℝ) (τ : ℝ) :
    normalForm n i (u, τ) ∈ range (cobordismModel (n + 2)) ↔ 0 ≤ u 0 ∧ 0 ≤ u 1 := by
  rw [MorseExistence.range_cobordismModel]
  change (∀ j, 0 ≤ coord (n + 1) j (normalForm n i (u, τ))) ↔ _
  obtain ⟨h0, h1⟩ := coord_normalForm n i u τ
  constructor
  · intro h
    exact ⟨h0 ▸ h i, h1 ▸ h i.rev⟩
  · intro h j
    obtain rfl | rfl : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide
    · rw [h0]; exact h.1
    · rw [h1]; exact h.2

section Cobordism

variable {n : ℕ} {V V' : CompactManifold.{u} (manifoldModel (n + 1 + 1))}
  {B : CompactManifold.{u} (closedModel (n + 1))} {c : RelativeCobordism V V' B}

theorem exists_smooth_extension (f : c.MorseFunction)
    {ψ : OpenPartialHomeomorph c.total
      (ModelProd (ManifoldHalfSpace (n + 1 + 1)) (EuclideanHalfSpace 1))}
    (hψ : ψ ∈ IsManifold.maximalAtlas (cobordismModel (n + 1 + 1)) ∞ c.total)
    {x : c.total} (hx : x ∈ ψ.source) :
    ∃ (G : Model (n + 1) → ℝ) (O : Set (Model (n + 1))), ContDiff ℝ ∞ G ∧ IsOpen O ∧
      ψ.extend (cobordismModel (n + 1 + 1)) x ∈ O ∧
      ∀ z ∈ O, z ∈ range (cobordismModel (n + 1 + 1)) →
        z ∈ (ψ.extend (cobordismModel (n + 1 + 1))).target ∧
          G z = f ((ψ.extend (cobordismModel (n + 1 + 1))).symm z) := by
  set I := cobordismModel (n + 1 + 1) with hI
  set z0 := ψ.extend I x with hz0
  set F : Model (n + 1) → ℝ := f ∘ (ψ.extend I).symm with hF
  have hrange : range I = {w | 0 ≤ coord (n + 1) 0 w ∧ 0 ≤ coord (n + 1) 1 w} := by
    rw [hI, MorseExistence.range_cobordismModel]
    exact Set.ext fun w => Fin.forall_fin_two
  obtain ⟨r, hr, hgood⟩ : ∃ r > 0, ∀ w ∈ ball z0 r, w ∈ range I → w ∈ (ψ.extend I).target := by
    have h : ∀ᶠ w in 𝓝[range I] z0, w ∈ (ψ.extend I).target := ψ.extend_target_mem_nhdsWithin hx
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp h
    exact ⟨r, hr, fun w hw hwr => h ⟨hw, hwr⟩⟩
  have hFs : ContDiffOn ℝ ∞ F (ψ.extend I).target := by
    have h : ContMDiffOn 𝓘(ℝ, Model (n + 1)) I ∞ (ψ.extend I).symm (ψ.extend I).target := by
      rw [ψ.extend_target']
      exact contMDiffOn_extend_symm hψ
    exact contMDiffOn_iff_contDiffOn.mp (f.contMDiff.comp_contMDiffOn h)
  set χ : ContDiffBump z0 := ⟨r / 4, r / 2, by linarith, by linarith⟩ with hχ
  set h : Model (n + 1) → ℝ := fun w => χ w * F w with hh
  have hout : ∀ w ∉ closedBall z0 (r / 2), h w = 0 := by
    intro w hw
    have : χ w = 0 := χ.zero_of_le_dist (le_of_lt (not_le.mp hw))
    simp [hh, this]
  have hhs : ContDiffOn ℝ ∞ h {w | 0 ≤ coord (n + 1) 0 w ∧ 0 ≤ coord (n + 1) 1 w} := by
    rw [← hrange]
    intro w hw
    by_cases hwb : w ∈ ball z0 r
    · have ht : (ψ.extend I).target ∈ 𝓝[range I] w := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hwb),
          self_mem_nhdsWithin] with y hy hyr using hgood y hy hyr
      exact χ.contDiff.contDiffWithinAt.mul
        ((hFs w (hgood w hwb hw)).mono_of_mem_nhdsWithin ht)
    · have hw' : w ∉ closedBall z0 (r / 2) := fun hc =>
        hwb (closedBall_subset_ball (by linarith) hc)
      have he : h =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw'] with y hy using hout y hy
      exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨G, hG, heq⟩ := exists_contDiff_quadrant_extension (coord (n + 1) 0) (coord (n + 1) 1)
    (axis (n + 1) 0) (axis (n + 1) 1) (by simp [coord_axis]) (by simp [coord_axis])
    (by simp [coord_axis]) h hhs (isCompact_closedBall z0 (r / 2)) hout
  refine ⟨G, ball z0 (r / 4), hG, isOpen_ball, mem_ball_self (by linarith), fun w hw hwr => ?_⟩
  have hwt := hgood w (ball_subset_ball (by linarith) hw) hwr
  refine ⟨hwt, ?_⟩
  have h1 : χ w = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hw)
  rw [heq (hrange ▸ hwr)]
  change χ w * F w = _
  rw [h1, one_mul]
  rfl

theorem exists_face_direction (f : c.MorseFunction) {x : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hreg : mfderiv (cobordismModel (n + 1 + 1)) 𝓘(ℝ) f x ≠ 0) :
    ∃ ψ : OpenPartialHomeomorph c.total
        (ModelProd (ManifoldHalfSpace (n + 1 + 1)) (EuclideanHalfSpace 1)),
      ψ ∈ IsManifold.maximalAtlas (cobordismModel (n + 1 + 1)) ∞ c.total ∧ x ∈ ψ.source ∧
      ∃ (i : Fin 2) (c0 : ℝ),
        (∀ᶠ z in 𝓝 (ψ.extend (cobordismModel (n + 1 + 1)) x),
          (z ∈ range (cobordismModel (n + 1 + 1)) ↔ 0 ≤ coord (n + 1) i z + c0)) ∧
        ∀ G : Model (n + 1) → ℝ, DifferentiableAt ℝ G (ψ.extend (cobordismModel (n + 1 + 1)) x) →
          (∀ᶠ z in 𝓝 (ψ.extend (cobordismModel (n + 1 + 1)) x),
            z ∈ range (cobordismModel (n + 1 + 1)) →
              G z = f ((ψ.extend (cobordismModel (n + 1 + 1))).symm z)) →
          ∃ w, coord (n + 1) i w = 0 ∧
            fderiv ℝ G (ψ.extend (cobordismModel (n + 1 + 1)) x) w ≠ 0 := by
  set I := cobordismModel (n + 1 + 1) with hI
  have hrange : ∀ z, z ∈ range I ↔ ∀ j, 0 ≤ coord (n + 1) j z := fun z => by
    rw [hI, MorseExistence.range_cobordismModel]
    rfl
  by_cases hb : x ∈ I.boundary c.total
  swap
  · set ψ := chartAt (ModelProd (ManifoldHalfSpace (n + 1 + 1)) (EuclideanHalfSpace 1)) x with hψd
    have hψ : ψ ∈ IsManifold.maximalAtlas I ∞ c.total := IsManifold.chart_mem_maximalAtlas x
    have hxs : x ∈ ψ.source := mem_chart_source _ x
    have hint : I.IsInteriorPoint x := by
      by_contra h
      exact hb ((I.isInteriorPoint_iff_not_isBoundaryPoint x).not_left.mp h)
    set z0 := ψ.extend I x with hz0
    have hz0i : z0 ∈ interior (range I) := (isInteriorPoint_iff_of_maximalAtlas hψ hxs).mp hint
    have hcoord : ∀ G : Model (n + 1) → ℝ, DifferentiableAt ℝ G z0 →
        (∀ᶠ z in 𝓝 z0, z ∈ range I → G z = f ((ψ.extend I).symm z)) →
        ∃ (i : Fin 2) (w : Model (n + 1)), coord (n + 1) i w = 0 ∧ fderiv ℝ G z0 w ≠ 0 := by
      intro G hG heq
      have hne : fderiv ℝ G z0 ≠ 0 := by
        intro h0
        apply hreg
        have hψx : MDifferentiableAt I 𝓘(ℝ, Model (n + 1)) (ψ.extend I) x :=
          ((ψ.contMDiffOn_extend hψ x hxs).contMDiffAt
            (ψ.open_source.mem_nhds hxs)).mdifferentiableAt (n := ∞) (by simp)
        have hfG : (f : c.total → ℝ) =ᶠ[𝓝 x] (G ∘ ψ.extend I) := by
          have htend : Tendsto (ψ.extend I) (𝓝 x) (𝓝 z0) :=
            (ψ.continuousAt_extend (I := I) hxs).tendsto
          filter_upwards [htend.eventually heq, ψ.open_source.mem_nhds hxs] with y hy hys
          have h1 := hy ⟨ψ y, rfl⟩
          rw [(ψ.extend I).left_inv (by rwa [ψ.extend_source])] at h1
          exact h1.symm
        have hGm : MDifferentiableAt 𝓘(ℝ, Model (n + 1)) 𝓘(ℝ) G z0 := hG.mdifferentiableAt
        rw [hfG.mfderiv_eq, mfderiv_comp x hGm hψx, mfderiv_eq_fderiv, h0]
        rfl
      by_contra h
      push Not at h
      refine hne (ContinuousLinearMap.ext fun v => ?_)
      have hsplit : v = (v - coord (n + 1) 0 v • axis (n + 1) 0) +
          coord (n + 1) 0 v • axis (n + 1) 0 := (sub_add_cancel _ _).symm
      have h1 := h 0 (v - coord (n + 1) 0 v • axis (n + 1) 0) (by simp [coord_axis])
      have h2 := h 1 (coord (n + 1) 0 v • axis (n + 1) 0) (by simp [coord_axis])
      rw [hsplit, map_add, h1, h2, add_zero]
      rfl
    have hint2 : ∀ i : Fin 2, ∀ᶠ z in 𝓝 z0,
        (z ∈ range I ↔ 0 ≤ coord (n + 1) i z + (1 - coord (n + 1) i z0)) := by
      intro i
      have hc : Continuous fun z => coord (n + 1) i z + (1 - coord (n + 1) i z0) := by fun_prop
      have hpos : ∀ᶠ z in 𝓝 z0, 0 < coord (n + 1) i z + (1 - coord (n + 1) i z0) :=
        (hc.tendsto' z0 1 (by ring)).eventually (lt_mem_nhds one_pos)
      filter_upwards [hpos, isOpen_interior.mem_nhds hz0i] with z h1 h2
      exact iff_of_true (interior_subset h2) h1.le
    by_cases hex : ∃ (G : Model (n + 1) → ℝ) (i : Fin 2), DifferentiableAt ℝ G z0 ∧
        (∀ᶠ z in 𝓝 z0, z ∈ range I → G z = f ((ψ.extend I).symm z)) ∧
        ∃ w, coord (n + 1) i w = 0 ∧ fderiv ℝ G z0 w ≠ 0
    · obtain ⟨G0, i, hG0, heq0, w, hw, hne⟩ := hex
      refine ⟨ψ, hψ, hxs, i, 1 - coord (n + 1) i z0, hint2 i, fun G hG heq => ⟨w, hw, ?_⟩⟩
      have h1 : G =ᶠ[𝓝 z0] G0 := by
        filter_upwards [heq, heq0, isOpen_interior.mem_nhds hz0i] with z h1 h2 h3
        rw [h1 (interior_subset h3), h2 (interior_subset h3)]
      rw [h1.fderiv_eq]
      exact hne
    · refine ⟨ψ, hψ, hxs, 0, 1 - coord (n + 1) 0 z0, hint2 0, fun G hG heq => ?_⟩
      obtain ⟨i, w, hw⟩ := hcoord G hG heq
      exact (hex ⟨G, i, hG, heq, w, hw⟩).elim
  · have hside : x ∈ range c.side := by
      refine ((mem_boundary_total_iff c x).mp hb).resolve_right fun ⟨e, he⟩ => ?_
      fin_cases e
      · exact hx.1.ne' ((f.eq_zero_iff x).mpr he)
      · exact hx.2.ne ((f.eq_one_iff x).mpr he)
    obtain ⟨⟨b, t⟩, rfl⟩ := hside
    have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by rwa [f.apply_side] at hx
    have himm := c.side_isSmoothEmbedding.isImmersion.isImmersionAt (b, t)
    set χ := himm.domChart with hχd
    set ψ := himm.codChart with hψd
    have hχ : χ ∈ IsManifold.maximalAtlas (sideModel (n + 1)) ∞ (B × unitInterval) :=
      himm.domChart_mem_maximalAtlas
    have hψ : ψ ∈ IsManifold.maximalAtlas I ∞ c.total := himm.codChart_mem_maximalAtlas
    have hp : (b, t) ∈ χ.source := himm.mem_domChart_source
    have hq : c.side (b, t) ∈ ψ.source := himm.mem_codChart_source
    set L : SideModel (n + 1) →L[ℝ] Model (n + 1) :=
      himm.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _) with hL
    have hLi : Injective L := LeftInverse.injective
      (g := fun z => (himm.equiv.symm z).1) fun w => by simp [hL]
    have hsource : ∀ w ∈ (χ.extend (sideModel (n + 1))).target,
        (χ.extend (sideModel (n + 1))).symm w ∈ χ.source := fun w hw => by
      rw [← χ.extend_source (I := sideModel (n + 1))]
      exact (χ.extend (sideModel (n + 1))).map_target hw
    have hchart : ∀ w ∈ (χ.extend (sideModel (n + 1))).target,
        ψ.extend I (c.side ((χ.extend (sideModel (n + 1))).symm w)) = L w :=
      fun w hw => himm.writtenInCharts hw
    obtain ⟨i, hi, hcase⟩ := exists_face c (b, t) hχ hψ hp hq L hLi
      (fun w hw => himm.source_subset_preimage_source (hsource w hw)) hchart
    have hrev : 0 < coord (n + 1) i.rev (ψ.extend I (c.side (b, t))) := by
      rcases hcase with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact (h ht).elim
    set z0 := ψ.extend I (c.side (b, t)) with hz0
    set P : ℝ → unitInterval := projIcc (0 : ℝ) 1 zero_le_one with hP
    have hPt : P t = t := projIcc_val zero_le_one t
    have hzero : ∀ y ∈ χ.source, coord (n + 1) i (ψ.extend I (c.side y)) = 0 := by
      intro y hy
      have h := hchart _ ((χ.extend (sideModel (n + 1))).map_source
        (by rwa [χ.extend_source]) : χ.extend (sideModel (n + 1)) y ∈ _)
      rw [(χ.extend (sideModel (n + 1))).left_inv (by rwa [χ.extend_source])] at h
      rw [h]
      exact hi _
    have hz0i : coord (n + 1) i z0 = 0 := hzero _ hp
    refine ⟨ψ, hψ, hq, i, 0, ?_, fun G hG heq => ?_⟩
    · have hpos : ∀ᶠ z in 𝓝 z0, 0 < coord (n + 1) i.rev z :=
        ((coord (n + 1) i.rev).continuous.tendsto z0).eventually (lt_mem_nhds hrev)
      filter_upwards [hpos] with z hz
      rw [hrange, add_zero]
      refine ⟨fun h => h i, fun h j => ?_⟩
      obtain rfl | rfl : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide
      · exact h
      · exact hz.le
    set γ : ℝ → Model (n + 1) := fun r => ψ.extend I (c.side (b, P r)) with hγ
    have hγt : γ t = z0 := by
      change ψ.extend I (c.side (b, P t)) = z0
      rw [hPt]
    have hIoo : ∀ᶠ r in 𝓝 (t : ℝ), r ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ht
    have hcont : Continuous fun r => (b, P r) := continuous_const.prodMk continuous_projIcc
    have hsrc : ∀ᶠ r in 𝓝 (t : ℝ), (b, P r) ∈ χ.source := by
      refine hcont.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds ?_)
      rwa [hPt]
    have hγd : DifferentiableAt ℝ γ t := by
      have h1 : ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞ P (t : ℝ) :=
        (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).contMDiffAt
          (Icc_mem_nhds ht.1 ht.2)
      have h2 : ContMDiffAt 𝓘(ℝ) (sideModel (n + 1)) ∞ (fun r => (b, P r)) (t : ℝ) :=
        contMDiffAt_const.prodMk h1
      have h3 : ContMDiffAt (sideModel (n + 1)) 𝓘(ℝ, Model (n + 1)) ∞ (ψ.extend I ∘ c.side)
          (b, P t) := by
        rw [hPt]
        exact ((ψ.contMDiffOn_extend hψ _ hq).contMDiffAt (ψ.open_source.mem_nhds hq)).comp _
          (c.side_isSmoothEmbedding.contMDiff _)
      exact (contMDiffAt_iff_contDiffAt.mp (h3.comp (t : ℝ) h2)).differentiableAt (by simp)
    refine ⟨deriv γ t, ?_, ?_⟩
    · have h1 := (coord (n + 1) i).hasFDerivAt.comp_hasDerivAt (t : ℝ) hγd.hasDerivAt
      have h2 : (coord (n + 1) i ∘ γ) =ᶠ[𝓝 (t : ℝ)] fun _ => (0 : ℝ) := by
        filter_upwards [hsrc] with r hr using hzero _ hr
      exact h1.unique ((hasDerivAt_const (t : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2)
    · have h1 : HasDerivAt (G ∘ γ) (fderiv ℝ G z0 (deriv γ t)) t := by
        have h : HasFDerivAt G (fderiv ℝ G z0) (γ t) := by
          rw [hγt]
          exact hG.hasFDerivAt
        exact h.comp_hasDerivAt (t : ℝ) hγd.hasDerivAt
      have h2 : (G ∘ γ) =ᶠ[𝓝 (t : ℝ)] id := by
        have htend : Tendsto γ (𝓝 (t : ℝ)) (𝓝 z0) := hγt ▸ hγd.continuousAt.tendsto
        have hsq : ∀ᶠ r in 𝓝 (t : ℝ), c.side (b, P r) ∈ ψ.source := by
          have hc : Continuous fun r => c.side (b, P r) :=
            c.side_isSmoothEmbedding.isEmbedding.continuous.comp hcont
          refine hc.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds ?_)
          rwa [hPt]
        filter_upwards [htend.eventually heq, hIoo, hsq] with r hr hr01 hrs
        have h3 := hr ⟨ψ (c.side (b, P r)), rfl⟩
        change G (γ r) = r
        rw [h3]
        change f ((ψ.extend I).symm (ψ.extend I (c.side (b, P r)))) = r
        rw [(ψ.extend I).left_inv (by rwa [ψ.extend_source]), f.apply_side]
        exact congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hr01))
      have h3 := h1.unique ((hasDerivAt_id (t : ℝ)).congr_of_eventuallyEq h2)
      rw [h3]
      exact one_ne_zero

theorem exists_adaptedChart (f : c.MorseFunction) {x : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hreg : mfderiv (cobordismModel (n + 1 + 1)) 𝓘(ℝ) f x ≠ 0) :
    ∃ Φ : OpenPartialHomeomorph c.total
        (ModelProd (ManifoldHalfSpace (n + 1 + 1)) (EuclideanHalfSpace 1)),
      Φ ∈ IsManifold.maximalAtlas (cobordismModel (n + 1 + 1)) ∞ c.total ∧ x ∈ Φ.source ∧
      ∃ i : Fin 2, ∀ y ∈ Φ.source,
        ((normalForm n i).symm (Φ.extend (cobordismModel (n + 1 + 1)) y)).2 = f y - f x ∧
          0 < ((normalForm n i).symm (Φ.extend (cobordismModel (n + 1 + 1)) y)).1 1 := by
  set I := cobordismModel (n + 1 + 1) with hI
  obtain ⟨ψ, hψ, hxs, i, c0, hrange, hdir⟩ := exists_face_direction f hx hreg
  obtain ⟨G, OG, hG, hOG, hz0G, hGF⟩ := exists_smooth_extension f hψ hxs
  set z0 := ψ.extend I x with hz0
  set δ : Model (n + 1) →L[ℝ] ℝ := fderiv ℝ G z0 with hδ
  set s : Model (n + 1) →L[ℝ] ℝ := coord (n + 1) i with hs
  obtain ⟨w, hws, hwδ⟩ := hdir G (hG.differentiable (by simp) z0) (by
    filter_upwards [hOG.mem_nhds hz0G] with z hz hzr using (hGF z hz hzr).2)
  have hsurj : Surjective (s.toLinearMap.prod δ.toLinearMap) := by
    rintro ⟨α, β⟩
    refine ⟨α • axis (n + 1) i + ((β - α * δ (axis (n + 1) i)) / δ w) • w, Prod.ext ?_ ?_⟩
    · change s (α • axis (n + 1) i + ((β - α * δ (axis (n + 1) i)) / δ w) • w) = α
      rw [map_add, map_smul, map_smul, hws, hs, coord_axis_self]
      simp
    · change δ (α • axis (n + 1) i + ((β - α * δ (axis (n + 1) i)) / δ w) • w) = β
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hwδ]
      ring
  obtain ⟨Q, hQ⟩ := exists_adapted_coordinates s δ hsurj
  set P : Model (n + 1) →L[ℝ] (Fin (n + 2) → ℝ) :=
    ContinuousLinearMap.pi (Fin.cons s fun j => (ContinuousLinearMap.proj j).comp Q) with hP
  have hP0 : ∀ v, P v 0 = s v := fun v => rfl
  have hPs : ∀ v (j : Fin (n + 1)), P v j.succ = Q v j := fun v j => rfl
  set κ : Fin (n + 2) → ℝ := Fin.cons c0 (fun j => 1 - Q z0 j) with hκ
  set N : ((Fin (n + 2) → ℝ) × ℝ) ≃L[ℝ] Model (n + 1) :=
    (normalForm n i).toContinuousLinearEquiv with hN
  set Θ : Model (n + 1) → Model (n + 1) := fun z => N (P z + κ, G z - f x) with hΘ
  have hΘs : ContDiff ℝ ∞ Θ :=
    N.contDiff.comp ((P.contDiff.add contDiff_const).prodMk (hG.sub contDiff_const))
  set D : Model (n + 1) → (Model (n + 1) →L[ℝ] Model (n + 1)) := fun z =>
    N.toContinuousLinearMap.comp (P.prod (fderiv ℝ G z)) with hD
  have hΘd : ∀ z, HasFDerivAt Θ (D z) z := fun z =>
    N.toContinuousLinearMap.hasFDerivAt.comp z
      ((P.hasFDerivAt.add_const κ).prodMk ((hG.differentiable (by simp) z).hasFDerivAt.sub_const _))
  have hinvertible : ∀ z, Injective (D z) → ∃ e : Model (n + 1) ≃L[ℝ] Model (n + 1),
      (e : Model (n + 1) →L[ℝ] Model (n + 1)) = D z := by
    intro z hz
    refine ⟨(LinearEquiv.ofInjectiveEndo (D z).toLinearMap hz).toContinuousLinearEquiv, ?_⟩
    exact ContinuousLinearMap.ext fun v => rfl
  have hD0 : Injective (D z0) := by
    refine (injective_iff_map_eq_zero (D z0)).mpr fun v hv => ?_
    have h1 : (P v, δ v) = 0 := N.injective (hv.trans (map_zero N).symm)
    have h2 : P v = 0 := congrArg Prod.fst h1
    refine hQ v ?_ (congrArg Prod.snd h1) (funext fun j => ?_)
    · rw [← hP0, h2]
      rfl
    · rw [← hPs, h2]
      rfl
  obtain ⟨e0, he0⟩ := hinvertible z0 hD0
  have hΘ0 : HasFDerivAt Θ (e0 : Model (n + 1) →L[ℝ] Model (n + 1)) z0 := he0 ▸ hΘd z0
  set h := (hΘs.contDiffAt (x := z0)).toOpenPartialHomeomorph Θ hΘ0 (by simp) with hh
  have hhΘ : (h : Model (n + 1) → Model (n + 1)) = Θ := rfl
  have hz0h : z0 ∈ h.source :=
    (hΘs.contDiffAt (x := z0)).mem_toOpenPartialHomeomorph_source hΘ0 (by simp)
  have hDc : Continuous D := by
    have h1 : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
    have h2 : Continuous fun z => P.prod (fderiv ℝ G z) := by
      have h3 : (fun z => P.prod (fderiv ℝ G z)) = fun z =>
          (ContinuousLinearMap.inl ℝ (Fin (n + 2) → ℝ) ℝ).comp P +
            (ContinuousLinearMap.inr ℝ (Fin (n + 2) → ℝ) ℝ).comp (fderiv ℝ G z) := by
        funext z
        refine ContinuousLinearMap.ext fun v => ?_
        simp
      rw [h3]
      exact continuous_const.add (continuous_const.clm_comp h1)
    exact (ContinuousLinearMap.compL ℝ (Model (n + 1)) ((Fin (n + 2) → ℝ) × ℝ) (Model (n + 1))
      N.toContinuousLinearMap).continuous.comp h2
  have hinj : ∀ᶠ z in 𝓝 z0, Injective (D z) :=
    (hDc.tendsto z0).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hD0)
  have hpos : ∀ᶠ z in 𝓝 z0, 0 < (P z + κ) 1 := by
    have hc : Continuous fun z => (P z + κ) 1 :=
      (continuous_apply 1).comp (P.continuous.add continuous_const)
    refine (hc.tendsto' z0 1 ?_).eventually (lt_mem_nhds one_pos)
    change P z0 (Fin.succ 0) + κ (Fin.succ 0) = 1
    rw [hPs, hκ, Fin.cons_succ]
    ring
  obtain ⟨O, hO, hOo, hz0O⟩ := _root_.eventually_nhds_iff.mp
    ((h.open_source.eventually_mem hz0h).and (hinj.and (hpos.and (hrange.and
      (hOG.eventually_mem hz0G)))))
  have hOsrc : O ⊆ h.source := fun z hz => (hO z hz).1
  have hΘrange : ∀ z ∈ O, (Θ z ∈ range I ↔ z ∈ range I) := by
    intro z hz
    have h1 := (hO z hz).2.2.1
    have h2 := (hO z hz).2.2.2.1
    have h3 : (P z + κ) 0 = s z + c0 := rfl
    have h4 : N (P z + κ, G z - f x) = normalForm n i (P z + κ, G z - f x) := rfl
    change N (P z + κ, G z - f x) ∈ range I ↔ _
    rw [h4, mem_range_normalForm, h3, h2]
    exact ⟨fun h => h.1, fun hh => ⟨hh, h1.le⟩⟩
  have himage : IsOpen (h '' O) := h.isOpen_image_of_subset_source hOo hOsrc
  have hsymm : ∀ w ∈ h '' O, h.symm w ∈ O ∧ Θ (h.symm w) = w := by
    rintro _ ⟨z, hz, rfl⟩
    rw [h.left_inv (hOsrc hz)]
    exact ⟨hz, rfl⟩
  set τ : OpenPartialHomeomorph
      (ModelProd (ManifoldHalfSpace (n + 1 + 1)) (EuclideanHalfSpace 1))
      (ModelProd (ManifoldHalfSpace (n + 1 + 1)) (EuclideanHalfSpace 1)) :=
    { toFun := fun y => I.symm (Θ (I y))
      invFun := fun y => I.symm (h.symm (I y))
      source := I ⁻¹' O
      target := I ⁻¹' (h '' O)
      map_source' := fun y hy => by
        have h1 : Θ (I y) ∈ range I := (hΘrange _ hy).mpr (mem_range_self y)
        rw [mem_preimage, I.right_inv h1]
        exact ⟨I y, hy, rfl⟩
      map_target' := fun y hy => by
        have h1 := hsymm _ hy
        have h2 : h.symm (I y) ∈ range I :=
          (hΘrange _ h1.1).mp (h1.2.symm ▸ mem_range_self y)
        rw [mem_preimage, I.right_inv h2]
        exact h1.1
      left_inv' := fun y hy => by
        have h1 : Θ (I y) ∈ range I := (hΘrange _ hy).mpr (mem_range_self y)
        rw [I.right_inv h1, ← hhΘ, h.left_inv (hOsrc hy), I.left_inv]
      right_inv' := fun y hy => by
        have h1 := hsymm _ hy
        have h2 : h.symm (I y) ∈ range I :=
          (hΘrange _ h1.1).mp (h1.2.symm ▸ mem_range_self y)
        rw [I.right_inv h2, h1.2, I.left_inv]
      open_source := hOo.preimage I.continuous
      open_target := himage.preimage I.continuous
      continuousOn_toFun := I.continuous_symm.comp_continuousOn
        (hΘs.continuous.comp_continuousOn I.continuous.continuousOn)
      continuousOn_invFun := I.continuous_symm.comp_continuousOn
        (h.continuousOn_symm.comp I.continuous.continuousOn fun y hy =>
          image_mono hOsrc |>.trans h.image_source_eq_target.subset <| hy) } with hτ
  set Φ := ψ.trans τ with hΦ
  have hxΦ : x ∈ Φ.source := by
    refine ⟨hxs, ?_⟩
    change I (ψ x) ∈ O
    exact hz0O
  have hΦapply : ∀ y ∈ Φ.source, Φ.extend I y = Θ (ψ.extend I y) := by
    intro y hy
    change I (I.symm (Θ (I (ψ y)))) = Θ (I (ψ y))
    exact I.right_inv ((hΘrange _ hy.2).mpr (mem_range_self _))
  have hΦmax : Φ ∈ IsManifold.maximalAtlas I ∞ c.total := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn Φ ?_ ?_
    · have h1 : ContMDiffOn I 𝓘(ℝ, Model (n + 1)) ∞ (fun y => Θ (ψ.extend I y)) Φ.source :=
        hΘs.contMDiff.comp_contMDiffOn ((ψ.contMDiffOn_extend hψ).mono fun y hy => hy.1)
      exact I.contMDiffOn_symm.comp h1 fun y hy => (hΘrange _ hy.2).mpr (mem_range_self _)
    · have h1 : ContDiffOn ℝ ∞ h.symm (h '' O) := by
        intro w hw
        have h2 := hsymm w hw
        obtain ⟨e, he⟩ := hinvertible _ (hO _ h2.1).2.1
        refine (h.contDiffAt_symm (f₀' := e) ?_ ?_ ?_).contDiffWithinAt
        · exact image_mono hOsrc |>.trans h.image_source_eq_target.subset <| hw
        · rw [he]
          exact hΘd _
        · exact hΘs.contDiffAt
      have h2 : ContMDiffOn I 𝓘(ℝ, Model (n + 1)) ∞ (fun y => h.symm (I y)) Φ.target :=
        h1.contMDiffOn.comp I.contMDiff.contMDiffOn fun y hy => hy.1
      have h3 : ContMDiffOn 𝓘(ℝ, Model (n + 1)) I ∞ (ψ.extend I).symm (ψ.extend I).target := by
        rw [ψ.extend_target']
        exact contMDiffOn_extend_symm hψ
      have h4 : ∀ y ∈ Φ.target, h.symm (I y) ∈ (ψ.extend I).target := by
        intro y hy
        have h5 := hsymm _ hy.1
        have h6 : h.symm (I y) ∈ range I :=
          (hΘrange _ h5.1).mp (h5.2.symm ▸ mem_range_self y)
        exact (hGF _ (hO _ h5.1).2.2.2.2 h6).1
      refine (h3.comp h2 h4).congr fun y hy => ?_
      have h5 := hsymm _ hy.1
      have h6 : h.symm (I y) ∈ range I := (hΘrange _ h5.1).mp (h5.2.symm ▸ mem_range_self y)
      change ψ.symm (I.symm (h.symm (I y))) = ψ.symm (I.symm (h.symm (I y)))
      rfl
  refine ⟨Φ, hΦmax, hxΦ, i, fun y hy => ?_⟩
  have h1 : (normalForm n i).symm (Φ.extend I y) =
      (P (ψ.extend I y) + κ, G (ψ.extend I y) - f x) := by
    rw [hΦapply y hy]
    exact N.symm_apply_apply _
  have hyO : ψ.extend I y ∈ O := hy.2
  have h2 := hGF _ (hO _ hyO).2.2.2.2 (show ψ.extend I y ∈ range I from ⟨ψ y, rfl⟩)
  rw [h1]
  refine ⟨?_, (hO _ hyO).2.2.1⟩
  change G (ψ.extend I y) - f x = f y - f x
  rw [h2.2, (ψ.extend I).left_inv (by rw [ψ.extend_source]; exact hy.1)]

end Cobordism

end Novikov.SmoothCobordism.Level

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction

universe u

open Novikov.SmoothCobordism.Level Novikov.SmoothCobordism.MorseExistence

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem exists_level (f : c.MorseFunction) (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) : Nonempty (f.Level a) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  set I := cobordismModel (n + 1 + 1) with hI
  set J := manifoldModel (n + 1 + 1) with hJ
  set L : Set c.total := f ⁻¹' {a} with hL
  have hLc : IsClosed L := isClosed_singleton.preimage f.contMDiff.continuous
  have hfa : ∀ x : L, f x.1 = a := fun x => x.2
  have key : ∀ x : L, ∃ Φ : OpenPartialHomeomorph c.total
        (ModelProd (ManifoldHalfSpace (n + 1 + 1)) (EuclideanHalfSpace 1)),
      Φ ∈ IsManifold.maximalAtlas I ∞ c.total ∧ x.1 ∈ Φ.source ∧
      ∃ i : Fin 2, ∀ y ∈ Φ.source, ((normalForm n i).symm (Φ.extend I y)).2 = f y - f x.1 ∧
        0 < ((normalForm n i).symm (Φ.extend I y)).1 1 := by
    intro x
    refine exists_adaptedChart f (by rw [hfa]; exact ⟨ha, ha'⟩) fun h => ?_
    exact hreg x.1 h (hfa x)
  choose Φ hΦ hxΦ i hchart using key
  set N : L → (((Fin (n + 2) → ℝ) × ℝ) ≃L[ℝ] Model (n + 1)) := fun x =>
    (normalForm n (i x)).toContinuousLinearEquiv with hN
  have hJrange : ∀ u : Fin (n + 2) → ℝ, u ∈ range J ↔ 0 ≤ u 0 := fun u => by
    rw [hJ, MorseExistence.range_manifoldModel]
    rfl
  have hu0 : ∀ (x : L) (y : c.total), 0 ≤ ((N x).symm ((Φ x).extend I y)).1 0 := by
    intro x y
    have h : (Φ x).extend I y ∈ range I := ⟨Φ x y, rfl⟩
    rw [← (N x).apply_symm_apply ((Φ x).extend I y)] at h
    exact ((mem_range_normalForm n (i x) _ _).mp h).1
  have hlevel : ∀ (x : L) (y : c.total), y ∈ (Φ x).source →
      (y ∈ L ↔ ((N x).symm ((Φ x).extend I y)).2 = 0) := by
    intro x y hy
    have h := (hchart x y hy).1
    change ((N x).symm ((Φ x).extend I y)).2 = _ at h
    rw [h, hfa, sub_eq_zero]
    exact Iff.rfl
  have htarget : ∀ (x : L) (u : Fin (n + 2) → ℝ), N x (u, 0) ∈ ((Φ x).extend I).target →
      ((Φ x).extend I).symm (N x (u, 0)) ∈ (Φ x).source ∧
        ((Φ x).extend I).symm (N x (u, 0)) ∈ L ∧
        (Φ x).extend I (((Φ x).extend I).symm (N x (u, 0))) = N x (u, 0) ∧ 0 < u 1 := by
    intro x u hu
    have hs : ((Φ x).extend I).symm (N x (u, 0)) ∈ (Φ x).source := by
      rw [← (Φ x).extend_source (I := I)]
      exact ((Φ x).extend I).map_target hu
    have hr := ((Φ x).extend I).right_inv hu
    have h1 : (N x).symm ((Φ x).extend I (((Φ x).extend I).symm (N x (u, 0)))) = (u, 0) := by
      rw [hr, (N x).symm_apply_apply]
    refine ⟨hs, (hlevel x _ hs).mpr (by rw [h1]), hr, ?_⟩
    have h2 := (hchart x _ hs).2
    change 0 < ((N x).symm _).1 1 at h2
    rwa [h1] at h2
  obtain ⟨inv, hinv⟩ : ∃ inv : L → ManifoldHalfSpace (n + 1 + 1) → L, ∀ x v,
      ((Φ x).extend I).symm (N x (v.1, 0)) ∈ L →
        (inv x v).1 = ((Φ x).extend I).symm (N x (v.1, 0)) := by
    refine ⟨fun x v => if h : ((Φ x).extend I).symm (N x (v.1, 0)) ∈ L then ⟨_, h⟩ else x,
      fun x v h => ?_⟩
    change ((if h : ((Φ x).extend I).symm (N x (v.1, 0)) ∈ L then (⟨_, h⟩ : L) else x)).1 = _
    rw [dite_eq_left h]
  set chart : L → OpenPartialHomeomorph L (ManifoldHalfSpace (n + 1 + 1)) := fun x =>
    { toFun := fun y => ⟨((N x).symm ((Φ x).extend I y.1)).1, fun j hj => by
        obtain rfl : j = 0 := Fin.ext hj
        exact hu0 x y.1⟩
      invFun := inv x
      source := Subtype.val ⁻¹' (Φ x).source
      target := {v | N x (v.1, 0) ∈ ((Φ x).extend I).target}
      map_source' := fun y hy => by
        have h1 : ((N x).symm ((Φ x).extend I y.1)).2 = 0 := (hlevel x y.1 hy).mp y.2
        change N x (((N x).symm ((Φ x).extend I y.1)).1, 0) ∈ ((Φ x).extend I).target
        have h2 : (((N x).symm ((Φ x).extend I y.1)).1, (0 : ℝ)) =
            (N x).symm ((Φ x).extend I y.1) := Prod.ext rfl h1.symm
        rw [h2, (N x).apply_symm_apply]
        exact ((Φ x).extend I).map_source (by rwa [(Φ x).extend_source])
      map_target' := fun v hv => by
        have h := htarget x v.1 hv
        change (inv x v).1 ∈ (Φ x).source
        rw [hinv x v h.2.1]
        exact h.1
      left_inv' := fun y hy => by
        have h1 : ((N x).symm ((Φ x).extend I y.1)).2 = 0 := (hlevel x y.1 hy).mp y.2
        have h2 : ((Φ x).extend I).symm (N x (((N x).symm ((Φ x).extend I y.1)).1, 0)) = y.1 := by
          have h3 : (((N x).symm ((Φ x).extend I y.1)).1, (0 : ℝ)) =
              (N x).symm ((Φ x).extend I y.1) := Prod.ext rfl h1.symm
          rw [h3, (N x).apply_symm_apply]
          exact ((Φ x).extend I).left_inv (by rw [(Φ x).extend_source]; exact hy)
        have h3 : ((Φ x).extend I).symm
            (N x (((N x).symm ((Φ x).extend I y.1)).1, 0)) ∈ L := by rw [h2]; exact y.2
        exact Subtype.ext ((hinv x _ h3).trans h2)
      right_inv' := fun v hv => by
        have h := htarget x v.1 hv
        refine Subtype.ext ?_
        change ((N x).symm ((Φ x).extend I (inv x v).1)).1 = v.1
        rw [hinv x v h.2.1, h.2.2.1, (N x).symm_apply_apply]
      open_source := (Φ x).open_source.preimage continuous_subtype_val
      open_target := by
        have h1 : {v : ManifoldHalfSpace (n + 1 + 1) | N x (v.1, 0) ∈ ((Φ x).extend I).target} =
            (fun v : ManifoldHalfSpace (n + 1 + 1) => I.symm (N x (v.1, 0))) ⁻¹' (Φ x).target ∩
              {v | 0 < v.1 1} := by
          ext v
          constructor
          · intro hv
            refine ⟨?_, (htarget x v.1 hv).2.2.2⟩
            rw [mem_ofPred_eq, (Φ x).extend_target] at hv
            exact hv.1
          · intro hv
            change N x (v.1, 0) ∈ ((Φ x).extend I).target
            rw [(Φ x).extend_target]
            refine ⟨hv.1, ?_⟩
            exact (mem_range_normalForm n (i x) _ _).mpr ⟨v.2 0 rfl, le_of_lt hv.2⟩
        rw [h1]
        have hc : Continuous fun v : ManifoldHalfSpace (n + 1 + 1) => I.symm (N x (v.1, 0)) :=
          I.continuous_symm.comp ((N x).continuous.comp
            (continuous_subtype_val.prodMk continuous_const))
        exact ((Φ x).open_target.preimage hc).inter
          (isOpen_lt continuous_const ((continuous_apply 1).comp continuous_subtype_val))
      continuousOn_toFun := by
        refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
        have h1 : ContinuousOn (fun y : L => (Φ x).extend I y.1)
            (Subtype.val ⁻¹' (Φ x).source) :=
          ((Φ x).continuousOn_extend (I := I)).comp continuous_subtype_val.continuousOn
            fun y hy => by rwa [(Φ x).extend_source]
        exact ((continuous_fst.comp (N x).symm.continuous).comp_continuousOn h1)
      continuousOn_invFun := by
        refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
        have h1 : ContinuousOn (fun v : ManifoldHalfSpace (n + 1 + 1) =>
            ((Φ x).extend I).symm (N x (v.1, 0))) {v | N x (v.1, 0) ∈ ((Φ x).extend I).target} :=
          ((Φ x).continuousOn_extend_symm (I := I)).comp
            ((N x).continuous.comp (continuous_subtype_val.prodMk continuous_const)).continuousOn
            fun v hv => hv
        exact h1.congr fun v hv => hinv x v (htarget x v.1 hv).2.1 } with hchartdef
  have hmem : ∀ x : L, x ∈ (chart x).source := fun x => hxΦ x
  let charts : ChartedSpace (ManifoldHalfSpace (n + 1 + 1)) L :=
    { atlas := range chart
      chartAt := chart
      mem_chart_source := hmem
      chart_mem_atlas := mem_range_self }
  have hsmooth : IsManifold J ∞ L := by
    refine isManifold_of_contDiffOn J ∞ L ?_
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    set χ := I.extendCoordChange (Φ x) (Φ y) with hχ
    have h1 : ContDiffOn ℝ ∞ χ χ.source :=
      ModelWithCorners.contDiffOn_extendCoordChange (hΦ x) (hΦ y)
    have h2 : ContDiff ℝ ∞ fun u : Fin (n + 2) → ℝ => N x (u, 0) :=
      (N x).contDiff.comp (contDiff_id.prodMk contDiff_const)
    have h3 : ContDiff ℝ ∞ fun z => ((N y).symm z).1 := contDiff_fst.comp (N y).symm.contDiff
    have hsub : ∀ u ∈ J.symm ⁻¹' ((chart x).symm ≫ₕ chart y).source ∩ range J,
        N x (u, 0) ∈ χ.source ∧
          J ((chart y) ((chart x).symm (J.symm u))) = ((N y).symm (χ (N x (u, 0)))).1 := by
      intro u hu
      have hJu : (J.symm u).1 = u := J.right_inv hu.2
      have ht : N x (u, 0) ∈ ((Φ x).extend I).target := by
        have h := hu.1.1
        change N x ((J.symm u).1, 0) ∈ ((Φ x).extend I).target at h
        rwa [hJu] at h
      have hh := htarget x u ht
      have hsy : ((chart x).symm (J.symm u)).1 = ((Φ x).extend I).symm (N x (u, 0)) := by
        have h := hinv x (J.symm u) (by rw [hJu]; exact hh.2.1)
        rwa [hJu] at h
      have hy : ((Φ x).extend I).symm (N x (u, 0)) ∈ (Φ y).source := by
        have h : ((chart x).symm (J.symm u)).1 ∈ (Φ y).source := hu.1.2
        rwa [hsy] at h
      constructor
      · rw [hχ]
        simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
          PartialEquiv.symm_source, mem_inter_iff, mem_preimage]
        exact ⟨ht, by rwa [(Φ y).extend_source]⟩
      · change ((N y).symm ((Φ y).extend I ((chart x).symm (J.symm u)).1)).1 = _
        rw [hsy]
        rfl
    refine ((h3.comp_contDiffOn (h1.comp h2.contDiffOn fun u hu => (hsub u hu).1))).congr
      fun u hu => ?_
    exact (hsub u hu).2
  have hcompact : CompactSpace L := isCompact_iff_compactSpace.mp hLc.isCompact
  let M : CompactManifold.{u} (manifoldModel (n + 1 + 1)) :=
    { carrier := L
      charts := charts
      smooth := hsmooth }
  refine ⟨{ manifold := M
            incl := (Subtype.val : L → c.total)
            isSmoothEmbedding := ⟨?_, IsEmbedding.subtypeVal⟩
            range_eq := Subtype.range_coe }⟩
  have himm : ∀ x : M, Manifold.IsImmersionAtOfComplement ℝ J I ∞
      (Subtype.val : L → c.total) x := by
    intro x
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      continuous_subtype_val.continuousAt (N x) (chart x) (Φ x) (hmem x) (hxΦ x) ?_ (hΦ x) ?_
    · exact IsManifold.subset_maximalAtlas (I := J) (mem_range_self x)
    · intro u hu
      rw [(chart x).extend_target] at hu
      have hJu : (J.symm u).1 = u := J.right_inv hu.2
      have ht : N x (u, 0) ∈ ((Φ x).extend I).target := by
        have h := hu.1
        change N x ((J.symm u).1, 0) ∈ ((Φ x).extend I).target at h
        rwa [hJu] at h
      have hh := htarget x u ht
      have hsy : (((chart x).extend J).symm u).1 = ((Φ x).extend I).symm (N x (u, 0)) := by
        have h := hinv x (J.symm u) (by rw [hJu]; exact hh.2.1)
        rwa [hJu] at h
      change (Φ x).extend I (((chart x).extend J).symm u).1 = N x (u, 0)
      rw [hsy, hh.2.2.1]
  exact Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) himm

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction
