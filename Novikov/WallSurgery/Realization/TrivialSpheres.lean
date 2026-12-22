module

public import Novikov.WallSurgery.Normal.Basic
public import Novikov.WallSurgery.Normal.Frame
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Realization

open Novikov.SmoothCobordism (CompactManifold IsSmoothOpenEmbedding SurgeryTube HandleSphere)
open Novikov.WallSurgery.Normal

universe u v

theorem isSmoothOpenEmbedding_of_partialDiffeomorph {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace H' N] (Φ : PartialDiffeomorph I J M N ∞) (h : Φ.source = univ) :
    IsSmoothOpenEmbedding I J Φ := by
  have hd : IsLocalDiffeomorph I J ∞ Φ := fun x =>
    Φ.isLocalDiffeomorphAt I J ∞ (h ▸ mem_univ x)
  refine ⟨.of_continuous_injective_isOpenMap hd.isLocalHomeomorph.continuous (fun x y e => ?_)
    hd.isLocalHomeomorph.isOpenMap, hd⟩
  exact Φ.toPartialEquiv.injOn (h ▸ mem_univ x) (h ▸ mem_univ y) e

theorem exists_interiorBall {n : ℕ} (V : CompactManifold.{u} (manifoldModel n)) [Nonempty V] :
    ∃ κ : EuclideanSpace ℝ (Fin n) → V, IsSmoothOpenEmbedding (𝓡 n) (manifoldModel n) κ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  set c := extChartAt (manifoldModel n) x with hc
  obtain ⟨U, hUo, hxU, hU⟩ := mem_nhdsWithin.1
    (extChartAt_target_mem_nhdsWithin (I := manifoldModel n) x)
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1
    ((manifoldModel n).range_subset_closure_interior (mem_range_self (chartAt _ x x))) U hUo
    (by simpa only [extChartAt_coe, comp_apply] using hxU)
  set e := (EuclideanSpace.equiv (Fin n) ℝ) with he
  have hW : IsOpen (e ⁻¹' (U ∩ interior (range (manifoldModel n)))) :=
    (hUo.inter isOpen_interior).preimage e.continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW (e.symm y)
    (by rw [mem_preimage, e.apply_symm_apply]; exact ⟨hyU, hy⟩)
  set β := OpenPartialHomeomorph.univBall (e.symm y) r with hβ
  have hβs : β.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hβt : β.target = ball (e.symm y) r := OpenPartialHomeomorph.univBall_target _ hr
  have hmem : ∀ v, β v ∈ ball (e.symm y) r := fun v =>
    hβt ▸ β.map_source (hβs ▸ mem_univ v)
  have htarget : ∀ w ∈ ball (e.symm y) r, e w ∈ c.target := fun w hw =>
    hU ⟨(hball hw).1, interior_subset (hball hw).2⟩
  set T : Set V := c.source ∩ c ⁻¹' (e '' ball (e.symm y) r) with hT
  have hTo : IsOpen T := by
    have h : IsOpen (e '' ball (e.symm y) r) := e.toHomeomorph.isOpenMap _ isOpen_ball
    rw [hT, hc, extChartAt_source]
    exact isOpen_extChartAt_preimage x h
  let Φ : PartialDiffeomorph (𝓡 n) (manifoldModel n) (EuclideanSpace ℝ (Fin n)) V ∞ :=
    { toFun := fun v => c.symm (e (β v))
      invFun := fun p => β.symm (e.symm (c p))
      source := univ
      target := T
      map_source' := fun v _ => by
        refine ⟨c.map_target (htarget _ (hmem v)), ?_⟩
        rw [mem_preimage, c.right_inv (htarget _ (hmem v))]
        exact mem_image_of_mem _ (hmem v)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => by
        rw [c.right_inv (htarget _ (hmem v)), e.symm_apply_apply,
          β.left_inv (hβs ▸ mem_univ v)]
      right_inv' := fun p hp => by
        obtain ⟨w, hw, hwp⟩ := hp.2
        rw [← hwp, e.symm_apply_apply, β.right_inv (hβt ▸ hw), hwp, c.left_inv hp.1]
      open_source := isOpen_univ
      open_target := hTo
      contMDiffOn_toFun :=
        (contMDiffOn_extChartAt_symm x).comp
          ((e.contDiff.comp OpenPartialHomeomorph.contDiff_univBall).contMDiff.contMDiffOn)
          fun v _ => htarget _ (hmem v)
      contMDiffOn_invFun := by
        have h₁ : ContMDiffOn (manifoldModel n) 𝓘(ℝ, Fin n → ℝ) ∞ c T :=
          (contMDiffOn_extChartAt (x := x)).mono fun p hp => by
            rw [← extChartAt_source (manifoldModel n)]
            exact hp.1
        have h₂ : ContDiffOn ℝ ∞ (fun w => β.symm (e.symm w)) (e '' ball (e.symm y) r) :=
          OpenPartialHomeomorph.contDiffOn_univBall_symm.comp e.symm.contDiff.contDiffOn
            fun w hw => by
              obtain ⟨z, hz, rfl⟩ := hw
              rwa [e.symm_apply_apply]
        exact h₂.contMDiffOn.comp h₁ fun p hp => hp.2 }
  exact ⟨Φ, isSmoothOpenEmbedding_of_partialDiffeomorph Φ rfl⟩

section Standard

variable {p m : ℕ}

def tailL (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj i.succ)

def consL (t : ℝ) (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) t b.ofLp)

theorem consL_zero_tailL (v : EuclideanSpace ℝ (Fin (m + 1))) : consL (v 0) (tailL m v) = v := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem tailL_consL (t : ℝ) (b : EuclideanSpace ℝ (Fin m)) : tailL m (consL t b) = b := by
  ext i
  rfl

theorem norm_consL_sq (t : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ‖consL t b‖ ^ 2 = t ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rfl

theorem contDiff_consL {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {t : X → ℝ}
    {b : X → EuclideanSpace ℝ (Fin m)} {s : Set X} (ht : ContDiffOn ℝ ∞ t s)
    (hb : ContDiffOn ℝ ∞ b s) : ContDiffOn ℝ ∞ (fun x => consL (t x) (b x)) s := by
  refine (contDiffOn_piLp 2).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ht
  · exact (contDiffOn_piLp 2).1 hb j

def spread (v : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  OpenPartialHomeomorph.univUnitBall v

theorem spread_zero : spread (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 :=
  OpenPartialHomeomorph.univUnitBall_apply_zero

theorem norm_spread_lt (v : EuclideanSpace ℝ (Fin (m + 1))) : ‖spread v‖ < 1 := by
  have h := OpenPartialHomeomorph.univUnitBall.map_source
    (show v ∈ (OpenPartialHomeomorph.univUnitBall (E := EuclideanSpace ℝ (Fin (m + 1)))).source from
      mem_univ v)
  exact mem_ball_zero_iff.1 h

theorem contDiff_spread : ContDiff ℝ ∞ (spread (m := m)) :=
  OpenPartialHomeomorph.contDiff_univUnitBall

theorem hasFDerivAt_spread :
    HasFDerivAt (spread (m := m)) (ContinuousLinearMap.id ℝ _) 0 := by
  have hn : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (m + 1)) => 1 + ‖v‖ ^ 2)
      (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) 0 := by
    simpa using ((hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin (m + 1)))).hasFDerivAt
      |>.const_add 1)
  have hs := hn.sqrt (by norm_num)
  rw [smul_zero] at hs
  have hi := (hasDerivAt_inv (show √(1 + ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2) ≠ 0 by
    norm_num)).comp_hasFDerivAt 0 hs
  rw [smul_zero] at hi
  have h := hi.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin (m + 1))))
  refine h.congr_fderiv ?_
  ext v i
  simp

def stdAmbient (c : EuclideanSpace ℝ (Fin (p + 1)))
    (y : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m) :=
  (c + (1 + spread y.2 0 / 2) • y.1, (1 / 2 : ℝ) • tailL m (spread y.2))

def stdTube (c : EuclideanSpace ℝ (Fin (p + 1)))
    (y : HandleSphere (p + 1) × EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m) :=
  stdAmbient c ((y.1 : EuclideanSpace ℝ (Fin (p + 1))), y.2)

theorem contDiff_stdAmbient (c : EuclideanSpace ℝ (Fin (p + 1))) :
    ContDiff ℝ ∞ (stdAmbient (m := m) c) := by
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (p + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1)) => spread y.2 := contDiff_spread.comp contDiff_snd
  exact (contDiff_const.add ((contDiff_const.add
    (((contDiff_piLp 2).1 h 0).div_const 2)).smul contDiff_fst)).prodMk
    (((tailL m).contDiff.comp h).const_smul (1 / 2 : ℝ))

theorem stdTube_zero (c : EuclideanSpace ℝ (Fin (p + 1))) (z : HandleSphere (p + 1)) :
    stdTube (m := m) c (z, 0) = (c + (z : EuclideanSpace ℝ (Fin (p + 1))), 0) := by
  simp [stdTube, stdAmbient, spread_zero]

def stdTarget (c : EuclideanSpace ℝ (Fin (p + 1))) :
    Set (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m)) :=
  {y | (‖y.1 - c‖ - 1) ^ 2 + ‖y.2‖ ^ 2 < 1 / 4}

theorem isOpen_stdTarget (c : EuclideanSpace ℝ (Fin (p + 1))) :
    IsOpen (stdTarget (m := m) c) :=
  isOpen_lt (((continuous_fst.sub continuous_const).norm.sub continuous_const).pow 2
    |>.add (continuous_snd.norm.pow 2)) continuous_const

theorem half_lt_norm_of_mem_stdTarget {c : EuclideanSpace ℝ (Fin (p + 1))}
    {y : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m)} (hy : y ∈ stdTarget c) :
    1 / 2 < ‖y.1 - c‖ := by
  have h : (‖y.1 - c‖ - 1) ^ 2 + ‖y.2‖ ^ 2 < 1 / 4 := hy
  nlinarith [sq_nonneg ‖y.2‖, sq_nonneg (‖y.1 - c‖ - 1 / 2)]

def radialPoint (a : EuclideanSpace ℝ (Fin (p + 1))) : HandleSphere (p + 1) :=
  if h : a = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖a‖⁻¹ • a, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem coe_radialPoint {a : EuclideanSpace ℝ (Fin (p + 1))} (h : a ≠ 0) :
    (radialPoint a : EuclideanSpace ℝ (Fin (p + 1))) = ‖a‖⁻¹ • a := by
  rw [radialPoint, dite_eq_right h]

theorem contMDiffAt_radialPoint {a : EuclideanSpace ℝ (Fin (p + 1))} (h : a ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1))) (𝓡 p) ∞ (radialPoint (p := p)) a := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let W : Opens (EuclideanSpace ℝ (Fin (p + 1))) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  refine (contMDiffAt_subtype_iff (U := W) (x := ⟨a, h⟩)).1 ?_
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1))) ∞
      (fun w : W => ‖(w : EuclideanSpace ℝ (Fin (p + 1)))‖⁻¹ •
        (w : EuclideanSpace ℝ (Fin (p + 1)))) := fun w => by
    have hd : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (p + 1)) => ‖v‖⁻¹ • v) w.1 :=
      ((contDiffAt_norm ℝ w.2).inv (norm_ne_zero_iff.2 w.2)).smul contDiffAt_id
    exact hd.contMDiffAt.comp w contMDiff_subtype_val.contMDiffAt
  have hs : ∀ w : W, ‖(w : EuclideanSpace ℝ (Fin (p + 1)))‖⁻¹ •
      (w : EuclideanSpace ℝ (Fin (p + 1))) ∈
        sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 := fun w => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 w.2)]
  have e : (fun w : W => radialPoint (w : EuclideanSpace ℝ (Fin (p + 1)))) =
      Set.codRestrict _ _ hs := funext fun w => Subtype.ext (coe_radialPoint w.2)
  rw [e]
  exact (hf.codRestrict_sphere hs).contMDiffAt

theorem exists_stdTube_partialDiffeomorph (c : EuclideanSpace ℝ (Fin (p + 1))) :
    ∃ Φ : PartialDiffeomorph ((𝓡 p).prod (𝓡 (m + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m))
        (HandleSphere (p + 1) × EuclideanSpace ℝ (Fin (m + 1)))
        (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m)) ∞,
      Φ.source = univ ∧ Φ.target = stdTarget c ∧ ⇑Φ = stdTube c := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set β := OpenPartialHomeomorph.univUnitBall (E := EuclideanSpace ℝ (Fin (m + 1))) with hβ
  let q : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y => consL (2 * (‖y.1 - c‖ - 1)) ((2 : ℝ) • y.2)
  have hq : ∀ y ∈ stdTarget (m := m) c, q y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    intro y hy
    have h : (‖y.1 - c‖ - 1) ^ 2 + ‖y.2‖ ^ 2 < 1 / 4 := hy
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_consL_sq, norm_smul,
      Real.norm_two]
    nlinarith
  have hpos : ∀ v : EuclideanSpace ℝ (Fin (m + 1)), 0 < 1 + spread v 0 / 2 := fun v => by
    have h := (PiLp.norm_apply_le (spread v) 0).trans_lt (norm_spread_lt v)
    rw [Real.norm_eq_abs, abs_lt] at h
    linarith [h.1]
  have hsub : ∀ y : HandleSphere (p + 1) × EuclideanSpace ℝ (Fin (m + 1)),
      (stdTube (m := m) c y).1 - c =
        (1 + spread y.2 0 / 2) • (y.1 : EuclideanSpace ℝ (Fin (p + 1))) := fun y => by
    simp [stdTube, stdAmbient]
  have hnorm : ∀ y : HandleSphere (p + 1) × EuclideanSpace ℝ (Fin (m + 1)),
      ‖(stdTube (m := m) c y).1 - c‖ = 1 + spread y.2 0 / 2 := fun y => by
    rw [hsub, norm_smul, Real.norm_of_nonneg (hpos y.2).le,
      mem_sphere_zero_iff_norm.1 y.1.2, mul_one]
  have hqs : ∀ y : HandleSphere (p + 1) × EuclideanSpace ℝ (Fin (m + 1)),
      q (stdTube c y) = spread y.2 := fun y => by
    have h₂ : (2 : ℝ) • (stdTube (m := m) c y).2 = tailL m (spread y.2) := by
      change (2 : ℝ) • (1 / 2 : ℝ) • tailL m (spread y.2) = _
      rw [smul_smul]
      norm_num
    change consL (2 * (‖(stdTube (m := m) c y).1 - c‖ - 1)) ((2 : ℝ) • (stdTube (m := m) c y).2) = _
    rw [hnorm, h₂, show 2 * (1 + spread y.2 0 / 2 - 1) = spread y.2 0 by ring, consL_zero_tailL]
  let inv : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m) →
      HandleSphere (p + 1) × EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y => (radialPoint (y.1 - c), β.symm (q y))
  have hne : ∀ y ∈ stdTarget (m := m) c, y.1 - c ≠ 0 := fun y hy => by
    have := half_lt_norm_of_mem_stdTarget hy
    exact norm_pos_iff.1 (by linarith)
  refine ⟨{ toFun := stdTube c
            invFun := inv
            source := univ
            target := stdTarget c
            map_source' := fun y _ => ?_
            map_target' := fun _ _ => mem_univ _
            left_inv' := fun y _ => ?_
            right_inv' := fun y hy => ?_
            open_source := isOpen_univ
            open_target := isOpen_stdTarget c
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, rfl, rfl, rfl⟩
  · have h : ‖spread y.2‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).2 (norm_spread_lt _)
    rw [← consL_zero_tailL (spread y.2), norm_consL_sq] at h
    change (‖(stdTube (m := m) c y).1 - c‖ - 1) ^ 2 + ‖(stdTube (m := m) c y).2‖ ^ 2 < 1 / 4
    have h₂ : ‖(stdTube (m := m) c y).2‖ = 1 / 2 * ‖tailL m (spread y.2)‖ := by
      change ‖(1 / 2 : ℝ) • tailL m (spread y.2)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [hnorm, h₂]
    nlinarith
  · have h₀ : (stdTube (m := m) c y).1 - c ≠ 0 := by
      rw [← norm_pos_iff, hnorm]
      exact hpos _
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (radialPoint ((stdTube (m := m) c y).1 - c) : EuclideanSpace ℝ (Fin (p + 1))) = _
      rw [coe_radialPoint h₀, hnorm, hsub, inv_smul_smul₀ (hpos _).ne']
    · change β.symm (q (stdTube c y)) = y.2
      rw [hqs]
      exact β.left_inv (mem_univ _)
  · have h₀ := hne y hy
    have hr : β (β.symm (q y)) = q y := β.right_inv (hq y hy)
    have hs : spread (inv y).2 = q y := hr
    have ht : spread (inv y).2 0 = 2 * (‖y.1 - c‖ - 1) := by rw [hs]; rfl
    refine Prod.ext ?_ ?_
    · change c + (1 + spread (inv y).2 0 / 2) •
        (radialPoint (y.1 - c) : EuclideanSpace ℝ (Fin (p + 1))) = y.1
      rw [ht, coe_radialPoint h₀, show 1 + 2 * (‖y.1 - c‖ - 1) / 2 = ‖y.1 - c‖ by ring,
        smul_inv_smul₀ (norm_ne_zero_iff.2 h₀), add_sub_cancel]
    · change (1 / 2 : ℝ) • tailL m (spread (inv y).2) = y.2
      rw [hs]
      change (1 / 2 : ℝ) • tailL m (consL _ _) = y.2
      rw [tailL_consL, smul_smul]
      norm_num
  · exact ((contDiff_stdAmbient c).contMDiff.comp_contMDiffOn (I := (𝓡 p).prod (𝓡 (m + 1)))
      (f := fun y : HandleSphere (p + 1) × EuclideanSpace ℝ (Fin (m + 1)) =>
        ((y.1 : EuclideanSpace ℝ (Fin (p + 1))), y.2))
      (((contMDiff_coe_sphere (m := ∞) (E := EuclideanSpace ℝ (Fin (p + 1))) (n := p)).comp
        contMDiff_fst).prodMk_space contMDiff_snd).contMDiffOn)
  · intro y hy
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk ?_ ?_)
    · exact (contMDiffAt_radialPoint (hne y hy)).comp y
        (contDiff_fst.sub contDiff_const).contMDiff.contMDiffAt
    · have h₁ : ContDiffAt ℝ ∞ q y := by
        have hn : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (p + 1)) ×
            EuclideanSpace ℝ (Fin m) => ‖y.1 - c‖) y :=
          (contDiffAt_fst.sub contDiffAt_const).norm ℝ (hne y hy)
        refine (contDiff_consL (s := stdTarget (m := m) c) (fun z hz => ?_)
          (contDiff_snd.const_smul (2 : ℝ)).contDiffOn).contDiffAt
            ((isOpen_stdTarget c).mem_nhds hy)
        exact (contDiffAt_const.mul (((contDiffAt_fst.sub contDiffAt_const).norm ℝ (hne z hz)).sub
          contDiffAt_const)).contDiffWithinAt
      have h₂ : ContDiffAt ℝ ∞ β.symm (q y) :=
        OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt (isOpen_ball.mem_nhds (hq y hy))
      exact (h₂.comp y h₁).contMDiffAt

theorem mfderiv_stdTube (c : EuclideanSpace ℝ (Fin (p + 1))) (z : HandleSphere (p + 1))
    (v : EuclideanSpace ℝ (Fin p)) (e : EuclideanSpace ℝ (Fin (m + 1))) :
    mfderiv ((𝓡 p).prod (𝓡 (m + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m)) (stdTube (m := m) c)
        (z, 0) (v, e) =
      ((show EuclideanSpace ℝ (Fin (p + 1)) from
          mfderiv (𝓡 p) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)))
            ((↑) : HandleSphere (p + 1) → EuclideanSpace ℝ (Fin (p + 1))) z v) +
          (e 0 / 2) • (z : EuclideanSpace ℝ (Fin (p + 1))), (1 / 2 : ℝ) • tailL m e) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set z' : EuclideanSpace ℝ (Fin (p + 1)) := (z : EuclideanSpace ℝ (Fin (p + 1))) with hz'
  have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (p + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1)) => spread y.2)
      (ContinuousLinearMap.snd ℝ _ _) (z', 0) := by
    have h := (hasFDerivAt_spread (m := m)).comp (z', (0 : EuclideanSpace ℝ (Fin (m + 1))))
      (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (p + 1))))
    rwa [ContinuousLinearMap.id_comp] at h
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (p + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1)) => spread y.2 0)
      ((EuclideanSpace.proj (0 : Fin (m + 1))).comp (ContinuousLinearMap.snd ℝ _ _)) (z', 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).hasFDerivAt.comp _ hs
  have h₁ := (((h0.mul_const (2 : ℝ)⁻¹).const_add 1).smul
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (z', (0 : EuclideanSpace ℝ (Fin (m + 1))))))).const_add c
  have h₂ := ((tailL m).hasFDerivAt.comp _ hs).const_smul (1 / 2 : ℝ)
  have h : HasFDerivAt (stdAmbient (m := m) c) _ (z', 0) := h₁.prodMk h₂
  have hcoe : ContMDiff (𝓡 p) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1))) ∞
      ((↑) : HandleSphere (p + 1) → EuclideanSpace ℝ (Fin (p + 1))) := contMDiff_coe_sphere
  have hι : MDifferentiableAt (𝓡 p) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)))
      ((↑) : HandleSphere (p + 1) → EuclideanSpace ℝ (Fin (p + 1))) z :=
    (hcoe z).mdifferentiableAt (by simp)
  have hid : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1))
      (id : EuclideanSpace ℝ (Fin (m + 1)) → _) 0 := mdifferentiableAt_id
  have hm := HasMFDerivAt.prodMap (p := (z, (0 : EuclideanSpace ℝ (Fin (m + 1)))))
    hι.hasMFDerivAt hid.hasMFDerivAt
  have hm' : HasMFDerivAt ((𝓡 p).prod (𝓡 (m + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (m + 1)))
      (Prod.map ((↑) : HandleSphere (p + 1) → EuclideanSpace ℝ (Fin (p + 1))) id)
      (z, (0 : EuclideanSpace ℝ (Fin (m + 1))))
      ((mfderiv (𝓡 p) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)))
          ((↑) : HandleSphere (p + 1) → EuclideanSpace ℝ (Fin (p + 1))) z).prodMap
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (id : EuclideanSpace ℝ (Fin (m + 1)) → _) 0)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hm
  have hc := h.hasMFDerivAt.comp (z, (0 : EuclideanSpace ℝ (Fin (m + 1)))) hm'
  change mfderiv _ _ (stdAmbient (m := m) c ∘ Prod.map Subtype.val id) (z, 0) (v, e) = _
  rw [hc.mfderiv]
  change (_, _) = (_, _)
  refine Prod.ext ?_ ?_
  · change (1 + spread (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 * 2⁻¹) •
        (show EuclideanSpace ℝ (Fin (p + 1)) from mfderiv (𝓡 p) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)))
          ((↑) : HandleSphere (p + 1) → EuclideanSpace ℝ (Fin (p + 1))) z v) +
        ((2 : ℝ)⁻¹ • (show EuclideanSpace ℝ (Fin (m + 1)) from mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
          (id : EuclideanSpace ℝ (Fin (m + 1)) → _) 0 e) 0) • z' = _
    rw [mfderiv_id, spread_zero]
    change (1 + (0 : ℝ) * 2⁻¹) • _ + ((2 : ℝ)⁻¹ * e 0) • z' = _
    rw [zero_mul, add_zero, one_smul, inv_mul_eq_div]
  · change (1 / 2 : ℝ) • tailL m (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
      (id : EuclideanSpace ℝ (Fin (m + 1)) → _) 0 e) = _
    rw [mfderiv_id]
    rfl

end Standard

section Turn

variable {p m : ℕ}

def lam (x : EuclideanSpace ℝ (Fin (p + 1))) : ℝ := √(1 - ‖x‖ ^ 2)

def turnFun (x : EuclideanSpace ℝ (Fin (p + 1)))
    (h : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :
    (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m)) × ℝ :=
  ((h.1 - (⟪x, h.1⟫ / (1 + lam x)) • x + (h.2 0 / 2) • x, (1 / 2 : ℝ) • tailL m h.2),
    ⟪x, h.1⟫ - lam x * (h.2 0 / 2))

def turnInv (x : EuclideanSpace ℝ (Fin (p + 1)))
    (y : (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m)) × ℝ) :
    EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (m + 1)) :=
  (y.1.1 - (⟪x, y.1.1⟫ / (1 + lam x)) • x + y.2 • x,
    consL (2 * (⟪x, y.1.1⟫ - lam x * y.2)) ((2 : ℝ) • y.1.2))

theorem lam_nonneg (x : EuclideanSpace ℝ (Fin (p + 1))) : 0 ≤ lam x := Real.sqrt_nonneg _

theorem norm_sq_eq_one_sub_lam {x : EuclideanSpace ℝ (Fin (p + 1))} (hx : ‖x‖ ≤ 1) :
    ‖x‖ ^ 2 = 1 - lam x ^ 2 := by
  have h : (0 : ℝ) ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [lam, Real.sq_sqrt h]
  ring

theorem rotate_rotate {x : EuclideanSpace ℝ (Fin (p + 1))} (hx : ‖x‖ ≤ 1)
    (a : EuclideanSpace ℝ (Fin (p + 1))) (t : ℝ) :
    let b := a - (⟪x, a⟫ / (1 + lam x)) • x + t • x
    let s := ⟪x, a⟫ - lam x * t
    b - (⟪x, b⟫ / (1 + lam x)) • x + s • x = a ∧ ⟪x, b⟫ - lam x * s = t := by
  intro b s
  have hl : (1 : ℝ) + lam x ≠ 0 := by have := lam_nonneg x; positivity
  have hxx : ⟪x, x⟫ = 1 - lam x ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sq_eq_one_sub_lam hx]
  have hb : ⟪x, b⟫ = lam x * ⟪x, a⟫ + t * (1 - lam x ^ 2) := by
    simp only [b, inner_add_right, inner_sub_right, real_inner_smul_right, hxx]
    field_simp
    ring
  constructor
  · have hc : -(⟪x, a⟫ / (1 + lam x)) + t - ⟪x, b⟫ / (1 + lam x) + s = 0 := by
      rw [hb]
      simp only [s]
      field_simp
      ring
    calc b - (⟪x, b⟫ / (1 + lam x)) • x + s • x
        = a + (-(⟪x, a⟫ / (1 + lam x)) + t - ⟪x, b⟫ / (1 + lam x) + s) • x := by
          simp only [b]
          module
      _ = a := by rw [hc, zero_smul, add_zero]
  · rw [hb]
    simp only [s]
    ring

def turn (x : EuclideanSpace ℝ (Fin (p + 1))) (hx : ‖x‖ ≤ 1) :
    (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (m + 1))) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m)) × ℝ where
  toFun := turnFun x
  invFun := turnInv x
  map_add' a b := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change (a.1 + b.1) - (⟪x, a.1 + b.1⟫ / (1 + lam x)) • x + ((a.2 0 + b.2 0) / 2) • x =
        (a.1 - (⟪x, a.1⟫ / (1 + lam x)) • x + (a.2 0 / 2) • x) +
          (b.1 - (⟪x, b.1⟫ / (1 + lam x)) • x + (b.2 0 / 2) • x)
      rw [inner_add_right, add_div, add_div]
      module
    · change (1 / 2 : ℝ) • tailL m (a.2 + b.2) =
        (1 / 2 : ℝ) • tailL m a.2 + (1 / 2 : ℝ) • tailL m b.2
      rw [map_add, smul_add]
    · change ⟪x, a.1 + b.1⟫ - lam x * ((a.2 0 + b.2 0) / 2) =
        (⟪x, a.1⟫ - lam x * (a.2 0 / 2)) + (⟪x, b.1⟫ - lam x * (b.2 0 / 2))
      rw [inner_add_right]
      ring
  map_smul' r a := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change (r • a.1) - (⟪x, r • a.1⟫ / (1 + lam x)) • x + ((r * a.2 0) / 2) • x =
        r • (a.1 - (⟪x, a.1⟫ / (1 + lam x)) • x + (a.2 0 / 2) • x)
      rw [real_inner_smul_right, mul_div_assoc, mul_div_assoc]
      module
    · change (1 / 2 : ℝ) • tailL m (r • a.2) = r • (1 / 2 : ℝ) • tailL m a.2
      rw [map_smul, smul_comm]
    · change ⟪x, r • a.1⟫ - lam x * ((r * a.2 0) / 2) = r * (⟪x, a.1⟫ - lam x * (a.2 0 / 2))
      rw [real_inner_smul_right]
      ring
  left_inv h := by
    have key := rotate_rotate hx h.1 (h.2 0 / 2)
    refine Prod.ext key.1 ?_
    change consL (2 * (⟪x, h.1 - (⟪x, h.1⟫ / (1 + lam x)) • x + (h.2 0 / 2) • x⟫ -
      lam x * (⟪x, h.1⟫ - lam x * (h.2 0 / 2)))) ((2 : ℝ) • (1 / 2 : ℝ) • tailL m h.2) = h.2
    rw [key.2, smul_smul, show (2 : ℝ) * (h.2 0 / 2) = h.2 0 by ring,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, consL_zero_tailL]
  right_inv y := by
    have key := rotate_rotate hx y.1.1 y.2
    have h₀ : (turnInv x y).2 0 / 2 = ⟪x, y.1.1⟫ - lam x * y.2 := by
      change 2 * (⟪x, y.1.1⟫ - lam x * y.2) / 2 = _
      ring
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change (turnInv x y).1 - (⟪x, (turnInv x y).1⟫ / (1 + lam x)) • x +
        ((turnInv x y).2 0 / 2) • x = y.1.1
      rw [h₀]
      exact key.1
    · change (1 / 2 : ℝ) • tailL m (consL _ ((2 : ℝ) • y.1.2)) = y.1.2
      rw [tailL_consL, smul_smul]
      norm_num
    · change ⟪x, (turnInv x y).1⟫ - lam x * ((turnInv x y).2 0 / 2) = y.2
      rw [h₀]
      exact key.2

theorem continuous_turnFun (h : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :
    Continuous fun x : EuclideanSpace ℝ (Fin (p + 1)) => turnFun x h := by
  have hl : Continuous fun x : EuclideanSpace ℝ (Fin (p + 1)) => lam x :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
  have hi : Continuous fun x : EuclideanSpace ℝ (Fin (p + 1)) => ⟪x, h.1⟫ :=
    continuous_id.inner continuous_const
  have hd : Continuous fun x : EuclideanSpace ℝ (Fin (p + 1)) => ⟪x, h.1⟫ / (1 + lam x) :=
    hi.div (continuous_const.add hl) fun x => by have := lam_nonneg x; positivity
  exact ((((continuous_const (y := h.1)).sub (hd.smul continuous_id)).add
    ((continuous_const (y := h.2 0 / 2)).smul continuous_id)).prodMk
    (continuous_const (y := (1 / 2 : ℝ) • tailL m h.2))).prodMk
    (hi.sub (hl.mul (continuous_const (y := h.2 0 / 2))))

theorem turnFun_sphere {x : EuclideanSpace ℝ (Fin (p + 1))} (hx : ‖x‖ = 1)
    {a : EuclideanSpace ℝ (Fin (p + 1))} (ha : ⟪x, a⟫ = 0) (r : ℝ)
    (e : EuclideanSpace ℝ (Fin (m + 1))) :
    turnFun x (a + r • x, e) = ((a + (e 0 / 2) • x, (1 / 2 : ℝ) • tailL m e), r) := by
  have hl : lam x = 0 := by rw [lam, hx]; norm_num
  have hi : ⟪x, a + r • x⟫ = r := by
    rw [inner_add_right, ha, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  simp only [turnFun, hl, hi, add_zero, div_one, zero_mul, sub_zero, add_sub_cancel_right]

end Turn

section Spheres

variable {p m : ℕ} {V : CompactManifold.{u} (manifoldModel (p + 1 + m))}
  {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {φ : C(V, X)} {s : ℕ}

theorem framingExtends_of_chart (F : StableFraming (manifoldModel (p + 1 + m)) (ξ.pullback φ) s)
    (κ : EuclideanSpace ℝ (Fin (p + 1 + m)) → V)
    (hκ : IsSmoothOpenEmbedding (𝓡 (p + 1 + m)) (manifoldModel (p + 1 + m)) κ)
    (L : (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (p + 1 + m)))
    (c : EuclideanSpace ℝ (Fin (p + 1)))
    (g : C(closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1, X))
    (hg : ∀ x, g x = φ (κ (L (c + x.1, 0)))) :
    FramingExtends (q := p + 1) (m := m) F (fun y => κ (L (stdTube c y))) g := by
  let pt : closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 →
      EuclideanSpace ℝ (Fin (p + 1 + m)) := fun x => L (c + x.1, 0)
  have hpt : Continuous pt :=
    L.continuous.comp ((continuous_const.add continuous_subtype_val).prodMk continuous_const)
  have hn : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1, ‖x.1‖ ≤ 1 := fun x =>
    mem_closedBall_zero_iff.1 x.2
  let D : EuclideanSpace ℝ (Fin (p + 1 + m)) → EuclideanSpace ℝ (Fin (p + 1 + m)) →L[ℝ]
      (Fin (p + 1 + m) → ℝ) := fun y => mfderiv (𝓡 (p + 1 + m)) (manifoldModel (p + 1 + m)) κ y
  let dκ : EuclideanSpace ℝ (Fin (p + 1 + m)) → EuclideanSpace ℝ (Fin (p + 1 + m)) ≃L[ℝ]
      (Fin (p + 1 + m) → ℝ) := fun y =>
    hκ.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) y
  have hdκ : ∀ y v, dκ y v = D y v := fun y v =>
    DFunLike.congr_fun (hκ.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) y) v
  let M : closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 →
      (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (m + 1))) ≃L[ℝ]
        (Fin (p + 1 + m) → ℝ) × ℝ := fun x =>
    (turn x.1 (hn x)).toContinuousLinearEquiv.trans
      ((L.trans (dκ (pt x))).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  have hM : ∀ x h, M x h = (D (pt x) (L (turnFun x.1 h).1), (turnFun x.1 h).2) := fun x h =>
    Prod.ext (hdκ _ _) rfl
  let B := Fin ξ.amb → ℝ
  let C := Fin s → ℝ
  let S : closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 →
      ((EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (m + 1))) × B × C) ≃ₗ[ℝ]
        ((Fin (p + 1 + m) → ℝ) × B × C) × ℝ := fun x =>
    { toFun := fun a => (((M x a.1).1, a.2.1, a.2.2), (M x a.1).2)
      invFun := fun b => ((M x).symm (b.1.1, b.2), b.1.2.1, b.1.2.2)
      map_add' := fun a b => by
        refine Prod.ext (Prod.ext ?_ rfl) ?_
        · change (M x (a.1 + b.1)).1 = (M x a.1).1 + (M x b.1).1
          rw [map_add]
          rfl
        · change (M x (a.1 + b.1)).2 = (M x a.1).2 + (M x b.1).2
          rw [map_add]
          rfl
      map_smul' := fun r a => by
        refine Prod.ext (Prod.ext ?_ rfl) ?_
        · change (M x (r • a.1)).1 = r • (M x a.1).1
          rw [map_smul]
          rfl
        · change (M x (r • a.1)).2 = r • (M x a.1).2
          rw [map_smul]
          rfl
      left_inv := fun a => by
        refine Prod.ext ?_ rfl
        exact (M x).symm_apply_apply a.1
      right_inv := fun b => by
        refine Prod.ext (Prod.ext ?_ rfl) ?_
        · change (M x ((M x).symm (b.1.1, b.2))).1 = b.1.1
          rw [(M x).apply_symm_apply]
        · change (M x ((M x).symm (b.1.1, b.2))).2 = b.2
          rw [(M x).apply_symm_apply] }
  let R : (((Fin (p + 1 + m) → ℝ) × (Fin ξ.rank → ℝ) × C) × ℝ) ≃ₗ[ℝ]
      (Fin (p + 1 + m) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + 1) → ℝ) :=
    { toFun := fun y => (y.1.1, y.1.2.1, Fin.snoc (α := fun _ => ℝ) y.1.2.2 y.2)
      invFun := fun z => ((z.1, z.2.1, Fin.init z.2.2), z.2.2 (Fin.last s))
      map_add' := fun a b => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        change Fin.snoc (α := fun _ => ℝ) (a.1.2.2 + b.1.2.2) (a.2 + b.2) i =
          Fin.snoc (α := fun _ => ℝ) a.1.2.2 a.2 i + Fin.snoc (α := fun _ => ℝ) b.1.2.2 b.2 i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc]
          rfl
      map_smul' := fun r a => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        change Fin.snoc (α := fun _ => ℝ) (r • a.1.2.2) (r * a.2) i =
          r * Fin.snoc (α := fun _ => ℝ) a.1.2.2 a.2 i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc]
          rfl
      left_inv := fun a => by simp
      right_inv := fun z => by simp }
  let G : V → ((Fin (p + 1 + m) → ℝ) × B × C) →L[ℝ] (Fin (p + 1 + m) → ℝ) × (Fin ξ.rank → ℝ) × C :=
    fun y => F.toFun y
  let Φ : closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 →
      ((EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (m + 1))) × B × C) →L[ℝ]
        (Fin (p + 1 + m) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + 1) → ℝ) := fun x =>
    R.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.prodMap (G (κ (pt x))) (ContinuousLinearMap.id ℝ ℝ)).comp
        (S x).toContinuousLinearEquiv.toContinuousLinearMap)
  have hΦ : ∀ x a, Φ x a =
      R (G (κ (pt x)) ((M x a.1).1, a.2.1, a.2.2), (M x a.1).2) := fun _ _ => rfl
  have hproj : ∀ x, ξ.proj (g x) = (ξ.pullback φ).proj (κ (pt x)) := fun x => by
    rw [hg]
    rfl
  refine ⟨0, Φ, ?_, fun x h w cc => ?_, fun x => ?_, fun z v r e w cc => ?_⟩
  · refine continuous_clm_apply.2 fun a => ?_
    have h₁ : Continuous fun x : closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 =>
        (turnFun x.1 a.1 : (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m)) × ℝ) :=
      (continuous_turnFun a.1).comp continuous_subtype_val
    have h₂ : Continuous fun x : closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 =>
        (⟨pt x, L (turnFun x.1 a.1).1⟩ :
        TangentBundle (𝓡 (p + 1 + m)) (EuclideanSpace ℝ (Fin (p + 1 + m)))) :=
      (tangentBundleModelSpaceHomeomorph (𝓡 (p + 1 + m))).symm.continuous.comp
        (hpt.prodMk (L.continuous.comp (continuous_fst.comp h₁)))
    have h₃ := ((hκ.isLocalDiffeomorph.contMDiff).continuous_tangentMap (by simp)).comp h₂
    have h₄ := F.continuous.comp (h₃.prodMk
      (continuous_const (y := (a.2.1, a.2.2)) : Continuous fun _ : closedBall
        (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 => (a.2.1, a.2.2)))
    have h₅ : Continuous fun y : ((Fin (p + 1 + m) → ℝ) × (Fin ξ.rank → ℝ) × C) × ℝ => R y :=
      R.toContinuousLinearEquiv.continuous
    have e : (fun x => Φ x a) = fun x => R (G (κ (pt x))
        (D (pt x) (L (turnFun x.1 a.1).1), a.2.1, a.2.2), (turnFun x.1 a.1).2) := funext fun x => by
      rw [hΦ, hM]
    rw [e]
    exact h₅.comp (h₄.prodMk (continuous_snd.comp h₁))
  · rw [hΦ, hΦ, hproj]
    exact congrArg (fun y => R (y, (M x h).2)) (F.apply_proj _ _ _ _)
  · have h₁ : BijOn (S x) {a | ξ.proj (g x) a.2.1 = a.2.1}
        ({b | (ξ.pullback φ).proj (κ (pt x)) b.2.1 = b.2.1} ×ˢ univ) := by
      refine ⟨fun a ha => ⟨?_, mem_univ _⟩, (S x).injective.injOn, fun b hb => ?_⟩
      · change (ξ.pullback φ).proj (κ (pt x)) a.2.1 = a.2.1
        rw [← hproj]
        exact ha
      · refine ⟨(S x).symm b, ?_, (S x).apply_symm_apply b⟩
        change ξ.proj (g x) b.1.2.1 = b.1.2.1
        rw [hproj]
        exact hb.1
    have h₂ : BijOn (Prod.map (G (κ (pt x))) (id : ℝ → ℝ))
        ({b | (ξ.pullback φ).proj (κ (pt x)) b.2.1 = b.2.1} ×ˢ univ) (univ ×ˢ univ) :=
      (F.bijOn (κ (pt x))).prodMap bijective_id.bijOn_univ
    rw [univ_prod_univ] at h₂
    exact (R.bijective.bijOn_univ.comp h₂).comp h₁
  · intro y
    have h0 : stdTube (m := m) c (z, 0) = (c + (z : EuclideanSpace ℝ (Fin (p + 1))), 0) :=
      stdTube_zero c z
    have hbase : κ (L (stdTube c (z, 0))) = κ (pt (sphereToBall z)) := by
      rw [h0]
      rfl
    set a : EuclideanSpace ℝ (Fin (p + 1)) :=
      mfderiv (𝓡 p) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)))
        ((↑) : HandleSphere (p + 1) → EuclideanSpace ℝ (Fin (p + 1))) z v with ha
    have hz : ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    have horth : ⟪(z : EuclideanSpace ℝ (Fin (p + 1))), a⟫ = 0 := by
      have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      have hmem : a ∈ (ℝ ∙ (z : EuclideanSpace ℝ (Fin (p + 1))))ᗮ := by
        rw [← range_mvfderiv_subtypeVal (n := p) z]
        exact ⟨v, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hmem
    have htube : mfderiv (tubeModel (p + 1) m) (manifoldModel (p + 1 + m))
        (fun y => κ (L (stdTube c y))) (z, 0) (v, e) =
          D (pt (sphereToBall z)) (L (a + (e 0 / 2) • (z : EuclideanSpace ℝ (Fin (p + 1))),
            (1 / 2 : ℝ) • tailL m e)) := by
      obtain ⟨Φs, hs, _, hfun⟩ := exists_stdTube_partialDiffeomorph (m := m) c
      have h₁ : MDifferentiableAt ((𝓡 p).prod (𝓡 (m + 1)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m)) (stdTube c) (z, 0) :=
        hfun ▸ Φs.mdifferentiableAt (by simp) (hs ▸ mem_univ _)
      have h₂ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m))
          (𝓡 (p + 1 + m)) L (stdTube c (z, 0)) := L.differentiableAt.mdifferentiableAt
      have h₃ : MDifferentiableAt (𝓡 (p + 1 + m)) (manifoldModel (p + 1 + m)) κ
          (L (stdTube c (z, 0))) :=
        (hκ.isLocalDiffeomorph.contMDiff _).mdifferentiableAt (by simp)
      have h₄ := mfderiv_comp (z, (0 : EuclideanSpace ℝ (Fin (m + 1)))) h₃ (h₂.comp _ h₁)
      have h₅ := mfderiv_comp (z, (0 : EuclideanSpace ℝ (Fin (m + 1)))) h₂ h₁
      change mfderiv ((𝓡 p).prod (𝓡 (m + 1))) (manifoldModel (p + 1 + m))
        (κ ∘ L ∘ stdTube c) (z, 0) (v, e) = _
      rw [h₄, h₅, mfderiv_eq_fderiv, L.fderiv]
      change D (L (stdTube c (z, 0))) (L (mfderiv ((𝓡 p).prod (𝓡 (m + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m)) (stdTube (m := m) c)
          (z, 0) (v, e))) = _
      rw [mfderiv_stdTube, h0]
      rfl
    have hturn : M (sphereToBall z) (a + r • (z : EuclideanSpace ℝ (Fin (p + 1))), e) =
        (D (pt (sphereToBall z)) (L (a + (e 0 / 2) • (z : EuclideanSpace ℝ (Fin (p + 1))),
          (1 / 2 : ℝ) • tailL m e)), r) := by
      rw [hM]
      have h := turnFun_sphere (m := m) hz horth r e
      exact congrArg (fun q => (D (pt (sphereToBall z)) (L q.1), q.2)) h
    have hy : G (κ (pt (sphereToBall z)))
        ((D (pt (sphereToBall z)) (L (a + (e 0 / 2) • (z : EuclideanSpace ℝ (Fin (p + 1))),
          (1 / 2 : ℝ) • tailL m e)), w, cc) : (Fin (p + 1 + m) → ℝ) × B × C) = y := by
      rw [← htube, ← hbase]
      rfl
    have hsnoc : appendStab (s + 1) 0
        (Fin.snoc (α := fun _ => ℝ) y.2.2 r, fun i => cc (Fin.natAdd s i)) =
          Fin.snoc (α := fun _ => ℝ) y.2.2 r := by
      funext i
      rw [appendStab_apply]
      exact Fin.append_right_nil _ _ rfl ▸ rfl
    change Φ (sphereToBall z) ((a + r • (z : EuclideanSpace ℝ (Fin (p + 1))), e), w, cc) =
      (y.1, y.2.1, appendStab (s + 1) 0
        (Fin.snoc (α := fun _ => ℝ) y.2.2 r, fun i => cc (Fin.natAdd s i)))
    rw [hsnoc, hΦ, hturn, hy]
    rfl

theorem exists_trivial_spheres (V : CompactManifold.{u} (manifoldModel (p + 1 + m))) [Nonempty V]
    (r : ℕ) :
    ∃ (T : Fin r → SurgeryTube V (p + 1) m)
      (h : Fin r → C(closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1, V)),
      Pairwise (fun i j => Disjoint (range (T i).toFun) (range (T j).toFun)) ∧
      (∀ i z, h i (sphereToBall z) = (T i).toFun (z, 0)) ∧
      ∀ (i : Fin r) (X : Type v) [TopologicalSpace X] (ξ : ProjectionBundle X) (φ : C(V, X))
        (s : ℕ) (F : StableFraming (manifoldModel (p + 1 + m)) (ξ.pullback φ) s),
        FramingExtends F (T i).toFun (φ.comp (h i)) := by
  obtain ⟨κ, hκ⟩ := exists_interiorBall V
  let L : (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (p + 1 + m)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let c : Fin r → EuclideanSpace ℝ (Fin (p + 1)) := fun i => EuclideanSpace.single 0 (5 * (i : ℝ))
  have htube : ∀ i, IsSmoothOpenEmbedding ((𝓡 p).prod (𝓡 (m + 1))) (manifoldModel (p + 1 + m))
      (fun y => κ (L (stdTube (m := m) (c i) y))) := fun i => by
    obtain ⟨Φ, hs, _, hfun⟩ := exists_stdTube_partialDiffeomorph (m := m) (c i)
    have h₁ := isSmoothOpenEmbedding_of_partialDiffeomorph Φ hs
    rw [hfun] at h₁
    refine ⟨hκ.isOpenEmbedding.comp (L.toHomeomorph.isOpenEmbedding.comp h₁.isOpenEmbedding),
      fun y => ?_⟩
    have h₂ : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m))
        (𝓡 (p + 1 + m)) ∞ L (stdTube (m := m) (c i) y) :=
      (L.toDiffeomorph.isLocalDiffeomorph) _
    exact IsLocalDiffeomorphAt.comp (hf := h₁.isLocalDiffeomorph y)
      (hg := IsLocalDiffeomorphAt.comp (hf := h₂) (hg := hκ.isLocalDiffeomorph _))
  let g : Fin r → C(closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1, V) := fun i =>
    ⟨fun x => κ (L (c i + x.1, 0)), hκ.isOpenEmbedding.continuous.comp
      (L.continuous.comp ((continuous_const.add continuous_subtype_val).prodMk continuous_const))⟩
  refine ⟨fun i => ⟨rfl, fun y => κ (L (stdTube (c i) y)), htube i⟩, g, fun i j hij => ?_,
    fun i z => ?_, fun i X _ ξ φ s F => ?_⟩
  · have hball : ∀ (k : Fin r) y, ‖(stdTube (m := m) (c k) y).1 - c k‖ < 3 / 2 := fun k y => by
      have h := (PiLp.norm_apply_le (spread y.2) 0).trans_lt (norm_spread_lt y.2)
      rw [Real.norm_eq_abs, abs_lt] at h
      change ‖c k + (1 + spread y.2 0 / 2) • (y.1 : EuclideanSpace ℝ (Fin (p + 1))) - c k‖ < _
      rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 y.1.2, mul_one,
        Real.norm_of_nonneg (by linarith [h.1])]
      linarith [h.2]
    refine disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨y, rfl⟩ := hv
    obtain ⟨y', hy'⟩ := hv'
    have he := congrArg Prod.fst (L.injective (hκ.isOpenEmbedding.injective hy'))
    have h₁ := hball i y
    have h₂ := hball j y'
    rw [he] at h₂
    have h₃ : ‖c i - c j‖ < 3 := by
      have := norm_sub_le_norm_sub_add_norm_sub (c i) (stdTube (m := m) (c i) y).1 (c j)
      rw [norm_sub_rev (c i) (stdTube (m := m) (c i) y).1] at this
      linarith
    have h₄ : c i - c j = EuclideanSpace.single 0 (5 * ((i : ℝ) - j)) := by
      ext k
      by_cases hk : k = 0 <;> simp [c, hk, mul_sub]
    rw [h₄, PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
      at h₃
    have h₅ : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
        have := Fin.val_injective.ne hij
        omega
      exact_mod_cast Int.one_le_abs this
    linarith
  · change κ (L (c i + z.1, 0)) = κ (L (stdTube (c i) (z, 0)))
    rw [stdTube_zero]
  · exact framingExtends_of_chart F κ hκ L (c i) (φ.comp (g i)) fun _ => rfl

theorem exists_trivial_spheres_inImmersionClass (V : CompactManifold.{u} (manifoldModel (p + 1 + m)))
    [Nonempty V] (r : ℕ) :
    ∃ T : Fin r → SurgeryTube V (p + 1) m,
      Pairwise (fun i j => Disjoint (range (T i).toFun) (range (T j).toFun)) ∧
      ∀ (i : Fin r) (X : Type v) [TopologicalSpace X] (ξ : ProjectionBundle X) (φ : C(V, X))
        (s : ℕ) (F : StableFraming (manifoldModel (p + 1 + m)) (ξ.pullback φ) s),
        ∃ α : SphereDatum φ (p + 1), (∀ z, α.sphere z = (T i).toFun (z, 0)) ∧ α.IsTrivial ∧
          InImmersionClass F α (T i).toFun := by
  obtain ⟨T, h, hd, hh, hF⟩ := exists_trivial_spheres.{u, v} (p := p) (m := m) V r
  refine ⟨T, hd, fun i X _ ξ φ s F => ?_⟩
  let σ : C(HandleSphere (p + 1), V) :=
    ⟨fun z => (T i).toFun (z, 0), (T i).isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const)⟩
  let α : SphereDatum φ (p + 1) := ⟨σ, φ.comp (h i), fun z => congrArg φ (hh i z)⟩
  refine ⟨α, fun _ => rfl, ⟨h i, hh i, ContinuousMap.HomotopicRel.refl _⟩,
    (T i).isSmoothOpenEmbedding.isLocalDiffeomorph, α, ?_, fun _ => rfl, hF i X ξ φ s F⟩
  exact ⟨σ.comp ContinuousMap.snd, α.disc.comp ContinuousMap.snd, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ z => α.disc_sphere z⟩

end Spheres

end Novikov.WallSurgery.Realization
