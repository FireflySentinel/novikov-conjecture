module

public import Novikov.WallSurgery.Tori.CobordismOfEquivMap

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold closedModel)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal
  (ProjectionBundle StableFraming appendStab liftTo contMDiffAt_liftTo ModelEmbedding Recharted
    toRecharted ofRecharted injective_mfderiv_of_eventually contMDiffAt_interval)

variable {k n : ℕ} (y : StructureRep k n)

variable {y' : StructureRep k n} (D : FaceHomotopy y y')

def faceRadius (w : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  min 1 (max 0 (merSig w ^ 2 + merDep w / 16))

def faceGate (r : ℝ) : ℝ := max 0 (min 1 (8 * r - 2))

def faceDiscProj (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) :=
  (faceGate ‖discX w‖ * (1 - faceRadius w / 2)) • merDir w

theorem norm_faceDiscProj (w : EuclideanSpace ℝ (Fin (k + 1))) : ‖faceDiscProj w‖ ≤ 1 := by
  have h1 : 0 ≤ faceRadius w := le_min zero_le_one (le_max_left _ _)
  have h2 : faceRadius w ≤ 1 := min_le_left _ _
  have h3 : 0 ≤ faceGate ‖discX w‖ := le_max_left _ _
  have h4 : faceGate ‖discX w‖ ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h5 : ‖merDir w‖ ≤ 1 := norm_merDir_le w
  have h6 : 0 ≤ faceGate ‖discX w‖ * (1 - faceRadius w / 2) := mul_nonneg h3 (by linarith)
  rw [faceDiscProj, norm_smul, Real.norm_of_nonneg h6]
  exact (mul_le_of_le_one_right h6 h5).trans ((mul_le_of_le_one_right h3
    (show 1 - faceRadius w / 2 ≤ 1 by linarith)).trans h4)

theorem continuous_faceDiscProj : Continuous (faceDiscProj (k := k)) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases h : ‖discX w‖ < 1 / 4
  · refine (continuousAt_const (y := (0 : EuclideanSpace ℝ (Fin k)))).congr ?_
    filter_upwards [(continuous_discX.norm.continuousAt).eventually (gt_mem_nhds h)] with z hz
    have h1 : faceGate ‖discX z‖ = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [faceDiscProj, h1, zero_mul, zero_smul]
  · have h0 : 0 < ‖discX w‖ := lt_of_lt_of_le (by norm_num) (not_lt.1 h)
    have h1 : ContinuousAt (merDir (k := k)) w := (contDiffAt_merDir h0).continuousAt
    have h2 : ContinuousAt (merSig (k := k)) w := (contDiffAt_merSig h0).continuousAt
    have h3 : ContinuousAt (faceRadius (k := k)) w :=
      continuousAt_const.min (continuousAt_const.max ((h2.pow 2).add
        ((continuousAt_const.mul (continuousAt_const.sub continuous_norm.continuousAt)).div_const
          _)))
    have h4 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin (k + 1)) => faceGate ‖discX z‖) w :=
      continuousAt_const.max (continuousAt_const.min ((continuousAt_const.mul
        continuous_discX.norm.continuousAt).sub continuousAt_const))
    exact (h4.mul (continuousAt_const.sub (h3.div_const 2))).smul h1

theorem faceDiscProj_merPt {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ s : ℝ}
    (hσ : |σ| < 1 / 2) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    faceDiscProj (merPt v σ s) = (1 - (σ ^ 2 + s / 16) / 2) • v := by
  have hσ2 : |σ| < 2 := hσ.trans (by norm_num)
  have hs2 : s < 2 := lt_of_le_of_lt hs1 (by norm_num)
  have hp := Real.pi_pos
  have hcos : 3 / 4 ≤ Real.cos (Real.pi * σ / 4) := by
    have h1 : |Real.pi * σ / 4| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h2 := mul_le_mul Real.pi_le_four hσ.le (abs_nonneg _) (by norm_num)
      linarith
    have h3 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * σ / 4)
    have h4 := abs_le.1 h1
    have h5 : (Real.pi * σ / 4) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' h4.1 h4.2
    linarith
  have hd : 3 / 8 ≤ ‖discX (merPt v σ s)‖ := by
    have h0 : (0 : ℝ) ≤ (1 - s / 2) * Real.cos (Real.pi * σ / 4) :=
      mul_nonneg (by linarith) (le_trans (by norm_num) hcos)
    rw [discX_merPt, norm_smul, hv, mul_one, Real.norm_of_nonneg h0]
    have h1 := mul_le_mul (show 1 / 2 ≤ 1 - s / 2 by linarith) hcos (by norm_num) (by linarith)
    linarith
  have h1 : faceGate ‖discX (merPt v σ s)‖ = 1 := by
    rw [faceGate, min_eq_left (by linarith), max_eq_right zero_le_one]
  have h2 : faceRadius (merPt v σ s) = σ ^ 2 + s / 16 := by
    have h3 := abs_lt.1 hσ
    have h4 : σ ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' h3.1.le h3.2.le
    rw [faceRadius, merSig_merPt hv hσ2 hs2, merDep_merPt hv σ hs2.le,
      max_eq_right (add_nonneg (sq_nonneg _) (div_nonneg hs (by norm_num))),
      min_eq_right (by linarith)]
  rw [faceDiscProj, h1, one_mul, h2, merDir_merPt hv hσ2 hs2]

def faceProj : C(Target (k + 1) n, Target k n) :=
  ⟨fun z => (⟨faceDiscProj (z.1 : EuclideanSpace ℝ (Fin (k + 1))),
      mem_closedBall_zero_iff.2 (norm_faceDiscProj _)⟩, z.2),
    ((continuous_faceDiscProj.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
      _).prodMk continuous_snd⟩

theorem faceProj_mem_coreImage {z : Target (k + 1) n}
    (hz : z ∈ coreImage (k + 1) n (equatorBand k)) : faceProj z ∈ coreImage k n ⊤ := by
  obtain ⟨u, hu, r, hr, h⟩ := hz
  have hr0 : 0 ≤ 2 * (1 - r) := by linarith [hr.2]
  have hr1 : 2 * (1 - r) < 1 := by linarith [hr.1]
  set a : BandDomain k n := ⟨(u, 0, ⟨2 * (1 - r), hr0, hr1.le⟩), hu, hr1⟩ with ha
  have h1 : (z.1 : EuclideanSpace ℝ (Fin (k + 1))) = merPt (dirn a) (sig a) (dep a) := by
    rw [← collarPoint_fst, h]
    change r • (u : EuclideanSpace ℝ (Fin (k + 1))) =
      (1 - 2 * (1 - r) / 2) • (u : EuclideanSpace ℝ (Fin (k + 1)))
    rw [show 1 - 2 * (1 - r) / 2 = r by ring]
  have h2 := abs_sig a
  have h3 : dep a = 2 * (1 - r) := rfl
  have h4 : dep a ≤ 1 / 2 := by
    rw [h3]
    linarith [hr.1]
  have h5 := abs_lt.1 h2
  have h6 : sig a ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' h5.1.le h5.2.le
  have h7 := dep_nonneg a
  refine ⟨dirn a, trivial, 1 - (sig a ^ 2 + dep a / 16) / 2, ⟨by linarith,
    by linarith [sq_nonneg (sig a)]⟩, ?_⟩
  change faceDiscProj (z.1 : EuclideanSpace ℝ (Fin (k + 1))) = _
  rw [h1, faceDiscProj_merPt (norm_dirn a) h2 h7 (h4.trans (by norm_num))]

def faceCoefficient (ξ : Coefficient k n ⊤) : Coefficient (k + 1) n (equatorBand k) where
  bundle := ξ.bundle.pullback faceProj
  triv := ξ.triv.comp faceProj
  triv_proj z w := ξ.triv_proj (faceProj z) w
  bijOn_triv z hz := ξ.bijOn_triv (faceProj z) (faceProj_mem_coreImage hz)

theorem faceProj_faceMap (a : BandDomain k n) :
    faceProj (faceMap y D (faceEmbed y a)) = y.map ((faceEmbed y a).val y).1 := by
  rw [faceMap_faceEmbed]
  change faceProj (collarPoint a.1) = y.map (y.collar.toFun (faceArg a))
  rw [y.collar.map_toFun]
  refine Prod.ext (Subtype.ext ?_) rfl
  change faceDiscProj ((collarPoint a.1).1 : EuclideanSpace ℝ (Fin (k + 1))) =
    (1 - (sig a ^ 2 + dep a / 16) / 2) • (dirn a : EuclideanSpace ℝ (Fin k))
  rw [collarPoint_fst, faceDiscProj_merPt (norm_dirn a) (abs_sig a) (dep_nonneg a)
    (dep_lt a).le]

def faceSlide (q : unitInterval × FaceProduct y) : unitInterval :=
  projIcc 0 1 zero_le_one ((1 - (q.1 : ℝ)) * faceTime y q.2 + q.1)

theorem continuous_faceSlide :
    Continuous fun q : unitInterval × FaceProduct y =>
      (D.homotopy (faceSlide y q, faceBase y q.2)).2 := by
  refine continuous_snd.comp (continuous_iff_continuousAt.2 fun q => ?_)
  refine continuous_faceHomotopy y D.homotopy D.homotopy_of_le (f := Prod.snd)
    continuous_snd (r := faceSlide y) fun h => ?_
  have h1 : ContinuousAt (faceTime y) q.2 :=
    continuousAt_faceTime y fun h1 h2 => h ⟨h1, h2⟩
  have h2 : ContinuousAt (fun q : unitInterval × FaceProduct y => faceTime y q.2) q :=
    h1.comp continuousAt_snd
  have h3 : ContinuousAt (fun q : unitInterval × FaceProduct y => (q.1 : ℝ)) q :=
    (continuous_subtype_val.comp continuous_fst).continuousAt
  exact continuous_projIcc.continuousAt.comp
    (((continuousAt_const.sub h3).mul h2).add h3)

theorem faceSlide_zero (p : FaceProduct y) :
    (D.homotopy (faceSlide y (0, p), faceBase y p)).2 = faceTorus y D p := by
  have h : faceSlide y (0, p) = projIcc 0 1 zero_le_one (faceTime y p) := by
    change projIcc (0 : ℝ) 1 zero_le_one ((1 - (0 : ℝ)) * faceTime y p + 0) = _
    rw [sub_zero, one_mul, add_zero]
  rw [h]
  rfl

theorem faceSlide_one (p : FaceProduct y) : faceSlide y (1, p) = 1 := by
  change projIcc (0 : ℝ) 1 zero_le_one ((1 - (1 : ℝ)) * faceTime y p + 1) = 1
  rw [sub_self, zero_mul, zero_add, projIcc_right]
  rfl

theorem faceSlide_end (p : FaceProduct y) :
    (D.homotopy (faceSlide y (1, p), faceBase y p)).2 = (y.map (p.val y).1).2 := by
  rw [faceSlide_one, D.homotopy_one, torus_faceBase]

theorem faceSlide_of_time_eq_one {p : FaceProduct y} (h : faceTime y p = 1)
    (t : unitInterval) : faceSlide y (t, p) = 1 := by
  change projIcc (0 : ℝ) 1 zero_le_one ((1 - (t : ℝ)) * faceTime y p + t) = 1
  rw [h, mul_one, sub_add_cancel, projIcc_right]
  rfl

theorem exists_faceTransport (ξ : Coefficient k n ⊤) :
    ∃ T : C(FaceProduct y, (Fin ξ.bundle.amb → ℝ) →L[ℝ] (Fin ξ.bundle.amb → ℝ)),
      (∀ p, BijOn (T p) {v | ξ.bundle.proj (faceProj (faceMap y D p)) v = v}
        {v | ξ.bundle.proj (y.map (p.val y).1) v = v}) ∧
      ∀ a : BandDomain k n, T (faceEmbed y a) = 1 := by
  set disc0 : FaceProduct y → EuclideanSpace ℝ (Fin k) := fun p =>
    ((faceProj (faceMap y D p)).1 : EuclideanSpace ℝ (Fin k)) with hd0
  set disc1 : FaceProduct y → EuclideanSpace ℝ (Fin k) := fun p =>
    ((y.map (p.val y).1).1 : EuclideanSpace ℝ (Fin k)) with hd1
  have c0 : Continuous disc0 := continuous_subtype_val.comp
    (continuous_fst.comp (faceProj.continuous.comp (faceMap y D).continuous))
  have c1 : Continuous disc1 := continuous_subtype_val.comp
    (continuous_fst.comp (y.map.continuous.comp (continuous_faceTilde y)))
  have hmem : ∀ q : unitInterval × FaceProduct y,
      (1 - (q.1 : ℝ)) • disc0 q.2 + (q.1 : ℝ) • disc1 q.2 ∈
        closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := fun q =>
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)
      (faceProj (faceMap y D q.2)).1.2 (y.map (q.2.val y).1).1.2
      (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)
  set K : C(unitInterval × FaceProduct y, Target k n) :=
    ⟨fun q => (⟨_, hmem q⟩, (D.homotopy (faceSlide y q, faceBase y q.2)).2),
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (c0.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
          (c1.comp continuous_snd))).subtype_mk _ |>.prodMk (continuous_faceSlide y D)⟩ with hK
  have hK0 : ∀ p, K (0, p) = faceProj (faceMap y D p) := by
    intro p
    refine Prod.ext (Subtype.ext ?_) (faceSlide_zero y D p)
    change (1 - (0 : ℝ)) • disc0 p + (0 : ℝ) • disc1 p = disc0 p
    rw [sub_zero, one_smul, zero_smul, add_zero]
  have hK1 : ∀ p, K (1, p) = y.map (p.val y).1 := by
    intro p
    refine Prod.ext (Subtype.ext ?_) (faceSlide_end y D p)
    change (1 - (1 : ℝ)) • disc0 p + (1 : ℝ) • disc1 p = disc1 p
    rw [sub_self, zero_smul, one_smul, zero_add]
  obtain ⟨T, hT, hT1⟩ := exists_transport (X := FaceProduct y) (V := Fin ξ.bundle.amb → ℝ)
    ⟨fun q => ξ.bundle.proj (K q), ξ.bundle.proj.continuous.comp K.continuous⟩
    (fun q v => DFunLike.congr_fun (ξ.bundle.idem (K q)) v)
  refine ⟨T, fun p => ?_, fun a => hT1 _ fun t => congrArg ξ.bundle.proj ?_⟩
  · have h := hT p
    change BijOn (T p) {v | ξ.bundle.proj (K (0, p)) v = v}
      {v | ξ.bundle.proj (K (1, p)) v = v} at h
    rwa [hK0, hK1] at h
  · have h0 : faceTime y (faceEmbed y a) = 1 :=
      faceTime_of_le y (show sig a ≤ 1 / 2 from (le_abs_self _).trans (abs_sig a).le)
    have hd : disc0 (faceEmbed y a) = disc1 (faceEmbed y a) :=
      congrArg (fun z : Target k n => (z.1 : EuclideanSpace ℝ (Fin k)))
        (faceProj_faceMap y D a)
    change K (t, faceEmbed y a) = K (0, faceEmbed y a)
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (1 - (t : ℝ)) • disc0 (faceEmbed y a) + (t : ℝ) • disc1 (faceEmbed y a) =
        (1 - (0 : ℝ)) • disc0 (faceEmbed y a) + (0 : ℝ) • disc1 (faceEmbed y a)
      rw [← hd, ← add_smul, sub_add_cancel, sub_zero, zero_smul, add_zero]
    · change (D.homotopy (faceSlide y (t, faceEmbed y a), _)).2 =
        (D.homotopy (faceSlide y (0, faceEmbed y a), _)).2
      rw [faceSlide_of_time_eq_one y h0, faceSlide_of_time_eq_one y h0]

end Novikov.WallSurgery.Tori
