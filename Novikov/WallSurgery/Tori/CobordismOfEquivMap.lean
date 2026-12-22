module

public import Novikov.WallSurgery.Tori.CobordismOfEquivBoundary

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

theorem torus_faceShift (x : y.manifold) : (y.map (faceShift y x)).2 = (y.map x).2 := by
  by_cases hx : x ∈ range y.collar.toFun
  · obtain ⟨b, rfl⟩ := hx
    rw [faceShift_collar, y.collar.map_toFun, y.collar.map_toFun]
    rfl
  · rw [faceShift, dite_eq_right hx]

theorem torus_faceBase (p : FaceProduct y) :
    (y.map (faceBase y p)).2 = (y.map (p.val y).1).2 := by
  rw [← faceShift_faceBase y p, torus_faceShift]

structure FaceHomotopy (y' : StructureRep k n) where
  diffeo : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y'.manifold
  diffeo_collar : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 →
    diffeo (y.collar.toFun a) = y'.collar.toFun a
  homotopy : C(unitInterval × y.manifold, Target k n)
  homotopy_zero : ∀ x, homotopy (0, x) = y'.map (diffeo x)
  homotopy_one : ∀ x, homotopy (1, x) = y.map x
  homotopy_of_le : ∀ t x, faceDepth y x ≤ 1 / 2 → homotopy (t, x) = y.map x

theorem nonempty_faceHomotopy {y' : StructureRep k n} (e : SEquiv y y') :
    Nonempty (FaceHomotopy y y') := by
  obtain ⟨G, hG, ⟨H⟩⟩ := e
  refine ⟨⟨G, hG, H.toContinuousMap, H.apply_zero, H.apply_one, fun t x hx => ?_⟩⟩
  obtain ⟨b, hb, hbd⟩ := exists_collar_of_faceDepth_lt y (hx.trans_lt (by norm_num))
  exact H.eq_snd t ⟨b, show (b.1.2.2 : ℝ) ≤ 1 / 2 from hbd ▸ hx, hb⟩

variable {y' : StructureRep k n} (D : FaceHomotopy y y')

def faceTorus (p : FaceProduct y) : Torus n :=
  (D.homotopy (projIcc 0 1 zero_le_one (faceTime y p), faceBase y p)).2

theorem continuous_faceTorus : Continuous (faceTorus y D) := by
  refine continuous_snd.comp (continuous_iff_continuousAt.2 fun p => ?_)
  exact continuous_faceHomotopy y D.homotopy D.homotopy_of_le (f := id) continuous_id
    (r := fun q => projIcc 0 1 zero_le_one (faceTime y q)) fun h =>
      continuous_projIcc.continuousAt.comp
        (continuousAt_faceTime y fun h1 h2 => h ⟨h1, h2⟩)

def faceMap : C(FaceProduct y, Target (k + 1) n) :=
  ⟨fun p => (⟨faceDisc y y' D.diffeo D.diffeo_collar p,
      mem_closedBall_zero_iff.2 (norm_faceDisc y y' D.diffeo D.diffeo_collar p)⟩,
    faceTorus y D p),
    ((continuous_faceDisc y y' D.diffeo D.diffeo_collar).subtype_mk _).prodMk
      (continuous_faceTorus y D)⟩

theorem faceTime_of_le {p : FaceProduct y} (h : (p.val y).2 ≤ 1 / 2) : faceTime y p = 1 :=
  ite_eq_right (not_lt.2 h)

theorem faceTorus_of_le {p : FaceProduct y} (h : (p.val y).2 ≤ 1 / 2) :
    faceTorus y D p = (y.map (p.val y).1).2 := by
  rw [faceTorus, faceTime_of_le y h, projIcc_right, show (⟨1, right_mem_Icc.2 zero_le_one⟩ :
    unitInterval) = 1 from rfl, D.homotopy_one, torus_faceBase]

theorem faceTorus_top {p : FaceProduct y} (h : p ∈ faceTop y) :
    faceTorus y D p = (y'.map (D.diffeo (faceBase y p))).2 := by
  have h2 : (p.val y).2 ^ 2 = faceHeight y (p.val y).1 :=
    (sq_eq_iff_mem_faces y p).2 (Or.inl h)
  have h0 : 0 ≤ (p.val y).2 := (show (p.val y).2 = _ from h) ▸ Real.sqrt_nonneg _
  by_cases h1 : (p.val y).2 ≤ 1 / 2
  · obtain ⟨b, hb, hbs, -, -⟩ := exists_edge_of_sq_eq y h2 (by rwa [abs_of_nonneg h0])
    have h3 : faceDepth y (faceBase y p) ≤ 1 / 2 := by
      rw [← hb, faceDepth_collar, hbs, abs_of_nonneg h0]
      exact h1
    rw [map_of_faceDepth_le y y' D.diffeo D.diffeo_collar h3, faceTorus_of_le y D h1,
      torus_faceBase]
  · have h3 : faceTime y p = 0 := by
      rw [faceTime, ite_eq_left (not_le.1 h1), h2, sub_self, mul_zero, zero_div,
        min_eq_right zero_le_one]
    rw [faceTorus, h3, projIcc_left, show (⟨0, left_mem_Icc.2 zero_le_one⟩ :
      unitInterval) = 0 from rfl, D.homotopy_zero]

theorem faceTorus_bottom {p : FaceProduct y} (h : p ∈ faceBottom y) :
    faceTorus y D p = (y.map (faceBase y p)).2 := by
  have h0 : (p.val y).2 ≤ 0 :=
    (show (p.val y).2 = _ from h) ▸ neg_nonpos.2 (Real.sqrt_nonneg _)
  rw [faceTorus_of_le y D (h0.trans (by norm_num)), torus_faceBase]

theorem mem_faceBox_faceEmbed (a : BandDomain k n) : faceEmbed y a ∈ faceBox y :=
  range_faceEmbed y ▸ mem_range_self a

theorem faceDisc_faceEmbed (a : BandDomain k n) :
    faceDisc y y' D.diffeo D.diffeo_collar (faceEmbed y a) =
      merPt (dirn a) (sig a) (dep a) := by
  rw [faceDisc, ite_eq_left (mem_faceBox_faceEmbed y a)]
  change merPt (faceDir y (y.collar.toFun (faceArg a))) (sig a)
    (16 * (faceDepth y (y.collar.toFun (faceArg a)) - sig a ^ 2)) = _
  rw [faceDir_collar, faceDepth_faceArg,
    show 16 * (sig a ^ 2 + dep a / 16 - sig a ^ 2) = dep a by ring]
  rfl

theorem faceTorus_faceEmbed (a : BandDomain k n) :
    faceTorus y D (faceEmbed y a) = torusMk a.1.2.1 := by
  rw [faceTorus_of_le y D (p := faceEmbed y a)
    (show sig a ≤ 1 / 2 from (le_abs_self _).trans (abs_sig a).le)]
  change (y.map (y.collar.toFun (faceArg a))).2 = _
  rw [y.collar.map_toFun]
  rfl

theorem faceMap_faceEmbed (a : BandDomain k n) :
    faceMap y D (faceEmbed y a) = collarPoint a.1 := by
  refine Prod.ext (Subtype.ext ?_) (faceTorus_faceEmbed y D a)
  change faceDisc y y' D.diffeo D.diffeo_collar (faceEmbed y a) = _
  rw [faceDisc_faceEmbed, collarPoint_fst]

theorem range_faceEmbed_eq_preimage :
    range (faceEmbed (k := k) y) = faceMap y D ⁻¹' collarImage (k + 1) n (equatorBand k) := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨a, rfl⟩
    rw [mem_preimage, faceMap_faceEmbed]
    have h1 : dep a < 1 := dep_lt a
    have h0 := dep_nonneg a
    exact ⟨a.1.1, a.2.1, 1 - dep a / 2, ⟨by linarith, by linarith⟩, rfl⟩
  · rw [range_faceEmbed]
    obtain ⟨u, hu, r, hr, h⟩ := hp
    refine mem_faceBox_of_faceDisc_mem y y' D.diffeo D.diffeo_collar ?_
    change faceDisc y y' D.diffeo D.diffeo_collar p = r • (u : EuclideanSpace ℝ (Fin (k + 1)))
      at h
    have hr0 : (0 : ℝ) < r := lt_trans (by norm_num) hr.1
    have hn : ‖r • (u : EuclideanSpace ℝ (Fin (k + 1)))‖ = r := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg hr0.le]
    rw [h]
    refine ⟨hn.symm ▸ hr.1, ?_⟩
    rw [hn, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr0, mul_comm faceCap]
    exact mul_lt_mul_of_pos_left hu hr0

theorem norm_faceMap_boundary (p : FaceProduct y)
    (hp : p ∈ (manifoldModel (k + 1 + n)).boundary (FaceProduct y)) :
    ‖((faceMap y D p).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
  change ‖faceDisc y y' D.diffeo D.diffeo_collar p‖ = 1
  rcases (sq_eq_iff_mem_faces y p).1 ((mem_boundary_faceProduct y p).1 hp) with h | h
  · rw [faceDisc_top y y' D.diffeo D.diffeo_collar h]
    exact norm_hemisphere_eq_one _
  · rw [faceDisc_bottom y y' D.diffeo D.diffeo_collar h]
    exact norm_reflectedHemisphere_eq_one _

def faceCollar : Collar (faceMap y D) (equatorBand k) where
  toFun := faceEmbed y
  isLocalDiffeomorph := isLocalDiffeomorph_faceEmbed y
  eq_iff a b := by
    constructor
    · intro h
      have h1 : y.collar.toFun (faceArg a) = y.collar.toFun (faceArg b) :=
        congrArg (fun p => (p.val y).1) h
      have h2 : sig a = sig b := congrArg (fun p => (p.val y).2) h
      obtain ⟨h3, h4, h5⟩ := (y.collar.eq_iff _ _).1 h1
      have h6 : dep a = dep b := by
        have h := congrArg (fun q : unitInterval => (q : ℝ)) h5
        change sig a ^ 2 + dep a / 16 = sig b ^ 2 + dep b / 16 at h
        rw [h2] at h
        linarith
      refine ⟨?_, h4, Subtype.ext h6⟩
      rw [← bandPoint_eta a, ← bandPoint_eta b]
      exact congrArg₂ faceSphere (show dirn a = dirn b from h3) h2
    · rintro ⟨h1, h2, h3⟩
      exact faceEmbed_eq_of_shift y h1 h2 h3
  map_toFun := faceMap_faceEmbed y D
  range_toFun := range_faceEmbed_eq_preimage y D

end Novikov.WallSurgery.Tori
