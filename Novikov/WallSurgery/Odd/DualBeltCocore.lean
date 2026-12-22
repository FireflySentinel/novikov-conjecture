module

public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Normal.Pieces
public import Novikov.SmoothCobordism.Basic
public import Mathlib.Geometry.Manifold.Instances.Icc

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff RealInnerProductSpace unitInterval

namespace Novikov.WallSurgery.Odd

open _root_.Novikov.SmoothCobordism (HandleSphere CompactManifold AttachingTube HandleAttachment
  openUnitBall handleCollar rimPoint cobordismModel)

universe u

variable {k n : ℕ} {X Y : CompactManifold.{u} (cobordismModel n)}
  {T : AttachingTube X (k + 1) (k + 1)} (h : HandleAttachment T Y)

local notation "V" => EuclideanSpace ℝ (Fin (k + 1))

theorem rimHeight_mem (y : V) : max 0 (min (1 - ‖y‖) (1 / 4)) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one ((min_le_right _ _).trans (by norm_num))⟩

def cocorePolar (y : V) : handleCollar (k + 1) :=
  ⟨(sphereRetract k y, ⟨max 0 (min (1 - ‖y‖) (1 / 4)), rimHeight_mem y⟩),
    (max_le (by norm_num) (min_le_right _ _) : max 0 (min (1 - ‖y‖) (1 / 4)) ≤ 1 / 4).trans_lt
      (by norm_num)⟩

open Classical in
def cocoreMap (p : V × V) : Y :=
  if hx : p.1 ∈ openUnitBall (k + 1) then
    if hy : ‖p.2‖ ≤ 7 / 8 then
      h.disc (⟨p.1, hx⟩, ⟨p.2, mem_ball_zero_iff.2 (hy.trans_lt (by norm_num))⟩)
    else h.rim (⟨p.1, hx⟩, cocorePolar p.2)
  else h.disc (⟨0, mem_ball_self one_pos⟩, ⟨0, mem_ball_self one_pos⟩)

def cocoreDomain (k : ℕ) : Set (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) :=
  ball 0 1 ×ˢ closedBall 0 1

theorem uniqueDiffOn_cocoreDomain : UniqueDiffOn ℝ (cocoreDomain k) :=
  (isOpen_ball.uniqueDiffOn).prod (uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩)

theorem rimPoint_cocorePolar {y : V} (h0 : 3 / 4 ≤ ‖y‖) (h1 : ‖y‖ ≤ 1) :
    rimPoint (cocorePolar y) = y := by
  have e : max 0 (min (1 - ‖y‖) (1 / 4)) = 1 - ‖y‖ := by
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have y0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
  have s : (sphereRetract k y : V) = ‖y‖⁻¹ • y := by
    rw [sphereRetract, dite_eq_right y0]
  change (1 - max 0 (min (1 - ‖y‖) (1 / 4))) • (sphereRetract k y : V) = y
  rw [e, sub_sub_cancel, s, smul_inv_smul₀ (norm_ne_zero_iff.2 y0)]

theorem cocoreMap_disc {x y : V} (hx : x ∈ openUnitBall (k + 1))
    (hy : y ∈ openUnitBall (k + 1)) : cocoreMap h (x, y) = h.disc (⟨x, hx⟩, ⟨y, hy⟩) := by
  have y1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
  unfold cocoreMap
  rw [dite_eq_left hx]
  split_ifs with c
  · rfl
  · refine ((h.disc_eq_rim _ _ _ _).2 ⟨rfl, ?_⟩).symm
    exact (rimPoint_cocorePolar (by linarith [not_le.1 c]) y1.le).symm

theorem cocoreMap_rim {x y : V} (hx : x ∈ openUnitBall (k + 1)) (h0 : 3 / 4 ≤ ‖y‖)
    (h1 : ‖y‖ ≤ 1) : cocoreMap h (x, y) = h.rim (⟨x, hx⟩, cocorePolar y) := by
  unfold cocoreMap
  rw [dite_eq_left hx]
  split_ifs with c
  · exact (h.disc_eq_rim _ _ _ _).2 ⟨rfl, (rimPoint_cocorePolar h0 h1).symm⟩
  · rfl

theorem cocoreMap_sphere (x : openUnitBall (k + 1)) (w : HandleSphere (k + 1)) :
    cocoreMap h ((x : V), (w : V)) =
      h.rim (x, ⟨(w, 0), show (0 : ℝ) < 1 / 2 by norm_num⟩) := by
  have w1 : ‖(w : V)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  rw [cocoreMap_rim h x.2 (by rw [w1]; norm_num) w1.le]
  refine congrArg h.rim (Prod.ext rfl (Subtype.ext (Prod.ext (sphereRetract_coe w)
    (Subtype.ext ?_))))
  change max 0 (min (1 - ‖(w : V)‖) (1 / 4)) = 0
  rw [w1]
  norm_num

end Novikov.WallSurgery.Odd
