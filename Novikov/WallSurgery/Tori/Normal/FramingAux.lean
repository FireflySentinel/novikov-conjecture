module

public import Novikov.WallSurgery.Tori.Normal.GaussStd
public import Novikov.WallSurgery.Tori.Normal.TubeEmbedInj
public import Novikov.WallSurgery.Tori.Normal.GrassFinite
public import Novikov.WallSurgery.Tori.Normal.Cells
public import Novikov.WallSurgery.Tori.Target

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval Topology.Homotopy
open Matrix

namespace Novikov.WallSurgery.Tori

def discCube (k : ℕ) : Disc k ≃ₜ (Fin k → I) where
  toFun u := fun i => ⟨((cubeHomeomorph k).symm u.1 i + 1) / 2, by
    have h : |(cubeHomeomorph k).symm u.1 i| ≤ 1 := by
      refine (norm_le_pi_norm ((cubeHomeomorph k).symm u.1) i).trans ?_
      rw [norm_cubeHomeomorph_symm]
      exact norm_coe_disc_le u
    have h' := abs_le.1 h
    constructor <;> linarith [h'.1, h'.2]⟩
  invFun t := ⟨cubeHomeomorph k fun i => 2 * (t i : ℝ) - 1, by
    rw [mem_closedBall_zero_iff, norm_cubeHomeomorph, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(t i).2.1, (t i).2.2]⟩
  left_inv u := by
    refine Subtype.ext ?_
    change cubeHomeomorph k (fun i => 2 * (((cubeHomeomorph k).symm u.1 i + 1) / 2) - 1) = u.1
    have e : (fun i => 2 * (((cubeHomeomorph k).symm u.1 i + 1) / 2) - 1) =
        (cubeHomeomorph k).symm u.1 := funext fun i => by ring
    rw [e, Homeomorph.apply_symm_apply]
  right_inv t := by
    refine funext fun i => Subtype.ext ?_
    change ((cubeHomeomorph k).symm (cubeHomeomorph k fun i => 2 * (t i : ℝ) - 1) i + 1) / 2 = t i
    rw [Homeomorph.symm_apply_apply]
    ring
  continuous_toFun := continuous_pi fun i => Continuous.subtype_mk
    ((((continuous_apply i).comp ((cubeHomeomorph k).symm.continuous.comp
      continuous_subtype_val)).add continuous_const).div_const 2) _
  continuous_invFun := Continuous.subtype_mk ((cubeHomeomorph k).continuous.comp
    (continuous_pi fun i => (continuous_const.mul
      (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const)) _

theorem discCube_mem_boundary_iff (k : ℕ) (u : Disc k) :
    ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 ↔ discCube k u ∈ Cube.boundary (Fin k) := by
  set x := (cubeHomeomorph k).symm u.1 with hx
  have hn : ‖x‖ = ‖(u : EuclideanSpace ℝ (Fin k))‖ := norm_cubeHomeomorph_symm _
  have hle : ∀ i, |x i| ≤ 1 := fun i =>
    (norm_le_pi_norm x i).trans (hn.le.trans (norm_coe_disc_le u))
  have hb : ∀ i, (discCube k u i = 0 ∨ discCube k u i = 1) ↔ |x i| = 1 := by
    intro i
    have h0 : discCube k u i = 0 ↔ x i = -1 := by
      rw [Subtype.ext_iff]
      change (x i + 1) / 2 = 0 ↔ _
      constructor <;> intro h <;> linarith
    have h1 : discCube k u i = 1 ↔ x i = 1 := by
      rw [Subtype.ext_iff]
      change (x i + 1) / 2 = 1 ↔ _
      constructor <;> intro h <;> linarith
    rw [h0, h1, abs_eq zero_le_one, or_comm]
  constructor
  · intro h
    have hs : x ∈ sphere (0 : Fin k → ℝ) 1 := mem_sphere_zero_iff_norm.2 (hn.trans h)
    obtain ⟨i, hi⟩ := exists_abs_eq_one_of_mem_sphere hs
    exact ⟨i, (hb i).2 hi⟩
  · rintro ⟨i, hi⟩
    refine le_antisymm (norm_coe_disc_le u) ?_
    rw [← hn, ← (hb i).1 hi]
    exact norm_le_pi_norm x i

theorem norm_discPoint_of_one_le {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} (h : 1 ≤ ‖v‖) :
    ‖(discPoint v : EuclideanSpace ℝ (Fin k))‖ = 1 := by
  change ‖(max 1 ‖v‖)⁻¹ • v‖ = 1
  rw [max_eq_right h, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (lt_of_lt_of_le one_pos h).ne']

def fibreInclusion (k n K : ℕ) : Fibre K →L[ℝ] EuclideanSpace ℝ (Fin (n + k + 2 + K)) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + k + 2 + K) => ℝ).symm :
    (Fin (n + k + 2 + K) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + k + 2 + K))).comp
    ((gaussCoords k n K).comp ((ContinuousLinearMap.inl ℝ (TubeLift k n K) (Fin 2 → ℝ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) (Fibre K))))

def liftProjection (k n K : ℕ) : EuclideanSpace ℝ (Fin (n + k + 2 + K)) →L[ℝ] TubeLift k n K :=
  (ContinuousLinearMap.fst ℝ (TubeLift k n K) (Fin 2 → ℝ)).comp ((gaussInverse k n K).comp
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + k + 2 + K) => ℝ) :
      EuclideanSpace ℝ (Fin (n + k + 2 + K)) →L[ℝ] (Fin (n + k + 2 + K) → ℝ)))

theorem liftProjection_fibreInclusion (k n K : ℕ) (w : Fibre K) :
    liftProjection k n K (fibreInclusion k n K w) = (0, w) := by
  change (gaussInverse k n K (gaussCoords k n K ((0, w), 0))).1 = (0, w)
  rw [gaussInverse_gaussCoords]

theorem injective_fibreInclusion (k n K : ℕ) : Injective (fibreInclusion k n K) := by
  intro a b h
  have h' := congrArg (liftProjection k n K) h
  rw [liftProjection_fibreInclusion, liftProjection_fibreInclusion] at h'
  exact (Prod.ext_iff.1 h').2

theorem fibreProjection_fibreInclusion (k n K : ℕ) (w : Fibre K) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (fibreProjection k n K).1 (fibreInclusion k n K w) =
      fibreInclusion k n K w := by
  refine congrArg (WithLp.toLp 2) ?_
  change (fibreProjection k n K).1 *ᵥ gaussCoords k n K ((0, w), 0) =
    gaussCoords k n K ((0, w), 0)
  rw [fibreProjection_mulVec, gaussInverse_gaussCoords]

theorem exists_finite_classes {k n K : ℕ} (h : k + n = 6 ∧ 1 ≤ k ∧ k ≤ 4 ∨ k = 0 ∧ 6 ≤ n)
    (hK : K = 2 * (k + n) + 2) :
    ∃ S : Set (HomotopyGroup (Fin k) (NormalGrass (n + k + 2 + K) K) (fibreProjection k n K)),
      S.Finite ∧ ∀ c : Ω^ (Fin k) (NormalGrass (n + k + 2 + K) K) (fibreProjection k n K),
        (∀ [NeZero k], IsOfFinOrder (loopClass c)) → loopClass c ∈ S := by
  rcases eq_or_ne k 0 with hk | hk
  · have : PathConnectedSpace (NormalGrass (n + k + 2 + K) K) :=
      pathConnectedSpace_normalGrass (by omega)
    subst hk
    have : Subsingleton (HomotopyGroup (Fin 0) (NormalGrass (n + 0 + 2 + K) K)
        (fibreProjection 0 n K)) :=
      HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
    exact ⟨univ, Set.toFinite _, fun _ _ => mem_univ _⟩
  · have : NeZero k := ⟨hk⟩
    have h' : k + n = 6 ∧ 1 ≤ k ∧ k ≤ 4 := h.resolve_right fun h => hk h.1
    exact ⟨_, finite_isOfFinOrder_normalGrass h'.2.2 (by omega) (by omega) _, fun c hc => hc⟩

end Novikov.WallSurgery.Tori
