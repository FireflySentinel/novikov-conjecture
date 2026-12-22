module

public import Novikov.WallSurgery.Normal.BelowMiddle.Defs

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped unitInterval

namespace Novikov.WallSurgery.Normal

open Novikov.SmoothCobordism (HandleSphere)

universe u v w

variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X] {φ : C(M, X)}

def centerZero : closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 :=
  ⟨0, mem_closedBall_self zero_le_one⟩

def datumZero (φ : C(M, X)) (x : X) : SphereDatum φ 0 where
  sphere := ⟨fun z => isEmptyElim z, continuous_of_discreteTopology⟩
  disc := ContinuousMap.const _ x
  disc_sphere z := isEmptyElim z

theorem SphereDatum.isTrivial_zero_iff (α : SphereDatum φ 0) :
    α.IsTrivial ↔ ∃ m, Joined (φ m) (α.disc centerZero) := by
  constructor
  · rintro ⟨h, -, ⟨E⟩⟩
    refine ⟨h centerZero, ⟨⟨⟨fun t => E (t, centerZero), ?_⟩, E.apply_zero _, E.apply_one _⟩⟩⟩
    exact E.continuous.comp (continuous_id.prodMk continuous_const)
  · rintro ⟨m, ⟨γ⟩⟩
    refine ⟨ContinuousMap.const _ m, fun z => isEmptyElim z, ⟨?_⟩⟩
    exact
      { toFun := fun w => γ w.1
        continuous_toFun := γ.continuous.comp continuous_fst
        map_zero_left := fun _ => γ.source
        map_one_left := fun x => by
          change γ 1 = α.disc x
          rw [γ.target]
          exact congrArg α.disc (Subsingleton.elim _ _)
        prop' := fun _ _ hx => by
          obtain ⟨z, -⟩ := hx
          exact isEmptyElim z }

def unitOne : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

theorem norm_unitOne : ‖unitOne‖ = 1 := by simp [unitOne]

theorem eq_smul_unitOne (x : EuclideanSpace ℝ (Fin 1)) : x = x 0 • unitOne := by
  ext i
  rw [Fin.fin_one_eq_zero i]
  simp [unitOne]

theorem norm_eq_abs_apply (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  conv_lhs => rw [eq_smul_unitOne x]
  rw [norm_smul, norm_unitOne, mul_one, Real.norm_eq_abs]

def ballOne : C(I, closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) where
  toFun t := ⟨(2 * (t : ℝ) - 1) • unitOne, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_unitOne, mul_one, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
  continuous_toFun := continuous_induced_rng.2
    (show Continuous fun t : I => (2 * (t : ℝ) - 1) • unitOne by fun_prop)

def ballOneInv : C(closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, I) where
  toFun x := ⟨(x.1 0 + 1) / 2, by
    have h : |x.1 0| ≤ 1 := norm_eq_abs_apply x.1 ▸ mem_closedBall_zero_iff.1 x.2
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    exact ⟨by linarith, by linarith⟩⟩
  continuous_toFun := continuous_induced_rng.2
    (show Continuous fun x : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 => (x.1 0 + 1) / 2 by
      fun_prop)

theorem ballOne_ballOneInv (x : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ballOne (ballOneInv x) = x := by
  apply Subtype.ext
  change (2 * ((x.1 0 + 1) / 2) - 1) • unitOne = x.1
  rw [show 2 * ((x.1 0 + 1) / 2) - 1 = x.1 0 by ring]
  exact (eq_smul_unitOne x.1).symm

theorem ballOneInv_ballOne (t : I) : ballOneInv (ballOne t) = t := by
  apply Subtype.ext
  change (((2 * (t : ℝ) - 1) • unitOne) 0 + 1) / 2 = t
  simp [unitOne]

def minusOne : HandleSphere 1 := ⟨(-1 : ℝ) • unitOne, by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_unitOne, norm_neg, norm_one, one_mul]⟩

def plusOne : HandleSphere 1 := ⟨unitOne, mem_sphere_zero_iff_norm.2 norm_unitOne⟩

theorem sphereToBall_minusOne : sphereToBall minusOne = ballOne 0 := by
  apply Subtype.ext
  change (-1 : ℝ) • unitOne = (2 * ((0 : I) : ℝ) - 1) • unitOne
  norm_num

theorem sphereToBall_plusOne : sphereToBall plusOne = ballOne 1 := by
  apply Subtype.ext
  change unitOne = (2 * ((1 : I) : ℝ) - 1) • unitOne
  norm_num

theorem eq_minusOne_or_plusOne (z : HandleSphere 1) : z = minusOne ∨ z = plusOne := by
  have h : |z.1 0| = 1 := (norm_eq_abs_apply z.1).symm.trans (mem_sphere_zero_iff_norm.1 z.2)
  rcases (abs_eq zero_le_one).1 h with h | h
  · refine Or.inr (Subtype.ext ?_)
    change z.1 = unitOne
    rw [eq_smul_unitOne z.1, h, one_smul]
  · refine Or.inl (Subtype.ext ?_)
    change z.1 = (-1 : ℝ) • unitOne
    rw [eq_smul_unitOne z.1, h]

theorem plusOne_ne_minusOne : plusOne ≠ minusOne := fun h => by
  have h' := congrArg (fun z : HandleSphere 1 => z.1 0) h
  change unitOne 0 = ((-1 : ℝ) • unitOne) 0 at h'
  simp [unitOne] at h'
  norm_num at h'

instance finite_handleSphere_one : Finite (HandleSphere 1) :=
  Finite.of_surjective (fun b : Bool => if b then plusOne else minusOne) fun z => by
    rcases eq_minusOne_or_plusOne z with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

def SphereDatum.discPath (α : SphereDatum φ 1) :
    Path (φ (α.sphere minusOne)) (φ (α.sphere plusOne)) where
  toContinuousMap := α.disc.comp ballOne
  source' := by
    change α.disc (ballOne 0) = _
    rw [← sphereToBall_minusOne]
    exact α.disc_sphere _
  target' := by
    change α.disc (ballOne 1) = _
    rw [← sphereToBall_plusOne]
    exact α.disc_sphere _

theorem SphereDatum.isTrivial_one_iff (α : SphereDatum φ 1) :
    α.IsTrivial ↔ ∃ p : Path (α.sphere minusOne) (α.sphere plusOne),
      (p.map φ.continuous).Homotopic α.discPath := by
  constructor
  · rintro ⟨h, hk, ⟨E⟩⟩
    let p : Path (α.sphere minusOne) (α.sphere plusOne) :=
      { toContinuousMap := h.comp ballOne
        source' := by
          change h (ballOne 0) = _
          rw [← sphereToBall_minusOne]
          exact hk _
        target' := by
          change h (ballOne 1) = _
          rw [← sphereToBall_plusOne]
          exact hk _ }
    refine ⟨p, ⟨?_⟩⟩
    exact
      { toFun := fun w => E (w.1, ballOne w.2)
        continuous_toFun := E.continuous.comp
          (continuous_fst.prodMk (ballOne.continuous.comp continuous_snd))
        map_zero_left := fun t => E.apply_zero _
        map_one_left := fun t => E.apply_one _
        prop' := fun s t ht => by
          refine E.eq_fst s ?_
          rcases ht with rfl | ht
          · exact ⟨minusOne, sphereToBall_minusOne⟩
          · rw [mem_singleton_iff] at ht
            subst ht
            exact ⟨plusOne, sphereToBall_plusOne⟩ }
  · rintro ⟨p, ⟨F⟩⟩
    have h0 (z : HandleSphere 1) : ballOneInv (sphereToBall z) ∈ ({0, 1} : Set I) := by
      rcases eq_minusOne_or_plusOne z with rfl | rfl
      · rw [sphereToBall_minusOne, ballOneInv_ballOne]
        exact Or.inl rfl
      · rw [sphereToBall_plusOne, ballOneInv_ballOne]
        exact Or.inr rfl
    refine ⟨p.toContinuousMap.comp ballOneInv, fun z => ?_, ⟨?_⟩⟩
    · change p (ballOneInv (sphereToBall z)) = α.sphere z
      rcases eq_minusOne_or_plusOne z with rfl | rfl
      · rw [sphereToBall_minusOne, ballOneInv_ballOne, p.source]
      · rw [sphereToBall_plusOne, ballOneInv_ballOne, p.target]
    · exact
        { toFun := fun w => F (w.1, ballOneInv w.2)
          continuous_toFun := F.continuous.comp
            (continuous_fst.prodMk (ballOneInv.continuous.comp continuous_snd))
          map_zero_left := fun x => F.apply_zero _
          map_one_left := fun x => by
            refine (F.apply_one _).trans ?_
            change α.disc (ballOne (ballOneInv x)) = α.disc x
            rw [ballOne_ballOneInv]
          prop' := fun s x hx => by
            obtain ⟨z, rfl⟩ := hx
            exact F.eq_fst s (h0 z) }

def datumOne (a b : M) (δ : Path (φ a) (φ b)) : SphereDatum φ 1 where
  sphere := by
    classical
    exact ⟨fun z => if z = minusOne then a else b, continuous_of_discreteTopology⟩
  disc := δ.toContinuousMap.comp ballOneInv
  disc_sphere z := by
    classical
    change δ (ballOneInv (sphereToBall z)) = φ (if z = minusOne then a else b)
    rcases eq_minusOne_or_plusOne z with rfl | rfl
    · rw [ite_eq_left rfl, sphereToBall_minusOne, ballOneInv_ballOne, δ.source]
    · rw [ite_eq_right plusOne_ne_minusOne, sphereToBall_plusOne, ballOneInv_ballOne, δ.target]

theorem exists_lift_of_isTrivial_datumOne {Z : Type w} [TopologicalSpace Z] {i : C(M, Z)}
    {Φ : C(Z, X)} {a b : M} {δ : Path (Φ (i a)) (Φ (i b))}
    (h : ((datumOne (φ := Φ.comp i) a b δ).push i Φ rfl).IsTrivial) :
    ∃ p : Path (i a) (i b), (p.map Φ.continuous).Homotopic δ := by
  classical
  obtain ⟨p, hp⟩ := (SphereDatum.isTrivial_one_iff _).1 h
  have key : ∀ (a' b' : M), a' = a → b' = b → ∀ (p : Path (i a') (i b'))
      (δ' : Path (Φ (i a')) (Φ (i b'))), (p.map Φ.continuous).Homotopic δ' →
      (∀ t, δ' t = δ t) → ∃ q : Path (i a) (i b), (q.map Φ.continuous).Homotopic δ := by
    rintro a' b' rfl rfl p δ' hp hδ
    have e : δ' = δ := Path.ext (funext hδ)
    exact ⟨p, e ▸ hp⟩
  refine key _ _ ?_ ?_ p _ hp fun t => ?_
  · exact ite_eq_left rfl
  · exact ite_eq_right plusOne_ne_minusOne
  · exact congrArg δ (ballOneInv_ballOne t)

end Novikov.WallSurgery.Normal
