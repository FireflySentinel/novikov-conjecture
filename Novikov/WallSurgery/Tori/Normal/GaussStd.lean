module

public import Novikov.WallSurgery.Tori.Normal.GaussNormal
public import Novikov.WallSurgery.Tori.Normal.TubeRadius

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Module Matrix

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

def tubeCollarLift (k n K : ℕ) : (Fin k → ℝ) × (Fin n → ℝ) →L[ℝ] TubeLift k n K :=
  ((((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm :
      (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k)).prodMap
    (ContinuousLinearMap.id ℝ (Fin n → ℝ)))).prod 0

theorem arg_conj_toCircle_mul (t t' : ℝ) (h : |t' - t| < 1 / 2) :
    Complex.arg (starRingEnd ℂ (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ) *
      (AddCircle.toCircle (t' : AddCircle (1 : ℝ)) : ℂ)) = 2 * Real.pi * (t' - t) := by
  have e : starRingEnd ℂ (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ) *
      (AddCircle.toCircle (t' : AddCircle (1 : ℝ)) : ℂ) =
      (Circle.exp (2 * Real.pi * (t' - t)) : ℂ) := by
    rw [AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk, div_one,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← Circle.exp_neg, ← Circle.exp_add]
    congr 2
    ring
  have h' := abs_lt.1 h
  have hpi := Real.pi_pos
  rw [e]
  exact Circle.arg_exp (by nlinarith [h'.1]) (by nlinarith [h'.2])

namespace TubeData

variable {k n K : ℕ} {y : StructureRep k n} (d : TubeData y K)

theorem deriv_collar (a : collarDomain k n ⊤) (ha : (a.1.2.2 : ℝ) < 3 / 4)
    (v : TangentSpace (collarModel k n) a) :
    d.deriv (y.collar.toFun a)
        (mfderiv (collarModel k n) (manifoldModel (k + n)) y.collar.toFun a v) =
      tubeCollarLift k n K (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
        collarCoord a v) := by
  set x₀ := y.collar.toFun a with hx₀
  obtain ⟨θ₀, hθ⟩ := d.exists_angle x₀
  set t := a.1.2.1 with ht
  set c₀ : TubeLift k n K := ((0, fun i => θ₀ i - t i), 0) with hc₀
  set G : collarDomain k n ⊤ → TubeLift k n K :=
    fun b => tubeCollarLift k n K (collarCoord b) + c₀ with hG
  have hnrm : ∀ b : collarDomain k n ⊤, nrm (y.collar.toFun b) = 1 - (b.1.2.2 : ℝ) / 2 := by
    intro b
    change ‖((y.map (y.collar.toFun b)).1 : EuclideanSpace ℝ (Fin k))‖ = _
    rw [y.collar.map_toFun, norm_collarPoint]
  have hdata : ∀ b : collarDomain k n ⊤, (b.1.2.2 : ℝ) < 3 / 4 →
      d.disc (y.collar.toFun b) = (collarPoint b.1 : Target k n).1 ∧
      (∀ i, d.circ (y.collar.toFun b) i =
        (AddCircle.toCircle (b.1.2.1 i : AddCircle (1 : ℝ)) : ℂ)) ∧
      d.fib (y.collar.toFun b) = 0 := by
    intro b hb
    have h₁ : 5 / 8 ≤ ‖((y.map (y.collar.toFun b)).1 : EuclideanSpace ℝ (Fin k))‖ := by
      change 5 / 8 ≤ nrm (y.collar.toFun b)
      rw [hnrm]
      linarith
    have h₂ := d.near _ h₁
    rw [y.collar.map_toFun] at h₂
    exact h₂
  have hnear : ∀ᶠ b : collarDomain k n ⊤ in 𝓝 a,
      (b.1.2.2 : ℝ) < 3 / 4 ∧ ∀ i, |b.1.2.1 i - t i| < 1 / 2 := by
    refine Filter.Eventually.and ?_ ?_
    · exact ((continuous_subtype_val.comp (continuous_snd.comp
        (continuous_snd.comp continuous_subtype_val))).continuousAt).eventually_lt_const ha
    · refine eventually_all.2 fun i => ?_
      have h : Continuous fun b : collarDomain k n ⊤ => |b.1.2.1 i - t i| :=
        (((continuous_apply i).comp (continuous_fst.comp
          (continuous_snd.comp continuous_subtype_val))).sub continuous_const).abs
      refine h.continuousAt.eventually_lt_const ?_
      change |t i - t i| < 1 / 2
      rw [sub_self, abs_zero]
      norm_num
  have heq : (fun b => d.liftAmb x₀ θ₀ (y.collar.toFun b)) =ᶠ[𝓝 a] G := by
    filter_upwards [hnear] with b hb
    obtain ⟨h₁, h₂, h₃⟩ := hdata b hb.1
    have h₄ := (hdata a ha).2.1
    refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_
    · change d.disc (y.collar.toFun b) = WithLp.toLp 2 (collarCoord b).1 + 0
      rw [h₁, add_zero]
      rfl
    · change θ₀ i + Complex.arg (starRingEnd ℂ (d.circ x₀ i) * d.circ (y.collar.toFun b) i) /
        (2 * Real.pi) = b.1.2.1 i + (θ₀ i - t i)
      rw [h₂ i, hx₀, h₄ i, ← ht, arg_conj_toCircle_mul _ _ (hb.2 i)]
      rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      ring
    · change d.fib (y.collar.toFun b) = 0 + 0
      rw [h₃, add_zero]
  have hcc : MDifferentiableAt (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
      (collarCoord (j := k) (n := n) (O := ⊤)) a :=
    (mdifferentiable_collarCoord a).mdifferentiableAt (by simp)
  have hG' : mfderiv (collarModel k n) 𝓘(ℝ, TubeLift k n K) G a v =
      tubeCollarLift k n K (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
        collarCoord a v) := by
    have h := ((tubeCollarLift k n K).hasFDerivAt.add_const c₀ (x := collarCoord a)).hasMFDerivAt.comp
      a hcc.hasMFDerivAt
    rw [show G = (fun z => tubeCollarLift k n K z + c₀) ∘ collarCoord from rfl, h.mfderiv]
    rfl
  have hc : MDifferentiableAt (collarModel k n) (manifoldModel (k + n)) y.collar.toFun a :=
    (y.collar.isLocalDiffeomorph a).contMDiffAt.mdifferentiableAt (by simp)
  have hA : MDifferentiableAt (manifoldModel (k + n)) 𝓘(ℝ, TubeLift k n K)
      (d.liftAmb x₀ θ₀) (y.collar.toFun a) :=
    (d.contMDiffAt_liftAmb x₀ θ₀ (d.mem_localDomain x₀)).mdifferentiableAt (by simp)
  have h := mfderiv_comp a hA hc
  have h' := DFunLike.congr_fun ((heq.mfderiv_eq (I := collarModel k n)
    (I' := 𝓘(ℝ, TubeLift k n K))).symm.trans h) v
  have e := DFunLike.congr_fun (d.mfderiv_liftFn_amb x₀ θ₀ (d.mem_localDomain x₀))
    (mfderiv (collarModel k n) (manifoldModel (k + n)) y.collar.toFun a v)
  exact e.symm.trans (h'.symm.trans hG')

theorem snd_deriv_of_lt {x : y.manifold} (hx : 5 / 8 < nrm x)
    (v : TangentSpace (manifoldModel (k + n)) x) : (d.deriv x v).2 = 0 := by
  obtain ⟨a, ha⟩ := exists_collar_eq y (show 1 / 2 <
    ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ from lt_trans (by norm_num) hx)
  subst ha
  have hs : (a.1.2.2 : ℝ) < 3 / 4 := by
    have h : nrm (y.collar.toFun a) = 1 - (a.1.2.2 : ℝ) / 2 := by
      change ‖((y.map (y.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k))‖ = _
      rw [y.collar.map_toFun, norm_collarPoint]
    rw [h] at hx
    linarith
  obtain ⟨w, hw⟩ := ((y.collar.isLocalDiffeomorph a).mfderivToContinuousLinearEquiv
    (by simp)).surjective v
  change mfderiv (collarModel k n) (manifoldModel (k + n)) y.collar.toFun a w = v at hw
  have h := d.deriv_collar a hs w
  rw [hw] at h
  exact congrArg Prod.snd h

theorem gaussP_of_le {x : y.manifold} (hx : 5 / 8 ≤ nrm x) :
    d.gaussP x = fibreProjection k n K := by
  set S : Set y.manifold := {x | d.gaussP x = fibreProjection k n K} with hS
  have hSc : IsClosed S := isClosed_eq d.gaussP.continuous continuous_const
  have hopen : {x : y.manifold | 5 / 8 < nrm x} ⊆ S := fun z hz =>
    d.gaussP_eq_fibre (d.snd_deriv_of_lt hz)
  refine hSc.closure_subset_iff.2 hopen ?_
  obtain ⟨a, ha⟩ := exists_collar_eq y (show 1 / 2 <
    ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ from lt_of_lt_of_le (by norm_num) hx)
  have hnrm : ∀ b : collarDomain k n ⊤, nrm (y.collar.toFun b) = 1 - (b.1.2.2 : ℝ) / 2 := by
    intro b
    change ‖((y.map (y.collar.toFun b)).1 : EuclideanSpace ℝ (Fin k))‖ = _
    rw [y.collar.map_toFun, norm_collarPoint]
  have hs : (a.1.2.2 : ℝ) ≤ 3 / 4 := by
    rw [← ha, hnrm] at hx
    linarith
  have hs0 : (0 : ℝ) ≤ a.1.2.2 := a.1.2.2.2.1
  set r : ℕ → ℝ := fun m => (a.1.2.2 : ℝ) * (1 - 1 / (m + 2)) with hr
  have hr0 : ∀ m : ℕ, 0 ≤ 1 - 1 / ((m : ℝ) + 2) ∧ 1 - 1 / ((m : ℝ) + 2) < 1 := by
    intro m
    have h : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h₁ : 1 / ((m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one h]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h₂ : 0 < 1 / ((m : ℝ) + 2) := by positivity
    constructor <;> linarith
  have hr1 : ∀ m, 0 ≤ r m ∧ r m ≤ a.1.2.2 := fun m =>
    ⟨mul_nonneg hs0 (hr0 m).1, mul_le_of_le_one_right hs0 (hr0 m).2.le⟩
  have hr2 : ∀ m, r m < 3 / 4 := by
    intro m
    rcases eq_or_lt_of_le hs0 with h | h
    · rw [hr]
      dsimp only
      rw [← h, zero_mul]
      norm_num
    · exact lt_of_lt_of_le (mul_lt_of_lt_one_right h (hr0 m).2) hs
  let b : ℕ → collarDomain k n ⊤ := fun m =>
    ⟨(a.1.1, a.1.2.1, ⟨r m, (hr1 m).1, le_trans (hr1 m).2 a.1.2.2.2.2⟩), trivial,
      lt_trans (hr2 m) (by norm_num)⟩
  have hlim : Tendsto r atTop (𝓝 (a.1.2.2 : ℝ)) := by
    have h : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      have h₁ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h₁.congr fun m => ?_
      change 1 / (((m + 1 : ℕ) : ℝ) + 1) = 1 / ((m : ℝ) + 2)
      push_cast
      ring
    have h₂ := (tendsto_const_nhds (x := (a.1.2.2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h)
    rwa [sub_zero, mul_one] at h₂
  have hb : Tendsto b atTop (𝓝 a) := by
    refine tendsto_subtype_rng.2 ?_
    refine Tendsto.prodMk_nhds tendsto_const_nhds (Tendsto.prodMk_nhds tendsto_const_nhds ?_)
    exact tendsto_subtype_rng.2 hlim
  have hcb : Tendsto (fun m => y.collar.toFun (b m)) atTop (𝓝 x) := by
    rw [← ha]
    exact ((y.collar.isLocalDiffeomorph.contMDiff.continuous).tendsto a).comp hb
  refine mem_closure_of_tendsto hcb (Eventually.of_forall fun m => ?_)
  change 5 / 8 < nrm (y.collar.toFun (b m))
  rw [hnrm]
  change 5 / 8 < 1 - r m / 2
  linarith [hr2 m]

def gaussJ (k n K : ℕ) : ((Fin k → ℝ) × (Fin n → ℝ)) × (Fin 2 → ℝ) →L[ℝ]
    (Fin (n + k + 2 + K) → ℝ) :=
  (gaussCoords k n K).comp ((tubeCollarLift k n K).prodMap (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)))

theorem gaussD_collar (a : collarDomain k n ⊤) (ha : (a.1.2.2 : ℝ) < 1 / 2)
    (v : TangentSpace (collarModel k n) a) (w : Fin 2 → ℝ) :
    d.gaussD (y.collar.toFun a)
        (mfderiv (collarModel k n) (manifoldModel (k + n)) y.collar.toFun a v, w) =
      gaussJ k n K (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
        collarCoord a v, w) :=
  congrArg (fun z => gaussCoords k n K (z, w)) (d.deriv_collar a (lt_trans ha (by norm_num)) v)

end TubeData

end Novikov.WallSurgery.Tori
