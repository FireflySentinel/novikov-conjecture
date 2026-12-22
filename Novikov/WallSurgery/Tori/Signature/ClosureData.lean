module

public import Novikov.WallSurgery.Tori.Signature.ClosureInterior

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff NNReal

namespace Novikov.WallSurgery.Tori

open Novikov.HomotopySphere
open SmoothCobordism (closedModel)
open Novikov.LefschetzDuality

structure SeamData (N : ℕ) (M Y : Type) [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (N + 1)) M] [IsManifold (manifoldModel (N + 1)) ∞ M]
    [TopologicalSpace Y] where
  lower : C(Y, M)
  upper : C(Y, M)
  B : Set Y
  gluing : IsBoundaryGluing ((manifoldModel (N + 1)).boundary M) lower upper B
  κ : (manifoldModel (N + 1)).boundary M × EuclideanHalfSpace 1 → M
  ε : ℝ
  εpos : 0 < ε
  κdiffeo : ∀ v : (manifoldModel (N + 1)).boundary M × EuclideanHalfSpace 1, v.2.1 0 < ε →
    IsLocalDiffeomorphAt ((closedModel N).prod (𝓡∂ 1)) (manifoldModel (N + 1)) ∞ κ v
  κinj : InjOn κ {v | v.2.1 0 < ε}
  κzero : ∀ x, κ (x, halfLine 0 le_rfl) = x
  j : ℕ
  hj : N = j + 1
  S : Type
  Θ : S → (Fin j → ℝ) × ℝ → (manifoldModel (N + 1)).boundary M
  Θdiffeo : ∀ a (x : (Fin j → ℝ) × ℝ), |x.2| < ε →
    IsLocalDiffeomorphAt 𝓘(ℝ, (Fin j → ℝ) × ℝ) (closedModel N) ∞ (Θ a) x
  Θinj : ∀ a, InjOn (Θ a) {x | |x.2| < ε}
  fold : ∀ a w θ, |θ| < ε → θ ≤ 0 →
    ∃ q, lower q = (Θ a (w, θ) : M) ∧ upper q = (Θ a (w, -θ) : M)
  cover : ∀ b ∈ B, ∃ a w, lower b = (Θ a (w, 0) : M)
  compat : ∀ a a' w θ w' θ', |θ| < ε → |θ'| < ε → Θ a (w, θ) = Θ a' (w', θ') →
    θ = θ' ∧ ∃ g : (Fin j → ℝ) → (Fin j → ℝ), ContDiffAt ℝ ∞ g w ∧ g w = w' ∧
      ∀ᶠ u in 𝓝 w, ∀ t, |t| < ε → Θ a' (g u, t) = Θ a (u, t)
  face : ∀ q ∉ B, ∃ χl χu : (Fin N → ℝ) → (manifoldModel (N + 1)).boundary M,
    (∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, Fin N → ℝ) (closedModel N) ∞ χl v) ∧
    (∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, Fin N → ℝ) (closedModel N) ∞ χu v) ∧
    Injective χl ∧ Injective χu ∧
    ∃ η : (Fin N → ℝ) → Y, (∀ v, lower (η v) = (χl v : M) ∧ upper (η v) = (χu v : M) ∧ η v ∉ B) ∧
      q ∈ range η

structure InteriorChart (N : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (N + 1)) M] where
  χ : (Fin (N + 1) → ℝ) → M
  diffeo : ∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, Fin (N + 1) → ℝ) (manifoldModel (N + 1)) ∞ χ v
  inj : Injective χ
  interior : ∀ v, χ v ∉ (manifoldModel (N + 1)).boundary M

structure FaceChart {N : ℕ} {M Y : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (N + 1)) M] [IsManifold (manifoldModel (N + 1)) ∞ M]
    [TopologicalSpace Y] (D : SeamData N M Y) where
  χl : (Fin N → ℝ) → (manifoldModel (N + 1)).boundary M
  χu : (Fin N → ℝ) → (manifoldModel (N + 1)).boundary M
  diffeol : ∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, Fin N → ℝ) (closedModel N) ∞ χl v
  diffeou : ∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, Fin N → ℝ) (closedModel N) ∞ χu v
  injl : Injective χl
  inju : Injective χu
  η : (Fin N → ℝ) → Y
  lower_η : ∀ v, D.lower (η v) = (χl v : M)
  upper_η : ∀ v, D.upper (η v) = (χu v : M)
  notMem : ∀ v, η v ∉ D.B

namespace SeamData

variable {N : ℕ} {M Y : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (N + 1)) M]
  [IsManifold (manifoldModel (N + 1)) ∞ M] [TopologicalSpace Y] (D : SeamData N M Y)

abbrev Space : Type := GluedSpace D.lower D.upper

def pt (p : M) : D.Space := glueMk D.lower D.upper p

theorem pt_eq_of_interior {p p' : M} (hp : p ∉ (manifoldModel (N + 1)).boundary M) :
    D.pt p' = D.pt p ↔ p' = p := by
  unfold pt
  rw [eq_comm, D.gluing.glueMk_eq_iff, D.gluing.rel_of_notMem hp]

theorem pt_upper (q : Y) : D.pt (D.upper q) = D.pt (D.lower q) := D.gluing.glueMk_upper q

theorem upper_eq_of_pt_eq {q q' : Y} (h : D.pt (D.upper q) = D.pt (D.upper q')) : q = q' := by
  rcases (D.gluing.rel_pair (q := q) (Or.inr rfl)).1 ((D.gluing.glueMk_eq_iff _ _).1 h) with e | e
  · exact ((D.gluing.eq_iff q q').1 e.symm).1
  · exact (D.gluing.injective_upper e).symm

theorem pt_boundary {p p' : M} (hp : p ∈ (manifoldModel (N + 1)).boundary M)
    (h : D.pt p = D.pt p') : p' ∈ (manifoldModel (N + 1)).boundary M := by
  by_contra hn
  have e := (D.pt_eq_of_interior hn).1 h
  exact hn (e ▸ hp)

theorem κ_boundary_iff {x : (manifoldModel (N + 1)).boundary M} {s : EuclideanHalfSpace 1}
    (hs : s.1 0 < D.ε) : D.κ (x, s) ∈ (manifoldModel (N + 1)).boundary M ↔ s.1 0 = 0 := by
  constructor
  · intro h
    have e : D.κ (x, s) = D.κ (⟨_, h⟩, halfLine 0 le_rfl) := (D.κzero ⟨_, h⟩).symm
    have m : (⟨_, h⟩, halfLine 0 le_rfl) ∈
        {v : (manifoldModel (N + 1)).boundary M × EuclideanHalfSpace 1 | v.2.1 0 < D.ε} := D.εpos
    have c := congrArg (fun v : (manifoldModel (N + 1)).boundary M × EuclideanHalfSpace 1 =>
      v.2.1 0) (D.κinj (x₁ := (x, s)) hs m e)
    exact c
  · intro h
    have e : s = halfLine 0 le_rfl := by
      rw [← timeLine_coordinate_self s, h]
      exact Subtype.ext (congrArg timeCoordinate (max_self (0 : ℝ)))
    rw [e, D.κzero]
    exact x.2

theorem κ_timeLine_zero (x : (manifoldModel (N + 1)).boundary M) : D.κ (x, timeLine 0) = x := by
  have e : timeLine 0 = halfLine 0 le_rfl :=
    Subtype.ext (congrArg timeCoordinate (max_self (0 : ℝ)))
  rw [e, D.κzero]

theorem κ_timeLine_notMem (x : (manifoldModel (N + 1)).boundary M) {s : ℝ} (hs : 0 < s)
    (hs' : s < D.ε) : D.κ (x, timeLine s) ∉ (manifoldModel (N + 1)).boundary M := by
  have c : (timeLine s).1 0 = s := by
    rw [timeLine_coordinate, max_eq_left hs.le]
  rw [D.κ_boundary_iff (c.symm ▸ hs'), c]
  exact hs.ne'

theorem κ_isOpenMap {V : Set ((manifoldModel (N + 1)).boundary M × EuclideanHalfSpace 1)}
    (hV : IsOpen V) (h : ∀ v ∈ V, v.2.1 0 < D.ε) : IsOpen (D.κ '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  have d := D.κdiffeo v (h v hv)
  have c := d.contMDiffAt_localInverse.continuousAt
  have e : d.localInverse (D.κ v) = v := d.localInverse_left_inv d.localInverse_mem_target
  have m : ∀ᶠ w in 𝓝 (D.κ v), d.localInverse w ∈ V :=
    c.preimage_mem_nhds (by rw [e]; exact hV.mem_nhds hv)
  filter_upwards [m, d.localInverse_eventuallyEq_right] with w hw hw'
  exact ⟨_, hw, hw'⟩

def interiorChart (c : InteriorChart N M) (x : Fin (N + 1) → ℝ) : D.Space := D.pt (c.χ x)

def faceEquiv (_D : SeamData N M Y) : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin N → ℝ) × ℝ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

def faceMap (c : FaceChart D) (y : (Fin N → ℝ) × ℝ) : D.Space :=
  D.pt (D.κ (if 0 ≤ y.2 then c.χu y.1 else c.χl y.1, timeLine (flatten D.ε |y.2|)))

def seamEquiv : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin D.j → ℝ) × ℂ :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Complex.finrank_real_complex]
    have := D.hj
    omega)

def seamRoot (ζ : ℂ) : ℂ := upperRoot (squash (D.ε ^ 2) ζ)

def seamMap (a : D.S) (y : (Fin D.j → ℝ) × ℂ) : D.Space :=
  D.pt (D.κ (D.Θ a (y.1, (D.seamRoot y.2).re), timeLine (D.seamRoot y.2).im))

theorem abs_re_lt {q : ℂ} {ε : ℝ} (hε : 0 < ε) (h : ‖q ^ 2‖ < ε ^ 2) : |q.re| < ε ∧ q.im < ε := by
  rw [norm_pow] at h
  have n : ‖q‖ < ε := abs_lt_of_sq_lt_sq h hε.le |> fun t => by rwa [abs_norm] at t
  exact ⟨lt_of_le_of_lt (Complex.abs_re_le_norm q) n,
    lt_of_le_of_lt ((le_abs_self _).trans (Complex.abs_im_le_norm q)) n⟩

theorem seamRoot_bounds (ζ : ℂ) : |(D.seamRoot ζ).re| < D.ε ∧ (D.seamRoot ζ).im < D.ε := by
  refine abs_re_lt D.εpos ?_
  rw [seamRoot, upperRoot_sq]
  exact norm_squash_lt (pow_pos D.εpos 2) ζ

end SeamData

end Novikov.WallSurgery.Tori
