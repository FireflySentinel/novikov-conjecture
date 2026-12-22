module

public import Novikov.WallSurgery.Odd.TrackFingerData
public import Novikov.WallSurgery.Odd.FingerStraightTubeSign
public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Odd.TrivialTube
public import Novikov.WallSurgery.Odd.TubeChart

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => FingerSpace k

theorem exists_positive_transition (P : DegreeOneNormalMap.{u} w U A ξ k z)
    (Θ : V → P.manifold)
    (hΘ : IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ Θ)
    (A₁ : (F₂ × F₁) ≃L[ℝ] V) :
    ∃ χ : ℤ, χ * χ = 1 ∧ ∀ (c₀ : V) (B : (F₂ × F₁) →L[ℝ] V) (s : FramedTube U P.map k)
      (_ : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) s) (b : Bool),
      (s (capSphere' b 0, 0)).1.1 = Θ c₀ →
      (SignType.sign (LinearMap.det (A₁.symm.toContinuousLinearMap.comp B).toLinearMap) : ℤ) =
        χ * capSphereSign k b →
      ∃ D : (F₂ × F₁) →L[ℝ] (F₂ × F₁), 0 < D.det ∧ ∀ v : F₂ × F₁,
        (show (F₂ × F₁) →L[ℝ] (Fin (2 * k + 1) → ℝ) from
          mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1))
            (fun q : F₂ × F₁ => Θ (c₀ + B q)) 0) v =
        (show (F₂ × F₁) →L[ℝ] (Fin (2 * k + 1) → ℝ) from
          mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1))
            (fun q : F₂ × F₁ => (s (capPar b q)).1.1) 0) (D v) := by
  set E : (F₂ × F₁) ≃L[ℝ] (Fin (2 * k + 1) → ℝ) :=
    (tubeSplitEquiv k).symm.trans (oddCoordinates k) with hE
  have hsplit : ∀ x, tubeSplit k ((oddCoordinates k).symm x) = E.symm x := fun _ => rfl
  set e : (Fin (2 * k + 1) → ℝ) ≃L[ℝ] V := E.symm.trans A₁ with he
  set G : C(Fin (2 * k + 1) → ℝ, P.manifold) :=
    ⟨fun x => Θ (e x), hΘ.contMDiff.continuous.comp e.continuous⟩ with hG
  have hGd : IsLocalDiffeomorph 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (manifoldModel (2 * k + 1)) ∞ G :=
    fun x => IsLocalDiffeomorphAt.comp
      (hf := e.toDiffeomorph.isLocalDiffeomorph x) (hg := hΘ _)
  obtain ⟨lam, hlam⟩ := exists_lift_cover U P.map G
  set o := P.degreeOne.orientation with ho
  set χ : ℤ := (o.sign (lam 0) : ℤ) *
    (SignType.sign (LinearMap.det (chartDeriv G 0).toLinearMap) : ℤ) with hχ
  have hsq : ∀ x : ℤˣ, (x : ℤ) * x = 1 := fun x => by
    rcases Int.units_eq_one_or x with h | h <;> simp [h]
  have hsgn : ∀ r : ℝ, r ≠ 0 → (SignType.sign r : ℤ) * (SignType.sign r : ℤ) = 1 := by
    intro r hr
    rcases lt_or_gt_of_ne hr with h | h
    · rw [sign_neg h]
      rfl
    · rw [sign_pos h]
      rfl
  have hdet : ∀ x, LinearMap.det (chartDeriv G x).toLinearMap ≠ 0 := det_chartDeriv_ne_zero hGd
  have hχ2 : χ * χ = 1 := by
    rw [hχ, mul_mul_mul_comm, hsq, hsgn _ (hdet 0), one_mul]
  refine ⟨χ, hχ2, fun c₀ B s hs b hpt hB => ?_⟩
  set x₀ := e.symm c₀ with hx₀
  set X : (F₂ × F₁) →L[ℝ] (Fin (2 * k + 1) → ℝ) :=
    mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1)) (fun q : F₂ × F₁ => Θ (c₀ + B q)) 0
    with hX
  set Z : (F₂ × F₁) →L[ℝ] (Fin (2 * k + 1) → ℝ) :=
    mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1))
      (fun q : F₂ × F₁ => (s (capPar b q)).1.1) 0 with hZ
  set cX : (F₂ × F₁) →ₗ[ℝ] F₂ × F₁ :=
    coordDerivative (fun q : F₂ × F₁ => Θ (c₀ + B q)) with hcX
  set cZ : (F₂ × F₁) →ₗ[ℝ] F₂ × F₁ :=
    coordDerivative (fun q : F₂ × F₁ => (s (capPar b q)).1.1) with hcZ
  have hcXv : ∀ v, cX v = E.symm (X v) := fun v => hsplit _
  have hcZv : ∀ v, cZ v = E.symm (Z v) := fun v => hsplit _
  set L : (F₂ × F₁) →L[ℝ] (Fin (2 * k + 1) → ℝ) := e.symm.toContinuousLinearMap.comp B with hL
  have hXL : X = (chartDeriv G x₀).comp L := by
    have haff : (fun q : F₂ × F₁ => Θ (c₀ + B q)) = G ∘ fun q => x₀ + L q := by
      funext q
      change Θ (c₀ + B q) = Θ (e (x₀ + e.symm (B q)))
      rw [map_add, hx₀, e.apply_symm_apply, e.apply_symm_apply]
    have hd : HasMFDerivAt 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
        (fun q => x₀ + L q) 0 L := (L.hasFDerivAt.const_add x₀).hasMFDerivAt
    have h0 : x₀ + L 0 = x₀ := by rw [map_zero, add_zero]
    have hGx : HasMFDerivAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (manifoldModel (2 * k + 1)) G
        (x₀ + L 0) (chartDeriv G x₀) := by
      rw [h0]
      exact ((hGd x₀).mdifferentiableAt (by simp)).hasMFDerivAt
    have h := (HasMFDerivAt.comp (0 : F₂ × F₁) hGx hd).mfderiv
    rw [← haff] at h
    exact h
  have hcXc : cX = (E.symm.toContinuousLinearMap.toLinearMap ∘ₗ
      (chartDeriv G x₀).toLinearMap ∘ₗ E.toContinuousLinearMap.toLinearMap) ∘ₗ
      (A₁.symm.toContinuousLinearMap.comp B).toLinearMap := by
    refine LinearMap.ext fun v => ?_
    rw [hcXv, hXL]
    change E.symm (chartDeriv G x₀ (e.symm (B v))) =
      E.symm (chartDeriv G x₀ (E (A₁.symm (B v))))
    rfl
  have hdX : LinearMap.det cX = LinearMap.det (chartDeriv G x₀).toLinearMap *
      LinearMap.det (A₁.symm.toContinuousLinearMap.comp B).toLinearMap := by
    rw [hcXc, LinearMap.det_comp]
    congr 1
    exact LinearMap.det_conj (chartDeriv G x₀).toLinearMap E.symm.toLinearEquiv
  have horb : (o.sign (lam x₀) : ℤ) = o.sign (s (capSphere' b 0, 0)) := by
    have hm : (lam x₀).1.1 = (s (capSphere' b 0, 0)).1.1 := by
      rw [hlam, hpt]
      change Θ (e x₀) = Θ c₀
      rw [hx₀, e.apply_symm_apply]
    have hp : U.proj (s (capSphere' b 0, 0)).1.2 = U.proj (lam x₀).1.2 := by
      rw [← (s (capSphere' b 0, 0)).2, ← (lam x₀).2, hm]
    obtain ⟨g, hg⟩ := U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 hp
    have e' : s (capSphere' b 0, 0) = g • lam x₀ :=
      Subtype.ext (Prod.ext hm.symm hg.symm)
    rw [e', o.equivariant]
    change (o.sign (lam x₀) : ℤ) = ((1 * o.sign (lam x₀) : ℤˣ) : ℤ)
    rw [one_mul]
  have hχx : (o.sign (lam x₀) : ℤ) *
      (SignType.sign (LinearMap.det (chartDeriv G x₀).toLinearMap) : ℤ) = χ :=
    chartSign_eq hGd lam hlam o x₀ 0
  have hsX : (SignType.sign (LinearMap.det cX) : ℤ) =
      o.sign (s (capSphere' b 0, 0)) * capSphereSign k b := by
    rw [hdX, sign_mul, SignType.coe_mul, hB, ← horb]
    have h₁ := hsq (o.sign (lam x₀))
    linear_combination (-(SignType.sign (LinearMap.det (chartDeriv G x₀).toLinearMap) : ℤ) *
      χ * capSphereSign k b) * h₁ +
      ((o.sign (lam x₀) : ℤ) * capSphereSign k b * χ) * hχx +
      ((o.sign (lam x₀) : ℤ) * capSphereSign k b) * hχ2
  obtain ⟨hsZ, hsb⟩ := sign_det_coordDerivative_capPar P s hs b
  have hdZ : LinearMap.det cZ ≠ 0 := by
    intro h
    rw [← hcZ, h, sign_zero] at hsZ
    refine mul_ne_zero ?_ hsb hsZ.symm
    exact (o.sign _).ne_zero
  set eZ := LinearMap.equivOfDetNeZero cZ hdZ with heZ
  set D : (F₂ × F₁) →L[ℝ] (F₂ × F₁) :=
    (eZ.symm.toLinearMap ∘ₗ cX).toContinuousLinearMap with hD
  have hZD : ∀ v, cZ (D v) = cX v := fun v => eZ.apply_symm_apply (cX v)
  refine ⟨D, ?_, fun v => E.symm.injective ?_⟩
  · have hcomp : cZ ∘ₗ D.toLinearMap = cX := LinearMap.ext hZD
    have hm : LinearMap.det cZ * LinearMap.det D.toLinearMap = LinearMap.det cX := by
      rw [← LinearMap.det_comp, hcomp]
    have hsame : SignType.sign (LinearMap.det cX) = SignType.sign (LinearMap.det cZ) := by
      have h : (SignType.sign (LinearMap.det cX) : ℤ) = (SignType.sign (LinearMap.det cZ) : ℤ) := by
        rw [hsX, hcZ, hsZ]
      revert h
      generalize SignType.sign (LinearMap.det cX) = a
      generalize SignType.sign (LinearMap.det cZ) = c
      revert a c
      decide
    change 0 < LinearMap.det D.toLinearMap
    rw [← hm, sign_mul] at hsame
    have h1 : SignType.sign (LinearMap.det D.toLinearMap) = 1 := by
      have h2 := sign_ne_zero.2 hdZ
      revert hsame h2
      generalize SignType.sign (LinearMap.det D.toLinearMap) = a
      generalize SignType.sign (LinearMap.det cZ) = c
      revert a c
      decide
    exact sign_eq_one_iff.1 h1
  · exact (hcXv v).symm.trans ((hZD v).symm.trans (hcZv _))

end Novikov.WallSurgery.Odd
