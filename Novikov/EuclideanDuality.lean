module

public import Novikov.EuclideanCompactCohomology
public import Novikov.RelativeDegreeZeroCap
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

def rationalDualSelf : Module.Dual ℚ ℚ ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofBijective (Module.Dual.eval ℚ ℚ 1) (by
    constructor
    · intro f g h
      apply LinearMap.ext
      intro x
      calc
        f x = x * f 1 := by simpa only [smul_eq_mul,mul_one] using f.map_smul x 1
        _ = x * g 1 := congrArg (x * ·) h
        _ = g x := by simpa only [smul_eq_mul,mul_one] using (g.map_smul x 1).symm
    · intro x
      refine ⟨LinearMap.toSpanSingleton ℚ ℚ x,?_⟩
      simp [LinearMap.toSpanSingleton_apply])

def euclideanCompactCohomologyTopEquiv (d : ℕ) : compactlySupportedCohomology (euclideanSpace d) d ≃ₗ[ℚ] ℚ :=
  (compactRelativeSingletonCohomologyEquiv (Fin d → ℝ) d).symm.trans
    ((relativeCohomologyDualEquiv ({0}ᶜ : Set (euclideanSpace d)) d).trans
      ((euclideanLocalHomologyTopEquiv d).symm.dualMap.trans rationalDualSelf))

theorem euclideanCompactCohomologyOffTop (d n : ℕ) (h : n ≠ d) : IsZero (compactlySupportedCohomology (euclideanSpace d) n) := by
  let e := (compactRelativeSingletonCohomologyEquiv (Fin d → ℝ) n).symm.trans (relativeCohomologyDualEquiv ({0}ᶜ : Set (euclideanSpace d)) n)
  let hs : Subsingleton ((relativeSingularComplex ({0}ᶜ : Set (euclideanSpace d))).homology n) :=
    ModuleCat.isZero_iff_subsingleton.mp (euclideanLocalHomologyOffTop d n h)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro x y
  apply e.injective
  ext z
  rw [@Subsingleton.elim _ hs z 0,map_zero,map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem euclideanDegreeZeroCap_bijective (d : ℕ) (z : relativeCycle ({0}ᶜ : Set (euclideanSpace d)) d)
    (hz : relativeHomologyClass ({0}ᶜ : Set (euclideanSpace d)) d z ≠ 0) :
    Function.Bijective (relativeCapCohomologyClass ({0}ᶜ : Set (euclideanSpace d)) 0 d d (Nat.zero_add d) z) := by
  let V := (relativeSingularComplex ({0}ᶜ : Set (euclideanSpace d))).homology d
  let e : V ≃ₗ[ℚ] ℚ := euclideanLocalHomologyTopEquiv d
  let v : V := relativeHomologyClass ({0}ᶜ : Set (euclideanSpace d)) d z
  let f := relativeCapCohomologyClass ({0}ᶜ : Set (euclideanSpace d)) 0 d d (Nat.zero_add d) z
  have hv : e v ≠ 0 := fun hv => hz (e.injective (hv.trans (map_zero e).symm))
  have h₀ (a : relativeCohomology ({0}ᶜ : Set (euclideanSpace d)) d) (ha : f a = 0) : a = 0 := by
    apply (relativeCohomologyDualEquiv ({0}ᶜ : Set (euclideanSpace d)) d).injective
    ext w
    have he : (relativeCohomologyDualEquiv ({0}ᶜ : Set (euclideanSpace d)) d a) v = 0 := by
      rw [←relativeCapCohomologyClass_degreeZero_pairing]
      change rationalCohomologyUnit (euclideanSpace d) (f a) = 0
      rw [ha,map_zero]
    have hw : (e w / e v) • v = w := by
      apply e.injective
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
    simp only [map_zero,LinearMap.zero_apply]
    rw [←hw,map_smul,he,smul_zero]
  have hf : Function.Injective f := (injective_iff_map_eq_zero _).mpr h₀
  let e₁ := (relativeCohomologyDualEquiv ({0}ᶜ : Set (euclideanSpace d)) d).trans (e.symm.dualMap.trans rationalDualSelf)
  let e₂ := contractibleHomologyZeroEquiv (euclideanSpace d)
  have : Module.Finite ℚ (relativeCohomology ({0}ᶜ : Set (euclideanSpace d)) d) := Module.Finite.of_injective e₁.toLinearMap e₁.injective
  have : Module.Finite ℚ (rationalHomology (euclideanSpace d) 0) := Module.Finite.of_injective e₂.toLinearMap e₂.injective
  exact ⟨hf,(LinearEquiv.ofInjectiveOfFinrankEq f hf (e₁.finrank_eq.trans e₂.finrank_eq.symm)).surjective⟩

end Novikov
