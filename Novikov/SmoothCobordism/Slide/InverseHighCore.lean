module

public import Novikov.SmoothCobordism.Slide.InverseModel
public import Novikov.SmoothCobordism.Slide.InverseGen
public import Novikov.SmoothCobordism.Slide.InversePairs
public import Novikov.SmoothCobordism.Slide.InverseBall

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem exists_sphere_annulus (q : ℕ) {ε : ℝ} (hpos : 0 < ε) :
    ∃ (r : ℝ) (sph : C(HandleSphere (q + 3), annulus (q + 3) ε))
      (ρ : C(annulus (q + 3) ε, HandleSphere (q + 3))), 0 < r ∧ r ^ 2 = 3 * ε / 2 ∧
      (∀ θ, ρ (sph θ) = θ) ∧ ∀ θ, (sph θ).1.1 = r • (θ : EuclideanSpace ℝ (Fin (q + 3))) := by
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 3 * ε / 2 :=
    ⟨Real.sqrt (3 * ε / 2), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  have hnorm : ∀ θ : HandleSphere (q + 3), ‖(θ : EuclideanSpace ℝ (Fin (q + 3)))‖ = 1 :=
    fun θ => mem_sphere_zero_iff_norm.mp θ.2
  have hrθ : ∀ θ : HandleSphere (q + 3), ‖r • (θ : EuclideanSpace ℝ (Fin (q + 3)))‖ ^ 2 =
      3 * ε / 2 := by
    intro θ
    rw [norm_smul, hnorm, mul_one, Real.norm_of_nonneg hr0.le, hr2]
  have hball : ∀ θ : HandleSphere (q + 3),
      r • (θ : EuclideanSpace ℝ (Fin (q + 3))) ∈ HandleHomology.ball (q + 3) ε := by
    intro θ
    change ‖r • (θ : EuclideanSpace ℝ (Fin (q + 3)))‖ ^ 2 < 2 * ε
    rw [hrθ]
    linarith
  have hann : ∀ u : annulus (q + 3) ε, ‖u.1.1‖ ≠ 0 := by
    intro u h0
    have h : ε < ‖u.1.1‖ ^ 2 := u.2
    rw [h0] at h
    linarith [h]
  have hmem : ∀ u : annulus (q + 3) ε,
      ‖u.1.1‖⁻¹ • u.1.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1 := by
    intro u
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hann u)]
  have hcu : Continuous fun u : annulus (q + 3) ε => u.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  refine ⟨r, ⟨fun θ => ⟨⟨r • θ.1, hball θ⟩,
      show ε < ‖r • (θ : EuclideanSpace ℝ (Fin (q + 3)))‖ ^ 2 by rw [hrθ]; linarith⟩,
      ((continuous_subtype_val.const_smul r).subtype_mk _).subtype_mk _⟩,
    ⟨fun u => ⟨‖u.1.1‖⁻¹ • u.1.1, hmem u⟩, ((hcu.norm.inv₀ hann).smul hcu).subtype_mk _⟩,
    hr0, hr2, fun θ => Subtype.ext ?_, fun θ => rfl⟩
  change ‖r • θ.1‖⁻¹ • r • θ.1 = θ.1
  rw [norm_smul, hnorm, mul_one, Real.norm_of_nonneg hr0.le, inv_smul_smul₀ hr0.ne']

theorem exists_core_data {q : ℕ} {g : c.MorseFunction} (η : g.GradientLikeField)
    {E : Type u} [TopologicalSpace E] (p : C(E, c.total)) {ε : ℝ} (hpos : 0 < ε)
    {χ : Model k (q + 3) → c.total} (hM : IsModel η χ (3 / 4) ε) (S₃ : Set c.total)
    (j : C(modelTotal k (q + 3) ε, p ⁻¹' S₃))
    (hj : MapsTo j (modelSub k (q + 3) ε) (sublevelPair p {y | g y < 3 / 4 - ε} S₃))
    (hpj : ∀ w, p (j w).1 = χ w.1)
    (z : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2))
    (hz : ∀ w, ∃ n : ℤ, w = n • z)
    (E₀ : Relative.Homology ℤ (modelSub k (q + 3) ε) (q + 3) ≃ₗ[ℤ] ℤ) :
    ∃ (bd : C(HandleSphere (q + 3), p ⁻¹' {y | g y < 3 / 4 - ε}))
      (core : C(HandleHomology.ball (q + 3) ε, p ⁻¹' (g ⁻¹' Iic 1)))
      (zc : Chains ℤ (HandleSphere (q + 3)) (q + 2))
      (y : Chains ℤ (HandleHomology.ball (q + 3) ε) (q + 3))
      (sph : C(HandleSphere (q + 3), HandleHomology.ball (q + 3) ε))
      (r : ℝ) (v : ℤˣ), 0 < r ∧ r ^ 2 = 3 * ε / 2 ∧
      (∀ θ, p (bd θ).1 = χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0)) ∧
      (∀ θ, (core (sph θ)).1 = (bd θ).1) ∧
      boundary ℤ (q + 2) y = push ℤ sph (q + 2) zc ∧
      (∃ hcore : MapsTo core (annulus (q + 3) ε)
          (sublevelPair p {y | g y < 3 / 4 - ε} (g ⁻¹' Iic 1)),
        ∃ hy : (supportedComplex ℤ (annulus (q + 3) ε)).projection.f (q + 3) y ∈
            (Relative.complex ℤ (annulus (q + 3) ε)).cycles (q + 3),
        ∀ hSY : S₃ ⊆ g ⁻¹' Iic 1,
          (tripleIn p (A := {y | g y < 3 / 4 - ε}) hSY).homologyMap (q + 3)
              ((Relative.inducedMap ℤ (modelSub k (q + 3) ε)
                (sublevelPair p {y | g y < 3 / 4 - ε} S₃) j hj).homologyMap (q + 3)
                  (E₀.symm 1)) =
            (v : ℤ) • (Relative.inducedMap ℤ (annulus (q + 3) ε)
              (sublevelPair p {y | g y < 3 / 4 - ε} (g ⁻¹' Iic 1)) core hcore).homologyMap
                (q + 3) ((Relative.complex ℤ (annulus (q + 3) ε)).cycleClass _ hy)) ∧
      ∃ hzc : (supportedComplex ℤ (∅ : Set (HandleSphere (q + 3)))).projection.f (q + 2) zc ∈
          (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2),
        (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ hzc = z := by
  have hYall : ∀ y, y ∈ g ⁻¹' Iic (1 : ℝ) := fun y => (g.mem_Icc y).2
  obtain ⟨r, sphA, ρ, hr0, hr2, hρ, hsph⟩ := exists_sphere_annulus q hpos
  obtain ⟨zc, y, hzc, hy, hzcl, hbd, ea, wa, hea⟩ :=
    exists_high_generator k q hpos z hz sphA ρ hρ
  obtain ⟨hmi, -⟩ := quasiIso_model k (q + 3) hpos
  let mi := modelInclusion k (q + 3) hpos
  let core : C(HandleHomology.ball (q + 3) ε, p ⁻¹' (g ⁻¹' Iic 1)) :=
    ⟨fun u => ⟨(j (mi u)).1, hYall _⟩,
      (continuous_subtype_val.comp (j.continuous.comp mi.continuous)).subtype_mk _⟩
  have hcore : ∀ u, p (core u).1 = χ (u.1, 0) := fun u => hpj (mi u)
  have hcoreg : ∀ u : HandleHomology.ball (q + 3) ε, g (χ (u.1, 0)) = 3 / 4 - ‖u.1‖ ^ 2 := by
    intro u
    have hm : ((u.1, 0) : Model k (q + 3)) ∈ modelBall k (q + 3) ε := (mi u).2.1
    rw [hM.value _ hm, norm_zero]
    ring
  let val : C(annulus (q + 3) ε, HandleHomology.ball (q + 3) ε) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hbdU : ∀ θ, p (core (val (sphA θ))).1 ∈ {y : c.total | g y < 3 / 4 - ε} := by
    intro θ
    rw [hcore]
    change g (χ ((sphA θ).1.1, 0)) < 3 / 4 - ε
    rw [hcoreg]
    have h : ε < ‖(sphA θ).1.1‖ ^ 2 := (sphA θ).2
    linarith
  let bd : C(HandleSphere (q + 3), p ⁻¹' {y | g y < 3 / 4 - ε}) :=
    ⟨fun θ => ⟨(core (val (sphA θ))).1, hbdU θ⟩,
      (continuous_subtype_val.comp (core.continuous.comp
        (val.continuous.comp sphA.continuous))).subtype_mk _⟩
  have hdmap : MapsTo core (annulus (q + 3) ε)
      (sublevelPair p {y | g y < 3 / 4 - ε} (g ⁻¹' Iic 1)) := by
    intro u hu
    change p (core u).1 ∈ {y : c.total | g y < 3 / 4 - ε}
    rw [hcore]
    change g (χ (u.1, 0)) < 3 / 4 - ε
    rw [hcoreg]
    change ε < ‖u.1‖ ^ 2 at hu
    linarith
  have hsphr : ∀ θ, p (bd θ).1 = χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0) := by
    intro θ
    refine (hcore (val (sphA θ))).trans ?_
    change χ ((sphA θ).1.1, 0) = _
    rw [hsph]
  have hrel : ∀ hSY : S₃ ⊆ g ⁻¹' Iic 1, ∃ v : ℤˣ,
      (tripleIn p (A := {y | g y < 3 / 4 - ε}) hSY).homologyMap (q + 3)
          ((Relative.inducedMap ℤ (modelSub k (q + 3) ε)
            (sublevelPair p {y | g y < 3 / 4 - ε} S₃) j hj).homologyMap (q + 3) (E₀.symm 1)) =
        (v : ℤ) • (Relative.inducedMap ℤ (annulus (q + 3) ε)
          (sublevelPair p {y | g y < 3 / 4 - ε} (g ⁻¹' Iic 1)) core hdmap).homologyMap
            (q + 3) ((Relative.complex ℤ (annulus (q + 3) ε)).cycleClass _ hy) := by
    intro hSY
    obtain ⟨v, hv⟩ := unit_of_generators E₀ ea _ wa (hea hmi)
      ((tripleIn p (A := {y | g y < 3 / 4 - ε}) hSY).homologyMap (q + 3) ∘ₗ
        (Relative.inducedMap ℤ (modelSub k (q + 3) ε)
          (sublevelPair p {y | g y < 3 / 4 - ε} S₃) j hj).homologyMap (q + 3))
    refine ⟨v, hv.trans (congrArg _ ?_)⟩
    refine (LinearMap.comp_apply _ _ _).trans ?_
    exact relative_triple_comp mi j (stepMap p hSY) core (ContinuousMap.ext fun _ => rfl) hmi hj
      (mapsTo_stepMap p hSY) hdmap (q + 3) _
  have hSY : S₃ ⊆ g ⁻¹' Iic 1 := fun y _ => hYall y
  obtain ⟨v, hv⟩ := hrel hSY
  exact ⟨bd, core, zc, y, val.comp sphA, r, v, hr0, hr2, hsphr, fun θ => rfl, hbd,
    ⟨hdmap, hy, fun _ => hv⟩, hzc, hzcl⟩

end Novikov.SmoothCobordism.Slide.Inverse
