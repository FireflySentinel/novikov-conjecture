module

public import Novikov.HomotopySphere.OddSurgery.Linking.Form
public import Novikov.HomotopySphere.OddSurgery.Linking.Tube
public import Novikov.HomotopySphere.OddSurgery.Representation.Surgery

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval AddSubgroup
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.OddSurgery

open SmoothCobordism (closedModel cobordismModel CompactManifold SurgeryTube Surgery HandleSphere
  openUnitBall RelativeCobordism)
open WallSurgery.Normal (SurgeryTrace ProjectionBundle StableFraming)

universe u

lemma capAt_eq_zero_of_supportedIn {X : Type u} [TopologicalSpace X] {U : Set X} {p q r : ℕ}
    (h : p + q = r) (φ : Cochain ℤ X q) (hφ : ∀ c ∈ supportedIn ℤ U q, φ c = 0)
    (c : Chains ℤ X r) (hc : c ∈ supportedIn ℤ U r) : capAt ℤ p q r h φ c = 0 := by
  rw [← range_push_inclusion] at hc
  obtain ⟨d, rfl⟩ := hc
  rw [EvenSurgery.cap_push]
  have e : φ.comp (push ℤ (Chains.inclusion U) q) = 0 :=
    LinearMap.ext fun a => hφ _ (push_inclusion_mem ℤ U a)
  have e' : capAt ℤ p q r h (0 : Cochain ℤ U q) = 0 := by
    refine Chains.hom_ext fun s => ?_
    unfold capAt
    rw [linearExtend_generator, LinearMap.zero_apply, zero_smul, LinearMap.zero_apply]
  rw [e, e', LinearMap.zero_apply, map_zero]

section Dual

variable {m : ℕ} {V : CompactManifold.{u} (manifoldModel (2 * (m + 2) + 1))}
  (T : SurgeryTube V (m + 2 + 1) (m + 2))

local notation "S" => HandleSphere (m + 2 + 1)
local notation "E" => EuclideanSpace ℝ (Fin (m + 2 + 1))

lemma exists_fibre_cochain {w : Homology ℤ S (m + 2)} (hw : zmultiples w = ⊤)
    (cw : (singularComplex ℤ S).cycles (m + 2))
    (hcw : (singularComplex ℤ S).cycleClass cw.1 cw.2 = w) (u₀ : S) :
    ∃ (θ : Cochain ℤ V (m + 2 + 1)) (Δ : Chains ℤ (closedBall (0 : E) (1 / 2)) (m + 2 + 1)),
      coboundary ℤ (m + 2 + 1) θ = 0 ∧
      (∀ c ∈ supportedIn ℤ (tubeFar T) (m + 2 + 1), θ c = 0) ∧
      (∃ K : Set V, IsCompact K ∧ Kᶜ = tubeFar T) ∧
      Chains.boundary ℤ (m + 2) Δ =
        push ℤ (⟨fun y : S => ⟨(1 / 2 : ℝ) • (y : E), mem_closedBall_zero_iff.2
          (norm_half_sphere y).le⟩, (continuous_subtype_val.const_smul (1 / 2 : ℝ)).subtype_mk _⟩ :
            C(S, closedBall (0 : E) (1 / 2))) (m + 2) cw.1 ∧
      θ (push ℤ (⟨fun v => T.toFun (u₀, v.1), (tubeMap T).continuous.comp
          (continuous_const.prodMk continuous_subtype_val)⟩ :
            C(closedBall (0 : E) (1 / 2), V)) (m + 2 + 1) Δ) = 1 := by
  have := pathConnectedSpace_handleSphere m
  let B := closedBall (0 : E) (1 / 2)
  let halfB : C(S, B) := ⟨fun y => ⟨(1 / 2 : ℝ) • (y : E), mem_closedBall_zero_iff.2
    (norm_half_sphere y).le⟩, (continuous_subtype_val.const_smul (1 / 2 : ℝ)).subtype_mk _⟩
  have : ContractibleSpace B := (convex_closedBall (0 : E) (1 / 2)).contractibleSpace
    ⟨0, mem_closedBall_self (by norm_num)⟩
  have hΔ : push ℤ halfB (m + 2) cw.1 ∈ (singularComplex ℤ B).cycles (m + 2) :=
    (inducedMap ℤ halfB).maps_cycles cw.2
  have : Subsingleton (Homology ℤ B (m + 2)) := subsingleton_of_contractible ℤ (m + 1)
  obtain ⟨Δ, hΔ'⟩ := ((singularComplex ℤ B).cycleClass_eq_zero_iff hΔ).1 (Subsingleton.elim _ _)
  change Chains.boundary ℤ (m + 2) Δ = push ℤ halfB (m + 2) cw.1 at hΔ'
  change Chains ℤ B (m + 2 + 1) at Δ
  obtain ⟨lam, hlam⟩ := exists_functional_of_generator m hw
  obtain ⟨eK, heK⟩ := EvenSurgery.exists_kroneckerEquiv (R := ℤ) (X := S) (m + 1)
    EvenSurgery.projective_homology_zero
    fun i h0 hi => EvenSurgery.subsingleton_homology_sphere h0 (by omega)
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (eK.symm lam)
  have hφeval (z : (singularComplex ℤ S).cycles (m + 2)) :
      φ.1 z.1 = lam ((singularComplex ℤ S).cycleClass z.1 z.2) := by
    have h1 := heK φ z
    have h2 : compactClass ℤ φ = eK.symm lam := hφ
    rw [h2] at h1
    exact h1.symm.trans (LinearMap.congr_fun (eK.apply_symm_apply _) _)
  have hφco : coboundary ℤ (m + 2) φ.1 = 0 := LinearMap.mem_ker.1 φ.2.2
  let Out : Set E := {v | 1 / 4 < ‖v‖}
  have hOut (v : Out) : ‖v.1‖ ≠ 0 := by
    have : 1 / 4 < ‖v.1‖ := v.2
    linarith
  have hOutS (v : Out) : ‖v.1‖⁻¹ • v.1 ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hOut v)]
  have hOutc : Continuous fun v : Out => ‖v.1‖⁻¹ • v.1 :=
    (continuous_subtype_val.norm.inv₀ hOut).smul continuous_subtype_val
  let rOut : C(Out, S) := ⟨fun v => ⟨‖v.1‖⁻¹ • v.1, hOutS v⟩, hOutc.subtype_mk hOutS⟩
  classical
  let f : Cochain ℤ E (m + 2) := linearExtend fun s =>
    if h : ∀ t, s t ∈ Out then
      φ.1 (push ℤ rOut (m + 2) (generator ⟨fun t => ⟨s t, h t⟩, s.continuous.subtype_mk h⟩))
    else 0
  have hf (c : Chains ℤ Out (m + 2)) :
      f (push ℤ (Chains.inclusion Out) (m + 2) c) = φ.1 (push ℤ rOut (m + 2) c) := by
    have h : f.comp (push ℤ (Chains.inclusion Out) (m + 2)) =
        φ.1.comp (push ℤ rOut (m + 2)) := Chains.hom_ext fun s => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator]
      change f (generator ((Chains.inclusion Out).comp s)) = _
      rw [show f (generator ((Chains.inclusion Out).comp s)) = _ from linearExtend_generator _ _]
      exact dite_eq_left fun t => (s t).2
    exact LinearMap.congr_fun h c
  let pr : C(TubeModel (m + 2), E) := ⟨Prod.snd, continuous_snd⟩
  let ψ : Cochain ℤ (TubeModel (m + 2)) (m + 2 + 1) :=
    (coboundary ℤ (m + 2) f).comp (push ℤ pr (m + 2 + 1))
  have hψ (c : Chains ℤ (TubeModel (m + 2)) (m + 2 + 1)) :
      ψ c = f (push ℤ pr (m + 2) (Chains.boundary ℤ (m + 2) c)) := by
    change f (Chains.boundary ℤ (m + 2) (push ℤ pr (m + 2 + 1) c)) = _
    rw [push_boundary]
  have hψco : coboundary ℤ (m + 2 + 1) ψ = 0 := by
    refine LinearMap.ext fun d => ?_
    change ψ (Chains.boundary ℤ (m + 2 + 1) d) = 0
    have h0 : Chains.boundary ℤ (m + 2) (Chains.boundary ℤ (m + 2 + 1) d) = 0 :=
      (singularComplex ℤ (TubeModel (m + 2))).d_sq (m + 2) d
    rw [hψ, h0, map_zero, map_zero]
  let K : Set (TubeModel (m + 2)) := univ ×ˢ closedBall (0 : E) (1 / 4)
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  have hKc : Kᶜ = tubeOuter (m + 2) (1 / 4) := by
    ext p
    change p ∉ K ↔ 1 / 4 < ‖p.2‖
    rw [Set.mem_prod, mem_closedBall_zero_iff, ← not_le]
    exact not_congr (and_iff_right (mem_univ _))
  have hψK : ∀ c ∈ supportedIn ℤ Kᶜ (m + 2 + 1), ψ c = 0 := by
    intro c hc
    rw [← range_push_inclusion] at hc
    obtain ⟨d, rfl⟩ := hc
    have hmap (p : (Kᶜ : Set (TubeModel (m + 2)))) : p.1.2 ∈ Out := by
      have h : p.1 ∈ tubeOuter (m + 2) (1 / 4) := hKc ▸ p.2
      exact h
    let q : C((Kᶜ : Set (TubeModel (m + 2))), Out) :=
      ⟨fun p => ⟨p.1.2, hmap p⟩, (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
    have e : push ℤ pr (m + 2) (Chains.boundary ℤ (m + 2)
        (push ℤ (Chains.inclusion Kᶜ) (m + 2 + 1) d)) =
        push ℤ (Chains.inclusion Out) (m + 2)
          (push ℤ q (m + 2) (Chains.boundary ℤ (m + 2) d)) := by
      rw [← push_boundary]
      exact (push_comp ℤ (Chains.inclusion Kᶜ) pr (m + 2) _).trans
        (push_comp ℤ q (Chains.inclusion Out) (m + 2) _).symm
    rw [hψ, e, hf, push_comp ℤ q rOut, push_boundary]
    exact LinearMap.congr_fun hφco _
  obtain ⟨Φ, χ, hΦ, hΦK, hχK, hdiff⟩ : ∃ (Φ : Cochain ℤ V (m + 2 + 1))
      (χ : Cochain ℤ (TubeModel (m + 2)) (m + 2)), coboundary ℤ (m + 2 + 1) Φ = 0 ∧
      (∀ c ∈ supportedIn ℤ (tubeMap T '' K)ᶜ (m + 2 + 1), Φ c = 0) ∧
      (∀ c ∈ supportedIn ℤ Kᶜ (m + 2), χ c = 0) ∧
      Φ ∘ₗ push ℤ (tubeMap T) (m + 2 + 1) - ψ = coboundary ℤ (m + 2) χ := by
    let down : C(ULift.{u} (TubeModel (m + 2)), TubeModel (m + 2)) :=
      ⟨ULift.down, continuous_uliftDown⟩
    let up : C(TubeModel (m + 2), ULift.{u} (TubeModel (m + 2))) := ⟨ULift.up, continuous_uliftUp⟩
    have hdu : down.comp up = ContinuousMap.id _ := rfl
    have hj : IsOpenEmbedding ((tubeMap T).comp down) :=
      T.isSmoothOpenEmbedding.isOpenEmbedding.comp Homeomorph.ulift.isOpenEmbedding
    have hK' : IsCompact (down ⁻¹' K) := Homeomorph.ulift.isCompact_preimage.2 hK
    have hco : coboundary ℤ (m + 2 + 1) (ψ ∘ₗ push ℤ down (m + 2 + 1)) = 0 := by
      refine LinearMap.ext fun d => ?_
      change ψ (push ℤ down (m + 2 + 1) (Chains.boundary ℤ (m + 2 + 1) d)) = 0
      rw [push_boundary]
      exact LinearMap.congr_fun hψco _
    obtain ⟨Φ, χ, hΦ, hΦK, hχK, hdiff⟩ := EvenSurgery.exists_extension_compact
      (j := (tubeMap T).comp down) hj hK' (m + 2) (ψ ∘ₗ push ℤ down (m + 2 + 1)) hco
      fun c hc => hψK _ (push_mem_supportedIn down (A := (down ⁻¹' K)ᶜ) (fun _ h => h) hc)
    have himage : (tubeMap T).comp down '' (down ⁻¹' K) = tubeMap T '' K := by
      change (tubeMap T ∘ ULift.down) '' (ULift.down ⁻¹' K) = _
      rw [image_comp, image_preimage_eq K ULift.down_surjective]
    refine ⟨Φ, χ ∘ₗ push ℤ up (m + 2), hΦ, fun c hc => hΦK c (himage ▸ hc),
      fun c hc => hχK _ (push_mem_supportedIn up (B := (down ⁻¹' K)ᶜ) (fun _ h => h) hc),
      LinearMap.ext fun c => ?_⟩
    have h := LinearMap.congr_fun hdiff (push ℤ up (m + 2 + 1) c)
    change Φ (push ℤ ((tubeMap T).comp down) (m + 2 + 1) (push ℤ up (m + 2 + 1) c)) -
      ψ (push ℤ down (m + 2 + 1) (push ℤ up (m + 2 + 1) c)) =
      χ (Chains.boundary ℤ (m + 2) (push ℤ up (m + 2 + 1) c)) at h
    rw [push_comp, push_comp, ContinuousMap.comp_assoc, hdu, ContinuousMap.comp_id, push_id,
      ← push_boundary] at h
    exact h
  let e0 : C(B, E) := Chains.inclusion B
  let i0 : C(E, TubeModel (m + 2)) := (ContinuousMap.const E u₀).prodMk (ContinuousMap.id E)
  let ΔM : Chains ℤ (TubeModel (m + 2)) (m + 2 + 1) :=
    push ℤ i0 (m + 2 + 1) (push ℤ e0 (m + 2 + 1) Δ)
  have hval : ψ ΔM = 1 := by
    have e : push ℤ pr (m + 2) (Chains.boundary ℤ (m + 2) ΔM) =
        push ℤ (Chains.inclusion Out) (m + 2)
          (push ℤ (⟨fun y => ⟨(1 / 2 : ℝ) • (y : E), quarter_lt_half_sphere y⟩,
            (continuous_subtype_val.const_smul (1 / 2 : ℝ)).subtype_mk _⟩ : C(S, Out))
            (m + 2) cw.1) := by
      simp only [ΔM]
      rw [← push_boundary, ← push_boundary, hΔ']
      have key (x : Chains ℤ S (m + 2)) :
          push ℤ pr (m + 2) (push ℤ i0 (m + 2) (push ℤ e0 (m + 2) (push ℤ halfB (m + 2) x))) =
          push ℤ (Chains.inclusion Out) (m + 2)
            (push ℤ (⟨fun y => ⟨(1 / 2 : ℝ) • (y : E), quarter_lt_half_sphere y⟩,
              (continuous_subtype_val.const_smul (1 / 2 : ℝ)).subtype_mk _⟩ : C(S, Out))
              (m + 2) x) := by
        simp only [push_comp]
        rfl
      exact key cw.1
    have e1 : rOut.comp (⟨fun y => ⟨(1 / 2 : ℝ) • (y : E), quarter_lt_half_sphere y⟩,
        (continuous_subtype_val.const_smul (1 / 2 : ℝ)).subtype_mk _⟩ : C(S, Out)) =
        ContinuousMap.id S := by
      refine ContinuousMap.ext fun y => Subtype.ext ?_
      change ‖(1 / 2 : ℝ) • (y : E)‖⁻¹ • (1 / 2 : ℝ) • (y : E) = y
      rw [norm_half_sphere, smul_smul]
      norm_num
    have e3 (x : Chains ℤ S (m + 2)) : push ℤ rOut (m + 2)
        (push ℤ (⟨fun y => ⟨(1 / 2 : ℝ) • (y : E), quarter_lt_half_sphere y⟩,
          (continuous_subtype_val.const_smul (1 / 2 : ℝ)).subtype_mk _⟩ : C(S, Out)) (m + 2) x) =
        x := by
      rw [push_comp, e1, push_id]
    rw [hψ, e, hf]
    exact (congrArg φ.1 (e3 cw.1)).trans ((hφeval cw).trans ((congrArg lam hcw).trans hlam))
  refine ⟨Φ, Δ, hΦ, fun c hc => hΦK c hc, ⟨_, hK.image (tubeMap T).continuous, rfl⟩, hΔ', ?_⟩
  have e : push ℤ (⟨fun v => T.toFun (u₀, v.1), (tubeMap T).continuous.comp
      (continuous_const.prodMk continuous_subtype_val)⟩ : C(B, V)) (m + 2 + 1) Δ =
      push ℤ (tubeMap T) (m + 2 + 1) ΔM := by
    simp only [ΔM]
    rw [push_comp ℤ e0 i0, push_comp ℤ (i0.comp e0) (tubeMap T)]
    rfl
  have h1 := LinearMap.congr_fun hdiff ΔM
  change Φ (push ℤ (tubeMap T) (m + 2 + 1) ΔM) - ψ ΔM =
    χ (Chains.boundary ℤ (m + 2) ΔM) at h1
  have h2 : χ (Chains.boundary ℤ (m + 2) ΔM) = 0 := by
    refine hχK _ ?_
    have e2 : Chains.boundary ℤ (m + 2) ΔM =
        push ℤ (i0.comp (e0.comp halfB)) (m + 2) cw.1 := by
      simp only [ΔM]
      rw [← push_boundary, ← push_boundary, hΔ']
      have key (x : Chains ℤ S (m + 2)) :
          push ℤ i0 (m + 2) (push ℤ e0 (m + 2) (push ℤ halfB (m + 2) x)) =
            push ℤ (i0.comp (e0.comp halfB)) (m + 2) x := by
        simp only [push_comp]
      exact key cw.1
    rw [e2, hKc]
    exact push_mem_supportedIn (i0.comp (e0.comp halfB)) (A := univ)
      (fun y _ => quarter_lt_half_sphere y) (mem_supportedIn_univ cw.1)
  rw [h2, sub_eq_zero] at h1
  rw [e]
  exact h1.trans hval

end Dual

end Novikov.HomotopySphere.OddSurgery
