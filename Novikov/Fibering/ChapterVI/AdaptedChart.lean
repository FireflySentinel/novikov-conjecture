module

public import Novikov.Fibering.ChapterII.PontryaginThom
public import Novikov.HomotopySphere.Collar
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Novikov.SmoothCobordism.Extension

@[expose] public section

noncomputable section

open Set Function Topology Filter Metric
open Novikov.SmoothCobordism Novikov.HomotopySphere Novikov.Fibering.ChapterII
open scoped Manifold ContDiff

namespace Novikov.Fibering.ChapterVI

universe u

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 2))}

theorem mem_range_manifoldModel (x : Fin (k + 2) → ℝ) :
    x ∈ range (manifoldModel (k + 2)) ↔ 0 ≤ x 0 := by
  rw [range_manifoldModel]
  rfl

theorem eq_one_iff_angle_eq_zero {X : Type*} (g : X → Circle) (y : X) :
    g y = 1 ↔ angle g 1 y = 0 := by
  constructor
  · intro h
    simp [angle, h]
  · intro h
    rw [eq_mul_exp_angle g 1 y, h, Circle.exp_zero, mul_one]

theorem exists_extension_near {x0 : Fin (k + 2) → ℝ} {F : (Fin (k + 2) → ℝ) → ℝ} {r : ℝ}
    (hr : 0 < r)
    (hF : ContDiffOn ℝ ∞ F (ball x0 r ∩ {x | 0 ≤ x 0})) :
    ∃ G : (Fin (k + 2) → ℝ) → ℝ, ContDiff ℝ ∞ G ∧
      ∀ x ∈ ball x0 (r / 4), 0 ≤ x 0 → G x = F x := by
  set χ : ContDiffBump x0 := ⟨r / 4, r / 2, by linarith, by linarith⟩ with hχ
  set h : (Fin (k + 2) → ℝ) → ℝ := fun x => χ x * F x with hh
  have hout : ∀ x ∉ closedBall x0 (r / 2), h x = 0 := by
    intro x hx
    have : χ x = 0 := χ.zero_of_le_dist (le_of_lt (not_le.1 hx))
    simp [hh, this]
  have hhs : ContDiffOn ℝ ∞ h {x | 0 ≤ x 0} := by
    intro x hx
    by_cases hxb : x ∈ ball x0 r
    · have ht : ball x0 r ∩ {x : Fin (k + 2) → ℝ | 0 ≤ x 0} ∈ 𝓝[{x | 0 ≤ x 0}] x :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxb)) self_mem_nhdsWithin
      exact χ.contDiff.contDiffWithinAt.mul ((hF x ⟨hxb, hx⟩).mono_of_mem_nhdsWithin ht)
    · have hx' : x ∉ closedBall x0 (r / 2) := fun hc =>
        hxb (closedBall_subset_ball (by linarith) hc)
      have he : h =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy using hout y hy
      exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨G, hG, heq, -⟩ := exists_contDiffOn_reflection_extension (C := univ) convex_univ
    isClosed_univ (by simp) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) => ℝ) 0)
    (Pi.single 0 1) (by simp) (fun _ _ _ => mem_univ _) h
    (hhs.mono fun x hx => hx.2) (isCompact_closedBall x0 (r / 2)) hout
  refine ⟨G, contDiffOn_univ.1 hG, fun x hx h0 => ?_⟩
  rw [heq ⟨mem_univ _, h0⟩]
  change χ x * F x = F x
  rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]

variable {B : CompactManifold.{u} (closedModel (k + 1))} (β : BoundaryParametrization B M)
  (g : C(M, Circle))

structure RegularAtOne : Prop where
  smooth : ContMDiff (manifoldModel (k + 2)) (𝓡 1) ∞ g
  regular : ∀ x, g x = 1 → Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) g x)
  regular_boundary : ∀ b, g (β b) = 1 →
    Surjective (mfderiv (closedModel (k + 1)) (𝓡 1) (g ∘ β) b)

variable {β g}

theorem exists_adapted_chart (hsm : ContMDiff (manifoldModel (k + 2)) (𝓡 1) ∞ g) (m : M)
    (hm : g m = 1) (hreg : Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) g m))
    (hbreg : ∀ b, β b = m →
      Surjective (mfderiv (closedModel (k + 1)) (𝓡 1) (g ∘ β) b)) :
    ∃ e ∈ IsManifold.maximalAtlas (manifoldModel (k + 2)) ∞ M, m ∈ e.source ∧
      e.source ⊆ angleDomain g 1 ∧
        (∀ y ∈ e.source, (e y).1 (Fin.last (k + 1)) = angle g 1 y) ∧
          ∀ y ∈ e.source, y ∈ (manifoldModel (k + 2)).boundary M ↔ (e y).1 0 = 0 := by
  let J := manifoldModel (k + 2)
  set e₀ := chartAt (ManifoldHalfSpace (k + 2)) m with he₀d
  have he₀ : e₀ ∈ IsManifold.maximalAtlas J ∞ M := IsManifold.chart_mem_maximalAtlas m
  have hm₀ : m ∈ e₀.source := mem_chart_source _ m
  set x0 : Fin (k + 2) → ℝ := e₀.extend J m with hx0
  set D := angleDomain g 1 with hD
  have hDo : IsOpen D := isOpen_angleDomain g.continuous 1
  have hmD : m ∈ D := by
    have := mem_angleDomain g m
    rwa [hm] at this
  set θ := angle g 1 with hθ
  have hθs : ContMDiffOn J 𝓘(ℝ) ∞ θ D := contMDiffOn_angle hsm 1
  set F : (Fin (k + 2) → ℝ) → ℝ := θ ∘ (e₀.extend J).symm with hF
  obtain ⟨r, hr, hgood⟩ : ∃ r > 0, ∀ w ∈ ball x0 r, w ∈ range J →
      w ∈ (e₀.extend J).target ∧ (e₀.extend J).symm w ∈ D := by
    have h1 : ∀ᶠ w in 𝓝[range J] x0, w ∈ (e₀.extend J).target :=
      e₀.extend_target_mem_nhdsWithin hm₀
    have h2 : ∀ᶠ w in 𝓝[range J] x0, (e₀.extend J).symm w ∈ D := by
      have hc : ContinuousWithinAt (e₀.extend J).symm (range J) x0 :=
        (e₀.continuousAt_extend_symm' (I := J)
          ((e₀.extend J).map_source (by rwa [e₀.extend_source]))).continuousWithinAt
      have hl : (e₀.extend J).symm x0 = m :=
        (e₀.extend J).left_inv (by rwa [e₀.extend_source])
      exact hc.tendsto.eventually (by rw [hl]; exact hDo.mem_nhds hmD)
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp (h1.and h2)
    exact ⟨r, hr, fun w hw hwr => h ⟨hw, hwr⟩⟩
  have hrange : range J = {x | 0 ≤ x 0} := Set.ext fun x => mem_range_manifoldModel x
  have hFs : ContDiffOn ℝ ∞ F (ball x0 r ∩ {x | 0 ≤ x 0}) := by
    have h1 : ContMDiffOn 𝓘(ℝ, Fin (k + 2) → ℝ) J ∞ (e₀.extend J).symm (e₀.extend J).target := by
      rw [e₀.extend_target']
      exact contMDiffOn_extend_symm he₀
    have h2 : ContMDiffOn 𝓘(ℝ, Fin (k + 2) → ℝ) 𝓘(ℝ) ∞ F (ball x0 r ∩ {x | 0 ≤ x 0}) :=
      hθs.comp (h1.mono fun w hw => (hgood w hw.1 (hrange ▸ hw.2)).1) fun w hw =>
        (hgood w hw.1 (hrange ▸ hw.2)).2
    exact contMDiffOn_iff_contDiffOn.mp h2
  obtain ⟨G, hG, hGF⟩ := exists_extension_near hr hFs
  set δ : (Fin (k + 2) → ℝ) →L[ℝ] ℝ := fderiv ℝ G x0 with hδ
  have hx0r : x0 ∈ range J := ⟨e₀ m, rfl⟩
  have hGd : HasFDerivAt G δ x0 := (hG.differentiable (by simp) x0).hasFDerivAt
  have hθm : MDifferentiableAt J 𝓘(ℝ) θ m :=
    (hθs.contMDiffAt (hDo.mem_nhds hmD)).mdifferentiableAt (by simp)
  have hθ0 : mfderiv J 𝓘(ℝ) θ m ≠ 0 :=
    (surjective_mfderiv_iff_of_eventuallyEq_exp (g := g) (θ := θ) (z := 1)
      (hsm.mdifferentiableAt (by simp)) hθm
      (Eventually.of_forall fun y => eq_mul_exp_angle g 1 y)).1 hreg
  have hδ0 : δ ≠ 0 := by
    intro h0
    refine hθ0 ?_
    have hFG : F =ᶠ[𝓝[range J] x0] G := by
      have : ball x0 (r / 4) ∈ 𝓝[range J] x0 :=
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by linarith))
      filter_upwards [this, self_mem_nhdsWithin] with y hy hyr
      exact (hGF y hy ((mem_range_manifoldModel y).1 hyr)).symm
    have h1 : fderivWithin ℝ F (range J) x0 = δ := by
      rw [hFG.fderivWithin_eq (hGF x0 (mem_ball_self (by linarith)) ((mem_range_manifoldModel x0).1 hx0r)).symm]
      exact hGd.hasFDerivWithinAt.fderivWithin (J.uniqueDiffOn x0 hx0r)
    rw [hθm.mfderiv]
    change fderivWithin ℝ F (range J) x0 = 0
    rw [h1, h0]
  obtain ⟨j, hj, hjb⟩ : ∃ j, δ (Pi.single j 1) ≠ 0 ∧
      (m ∈ J.boundary M → j ≠ 0) := by
    by_cases hmb : m ∈ J.boundary M
    · by_contra hcon
      push Not at hcon
      have hzero : ∀ v : Fin (k + 2) → ℝ, v 0 = 0 → δ v = 0 := by
        intro v hv
        have : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
          conv_lhs => rw [← Finset.univ_sum_single v]
          exact Finset.sum_congr rfl fun i _ => by
            rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [this, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul]
        by_cases hi : i = 0
        · rw [hi, hv, zero_smul]
        · have : δ (Pi.single i 1) = 0 := by
            by_contra h
            exact hi (hcon i h).2
          rw [this, smul_zero]
      rw [← β.range_eq] at hmb
      obtain ⟨b, hb⟩ := hmb
      have hβs : ContMDiff (closedModel (k + 1)) J ∞ β := β.isSmoothEmbedding.contMDiff
      set w : B → (Fin (k + 2) → ℝ) := fun y => e₀.extend J (β y) with hw
      have hsrc : ∀ᶠ y in 𝓝 b, β y ∈ e₀.source :=
        hβs.continuous.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds (hb ▸ hm₀))
      have hwb : w b = x0 := by rw [hw, hx0, ← hb]
      have hws : MDifferentiableAt (closedModel (k + 1)) 𝓘(ℝ, Fin (k + 2) → ℝ) w b :=
        (((e₀.contMDiffOn_extend he₀).contMDiffAt (e₀.open_source.mem_nhds (show β b ∈ e₀.source by
          rw [hb]; exact hm₀))).comp b hβs.contMDiffAt).mdifferentiableAt (by simp)
      have hw0 : (fun y => w y 0) =ᶠ[𝓝 b] fun _ => 0 := by
        filter_upwards [hsrc] with y hy
        exact (mem_boundary_iff_coordinate (chart_mem_atlas _ m) hy).1
          (β.range_eq ▸ mem_range_self y)
      have hθw : (θ ∘ β) =ᶠ[𝓝 b] G ∘ w := by
        have h1 : ∀ᶠ y in 𝓝 b, w y ∈ ball x0 (r / 4) := by
          refine hws.continuousAt.preimage_mem_nhds ?_
          rw [hwb]
          exact ball_mem_nhds _ (by linarith)
        filter_upwards [h1, hsrc] with y hy hys
        have hyr : w y ∈ range J := ⟨e₀ (β y), rfl⟩
        change θ (β y) = G (w y)
        rw [hGF _ hy ((mem_range_manifoldModel _).1 hyr)]
        change θ (β y) = θ ((e₀.extend J).symm (e₀.extend J (β y)))
        rw [(e₀.extend J).left_inv (by rwa [e₀.extend_source])]
      have hd : HasMFDerivAt (closedModel (k + 1)) 𝓘(ℝ) (θ ∘ β) b
          (δ.comp (mfderiv (closedModel (k + 1)) 𝓘(ℝ, Fin (k + 2) → ℝ) w b)) := by
        have hGm : HasMFDerivAt 𝓘(ℝ, Fin (k + 2) → ℝ) 𝓘(ℝ) G (w b) δ :=
          (hwb ▸ hGd).hasMFDerivAt
        exact (hGm.comp b hws.hasMFDerivAt).congr_of_eventuallyEq hθw
      have hd0 : δ.comp (mfderiv (closedModel (k + 1)) 𝓘(ℝ, Fin (k + 2) → ℝ) w b) = 0 := by
        refine ContinuousLinearMap.ext fun v => hzero _ ?_
        have h1 : HasMFDerivAt (closedModel (k + 1)) 𝓘(ℝ) (fun y => w y 0) b
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) => ℝ) 0).comp
              (mfderiv (closedModel (k + 1)) 𝓘(ℝ, Fin (k + 2) → ℝ) w b)) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) => ℝ)
            0).hasMFDerivAt.comp b hws.hasMFDerivAt
        have h2 : HasMFDerivAt (closedModel (k + 1)) 𝓘(ℝ) (fun y => w y 0) b
            (0 : (Fin (k + 1) → ℝ) →L[ℝ] ℝ) :=
          (hasMFDerivAt_const (0 : ℝ) b).congr_of_eventuallyEq hw0
        exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v
      have hθβ : MDifferentiableAt (closedModel (k + 1)) 𝓘(ℝ) (θ ∘ β) b := hd.mdifferentiableAt
      have := (surjective_mfderiv_iff_of_eventuallyEq_exp (g := g ∘ β) (θ := θ ∘ β) (z := 1)
        ((hsm.comp hβs).mdifferentiableAt (by simp)) hθβ
        (Eventually.of_forall fun y => eq_mul_exp_angle g 1 (β y))).1
        (hbreg b hb)
      exact this (hd.mfderiv.trans hd0)
    · obtain ⟨j, hj⟩ : ∃ j, δ (Pi.single j 1) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        refine hδ0 (ContinuousLinearMap.ext fun v => ?_)
        have : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
          conv_lhs => rw [← Finset.univ_sum_single v]
          exact Finset.sum_congr rfl fun i _ => by
            rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [this, map_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hcon i, smul_zero]
      exact ⟨j, hj, fun h => (hmb h).elim⟩
  set l := Fin.last (k + 1) with hl
  have hl0 : l ≠ 0 := Fin.last_pos.ne'
  set a : ℝ := if j = 0 then 1 - x0 l else 0 with ha
  set P : (Fin (k + 2) → ℝ) →ₗ[ℝ] (Fin (k + 2) → ℝ) :=
    LinearMap.pi fun i => if i = l then 0 else if i = j then LinearMap.proj l else
      LinearMap.proj i with hP
  set L := P.toContinuousLinearMap with hL
  set κ : Fin (k + 2) → ℝ := fun i => if i = l then 0 else if i = j then a else 0 with hκ
  set Θ : (Fin (k + 2) → ℝ) → (Fin (k + 2) → ℝ) := fun z => L z + κ + G z • Pi.single l 1
    with hΘ
  have hLa (v : Fin (k + 2) → ℝ) (i) : L v i = if i = l then 0 else if i = j then v l else v i := by
    change (if i = l then (0 : (Fin (k + 2) → ℝ) →ₗ[ℝ] ℝ) else if i = j then LinearMap.proj l
      else LinearMap.proj i) v = _
    split_ifs <;> rfl
  have hΘl (z) : Θ z l = G z := by
    change L z l + κ l + G z * (Pi.single l 1 : Fin (k + 2) → ℝ) l = G z
    simp [hLa, hκ]
  have hΘo (z) (i) (hi : i ≠ l) : Θ z i = if i = j then z l + a else z i := by
    change L z i + κ i + G z * (Pi.single l 1 : Fin (k + 2) → ℝ) i = _
    rw [Pi.single_eq_of_ne hi, mul_zero, add_zero, hLa]
    simp only [hκ, ite_eq_right hi]
    split_ifs
    · rfl
    · rw [add_zero]
  have hΘs : ContDiff ℝ ∞ Θ :=
    (L.contDiff.add contDiff_const).add (hG.smul contDiff_const)
  set Dv : (Fin (k + 2) → ℝ) → ((Fin (k + 2) → ℝ) →L[ℝ] (Fin (k + 2) → ℝ)) := fun z =>
    L + (fderiv ℝ G z).smulRight (Pi.single l 1) with hDv
  have hΘd : ∀ z, HasFDerivAt Θ (Dv z) z := fun z =>
    (L.hasFDerivAt.add_const κ).add ((hG.differentiable (by simp) z).hasFDerivAt.smul_const _)
  have hinvertible : ∀ z, Injective (Dv z) →
      ∃ e : (Fin (k + 2) → ℝ) ≃L[ℝ] (Fin (k + 2) → ℝ),
        (e : (Fin (k + 2) → ℝ) →L[ℝ] (Fin (k + 2) → ℝ)) = Dv z := by
    intro z hz
    refine ⟨(LinearEquiv.ofInjectiveEndo (Dv z).toLinearMap hz).toContinuousLinearEquiv, ?_⟩
    exact ContinuousLinearMap.ext fun v => rfl
  have hD0 : Injective (Dv x0) := by
    refine (injective_iff_map_eq_zero (Dv x0)).2 fun v hv => ?_
    have hvo (i) (hi : i ≠ l) : (if i = j then v l else v i) = 0 := by
      have h1 := congrFun hv i
      change L v i + δ v * (Pi.single l 1 : Fin (k + 2) → ℝ) i = 0 at h1
      rwa [Pi.single_eq_of_ne hi, mul_zero, add_zero, hLa, ite_eq_right hi] at h1
    have hδv : δ v = 0 := by
      have h1 := congrFun hv l
      change L v l + δ v * (Pi.single l 1 : Fin (k + 2) → ℝ) l = 0 at h1
      rwa [hLa, ite_eq_left rfl, zero_add, Pi.single_eq_same, mul_one] at h1
    have hvj : v = v j • Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hij, smul_zero]
        by_cases hil : i = l
        · have hjl : j ≠ l := fun h => hij (hil.trans h.symm)
          have h1 := hvo j hjl
          rw [ite_eq_left rfl] at h1
          rw [hil]
          exact h1
        · have h1 := hvo i hil
          rwa [ite_eq_right hij] at h1
    have h1 : v j * δ (Pi.single j 1) = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← hvj, hδv]
    have h2 : v j = 0 := (mul_eq_zero.1 h1).resolve_right hj
    rw [hvj, h2, zero_smul]
  obtain ⟨e0, he0⟩ := hinvertible x0 hD0
  have hΘ0 : HasFDerivAt Θ (e0 : (Fin (k + 2) → ℝ) →L[ℝ] (Fin (k + 2) → ℝ)) x0 :=
    he0 ▸ hΘd x0
  set h := (hΘs.contDiffAt (x := x0)).toOpenPartialHomeomorph Θ hΘ0 (by simp) with hh
  have hhΘ : (h : (Fin (k + 2) → ℝ) → (Fin (k + 2) → ℝ)) = Θ := rfl
  have hx0h : x0 ∈ h.source :=
    (hΘs.contDiffAt (x := x0)).mem_toOpenPartialHomeomorph_source hΘ0 (by simp)
  have hDc : Continuous Dv := by
    have h1 : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
    exact continuous_const.add ((ContinuousLinearMap.smulRightL ℝ (Fin (k + 2) → ℝ)
      (Fin (k + 2) → ℝ)).continuous₂.comp (h1.prodMk continuous_const))
  have hinj : ∀ᶠ z in 𝓝 x0, Injective (Dv z) :=
    (hDc.tendsto x0).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hD0)
  have hpos : ∀ᶠ z in 𝓝 x0, j = 0 → 0 < z 0 ∧ 0 < Θ z 0 := by
    by_cases hj0 : j = 0
    · have hmi : m ∉ J.boundary M := fun h => hjb h hj0
      have h1 : 0 < x0 0 := by
        have h2 : 0 ≤ x0 0 := (e₀ m).2 0 rfl
        refine h2.lt_of_ne fun h => hmi ?_
        exact (mem_boundary_iff_coordinate (chart_mem_atlas _ m) hm₀).2 h.symm
      have h2 : ∀ᶠ z in 𝓝 x0, 0 < z 0 :=
        (continuous_apply 0).continuousAt.eventually (lt_mem_nhds h1)
      have h3 : ∀ᶠ z in 𝓝 x0, 0 < Θ z 0 := by
        refine ((continuous_apply 0).comp hΘs.continuous).continuousAt.eventually
          (lt_mem_nhds (?_ : (0 : ℝ) < Θ x0 0))
        rw [hΘo x0 0 hl0.symm, ite_eq_left hj0.symm, ha, ite_eq_left hj0]
        linarith
      filter_upwards [h2, h3] with z hz hz' _ using ⟨hz, hz'⟩
    · exact Eventually.of_forall fun z h => (hj0 h).elim
  obtain ⟨O, hO, hOo, hx0O⟩ := _root_.eventually_nhds_iff.mp
    ((h.open_source.eventually_mem hx0h).and (hinj.and (hpos.and
      (isOpen_ball.eventually_mem (mem_ball_self (show (0 : ℝ) < r / 4 by linarith))))))
  have hOsrc : O ⊆ h.source := fun z hz => (hO z hz).1
  have hΘrange : ∀ z ∈ O, (Θ z ∈ range J ↔ z ∈ range J) := by
    intro z hz
    rw [hrange]
    change 0 ≤ Θ z 0 ↔ 0 ≤ z 0
    by_cases hj0 : j = 0
    · have := (hO z hz).2.2.1 hj0
      exact iff_of_true this.2.le this.1.le
    · rw [hΘo z 0 hl0.symm, ite_eq_right (Ne.symm hj0)]
  have himage : IsOpen (h '' O) := h.isOpen_image_of_subset_source hOo hOsrc
  have hsymm : ∀ w ∈ h '' O, h.symm w ∈ O ∧ Θ (h.symm w) = w := by
    rintro _ ⟨z, hz, rfl⟩
    rw [h.left_inv (hOsrc hz)]
    exact ⟨hz, rfl⟩
  set τ : OpenPartialHomeomorph (ManifoldHalfSpace (k + 2)) (ManifoldHalfSpace (k + 2)) :=
    { toFun := fun y => J.symm (Θ (J y))
      invFun := fun y => J.symm (h.symm (J y))
      source := J ⁻¹' O
      target := J ⁻¹' (h '' O)
      map_source' := fun y hy => by
        have h1 : Θ (J y) ∈ range J := (hΘrange _ hy).2 (mem_range_self y)
        rw [mem_preimage, J.right_inv h1]
        exact ⟨J y, hy, rfl⟩
      map_target' := fun y hy => by
        have h1 := hsymm _ hy
        have h2 : h.symm (J y) ∈ range J := (hΘrange _ h1.1).1 (h1.2.symm ▸ mem_range_self y)
        rw [mem_preimage, J.right_inv h2]
        exact h1.1
      left_inv' := fun y hy => by
        have h1 : Θ (J y) ∈ range J := (hΘrange _ hy).2 (mem_range_self y)
        rw [J.right_inv h1, ← hhΘ, h.left_inv (hOsrc hy), J.left_inv]
      right_inv' := fun y hy => by
        have h1 := hsymm _ hy
        have h2 : h.symm (J y) ∈ range J := (hΘrange _ h1.1).1 (h1.2.symm ▸ mem_range_self y)
        rw [J.right_inv h2, h1.2, J.left_inv]
      open_source := hOo.preimage J.continuous
      open_target := himage.preimage J.continuous
      continuousOn_toFun := J.continuous_symm.comp_continuousOn
        (hΘs.continuous.comp_continuousOn J.continuous.continuousOn)
      continuousOn_invFun := J.continuous_symm.comp_continuousOn
        (h.continuousOn_symm.comp J.continuous.continuousOn fun y hy =>
          image_mono hOsrc |>.trans h.image_source_eq_target.subset <| hy) } with hτ
  set Φ := e₀.trans τ with hΦ
  have hmΦ : m ∈ Φ.source := ⟨hm₀, hx0O⟩
  have hΦJ : ∀ y ∈ Φ.source, J (Φ y) = Θ (J (e₀ y)) := by
    intro y hy
    exact J.right_inv ((hΘrange _ hy.2).2 (mem_range_self _))
  have hΦmax : Φ ∈ IsManifold.maximalAtlas J ∞ M := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn Φ ?_ ?_
    · have h1 : ContMDiffOn J 𝓘(ℝ, Fin (k + 2) → ℝ) ∞ (fun y => Θ (e₀.extend J y)) Φ.source :=
        hΘs.contMDiff.comp_contMDiffOn ((e₀.contMDiffOn_extend he₀).mono fun y hy => hy.1)
      exact J.contMDiffOn_symm.comp h1 fun y hy => (hΘrange _ hy.2).2 (mem_range_self _)
    · have h1 : ContDiffOn ℝ ∞ h.symm (h '' O) := by
        intro w hw
        have h2 := hsymm w hw
        obtain ⟨e, he⟩ := hinvertible _ (hO _ h2.1).2.1
        refine (h.contDiffAt_symm (f₀' := e) ?_ ?_ ?_).contDiffWithinAt
        · exact image_mono hOsrc |>.trans h.image_source_eq_target.subset <| hw
        · rw [he]
          exact hΘd _
        · exact hΘs.contDiffAt
      have h2 : ContMDiffOn J 𝓘(ℝ, Fin (k + 2) → ℝ) ∞ (fun y => h.symm (J y)) Φ.target :=
        h1.contMDiffOn.comp J.contMDiff.contMDiffOn fun y hy => hy.1
      have h3 : ContMDiffOn 𝓘(ℝ, Fin (k + 2) → ℝ) J ∞ (e₀.extend J).symm (e₀.extend J).target := by
        rw [e₀.extend_target']
        exact contMDiffOn_extend_symm he₀
      have h4 : ∀ y ∈ Φ.target, h.symm (J y) ∈ (e₀.extend J).target := by
        intro y hy
        have h5 := hsymm _ hy.1
        have h6 : h.symm (J y) ∈ range J := (hΘrange _ h5.1).1 (h5.2.symm ▸ mem_range_self y)
        exact (hgood _ (ball_subset_ball (by linarith) (hO _ h5.1).2.2.2) h6).1
      refine (h3.comp h2 h4).congr fun y hy => ?_
      rfl
  refine ⟨Φ, hΦmax, hmΦ, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have h1 := (hO _ hy.2).2.2.2
    have h2 := (hgood _ (ball_subset_ball (by linarith) h1) ⟨e₀ y, rfl⟩).2
    change (e₀.extend J).symm (e₀.extend J y) ∈ D at h2
    rwa [(e₀.extend J).left_inv (by rw [e₀.extend_source]; exact hy.1)] at h2
  · change J (Φ y) l = θ y
    rw [hΦJ y hy, hΘl]
    have h1 : e₀.extend J y ∈ ball x0 (r / 4) := (hO _ hy.2).2.2.2
    change G (e₀.extend J y) = θ y
    rw [hGF _ h1 ((e₀ y).2 0 rfl)]
    change θ ((e₀.extend J).symm (e₀.extend J y)) = θ y
    rw [(e₀.extend J).left_inv (by rw [e₀.extend_source]; exact hy.1)]
  · rw [mem_boundary_iff_coordinate (chart_mem_atlas _ m) hy.1]
    change J (e₀ y) 0 = 0 ↔ J (Φ y) 0 = 0
    rw [hΦJ y hy]
    by_cases hj0 : j = 0
    · have h1 : J (e₀ y) 0 ≠ 0 ∧ Θ (J (e₀ y)) 0 ≠ 0 := by
        have := (hO _ hy.2).2.2.1 hj0
        exact ⟨this.1.ne', this.2.ne'⟩
      exact iff_of_false h1.1 h1.2
    · rw [hΘo _ 0 hl0.symm, ite_eq_right (Ne.symm hj0)]

end Novikov.Fibering.ChapterVI
