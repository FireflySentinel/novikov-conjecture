module

public import Novikov.SmoothCobordism.Slide.Presentation
public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.HandleHomology
public import Novikov.SmoothCobordism.Slide.CoverHomology
public import Novikov.Fibering.CircleCover
public import Novikov.WallSurgery.Odd.LocalClass

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

universe u

section Algebra

variable {π H : Type*} [Group π] [AddCommGroup H] (T : π →* Module.End ℤ H)

theorem lift_apply_apply (c : MonoidAlgebra ℤ π) (v : H) :
    MonoidAlgebra.lift ℤ (Module.End ℤ H) π T c v = c.coeff.sum fun g a => a • T g v := by
  rw [MonoidAlgebra.lift_apply, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply]
  rfl

theorem bijective_sum_lift {γ : Type*} [Fintype γ] (u : γ → H)
    (hu : Bijective (Finsupp.linearCombination ℤ fun x : π × γ => T x.1 (u x.2))) :
    Bijective fun c : γ → MonoidAlgebra ℤ π =>
      ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ H) π T (c j) (u j) := by
  classical
  let F : (γ → MonoidAlgebra ℤ π) → (π × γ →₀ ℤ) :=
    fun c => ∑ j, (c j).coeff.mapDomain fun g => (g, j)
  have hF : ∀ c, ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ H) π T (c j) (u j) =
      Finsupp.linearCombination ℤ (fun x : π × γ => T x.1 (u x.2)) (F c) := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.linearCombination_mapDomain, lift_apply_apply]
    rfl
  have hFa : ∀ c g j, F c (g, j) = (c j).coeff g := by
    intro c g j
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · exact Finsupp.mapDomain_apply_of_injective (fun a b h => (Prod.mk.inj h).1) _ g
    · intro i _ hi
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨a, ha⟩ => hi (Prod.mk.inj ha).2
    · exact fun h => (h (Finset.mem_univ j)).elim
  refine ⟨fun c c' h => ?_, fun v => ?_⟩
  · have h' : F c = F c' := hu.1 ((hF c).symm.trans (h.trans (hF c')))
    refine funext fun j => MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
    rw [← hFa, ← hFa, h']
  · obtain ⟨y, hy⟩ := hu.2 v
    let c : γ → MonoidAlgebra ℤ π := fun j => MonoidAlgebra.ofCoeff
      (y.comapDomain (fun g => (g, j)) fun a _ b _ h => (Prod.mk.inj h).1)
    have hc : F c = y := Finsupp.ext fun x => by
      rw [show x = (x.1, x.2) from rfl, hFa]
      rfl
    exact ⟨c, (hF c).trans (by rw [hc, hy])⟩

theorem exists_inverse_of_orbit_bases {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (b : β → H) (s : α → H)
    (hb : Bijective (Finsupp.linearCombination ℤ fun x : π × β => T x.1 (b x.2)))
    (hs : Bijective (Finsupp.linearCombination ℤ fun x : π × α => T x.1 (s x.2)))
    (M : Matrix α β (MonoidAlgebra ℤ π))
    (h : ∀ i, s i = ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ H) π T (M i j) (b j)) :
    ∃ N : Matrix β α (MonoidAlgebra ℤ π), M * N = 1 ∧ N * M = 1 := by
  have Bb := bijective_sum_lift T b hb
  have Bs := bijective_sum_lift T s hs
  generalize MonoidAlgebra.lift ℤ (Module.End ℤ H) π T = A at h Bb Bs
  obtain ⟨N, hN⟩ : ∃ N : Matrix β α (MonoidAlgebra ℤ π), ∀ j, ∑ l, A (N j l) (s l) = b j :=
    ⟨fun j => (Bs.2 (b j)).choose, fun j => (Bs.2 (b j)).choose_spec⟩
  have key : ∀ {γ δ ε : Type} [Fintype γ] [Fintype δ] (P : Matrix ε γ (MonoidAlgebra ℤ π))
      (Q : Matrix γ δ (MonoidAlgebra ℤ π)) (v : δ → H) (w : γ → H),
      (∀ k, ∑ l, A (Q k l) (v l) = w k) → ∀ i,
        ∑ l, A ((P * Q) i l) (v l) = ∑ k, A (P i k) (w k) := by
    intro γ δ ε _ _ P Q v w hw i
    simp only [Matrix.mul_apply, map_sum, LinearMap.sum_apply, map_mul, Module.End.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_sum, hw]
  have one : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (v : γ → H) (i : γ),
      ∑ l, A ((1 : Matrix γ γ (MonoidAlgebra ℤ π)) i l) (v l) = v i := by
    intro γ _ _ v i
    rw [Finset.sum_eq_single i]
    · rw [Matrix.one_apply_eq, map_one, Module.End.one_apply]
    · intro l _ hl
      rw [Matrix.one_apply_ne hl.symm, map_zero, LinearMap.zero_apply]
    · exact fun h => (h (Finset.mem_univ i)).elim
  have hM : ∀ i, ∑ l, A (M i l) (b l) = s i := fun i => (h i).symm
  refine ⟨N, ?_, ?_⟩
  · have e : ∀ i, (M * N) i = (1 : Matrix α α (MonoidAlgebra ℤ π)) i := by
      intro i
      have hi : ∑ l, A ((M * N) i l) (s l) =
          ∑ l, A ((1 : Matrix α α (MonoidAlgebra ℤ π)) i l) (s l) := by
        rw [key M N s b hN, hM, one]
      exact Bs.1 hi
    exact funext e
  · have e : ∀ j, (N * M) j = (1 : Matrix β β (MonoidAlgebra ℤ π)) j := by
      intro j
      have hj : ∑ l, A ((N * M) j l) (b l) =
          ∑ l, A ((1 : Matrix β β (MonoidAlgebra ℤ π)) j l) (b l) := by
        rw [key N M b s hM, one]
        exact hN j
      exact Bb.1 hj
    exact funext e

end Algebra

section Lift

variable {X E π : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group π] [MulAction π E]
  [ContinuousConstSMul π E] (p : C(E, X)) (hp : IsQuotientCoveringMap p π)

include hp

omit [ContinuousConstSMul π E] in
theorem proj_smul (g : π) (e : E) : p (g • e) = p e :=
  hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩

theorem exists_lift_flow (φ : C(ℝ × X, X)) (h0 : ∀ x, φ (0, x) = x) :
    ∃ Φ : C(ℝ × E, E), (∀ t e, p (Φ (t, e)) = φ (t, p e)) ∧ (∀ e, Φ (0, e) = e) ∧
      ∀ (g : π) t e, Φ (t, g • e) = g • Φ (t, e) := by
  have cov : IsCoveringMap p := hp.isCoveringMap
  let H : C(unitInterval × (ℝ × E), X) := ⟨fun z => φ ((z.1 : ℝ) * z.2.1, p z.2.2),
    φ.continuous.comp (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_fst.comp continuous_snd)).prodMk
        (p.continuous.comp (continuous_snd.comp continuous_snd)))⟩
  have H0 : ∀ a : ℝ × E, H (0, a) = p (ContinuousMap.snd a) := fun a => by
    change φ (((0 : unitInterval) : ℝ) * a.1, p a.2) = p a.2
    rw [Set.Icc.coe_zero, zero_mul, h0]
  set K := cov.liftHomotopy H ContinuousMap.snd H0 with hK
  have hKp : ∀ s a, p (K (s, a)) = H (s, a) := fun s a =>
    congrFun (cov.liftHomotopy_lifts H ContinuousMap.snd H0) (s, a)
  have hK0 : ∀ a, K (0, a) = a.2 := fun a => cov.liftHomotopy_zero H ContinuousMap.snd H0 a
  have hc : ∀ a, Continuous fun s => K (s, a) := fun a =>
    K.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨⟨fun a => K (1, a), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun t e => ?_, fun e => ?_, fun g t e => ?_⟩
  · change p (K (1, (t, e))) = φ (t, p e)
    rw [hKp]
    change φ (((1 : unitInterval) : ℝ) * t, p e) = φ (t, p e)
    rw [Set.Icc.coe_one, one_mul]
  · have h := cov.eq_of_comp_eq (hc (0, e)) (continuous_const (y := e)) (funext fun s => by
      change p (K (s, (0, e))) = p e
      rw [hKp]
      change φ ((s : ℝ) * 0, p e) = p e
      rw [mul_zero, h0]) 0 (hK0 _)
    exact congrFun h 1
  · have h := cov.eq_of_comp_eq (hc (t, g • e)) ((hc (t, e)).const_smul g) (funext fun s => by
      change p (K (s, (t, g • e))) = p (g • K (s, (t, e)))
      rw [proj_smul p hp, hKp, hKp]
      change φ ((s : ℝ) * t, p (g • e)) = φ ((s : ℝ) * t, p e)
      rw [proj_smul p hp]) 0 (by
        change K (0, (t, g • e)) = g • K (0, (t, e))
        rw [hK0, hK0])
    exact congrFun h 1

end Lift

section PathLift

open Novikov.Fibering

variable {X : Type u} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [StronglyLocallyContractibleSpace X] [PathConnectedSpace X] {x : X}

theorem pathCover_lift_apply (G : C(Y, PathCover x)) (F : C(Y, X)) (hG : ∀ y, (G y).1 = F y)
    {y₀ y : Y} (δ : Path y₀ y) (α : Path x (F y₀)) (h₀ : G y₀ = ⟨F y₀, .mk α⟩) :
    G y = ⟨F y, .mk (α.trans (δ.map F.continuous))⟩ := by
  have cov : IsCoveringMap fun a : PathCover x => a.1 :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  set Γ := α.trans (δ.map F.continuous) with hΓ
  let P : Path (⟨x, .refl x⟩ : PathCover x) ⟨F y₀, .mk α⟩ :=
    { toContinuousMap := canonicalLift α
      source' := initialPath_zero_eq α
      target' := initialPath_one_eq α }
  let Λ := P.trans ((δ.map G.continuous).cast h₀.symm rfl)
  have hΛ : ∀ t, (Λ t).1 = Γ t := by
    intro t
    simp only [Λ, hΓ, Path.trans_apply]
    split_ifs with h
    · rfl
    · exact hG _
  have h := cov.eq_of_comp_eq Λ.continuous (canonicalLift Γ).continuous (funext hΛ) 0
    (Λ.source.trans (initialPath_zero_eq Γ).symm)
  have h1 := congrFun h 1
  exact (Λ.target.symm.trans h1).trans (initialPath_one_eq Γ)

end PathLift

section Chart

open HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem exists_vector_chart (ξ : f.GradientLikeField) {l : ℕ} {p : c.total}
    (C : f.CriticalChart ξ.toFun p) (hl : C.index = l) (D : Set (Model k l)) (hD : IsOpen D)
    (e : D → c.total) (h : ∀ z : D, ∃ w : C.domain, HEq w.1 z.1 ∧ C.toFun w = e z) :
    ∃ χ : Model k l → c.total, (∀ z : D, χ z.1 = e z) ∧ χ 0 = p ∧
      (∀ z ∈ D, ContMDiffAt 𝓘(ℝ, Model k l) (cobordismModel (k + 1)) ∞ χ z) ∧
      (∀ z ∈ D, ∃ ζ : c.total → Model k l,
        ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Model k l) ∞ ζ (χ z) ∧
          ∀ᶠ z' in 𝓝 z, ζ (χ z') = z') ∧
      ∀ z ∈ D, (show (cobordismSpace (k + 1)) from
          mfderiv 𝓘(ℝ, Model k l) (cobordismModel (k + 1)) χ z ((-z.1, z.2) : Model k l)) =
        ξ.toFun (χ z) := by
  classical
  obtain rfl := hl
  let χ : Model k C.index → c.total := fun z => if hz : z ∈ C.domain then C.toFun ⟨z, hz⟩ else p
  have hχ : ∀ w : C.domain, χ w.1 = C.toFun w := fun w => dite_eq_left w.2
  have hDC : ∀ z ∈ D, z ∈ C.domain := by
    intro z hz
    obtain ⟨w, hw, -⟩ := h ⟨z, hz⟩
    have e₁ : w.1 = z := eq_of_heq hw
    exact e₁ ▸ w.2
  have hcomp : (fun w : C.domain => χ w.1) = C.toFun := funext hχ
  have hsm : ∀ w : C.domain,
      ContMDiffAt 𝓘(ℝ, Model k C.index) (cobordismModel (k + 1)) ∞ χ w.1 := by
    intro w
    refine contMDiffAt_subtype_iff.mp ?_
    rw [hcomp]
    exact C.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff w
  refine ⟨χ, fun z => ?_, ?_, fun z hz => hsm ⟨z, hDC z hz⟩, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw, he⟩ := h z
    rw [← he, ← eq_of_heq hw, hχ]
  · rw [show (0 : Model k C.index) = (⟨0, C.zero_mem⟩ : C.domain).1 from rfl, hχ, C.apply_zero]
  · set w : C.domain := ⟨z, hDC z hz⟩ with hw
    have hld := C.isSmoothOpenEmbedding.isLocalDiffeomorph w
    refine ⟨fun y => (hld.localInverse y).1, ?_, ?_⟩
    · rw [show χ z = C.toFun w from hχ w]
      exact (contMDiff_subtype_val.contMDiffAt).comp _ hld.contMDiffAt_localInverse
    · have hev : ∀ᶠ w' : C.domain in 𝓝 w, hld.localInverse (C.toFun w') = w' :=
        hld.localInverse_eventuallyEq_left
      rw [show z = w.1 from rfl, ← C.domain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq w,
        eventually_map]
      filter_upwards [hev] with w' hw'
      rw [hχ, hw']
  · set w : C.domain := ⟨z, hDC z hz⟩ with hw
    have h₁ := ((hsm w).mdifferentiableAt (by simp)).hasMFDerivAt
    have h₂ := h₁.comp w (hasMFDerivAt_opens_val C.domain w)
    have h₄ : χ ∘ (Subtype.val : C.domain → Model k C.index) = C.toFun := hcomp
    rw [h₄] at h₂
    have h₅ := C.field w
    rw [h₂.mfderiv] at h₅
    rw [show χ z = C.toFun w from hχ w]
    exact h₅

theorem exists_flow_chart (ξ : f.GradientLikeField) {l : ℕ} (χ : Model k l → c.total)
    (D : Set (Model k l))
    (hsm : ∀ z ∈ D, ContMDiffAt 𝓘(ℝ, Model k l) (cobordismModel (k + 1)) ∞ χ z)
    (hfield : ∀ z ∈ D, (show (cobordismSpace (k + 1)) from
        mfderiv 𝓘(ℝ, Model k l) (cobordismModel (k + 1)) χ z ((-z.1, z.2) : Model k l)) =
      ξ.toFun (χ z))
    (σ : ℝ) (z : Model k l) {t : ℝ} (ht : 0 ≤ t)
    (hmem : ∀ s ∈ Icc 0 t,
      ((Real.exp (-(σ * s)) • z.1, Real.exp (σ * s) • z.2) : Model k l) ∈ D)
    (hint : ∀ s ∈ Icc 0 t,
      f (χ (Real.exp (-(σ * s)) • z.1, Real.exp (σ * s) • z.2)) ∈ Ioo (0 : ℝ) 1) :
    ∃ τ, t ≤ τ ∧ flow ξ (σ * τ) (χ z) =
      χ (Real.exp (-(σ * t)) • z.1, Real.exp (σ * t) • z.2) := by
  set γ : ℝ → Model k l := fun s => (Real.exp (-(σ * s)) • z.1, Real.exp (σ * s) • z.2)
    with hγ
  have hγc : Continuous γ := by
    rw [hγ]
    fun_prop
  set q : ℝ → ℝ := fun s => speed (f (χ (γ (projIcc 0 t ht s)))) with hq
  have hmemI : ∀ s, (projIcc 0 t ht s : ℝ) ∈ Icc 0 t := fun s => (projIcc 0 t ht s).2
  have hq0 : ∀ s, 0 < q s := fun s => speed_pos (hint _ (hmemI s))
  have hq1 : ∀ s, q s ≤ 1 := fun s => speed_le_one (Ioo_subset_Icc_self (hint _ (hmemI s)))
  have hqc : Continuous q := by
    refine continuous_speed.comp (continuous_iff_continuousAt.mpr fun s => ?_)
    have h₁ : ContinuousAt (fun s => γ (projIcc 0 t ht s)) s :=
      (hγc.comp (continuous_subtype_val.comp continuous_projIcc)).continuousAt
    have h₂ : ContinuousAt χ (γ (projIcc 0 t ht s)) :=
      (hsm _ (hmem _ (hmemI s))).continuousAt
    exact f.contMDiff.continuous.continuousAt.comp
      (ContinuousAt.comp (f := fun s => γ (projIcc 0 t ht s)) (x := s) h₂ h₁)
  set h : ℝ → ℝ := fun s => σ * (q s)⁻¹ with hh
  have hhc : Continuous h := continuous_const.mul (hqc.inv₀ fun s => (hq0 s).ne')
  have hcurve : ∀ s ∈ Icc 0 t, HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) (χ ∘ γ)
      (Icc 0 t) s ((1 : ℝ →L[ℝ] ℝ).smulRight (h s • field ξ ((χ ∘ γ) s))) := by
    intro s hs
    have hd : HasDerivAt γ ((σ • (-(γ s).1), σ • (γ s).2) : Model k l) s := by
      have e₁ : HasDerivAt (fun s => Real.exp (-(σ * s))) (Real.exp (-(σ * s)) * -σ) s := by
        simpa using ((hasDerivAt_id s).const_mul σ).neg.exp
      have e₂ : HasDerivAt (fun s => Real.exp (σ * s)) (Real.exp (σ * s) * σ) s := by
        simpa using ((hasDerivAt_id s).const_mul σ).exp
      refine ((e₁.smul_const z.1).prodMk (e₂.smul_const z.2)).congr_deriv (Prod.ext ?_ ?_)
      · change (Real.exp (-(σ * s)) * -σ) • z.1 = σ • -(Real.exp (-(σ * s)) • z.1)
        rw [smul_neg, smul_smul, mul_neg, neg_smul, mul_comm]
      · change (Real.exp (σ * s) * σ) • z.2 = σ • Real.exp (σ * s) • z.2
        rw [smul_smul, mul_comm]
    have hχd := ((hsm _ (hmem s hs)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hc := hχd.comp s hd.hasFDerivAt.hasMFDerivAt
    refine (hc.congr_mfderiv ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext_ring ?_
    have hf := hfield _ (hmem s hs)
    have hqs : q s = speed (f (χ (γ s))) := by
      change speed (f (χ (γ (projIcc 0 t ht s)))) = _
      rw [projIcc_of_mem ht hs]
    set L : Model k l →L[ℝ] cobordismSpace (k + 1) :=
      mfderiv 𝓘(ℝ, Model k l) (cobordismModel (k + 1)) χ (γ s) with hL
    change L ((1 : ℝ) • ((σ • (-(γ s).1), σ • (γ s).2) : Model k l)) =
      (1 : ℝ) • (h s • (speed (f (χ (γ s))) • (show cobordismSpace (k + 1) from ξ.toFun (χ (γ s)))))
    rw [one_smul, one_smul,
      show ((σ • (-(γ s).1), σ • (γ s).2) : Model k l) = σ • ((-(γ s).1, (γ s).2) : Model k l)
        from rfl, map_smul, smul_smul]
    rw [show h s * speed (f (χ (γ s))) = σ by
      rw [hh]
      change σ * (q s)⁻¹ * speed (f (χ (γ s))) = σ
      rw [← hqs, mul_assoc, inv_mul_cancel₀ (hq0 s).ne', mul_one]]
    exact congrArg (σ • ·) hf
  have hflow := flow_eq_of_isMIntegralCurveOn_smul ξ hhc ht hcurve
  set τ := ∫ s in (0 : ℝ)..t, (q s)⁻¹ with hτ
  refine ⟨τ, ?_, ?_⟩
  · have h₁ : ∫ _ in (0 : ℝ)..t, (1 : ℝ) ≤ τ := by
      refine intervalIntegral.integral_mono_on ht intervalIntegrable_const
        ((hqc.inv₀ fun s => (hq0 s).ne').intervalIntegrable _ _) fun s _ => ?_
      exact (one_le_inv₀ (hq0 s)).mpr (hq1 s)
    simpa using h₁
  · have hint' : ∫ s in (0 : ℝ)..t, h s = σ * τ := intervalIntegral.integral_const_mul _ _
    have h0 : γ 0 = z := by
      rw [hγ]
      simp
    rw [hint'] at hflow
    change (χ ∘ γ) t = flow ξ (σ * τ) ((χ ∘ γ) 0) at hflow
    rw [comp_apply, comp_apply, h0] at hflow
    exact hflow.symm

end Chart

end Novikov.SmoothCobordism.Slide.Inverse
