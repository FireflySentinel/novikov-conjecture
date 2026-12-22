module

public import Novikov.WallSurgery.Odd.TrackFingerSetup
public import Novikov.WallSurgery.Odd.FingerFrame

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Radial

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

structure IsRadial (ψ : F₁ → F₁) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, F₁) 𝓘(ℝ, F₁) ∞ ψ
  factor : ∃ c : F₁ → ℝ, Continuous c ∧ (∀ v, 0 < c v) ∧ ∀ v, ψ v = c v • v

theorem IsRadial.comp {ψ χ : F₁ → F₁} (h : IsRadial ψ) (h' : IsRadial χ) : IsRadial (ψ ∘ χ) where
  smooth := h.smooth.comp h'.smooth
  isLocalDiffeomorph v :=
    IsLocalDiffeomorphAt.comp (hf := h'.isLocalDiffeomorph v) (hg := h.isLocalDiffeomorph _)
  factor := by
    obtain ⟨c, hc, hp, he⟩ := h.factor
    obtain ⟨c', hc', hp', he'⟩ := h'.factor
    refine ⟨fun v => c (χ v) * c' v, (hc.comp h'.smooth.continuous).mul hc',
      fun v => mul_pos (hp _) (hp' v), fun v => ?_⟩
    change ψ (χ v) = _
    rw [he, mul_smul, ← he' v]

theorem IsRadial.zero {ψ : F₁ → F₁} (h : IsRadial ψ) : ψ 0 = 0 := by
  obtain ⟨c, -, -, he⟩ := h.factor
  rw [he, smul_zero]

theorem isRadial_linShrink {R : ℝ} {κ : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    IsRadial (k := k) (linShrink κ R) := by
  refine ⟨?_, ?_, shrinkFactor κ R, continuous_shrinkFactor κ R, shrinkFactor_pos hκ hR,
    linShrink_eq_factor κ R⟩
  · have h : ContDiff ℝ ∞ fun v : F₁ => fadeShrink κ R 1 v :=
      (contDiff_fadeShrink κ R).comp (contDiff_const.prodMk contDiff_id)
    simpa only [fadeShrink_one] using h
  · have h := isLocalDiffeomorph_fadeShrink (F := F₁) hκ hR 1
    have e : fadeShrink (F := F₁) κ R 1 = linShrink κ R := funext fun v => fadeShrink_one κ R v
    rwa [e] at h

theorem linShrink_one_of_le {r : ℝ} (hr : 0 < r) {v : F₁} (hv : ‖v‖ ≤ r) : linShrink 1 r v = v := by
  rw [linShrink_of_norm_le hr hv, one_smul]

theorem isRadial_capRadial {κ : ℝ} (hκ : 0 < κ) : IsRadial (k := k) (capRadial κ 1) := by
  have he : capRadial (m := k) κ 1 = fun v => κ • ballSquash v :=
    funext fun v => capRadial_one_eq κ v
  have hs : ContDiff ℝ ∞ (capRadial (m := k) κ 1) := contDiff_capRadial κ 1
  refine ⟨hs, fun v => ?_, fun v => κ * (√(1 + ‖v‖ ^ 2))⁻¹, ?_, fun v => ?_, fun v => ?_⟩
  · refine Novikov.EndCollar.isLocalDiffeomorphAt_of_injective_fderiv rfl isOpen_univ
      hs.contDiffOn (mem_univ v) ?_
    have hd := ((hs.differentiable (by simp)) v).hasFDerivAt
    have hinv : ContDiffAt ℝ ∞ (fun y : F₁ => ballStretch (κ⁻¹ • y)) (capRadial κ 1 v) := by
      have h₁ : ‖κ⁻¹ • capRadial κ 1 v‖ < 1 := by
        rw [capRadial_one_eq, inv_smul_smul₀ hκ.ne']
        exact norm_ballSquash_lt_one v
      exact ContDiffAt.comp _ (g := ballStretch) (f := fun y : F₁ => κ⁻¹ • y)
        (contDiffAt_ballStretch h₁) (contDiffAt_id.const_smul κ⁻¹)
    have hc := ((hinv.differentiableAt (by simp)).hasFDerivAt).comp v hd
    have hid : (fun y : F₁ => ballStretch (κ⁻¹ • y)) ∘ capRadial κ 1 = id := by
      funext y
      change ballStretch (κ⁻¹ • capRadial κ 1 y) = y
      rw [capRadial_one_eq, inv_smul_smul₀ hκ.ne', ballStretch_ballSquash]
    rw [hid] at hc
    have h := hc.unique (hasFDerivAt_id v)
    intro a b hab
    have ha := congrArg (fun D => D a) h
    have hb := congrArg (fun D => D b) h
    exact ha.symm.trans ((congrArg _ hab).trans hb)
  · exact continuous_const.mul (((continuous_const.add (continuous_norm.pow 2)).sqrt).inv₀
      fun v => (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖v‖ ^ 2 by positivity)).ne')
  · exact mul_pos hκ (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  · rw [he]
    change κ • ballSquash v = _
    rw [ballSquash, smul_smul]

theorem lastCoord_capSphere_false (y : F₂) :
    lastCoord k (capSphere' (d := k) false y).1 = (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1) := by
  change lastCoord k (stereo k 1 y) = _
  rw [stereo, map_smul, map_add, map_smul, map_smul, lastCoord_coordinateInclusion_zero,
    lastCoord_pole_one]
  rw [smul_zero, zero_add, smul_eq_mul, smul_eq_mul, mul_one, one_pow, one_mul,
    div_eq_inv_mul, add_comm (‖y‖ ^ 2) 1]

theorem lastCoord_capSphere_true (y : F₂) :
    lastCoord k (capSphere' (d := k) true y).1 = -((‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1)) := by
  rw [← lastCoord_capSphere_false]
  exact lastCoord_capSign_true _

theorem le_lastCoord_capSphere_true {x : F₂} (hx : ‖x‖ ≤ 1 / 2) :
    3 / 5 ≤ lastCoord k (capSphere' (d := k) true x).1 := by
  have h : ‖x‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  rw [lastCoord_capSphere_true, ← neg_div, le_div_iff₀ (by positivity)]
  linarith

theorem lastCoord_capSphere_false_nonpos {y : F₂} (hy : ‖y‖ ≤ 1) :
    lastCoord k (capSphere' (d := k) false y).1 ≤ 0 := by
  have h : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
  rw [lastCoord_capSphere_false]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem lastCoord_capSphere_false_le {y : F₂} (hy : ‖y‖ ≤ 2) :
    lastCoord k (capSphere' (d := k) false y).1 < 3 / 5 + 1 / 1000 := by
  have h : ‖y‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
  rw [lastCoord_capSphere_false, div_lt_iff₀ (by positivity)]
  linarith

theorem capSphere_true_notMem_false {x : F₂} (hx : ‖x‖ < 1 / 4) :
    capSphere' (d := k) true x ∉ capSphere' false '' closedBall (0 : F₂) 2 := by
  rintro ⟨y, hy, e⟩
  have h₁ := lastCoord_capSphere_false_le (mem_closedBall_zero_iff.1 hy)
  rw [e, lastCoord_capSphere_true, ← neg_div, div_lt_iff₀ (by positivity)] at h₁
  have h₂ : ‖x‖ ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx.le 2
  have h₃ := sq_nonneg ‖x‖
  linarith

theorem capSphere_false_notMem_true {y : F₂} (hy : ‖y‖ ≤ 1) :
    capSphere' (d := k) false y ∉ capSphere' true '' closedBall (0 : F₂) (1 / 2) := by
  rintro ⟨x, hx, e⟩
  have h₁ := le_lastCoord_capSphere_true (mem_closedBall_zero_iff.1 hx)
  rw [e] at h₁
  have h₂ := lastCoord_capSphere_false_nonpos hy
  linarith

theorem capSphere_mem_germBall (b : Bool) {x : F₂} {ρ : ℝ} (hx : ‖x‖ < ρ) :
    capSphere' (d := k) b x ∈ germBall (k := k) b 0 ρ := by
  have h : (capCoord (d := k) (m := k) b (capSphere' b x, 0)).1 = x :=
    congrArg Prod.fst (capCoord_capPar (d := k) (m := k) b (x, 0))
  refine ⟨capSphere_mem_capDomain b x 0, ?_⟩
  rw [h, sub_zero]
  exact hx

end Radial

theorem exists_small_fibre {P X E : Type*} [SeminormedAddCommGroup P] [TopologicalSpace X]
    [NormedAddCommGroup E] (e : P → X) (he : Continuous e) (Ξ : ℝ × (X × E) → X × E)
    (hΞ : Continuous Ξ) (h0 : ∀ a, Ξ (1, (a, 0)) = (a, 0)) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∀ (y : P) (v : E), ‖y‖ ≤ ρ → ‖v‖ ≤ ρ → ‖(Ξ (1, (e y, v))).2‖ ≤ r := by
  have hc : Continuous fun q : P × E => ‖(Ξ (1, (e q.1, q.2))).2‖ :=
    (continuous_snd.comp (hΞ.comp (continuous_const.prodMk
      ((he.comp continuous_fst).prodMk continuous_snd)))).norm
  have hl : ‖(Ξ (1, (e (0 : P), (0 : E)))).2‖ < r := by
    have hv : (Ξ (1, (e 0, 0))).2 = 0 := congrArg Prod.snd (h0 (e 0))
    rw [hv, norm_zero]
    exact hr
  have h : ∀ᶠ q in 𝓝 ((0 : P), (0 : E)), ‖(Ξ (1, (e q.1, q.2))).2‖ < r :=
    hc.continuousAt.eventually_lt_const hl
  obtain ⟨ρ, hρ, h'⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ρ / 2, half_pos hρ, fun y v hy hv => ?_⟩
  have h₁ : dist (y, v) ((0 : P), (0 : E)) < ρ := by
    rw [Prod.dist_eq]
    change max (dist y 0) (dist v 0) < ρ
    rw [dist_zero_right, dist_zero_right]
    exact max_lt (hy.trans_lt (half_lt_self hρ)) (hv.trans_lt (half_lt_self hρ))
  exact (h' h₁).le

section Tracks

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y] [CWComplex (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

omit [CWComplex (univ : Set Y)] in
theorem exists_sourceTrack {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
    {U' : UniversalCover (Multiplicative (Fin d → ℤ)) Y} {φ : C(M, Y)} {ι : Type*}
    (K : ι → TubeTrack U' φ k) (hK : IsTubeTrack K) (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (W : ι → ℝ → S × F₁ → S × F₁)
    (hW : ∀ l, ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (tubeModel (k + 1) k) ∞
      fun q : ℝ × (S × F₁) => W l q.1 q.2)
    (hWd : ∀ l θ, IsLocalDiffeomorph (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ (W l θ)) :
    ∃ Λ : ι → TubeTrack U' φ k, IsTubeTrack Λ ∧ ∀ l θ p, Λ l (θ, p) = K l (τ θ, W l θ p) := by
  have hs : ∀ l, ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (𝓘(ℝ).prod (tubeModel (k + 1) k)) ∞
      fun q : ℝ × (S × F₁) => (τ q.1, W l q.1 q.2) := fun l =>
    (hτ.contMDiff.comp contMDiff_fst).prodMk (hW l)
  refine ⟨fun l => (K l).comp ⟨fun q : ℝ × (S × F₁) => (τ q.1, W l q.1 q.2), (hs l).continuous⟩,
    ⟨fun l => (hK.smooth l).comp (hs l), fun l θ p => ?_⟩, fun _ _ _ => rfl⟩
  exact IsLocalDiffeomorphAt.comp (hf := hWd l θ p) (hg := hK.isLocalDiffeomorph l (τ θ) _)

theorem exists_thinned (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) {ι : Type}
    [Fintype ι] (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g) :
    ∃ κ₀ > 0, ∀ κ R : ℝ, 0 < κ → 0 < R → κ * R ≤ κ₀ →
      ∃ (g' : ι → FramedTube U P.map k) (_ : P.IsTubeSystem g'),
        ∀ i a v, g' i (a, v) = g i (a, linShrink κ R v) := by
  have hl : ∀ i, IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (g i p).1.1 := fun i => (hg.framed i).isSmoothOpenEmbedding.isLocalDiffeomorph
  set K : ι → TubeTrack U P.map k := fun i => (g i).comp ⟨Prod.snd, continuous_snd⟩ with hK
  have htr : IsTubeTrack K :=
    ⟨fun i => (hl i).contMDiff.comp contMDiff_snd, fun i _ => hl i⟩
  have hfree : (1 : ℝ) ∉ crossingTimes K := by
    rintro ⟨-, ⟨i, a⟩, ⟨j, b⟩, hpq, e⟩
    refine hpq ?_
    change (g i (a, 0)).1.1 = (g j (b, 0)).1.1 at e
    by_cases hij : i = j
    · subst hij
      have h := (hg.framed i).isSmoothOpenEmbedding.isOpenEmbedding.injective e
      exact congrArg (Prod.mk i) (Prod.ext_iff.1 h).1
    · exact absurd (Set.disjoint_left.1 (hg.disjoint hij) ⟨(a, 0), rfl⟩)
        (not_not_intro ⟨(b, 0), e.symm⟩)
  obtain ⟨κ₀, hκ₀, h⟩ := exists_shrunk_of_track P K htr g hg (fun _ _ => rfl) hfree
  refine ⟨κ₀, hκ₀, fun κ R hκ hR hκR => ?_⟩
  obtain ⟨g', hg', he, -⟩ := h κ R hκ hR hκR
  exact ⟨g', hg', he⟩

omit [CWComplex (univ : Set Y)] in
theorem injective_family {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
    {U' : UniversalCover (Multiplicative (Fin d → ℤ)) Y} {φ : C(M, Y)} {ι : Type*}
    {K : ι → TubeTrack U' φ k} {i j : ι} {α β : F₂ → S} {Θ : FingerSpace k → M} {N : ℕ}
    (h : CrossData K i j α β Θ N) (γ : ι → S → S) (hγ : ∀ l, Injective (γ l))
    (c : ι × S → M) (P : F₂ → ℝ) (hP0 : P 0 ≠ 0) (hP : ∀ x, ‖x‖ ≤ 20 → |P x| ≤ 20)
    (hin : ∀ a x, ‖x‖ ≤ 20 → γ j a = β x → c (j, a) = Θ (0, P x, x))
    (hout : ∀ l a, ¬(l = j ∧ γ l a ∈ β '' closedBall 0 20) → c (l, a) = trackCore K (l, γ l a) 0) :
    Injective c := by
  classical
  have : Nonempty F₂ := ⟨0⟩
  set c' : ι × S → M := fun q => if q.1 = j ∧ q.2 ∈ β '' closedBall 0 20 then
    Θ (0, P (invFun β q.2), invFun β q.2) else trackCore K q 0 with hc'
  have hinv : ∀ x, invFun β (β x) = x :=
    leftInverse_invFun h.isOpenEmbedding_sheetZ.injective
  have hinj : Injective c' := by
    refine h.injective_of c' P hP0 hP (fun x hx => ?_) fun q hq => ite_eq_right hq
    have hmem : (j, β x).1 = j ∧ (j, β x).2 ∈ β '' closedBall 0 20 :=
      ⟨rfl, x, mem_closedBall_zero_iff.2 hx, rfl⟩
    refine (ite_eq_left hmem).trans ?_
    rw [hinv]
  have he : c = c' ∘ fun q : ι × S => (q.1, γ q.1 q.2) := by
    funext ⟨l, a⟩
    change c (l, a) = c' (l, γ l a)
    by_cases hq : l = j ∧ γ l a ∈ β '' closedBall 0 20
    · obtain ⟨hl, x, hx, e⟩ := hq
      subst hl
      have hmem : l = l ∧ γ l a ∈ β '' closedBall 0 20 := ⟨rfl, x, hx, e⟩
      refine (hin a x (mem_closedBall_zero_iff.1 hx) e.symm).trans (Eq.symm ?_)
      refine (ite_eq_left hmem).trans ?_
      rw [← e, hinv]
    · exact (hout l a hq).trans (ite_eq_right hq).symm
  rw [he]
  refine hinj.comp fun q q' e => ?_
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
  change q.1 = q'.1 at h₁
  change γ q.1 q.2 = γ q'.1 q'.2 at h₂
  rw [← h₁] at h₂
  exact Prod.ext h₁ (hγ _ h₂)

end Tracks

end Novikov.WallSurgery.Odd
