module

public import Novikov.WallSurgery.Odd.TrackFingerTools

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (HandleSphere)

universe u

section Ambient

variable {k : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
  [IsManifold (manifoldModel (2 * k + 1)) ∞ M]

local notation "V" => FingerSpace k

open Classical in
def ambientPush (Θ : FingerSpace k → M) (N : ℕ) (μ : ℝ) (y : M) : M :=
  if h : ∃ v, Θ v = y then Θ (shear k N μ h.choose) else y

structure IsPushChart (Θ : FingerSpace k → M) (N : ℕ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, FingerSpace k) (manifoldModel (2 * k + 1)) ∞ Θ
  isOpenEmbedding : IsOpenEmbedding Θ
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, FingerSpace k) (manifoldModel (2 * k + 1)) ∞ Θ
  pos : 0 < N
  push : ∀ μ : ℝ, |μ| ≤ 1 → Injective (shear k N μ) ∧ ∀ v, Injective (fderiv ℝ (shear k N μ) v)

variable {Θ : FingerSpace k → M} {N : ℕ}

omit [T2Space M] [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem ambientPush_chart (hΘ : IsPushChart Θ N) (μ : ℝ) (v : V) :
    ambientPush Θ N μ (Θ v) = Θ (shear k N μ v) := by
  have h : ∃ v', Θ v' = Θ v := ⟨v, rfl⟩
  rw [ambientPush, dite_eq_left h, hΘ.isOpenEmbedding.injective h.choose_spec]

omit [T2Space M] [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem ambientPush_of_notMem (hΘ : IsPushChart Θ N) (μ : ℝ) {y : M}
    (hy : y ∉ Θ '' shearBox k) : ambientPush Θ N μ y = y := by
  by_cases h : ∃ v, Θ v = y
  · obtain ⟨v, rfl⟩ := h
    rw [ambientPush_chart hΘ, shear_of_notMem k N μ fun hv => hy ⟨v, hv, rfl⟩]
  · rw [ambientPush, dite_eq_right h]

omit [T2Space M] [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem ambientPush_zero (hΘ : IsPushChart Θ N) (y : M) : ambientPush Θ N 0 y = y := by
  by_cases h : ∃ v, Θ v = y
  · obtain ⟨v, rfl⟩ := h
    rw [ambientPush_chart hΘ, shear_zero]
  · rw [ambientPush, dite_eq_right h]

theorem isCompact_shearBox : IsCompact (shearBox k) := by
  have e : shearBox k = closedBall (0 : EuclideanSpace ℝ (Fin k)) 2 ×ˢ
      (Icc (-6 : ℝ) 6 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := by
    ext v
    simp only [shearBox, mem_ofPred_eq, mem_prod, mem_closedBall_zero_iff, mem_Icc, abs_le]
  rw [e]
  exact (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))

omit [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem isClosed_image_shearBox (hΘ : IsPushChart Θ N) : IsClosed (Θ '' shearBox k) :=
  (isCompact_shearBox.image hΘ.smooth.continuous).isClosed

omit [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem contMDiff_ambientPush (hΘ : IsPushChart Θ N) :
    ContMDiff (𝓘(ℝ).prod (manifoldModel (2 * k + 1))) (manifoldModel (2 * k + 1)) ∞
      fun q : ℝ × M => ambientPush Θ N q.1 q.2 := by
  rintro ⟨μ, y⟩
  by_cases hy : y ∈ Θ '' shearBox k
  · obtain ⟨v, -, rfl⟩ := hy
    have hΘv := hΘ.isLocalDiffeomorph v
    set L := hΘv.localInverse with hL
    have hLs : ContMDiffAt (manifoldModel (2 * k + 1)) 𝓘(ℝ, V) ∞ L (Θ v) :=
      hΘv.localInverse_isLocalDiffeomorphAt.contMDiffAt
    have hR : ∀ᶠ y' in 𝓝 (Θ v), Θ (L y') = y' := hΘv.localInverse_eventuallyEq_right
    have h₁ : ContMDiffAt (𝓘(ℝ).prod (manifoldModel (2 * k + 1))) 𝓘(ℝ, ℝ × V) ∞
        (fun q : ℝ × M => ((q.1, L q.2) : ℝ × V)) (μ, Θ v) :=
      contMDiffAt_fst.prodMk_space (hLs.comp (μ, Θ v) contMDiffAt_snd)
    have h₂ : ContMDiff 𝓘(ℝ, ℝ × V) 𝓘(ℝ, V) ∞ fun q : ℝ × V => shear k N q.1 q.2 :=
      (contDiff_shear k N).contMDiff
    refine (hΘ.smooth.contMDiffAt.comp _ (h₂.contMDiffAt.comp _ h₁)).congr_of_eventuallyEq ?_
    have h₃ : ∀ᶠ q : ℝ × M in 𝓝 (μ, Θ v), Θ (L q.2) = q.2 :=
      continuous_snd.continuousAt.eventually (p := fun y' => Θ (L y') = y') hR
    filter_upwards [h₃] with q hq
    change ambientPush Θ N q.1 q.2 = Θ (shear k N q.1 (L q.2))
    rw [← ambientPush_chart hΘ, hq]
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have h : ∀ᶠ q : ℝ × M in 𝓝 (μ, y), q.2 ∉ Θ '' shearBox k :=
      continuous_snd.continuousAt.preimage_mem_nhds (x := (μ, y))
        ((isClosed_image_shearBox hΘ).isOpen_compl.mem_nhds hy)
    filter_upwards [h] with q hq
    exact ambientPush_of_notMem hΘ q.1 hq

omit [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem isLocalDiffeomorph_ambientPush (hΘ : IsPushChart Θ N) {μ : ℝ} (hμ : |μ| ≤ 1) :
    IsLocalDiffeomorph (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) ∞
      (ambientPush Θ N μ) := by
  intro y
  by_cases hy : y ∈ Θ '' shearBox k
  · obtain ⟨v, -, rfl⟩ := hy
    have hΘv := hΘ.isLocalDiffeomorph v
    set L := hΘv.localInverse with hL
    have hLv : L (Θ v) = v := hΘv.localInverse_left_inv hΘv.localInverse_mem_target
    have hsd : ContDiff ℝ ∞ (shear k N μ) :=
      (contDiff_shear k N).comp (contDiff_const.prodMk contDiff_id)
    have hs : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (shear k N μ) v :=
      Novikov.EndCollar.isLocalDiffeomorphAt_of_injective_fderiv rfl isOpen_univ
        hsd.contDiffOn (mem_univ v) ((hΘ.push μ hμ).2 v)
    have h₁ : IsLocalDiffeomorphAt (manifoldModel (2 * k + 1)) 𝓘(ℝ, V) ∞ (shear k N μ ∘ L)
        (Θ v) := by
      refine IsLocalDiffeomorphAt.comp (hf := hΘv.localInverse_isLocalDiffeomorphAt) (hg := ?_)
      rw [← hL, hLv]
      exact hs
    have h₂ : IsLocalDiffeomorphAt (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) ∞
        (Θ ∘ (shear k N μ ∘ L)) (Θ v) :=
      IsLocalDiffeomorphAt.comp (hf := h₁) (hg := hΘ.isLocalDiffeomorph _)
    refine Novikov.HomotopySphere.EvenSurgery.isLocalDiffeomorphAt_congr h₂ ?_
    filter_upwards [hΘv.localInverse_eventuallyEq_right] with y' hy'
    change Θ (shear k N μ (L y')) = ambientPush Θ N μ y'
    have e : Θ (L y') = y' := hy'
    rw [← ambientPush_chart hΘ, e]
  · refine Novikov.HomotopySphere.EvenSurgery.isLocalDiffeomorphAt_congr
      ((Diffeomorph.refl (manifoldModel (2 * k + 1)) M ∞).isLocalDiffeomorph y) ?_
    filter_upwards [(isClosed_image_shearBox hΘ).isOpen_compl.mem_nhds hy] with y' hy'
    exact (ambientPush_of_notMem hΘ μ hy').symm

end Ambient

section Radial

variable {k : ℕ}

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

def radFactor (a l r : ℝ) : ℝ := l + (1 - l) * Real.smoothTransition ((r - a ^ 2) / (3 * a ^ 2))

def radMap (a l : ℝ) (x : F₂) : F₂ := radFactor a l (‖x‖ ^ 2) • x

theorem radFactor_pos {a l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (r : ℝ) : 0 < radFactor a l r :=
  add_pos_of_pos_of_nonneg hl
    (mul_nonneg (sub_nonneg.2 hl1) (Real.smoothTransition.nonneg _))

theorem radFactor_one (a r : ℝ) : radFactor a 1 r = 1 := by
  rw [radFactor, sub_self, zero_mul, add_zero]

theorem radMap_one (a : ℝ) (x : F₂) : radMap a 1 x = x := by
  rw [radMap, radFactor_one, one_smul]

theorem radMap_of_le {a l : ℝ} {x : F₂} (hx : ‖x‖ ≤ a) : radMap a l x = l • x := by
  have h : ‖x‖ ^ 2 - a ^ 2 ≤ 0 := by
    have := pow_le_pow_left₀ (norm_nonneg x) hx 2
    linarith
  rw [radMap, radFactor, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg h (by positivity)), mul_zero, add_zero]

theorem radMap_of_ge {a l : ℝ} (ha : 0 < a) {x : F₂} (hx : 2 * a ≤ ‖x‖) : radMap a l x = x := by
  have h : 1 ≤ (‖x‖ ^ 2 - a ^ 2) / (3 * a ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hx 2
    linarith
  rw [radMap, radFactor, Real.smoothTransition.one_of_one_le h, mul_one, add_sub_cancel,
    one_smul]

theorem contDiff_radMap (a : ℝ) : ContDiff ℝ ∞ fun q : ℝ × F₂ => radMap a q.1 q.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × F₂ =>
      Real.smoothTransition ((‖q.2‖ ^ 2 - a ^ 2) / (3 * a ^ 2)) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_snd.norm_sq ℝ).sub contDiff_const).div_const _)
  exact (contDiff_fst.add ((contDiff_const.sub contDiff_fst).mul h)).smul contDiff_snd

theorem monotone_radFactor {a l : ℝ} (hl1 : l ≤ 1) : Monotone (radFactor a l) := by
  intro r s h
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_)
    (sub_nonneg.2 hl1))
  exact div_le_div_of_nonneg_right (sub_le_sub_right h _) (by positivity)

theorem injective_radMap {a l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    Injective (radMap (k := k) a l) := by
  intro x y h
  have hn : StrictMonoOn (fun t : ℝ => radFactor a l (t ^ 2) * t) (Ici 0) := by
    intro s hs t ht hst
    have h₁ : radFactor a l (s ^ 2) ≤ radFactor a l (t ^ 2) :=
      monotone_radFactor hl1 (pow_le_pow_left₀ hs hst.le 2)
    exact (mul_le_mul_of_nonneg_right h₁ hs).trans_lt
      (mul_lt_mul_of_pos_left hst (radFactor_pos hl hl1 _))
  have hnorm : ∀ x : F₂, ‖radMap a l x‖ = radFactor a l (‖x‖ ^ 2) * ‖x‖ := fun x => by
    rw [radMap, norm_smul, Real.norm_of_nonneg (radFactor_pos hl hl1 _).le]
  have hxy : ‖x‖ = ‖y‖ := by
    refine hn.injOn (norm_nonneg x) (norm_nonneg y) ?_
    change radFactor a l (‖x‖ ^ 2) * ‖x‖ = radFactor a l (‖y‖ ^ 2) * ‖y‖
    rw [← hnorm, ← hnorm, h]
  unfold radMap at h
  rw [hxy] at h
  exact smul_right_injective F₂ (radFactor_pos hl hl1 _).ne' h

theorem injective_fderiv_radMap {a l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (x : F₂) :
    Injective (fderiv ℝ (radMap a l) x) := by
  set g : ℝ → ℝ := radFactor a l with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hd : HasDerivAt g (deriv g (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
    ((hgs.differentiable (by simp)) _).hasDerivAt
  have hn : HasFDerivAt (fun y : F₂ => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hc : HasFDerivAt (fun y : F₂ => g (‖y‖ ^ 2))
      (deriv g (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    HasDerivAt.comp_hasFDerivAt (f := fun y : F₂ => ‖y‖ ^ 2) x hd hn
  have h : HasFDerivAt (radMap (k := k) a l)
      (g (‖x‖ ^ 2) • ContinuousLinearMap.id ℝ F₂ +
        (deriv g (‖x‖ ^ 2) • (2 • innerSL ℝ x)).smulRight x) x := hc.smul (hasFDerivAt_id x)
  rw [h.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set e : ℝ := deriv g (‖x‖ ^ 2) * (2 * inner ℝ x v) with he
  have hv' : g (‖x‖ ^ 2) • v + e • x = 0 := by
    rw [he, ← hv]
    change _ = g (‖x‖ ^ 2) • v + (deriv g (‖x‖ ^ 2) * (2 • inner ℝ x v)) • x
    rw [two_smul, two_mul]
  have hg0 : 0 < g (‖x‖ ^ 2) := radFactor_pos hl hl1 _
  have hgd : 0 ≤ deriv g (‖x‖ ^ 2) := (monotone_radFactor hl1).deriv_nonneg
  have h₁ := congrArg (fun w => inner ℝ x w) hv'
  change inner ℝ x (g (‖x‖ ^ 2) • v + e • x) = inner ℝ x (0 : F₂) at h₁
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq] at h₁
  have h₂ : inner ℝ x v = (0 : ℝ) := by
    have h₃ : (g (‖x‖ ^ 2) + deriv g (‖x‖ ^ 2) * (2 * ‖x‖ ^ 2)) * inner ℝ x v = 0 := by
      rw [he] at h₁
      linear_combination h₁
    refine (mul_eq_zero.1 h₃).resolve_left (add_pos_of_pos_of_nonneg hg0 ?_).ne'
    exact mul_nonneg hgd (by positivity)
  rw [he, h₂, mul_zero, mul_zero, zero_smul, add_zero] at hv'
  exact (smul_eq_zero.1 hv').resolve_left hg0.ne'

open Classical in
def capDil (b : Bool) (a l : ℝ) (p : S) : S :=
  if lastCoord k (capSign k b p.1) < 1 then
    capSphere' b (radMap a l (unstereo k 1 (capSign k b p.1)))
  else p

theorem capSphere_unstereo (b : Bool) {p : S} (hp : lastCoord k (capSign k b p.1) < 1) :
    capSphere' b (unstereo k 1 (capSign k b p.1)) = p :=
  congrArg Prod.fst (capPar_capCoord (d := k) (m := k) (b := b) (p := (p, 0)) hp)

theorem unstereo_capSphere (b : Bool) (x : F₂) :
    unstereo k 1 (capSign k b (capSphere' (d := k) b x).1) = x :=
  congrArg Prod.fst (capCoord_capPar (d := k) (m := k) b (x, 0))

theorem lastCoord_capSphere (b : Bool) (x : F₂) :
    lastCoord k (capSign k b (capSphere' (d := k) b x).1) < 1 :=
  capPar_mem_capDomain (d := k) (m := k) b (x, 0)

theorem capDil_capSphere (b : Bool) (a l : ℝ) (x : F₂) :
    capDil b a l (capSphere' b x) = capSphere' b (radMap a l x) := by
  rw [capDil, ite_eq_left (lastCoord_capSphere b x), unstereo_capSphere]

theorem capDil_one (b : Bool) (a : ℝ) (p : S) : capDil b a 1 p = p := by
  unfold capDil
  split_ifs with h
  · rw [radMap_one, capSphere_unstereo b h]
  · rfl

theorem capDil_of_notMem (b : Bool) {a l : ℝ} (ha : 0 < a) {p : S}
    (hp : p ∉ capSphere' b '' closedBall (0 : F₂) (2 * a)) : capDil b a l p = p := by
  unfold capDil
  split_ifs with h
  · have hx : 2 * a < ‖unstereo k 1 (capSign k b p.1)‖ := by
      by_contra hn
      exact hp ⟨_, mem_closedBall_zero_iff.2 (not_lt.1 hn), capSphere_unstereo b h⟩
    rw [radMap_of_ge ha hx.le, capSphere_unstereo b h]
  · rfl

theorem isClosed_capBall (b : Bool) (r : ℝ) :
    IsClosed (capSphere' (d := k) b '' closedBall (0 : F₂) r) :=
  ((isCompact_closedBall _ _).image (contMDiff_capSphere' b).continuous).isClosed

theorem contMDiffAt_unstereo_cap (b : Bool) {p : S} (hp : lastCoord k (capSign k b p.1) < 1) :
    ContMDiffAt (𝓡 k) 𝓘(ℝ, F₂) ∞ (fun p : S => unstereo k 1 (capSign k b p.1)) p := by
  have h₁ : ContMDiffOn (tubeModel (k + 1) k) 𝓘(ℝ, F₂ × EuclideanSpace ℝ (Fin (k + 1))) ∞
      (capCoord (d := k) (m := k) b) (capDomain b) := contMDiffOn_capCoord b
  have h₂ : ContMDiffAt (tubeModel (k + 1) k) 𝓘(ℝ, F₂ × EuclideanSpace ℝ (Fin (k + 1))) ∞
      (capCoord (d := k) (m := k) b) (p, 0) :=
    h₁.contMDiffAt ((isOpen_capDomain b).mem_nhds hp)
  have h₃ : ContMDiffAt (𝓡 k) (tubeModel (k + 1) k) ∞
      (fun p : S => (p, (0 : EuclideanSpace ℝ (Fin (k + 1))))) p :=
    contMDiffAt_id.prodMk contMDiffAt_const
  exact (contDiff_fst.contMDiff.contMDiffAt).comp p (h₂.comp p h₃)

theorem contMDiff_capDil (b : Bool) {a : ℝ} (ha : 0 < a) (l : ℝ → ℝ) (hl : ContDiff ℝ ∞ l) :
    ContMDiff (𝓘(ℝ).prod (𝓡 k)) (𝓡 k) ∞ fun q : ℝ × S => capDil b a (l q.1) q.2 := by
  rintro ⟨t, p⟩
  have hopen : IsOpen {p : S | lastCoord k (capSign k b p.1) < 1} :=
    isOpen_lt ((lastCoord k).continuous.comp ((capSign k b).continuous.comp
      continuous_subtype_val)) continuous_const
  by_cases hp : lastCoord k (capSign k b p.1) < 1
  · have h₁ : ContMDiffAt (𝓘(ℝ).prod (𝓡 k)) 𝓘(ℝ, ℝ × F₂) ∞
        (fun q : ℝ × S => ((l q.1, unstereo k 1 (capSign k b q.2.1)) : ℝ × F₂)) (t, p) :=
      (hl.contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk_space
        (ContMDiffAt.comp (I' := 𝓡 k) (t, p)
          (g := fun p : S => unstereo k 1 (capSign k b p.1)) (contMDiffAt_unstereo_cap b hp)
          contMDiffAt_snd)
    have h₂ : ContMDiff 𝓘(ℝ, ℝ × F₂) 𝓘(ℝ, F₂) ∞ fun q : ℝ × F₂ => radMap a q.1 q.2 :=
      (contDiff_radMap a).contMDiff
    refine ((contMDiff_capSphere' b).contMDiffAt.comp _
      (h₂.contMDiffAt.comp _ h₁)).congr_of_eventuallyEq ?_
    have h₃ : ∀ᶠ q : ℝ × S in 𝓝 (t, p), lastCoord k (capSign k b q.2.1) < 1 :=
      continuous_snd.continuousAt.preimage_mem_nhds (x := (t, p))
        (hopen.mem_nhds (show p ∈ {p : S | lastCoord k (capSign k b p.1) < 1} from hp))
    filter_upwards [h₃] with q hq
    exact ite_eq_left hq
  · have hC : p ∉ capSphere' b '' closedBall (0 : F₂) (2 * a) := by
      rintro ⟨x, -, rfl⟩
      exact hp (lastCoord_capSphere b x)
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have h₃ : ∀ᶠ q : ℝ × S in 𝓝 (t, p), q.2 ∉ capSphere' b '' closedBall (0 : F₂) (2 * a) :=
      continuous_snd.continuousAt.preimage_mem_nhds (x := (t, p))
        ((isClosed_capBall b _).isOpen_compl.mem_nhds hC)
    filter_upwards [h₃] with q hq
    exact capDil_of_notMem b ha hq

theorem injective_capDil (b : Bool) {a l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    Injective (capDil (k := k) b a l) := by
  have key : ∀ p q : S, ¬lastCoord k (capSign k b q.1) < 1 → capDil b a l p = q → p = q := by
    intro p q hq h
    by_cases hp : lastCoord k (capSign k b p.1) < 1
    · rw [capDil, ite_eq_left hp] at h
      exact absurd (h ▸ lastCoord_capSphere b _) hq
    · rwa [capDil, ite_eq_right hp] at h
  intro p q h
  by_cases hq : lastCoord k (capSign k b q.1) < 1
  · by_cases hp : lastCoord k (capSign k b p.1) < 1
    · rw [capDil, capDil, ite_eq_left hp, ite_eq_left hq] at h
      have h' := congrArg (fun s : S => unstereo k 1 (capSign k b s.1)) h
      simp only [unstereo_capSphere] at h'
      rw [← capSphere_unstereo b hp, ← capSphere_unstereo b hq, injective_radMap hl hl1 h']
    · have e : capDil b a l p = p := by rw [capDil, ite_eq_right hp]
      exact (key q p hp (h.symm.trans e)).symm
  · have e : capDil b a l q = q := by rw [capDil, ite_eq_right hq]
    exact key p q hq (h.trans e)

theorem isLocalDiffeomorph_capDil (b : Bool) {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (hl1 : l ≤ 1) :
    IsLocalDiffeomorph (𝓡 k) (𝓡 k) ∞ (capDil (k := k) b a l) := by
  have hs : ContMDiff (𝓡 k) (𝓡 k) ∞ (capDil (k := k) b a l) :=
    (contMDiff_capDil b ha (fun _ => l) contDiff_const).comp
      (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 k) (𝓘(ℝ).prod (𝓡 k)) ∞
        fun p : S => ((0 : ℝ), p))
  refine isLocalDiffeomorph_of_bijective_mfderiv hs (fun p => ?_)
    fun _ => BoundarylessManifold.isInteriorPoint
  by_cases hp : lastCoord k (capSign k b p.1) < 1
  · set x := unstereo k 1 (capSign k b p.1) with hx
    have hpx : capSphere' b x = p := capSphere_unstereo b hp
    have hcap : ∀ y : F₂, Bijective (mfderiv 𝓘(ℝ, F₂) (𝓡 k)
        (fun y : F₂ => capSphere' (d := k) b y) y) := by
      intro y
      have h₁ : MDifferentiableAt 𝓘(ℝ, F₂) (𝓡 k) (fun y : F₂ => capSphere' (d := k) b y) y :=
        (contMDiff_capSphere' b).mdifferentiableAt (by simp)
      have h₂ : MDifferentiableAt (𝓡 k) 𝓘(ℝ, F₂)
          (fun p : S => unstereo k 1 (capSign k b p.1)) (capSphere' b y) :=
        (contMDiffAt_unstereo_cap b (lastCoord_capSphere b y)).mdifferentiableAt (by simp)
      have h₃ := mfderiv_comp y h₂ h₁
      have e : ((fun p : S => unstereo k 1 (capSign k b p.1)) ∘
          fun y : F₂ => capSphere' (d := k) b y) = id :=
        funext fun y => unstereo_capSphere b y
      rw [e, mfderiv_id] at h₃
      have hi : Injective (mfderiv 𝓘(ℝ, F₂) (𝓡 k) (fun y : F₂ => capSphere' (d := k) b y) y) := by
        intro v w hvw
        have h₄ := congrArg (fun D => D v) h₃
        have h₅ := congrArg (fun D => D w) h₃
        refine h₄.trans (Eq.trans ?_ h₅.symm)
        exact congrArg (fun z => mfderiv (𝓡 k) 𝓘(ℝ, F₂)
          (fun p : S => unstereo k 1 (capSign k b p.1)) (capSphere' b y) z) hvw
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (K := ℝ) (V := F₂) (V₂ := EuclideanSpace ℝ (Fin (k + 1 - 1)))
        (f := (show F₂ →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) from
          mfderiv 𝓘(ℝ, F₂) (𝓡 k) (fun y : F₂ => capSphere' (d := k) b y) y).toLinearMap)
        (by simp)).1 hi⟩
    have hrs : ContDiff ℝ ∞ (radMap (k := k) a l) :=
      (contDiff_radMap a).comp (contDiff_const.prodMk contDiff_id)
    have hr : Bijective (fderiv ℝ (radMap (k := k) a l) x) :=
      ⟨injective_fderiv_radMap hl hl1 x, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ (radMap (k := k) a l) x).toLinearMap)).1
        (injective_fderiv_radMap hl hl1 x)⟩
    have e : (capDil b a l ∘ fun y : F₂ => capSphere' (d := k) b y) =
        (fun y : F₂ => capSphere' (d := k) b y) ∘ radMap a l :=
      funext fun y => capDil_capSphere b a l y
    have h₁ := mfderiv_comp (I' := 𝓡 k) x (g := capDil (k := k) b a l)
      (f := fun y : F₂ => capSphere' (d := k) b y) (hs.mdifferentiableAt (by simp))
      ((contMDiff_capSphere' b).mdifferentiableAt (by simp))
    have h₂ := mfderiv_comp (I' := 𝓘(ℝ, F₂)) x
      (g := fun y : F₂ => capSphere' (d := k) b y) (f := radMap (k := k) a l)
      ((contMDiff_capSphere' b).mdifferentiableAt (by simp))
      (hrs.contMDiff.mdifferentiableAt (by simp))
    rw [e, h₂, mfderiv_eq_fderiv] at h₁
    have h₃ := ((hcap (radMap a l x)).comp hr)
    have h₄ : Bijective (mfderiv (𝓡 k) (𝓡 k) (capDil (k := k) b a l) (capSphere' b x) ∘
        mfderiv 𝓘(ℝ, F₂) (𝓡 k) (fun y : F₂ => capSphere' (d := k) b y) x) := by
      change Bijective ((mfderiv (𝓡 k) (𝓡 k) (capDil (k := k) b a l) (capSphere' b x)).comp
        (mfderiv 𝓘(ℝ, F₂) (𝓡 k) (fun y : F₂ => capSphere' (d := k) b y) x))
      rw [← h₁]
      exact h₃
    rw [← hpx]
    exact (Bijective.of_comp_iff _ (hcap x)).1 h₄
  · have hC : p ∉ capSphere' b '' closedBall (0 : F₂) (2 * a) := by
      rintro ⟨y, -, rfl⟩
      exact hp (lastCoord_capSphere b y)
    have e : capDil (k := k) b a l =ᶠ[𝓝 p] id := by
      filter_upwards [(isClosed_capBall b _).isOpen_compl.mem_nhds hC] with q hq
      exact capDil_of_notMem b ha hq
    rw [e.mfderiv_eq, mfderiv_id]
    exact bijective_id

end Radial

end Novikov.WallSurgery.Odd
