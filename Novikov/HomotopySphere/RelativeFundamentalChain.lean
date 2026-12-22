module

public import Novikov.HomotopySphere.EvenSurgery.Hurewicz
public import Novikov.HomotopySphere.Collar
public import Novikov.LefschetzDuality.Statements
public import Novikov.CollaredFundamentalClass
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.FiberBundle.Basic

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Analysis
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization)
open LefschetzDuality (compactCocycles compactClass capAt intCast coboundary IsLocalGenerator)

universe u

variable {n k : ℕ}

section Orientation

variable {V : Type u} [TopologicalSpace V] [ChartedSpace (ManifoldHalfSpace (n + 1)) V]

local notation "𝕀" => manifoldModel (n + 1)

def transitionMap (a b : OpenPartialHomeomorph V (ManifoldHalfSpace (n + 1))) :
    (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
  fun v => 𝕀 (b (a.symm ((𝕀).symm v)))

def transitionDerivative (a b : OpenPartialHomeomorph V (ManifoldHalfSpace (n + 1))) (p : V) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  fderivWithin ℝ (transitionMap a b) (range 𝕀) (𝕀 (a p))

variable {a b c : OpenPartialHomeomorph V (ManifoldHalfSpace (n + 1))}

theorem contDiffOn_transitionMap (ha : a ∈ IsManifold.maximalAtlas 𝕀 ∞ V)
    (hb : b ∈ IsManifold.maximalAtlas 𝕀 ∞ V) :
    ContDiffOn ℝ ∞ (transitionMap a b) ((𝕀).symm ⁻¹' (a.symm.trans b).source ∩ range 𝕀) :=
  (IsManifold.compatible_of_mem_maximalAtlas ha hb).1

omit [ChartedSpace (ManifoldHalfSpace (n + 1)) V] in
theorem transitionSet_mem_nhds {p : V} (ha : p ∈ a.source) (hb : p ∈ b.source) :
    (𝕀).symm ⁻¹' (a.symm.trans b).source ∈ 𝓝 (𝕀 (a p)) := by
  refine ((a.symm.trans b).open_source.preimage (𝕀).continuous_symm).mem_nhds ?_
  change (𝕀).symm (𝕀 (a p)) ∈ (a.symm.trans b).source
  rw [(𝕀).left_inv]
  exact ⟨a.map_source ha, by
    change a.symm (a p) ∈ b.source
    rwa [a.left_inv ha]⟩

theorem hasFDerivWithinAt_transitionMap (ha : a ∈ IsManifold.maximalAtlas 𝕀 ∞ V)
    (hb : b ∈ IsManifold.maximalAtlas 𝕀 ∞ V) {p : V} (hpa : p ∈ a.source) (hpb : p ∈ b.source) :
    HasFDerivWithinAt (transitionMap a b) (transitionDerivative a b p) (range 𝕀) (𝕀 (a p)) := by
  have hmem : 𝕀 (a p) ∈ (𝕀).symm ⁻¹' (a.symm.trans b).source ∩ range 𝕀 :=
    ⟨mem_of_mem_nhds (transitionSet_mem_nhds hpa hpb), mem_range_self _⟩
  have h := (contDiffOn_transitionMap ha hb _ hmem).differentiableWithinAt (by simp)
  rw [inter_comm] at h
  exact ((differentiableWithinAt_inter (transitionSet_mem_nhds hpa hpb)).1 h).hasFDerivWithinAt

omit [ChartedSpace (ManifoldHalfSpace (n + 1)) V] in
theorem transitionMap_apply {p : V} (hpa : p ∈ a.source) :
    transitionMap a b (𝕀 (a p)) = 𝕀 (b p) := by
  change 𝕀 (b (a.symm ((𝕀).symm (𝕀 (a p))))) = _
  rw [(𝕀).left_inv, a.left_inv hpa]

theorem transitionDerivative_comp (ha : a ∈ IsManifold.maximalAtlas 𝕀 ∞ V)
    (hb : b ∈ IsManifold.maximalAtlas 𝕀 ∞ V) (hc : c ∈ IsManifold.maximalAtlas 𝕀 ∞ V) {p : V}
    (hpa : p ∈ a.source) (hpb : p ∈ b.source) (hpc : p ∈ c.source) :
    transitionDerivative a c p =
      (transitionDerivative b c p).comp (transitionDerivative a b p) := by
  have h₁ := hasFDerivWithinAt_transitionMap ha hb hpa hpb
  have h₂ := hasFDerivWithinAt_transitionMap hb hc hpb hpc
  rw [← transitionMap_apply (b := b) hpa] at h₂
  have h := h₂.comp (𝕀 (a p)) h₁ fun _ _ => mem_range_self _
  have heq : transitionMap a c =ᶠ[𝓝[range 𝕀] (𝕀 (a p))]
      transitionMap b c ∘ transitionMap a b := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [transitionSet_mem_nhds hpa hpb] with v hv
    have hv' : a.symm ((𝕀).symm v) ∈ b.source := hv.2
    change 𝕀 (c (a.symm ((𝕀).symm v))) =
      𝕀 (c (b.symm ((𝕀).symm (𝕀 (b (a.symm ((𝕀).symm v)))))))
    rw [(𝕀).left_inv, b.left_inv hv']
  have h' := h.congr_of_eventuallyEq heq (by
    rw [comp_apply, transitionMap_apply (b := b) hpa, transitionMap_apply hpb,
      transitionMap_apply hpa])
  exact ((𝕀).uniqueDiffOn _ (mem_range_self _)).eq
    (hasFDerivWithinAt_transitionMap ha hc hpa hpc) h'

theorem transitionDerivative_self (ha : a ∈ IsManifold.maximalAtlas 𝕀 ∞ V) {p : V}
    (hpa : p ∈ a.source) : transitionDerivative a a p = ContinuousLinearMap.id ℝ _ := by
  have heq : transitionMap a a =ᶠ[𝓝[range 𝕀] (𝕀 (a p))] id := by
    have h₁ : (𝕀).symm ⁻¹' (a.symm.trans a).source ∩ range 𝕀 ∈ 𝓝[range 𝕀] (𝕀 (a p)) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (transitionSet_mem_nhds hpa hpa)) self_mem_nhdsWithin
    filter_upwards [h₁] with v hv
    change 𝕀 (a (a.symm ((𝕀).symm v))) = v
    rw [a.right_inv hv.1.1, (𝕀).right_inv hv.2]
  have h := (hasFDerivWithinAt_id (𝕜 := ℝ) (𝕀 (a p)) (range 𝕀)).congr_of_eventuallyEq heq
    (by rw [transitionMap_apply hpa]; rfl)
  exact ((𝕀).uniqueDiffOn _ (mem_range_self _)).eq
    (hasFDerivWithinAt_transitionMap ha ha hpa hpa) h

theorem det_transitionDerivative_ne_zero (ha : a ∈ IsManifold.maximalAtlas 𝕀 ∞ V)
    (hb : b ∈ IsManifold.maximalAtlas 𝕀 ∞ V) {p : V} (hpa : p ∈ a.source) (hpb : p ∈ b.source) :
    (transitionDerivative a b p).det ≠ 0 := by
  intro h0
  have h := congrArg ContinuousLinearMap.det
    (transitionDerivative_comp ha hb ha hpa hpb hpa)
  rw [transitionDerivative_self ha hpa] at h
  change LinearMap.det LinearMap.id = LinearMap.det
    ((transitionDerivative b a p).toLinearMap.comp (transitionDerivative a b p).toLinearMap) at h
  rw [LinearMap.det_id, LinearMap.det_comp] at h
  change 1 = _ * (transitionDerivative a b p).det at h
  rw [h0, mul_zero] at h
  exact one_ne_zero h

theorem continuousOn_det_transitionDerivative (ha : a ∈ IsManifold.maximalAtlas 𝕀 ∞ V)
    (hb : b ∈ IsManifold.maximalAtlas 𝕀 ∞ V) :
    ContinuousOn (fun p => (transitionDerivative a b p).det) (a.source ∩ b.source) := by
  set S := (𝕀).symm ⁻¹' (a.symm.trans b).source ∩ range 𝕀 with hS
  have hu : UniqueDiffOn ℝ S :=
    (𝕀).uniqueDiffOn_preimage (a.symm.trans b).open_source
  have hd : ContinuousOn (fderivWithin ℝ (transitionMap a b) S) S :=
    (contDiffOn_transitionMap ha hb).continuousOn_fderivWithin hu (by simp)
  have hm : MapsTo (fun p => 𝕀 (a p)) (a.source ∩ b.source) S := fun p hp =>
    ⟨mem_of_mem_nhds (transitionSet_mem_nhds hp.1 hp.2), mem_range_self _⟩
  have hc : ContinuousOn (fun p => 𝕀 (a p)) (a.source ∩ b.source) :=
    (𝕀).continuous.comp_continuousOn (a.continuousOn.mono inter_subset_left)
  refine (ContinuousLinearMap.continuous_det.comp_continuousOn (hd.comp hc hm)).congr
    fun p hp => ?_
  change (fderivWithin ℝ (transitionMap a b) (range 𝕀) (𝕀 (a p))).det =
    (fderivWithin ℝ (transitionMap a b) S (𝕀 (a p))).det
  rw [hS, inter_comm, fderivWithin_inter (transitionSet_mem_nhds hp.1 hp.2)]

open Classical in
def transitionSign (a b : OpenPartialHomeomorph V (ManifoldHalfSpace (n + 1))) (p : V) : ℤˣ :=
  if 0 < (transitionDerivative a b p).det then 1 else -1

theorem exists_orientationSigns_of_simplyConnected [SimplyConnectedSpace V]
    (a : V → OpenPartialHomeomorph V (ManifoldHalfSpace (n + 1)))
    (ha : ∀ x, a x ∈ IsManifold.maximalAtlas 𝕀 ∞ V) (hx : ∀ x, x ∈ (a x).source)
    (hconn : ∀ x, IsPreconnected (a x).source) :
    ∃ d : V → ℤˣ, ∀ x y p, p ∈ (a x).source → p ∈ (a y).source →
      0 < ((d x : ℤ) : ℝ) * ((d y : ℤ) : ℝ) * (transitionDerivative (a x) (a y) p).det := by
  have hlocal : ∀ x y, ∀ p ∈ (a x).source ∩ (a y).source,
      ∀ᶠ q in 𝓝[(a x).source ∩ (a y).source] p,
        transitionSign (a x) (a y) q = transitionSign (a x) (a y) p := by
    intro x y p hp
    have hc := continuousOn_det_transitionDerivative (ha x) (ha y) p hp
    rcases lt_or_gt_of_ne (det_transitionDerivative_ne_zero (ha x) (ha y) hp.1 hp.2) with h | h
    · filter_upwards [hc.eventually_lt_const h] with q hq
      unfold transitionSign
      rw [ite_eq_right (not_lt.2 hq.le), ite_eq_right (not_lt.2 h.le)]
    · filter_upwards [hc.eventually_const_lt h] with q hq
      unfold transitionSign
      rw [ite_eq_left hq, ite_eq_left h]
  have hsign : ∀ x y p, p ∈ (a x).source → p ∈ (a y).source →
      0 < ((transitionSign (a x) (a y) p : ℤ) : ℝ) * (transitionDerivative (a x) (a y) p).det := by
    intro x y p hpx hpy
    unfold transitionSign
    split_ifs with h
    · simpa using h
    · have := lt_of_le_of_ne (not_lt.1 h) (det_transitionDerivative_ne_zero (ha x) (ha y) hpx hpy)
      simpa using this
  have hmul : ∀ x y z p, p ∈ (a x).source → p ∈ (a y).source → p ∈ (a z).source →
      transitionSign (a y) (a z) p * transitionSign (a x) (a y) p =
        transitionSign (a x) (a z) p := by
    intro x y z p hpx hpy hpz
    have hdet : (transitionDerivative (a x) (a z) p).det =
        (transitionDerivative (a y) (a z) p).det * (transitionDerivative (a x) (a y) p).det := by
      rw [transitionDerivative_comp (ha x) (ha y) (ha z) hpx hpy hpz]
      exact LinearMap.det_comp _ _
    have h₁ := det_transitionDerivative_ne_zero (ha x) (ha y) hpx hpy
    have h₂ := det_transitionDerivative_ne_zero (ha y) (ha z) hpy hpz
    unfold transitionSign
    rw [hdet]
    rcases lt_or_gt_of_ne h₁ with h₁ | h₁ <;> rcases lt_or_gt_of_ne h₂ with h₂ | h₂
    · rw [ite_eq_right (not_lt.2 h₂.le), ite_eq_right (not_lt.2 h₁.le),
        ite_eq_left (mul_pos_of_neg_of_neg h₂ h₁)]
      decide
    · rw [ite_eq_left h₂, ite_eq_right (not_lt.2 h₁.le),
        ite_eq_right (not_lt.2 (mul_neg_of_pos_of_neg h₂ h₁).le), one_mul]
    · rw [ite_eq_right (not_lt.2 h₂.le), ite_eq_left h₁,
        ite_eq_right (not_lt.2 (mul_neg_of_neg_of_pos h₂ h₁).le), mul_one]
    · rw [ite_eq_left h₂, ite_eq_left h₁, ite_eq_left (mul_pos h₂ h₁), one_mul]
  have hself : ∀ x p, p ∈ (a x).source → transitionSign (a x) (a x) p = 1 := by
    intro x p hp
    unfold transitionSign
    rw [transitionDerivative_self (ha x) hp]
    exact ite_eq_left (by
      change 0 < LinearMap.det LinearMap.id
      rw [LinearMap.det_id]
      exact zero_lt_one)
  let core : FiberBundleCore V V ℤˣ :=
    { baseSet := fun x => (a x).source
      isOpen_baseSet := fun x => (a x).open_source
      indexAt := id
      mem_baseSet_at := hx
      coordChange := fun x y p v => transitionSign (a x) (a y) p * v
      coordChange_self := fun x p hp v => by rw [hself x p hp, one_mul]
      continuousOn_coordChange := fun x y => by
        rintro ⟨p, v⟩ ⟨hp, -⟩
        refine (continuousWithinAt_const
          (b := transitionSign (a x) (a y) p * v)).congr_of_eventuallyEq ?_ rfl
        have h₁ : ∀ᶠ q : V × ℤˣ in 𝓝[((a x).source ∩ (a y).source) ×ˢ univ] (p, v),
            transitionSign (a x) (a y) q.1 = transitionSign (a x) (a y) p := by
          rw [nhdsWithin_prod_eq]
          exact (hlocal x y p hp).prod_inl _
        have h₂ : ∀ᶠ q : V × ℤˣ in 𝓝[((a x).source ∩ (a y).source) ×ˢ univ] (p, v), q.2 = v := by
          refine mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
            (t := {v}) ?_)
          exact (isOpen_discrete _).mem_nhds rfl
        filter_upwards [h₁, h₂] with q hq hq'
        rw [hq, hq']
      coordChange_comp := fun x y z p hp v => by
        rw [← mul_assoc, hmul x y z p hp.1.1 hp.1.2 hp.2] }
  have : LocallyPathConnectedSpace (ManifoldHalfSpace (n + 1)) := by
    have h : Convex ℝ {v : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ v i} :=
      fun x hx y hy s t hs ht _ i hi =>
        add_nonneg (mul_nonneg hs (hx i hi)) (mul_nonneg ht (hy i hi))
    exact h.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (ManifoldHalfSpace (n + 1)) V
  have hcov : IsCoveringMap core.proj := FiberBundle.isCoveringMap (F := ℤˣ) (E := core.Fiber)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty V)
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id V) x₀
    (⟨x₀, (1 : ℤˣ)⟩ : core.TotalSpace) rfl
  have hproj : ∀ p, (s p).1 = p := fun p => congrFun hs p
  let ε : V → V → ℤˣ := fun x p => show ℤˣ from (core.localTriv x (s p)).2
  let σ₀ : V → ℤˣ := fun p => show ℤˣ from (s p).2
  have hε : ∀ x p, ε x p = transitionSign (a (s p).1) (a x) (s p).1 * σ₀ p := fun _ _ => rfl
  have hcont : ∀ x, ContinuousOn (ε x) (a x).source := fun x => by
    refine continuous_snd.comp_continuousOn ((core.localTriv x).continuousOn.comp
      s.continuous.continuousOn fun p hp => ?_)
    change (s p) ∈ core.proj ⁻¹' (a x).source
    change (s p).1 ∈ (a x).source
    rwa [hproj]
  have hconst : ∀ x p, p ∈ (a x).source → ε x p = ε x x := fun x p hp =>
    (hconn x).constant (hcont x) hp (hx x)
  have hrel : ∀ x y p, p ∈ (a x).source → p ∈ (a y).source →
      ε y p = transitionSign (a x) (a y) p * ε x p := by
    intro x y p hpx hpy
    rw [hε, hε, hproj, ← mul_assoc, hmul p x y p (hx p) hpx hpy]
  refine ⟨fun x => ε x x, fun x y p hpx hpy => ?_⟩
  have h : transitionSign (a x) (a y) p = ε y y * ε x x := by
    have h := hrel x y p hpx hpy
    rw [hconst x p hpx, hconst y p hpy] at h
    rw [h, mul_assoc, Int.units_mul_self, mul_one]
  have h' := hsign x y p hpx hpy
  rw [h] at h'
  push_cast at h'
  rwa [mul_comm ((ε x x : ℤ) : ℝ)]

end Orientation

def halfSpaceInterior (n : ℕ) :
    OpenPartialHomeomorph (ManifoldHalfSpace (n + 1)) (Fin (n + 1) → ℝ) where
  toFun v := v.1
  invFun v := (manifoldModel (n + 1)).symm v
  source := {v | 0 < v.1 0}
  target := {v | 0 < v 0}
  map_source' _ h := h
  map_target' v h := by
    change 0 < (if (0 : Fin (n + 1)).val = 0 then max (v 0) 0 else v 0)
    rw [ite_eq_left (show (0 : Fin (n + 1)).val = 0 from rfl)]
    exact lt_max_of_lt_left h
  left_inv' v _ := (manifoldModel (n + 1)).left_inv v
  right_inv' v h := by
    funext i
    change (if i.val = 0 then max (v i) 0 else v i) = v i
    split_ifs with hi
    · obtain rfl : i = 0 := Fin.ext hi
      exact max_eq_left (le_of_lt h)
    · rfl
  open_source := isOpen_lt continuous_const
    ((continuous_apply (0 : Fin (n + 1))).comp continuous_subtype_val)
  open_target := isOpen_lt continuous_const (continuous_apply (0 : Fin (n + 1)))
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := (manifoldModel (n + 1)).continuous_symm.continuousOn

def signFlip (n : ℕ) (d : ℤˣ) : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v i => (if i = 1 then ((d : ℤ) : ℝ) else 1) * v i
      map_add' := fun u v => funext fun i => mul_add _ _ _
      map_smul' := fun r v => funext fun i => mul_left_comm _ _ _
      invFun := fun v i => (if i = 1 then ((d : ℤ) : ℝ) else 1) * v i
      left_inv := fun v => funext fun i => by
        have h : ((d : ℤ) : ℝ) * ((d : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or d with rfl | rfl <;> norm_num
        change _ * (_ * v i) = v i
        split_ifs
        · rw [← mul_assoc, h, one_mul]
        · rw [one_mul, one_mul]
      right_inv := fun v => funext fun i => by
        have h : ((d : ℤ) : ℝ) * ((d : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or d with rfl | rfl <;> norm_num
        change _ * (_ * v i) = v i
        split_ifs
        · rw [← mul_assoc, h, one_mul]
        · rw [one_mul, one_mul] }

theorem det_signFlip (d : ℤˣ) :
    (signFlip n d : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).det = ((d : ℤ) : ℝ) := by
  have h : LinearMap.toMatrix' (signFlip n d).toLinearEquiv.toLinearMap =
      Matrix.diagonal fun i => if i = 1 then ((d : ℤ) : ℝ) else 1 := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change (if i = 1 then ((d : ℤ) : ℝ) else 1) * (Pi.single j (1 : ℝ) : Fin (n + 2) → ℝ) i = _
    rw [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same, mul_one, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne hij, mul_zero, ite_eq_right hij]
  change LinearMap.det (signFlip n d).toLinearEquiv.toLinearMap = _
  rw [← LinearMap.det_toMatrix', h, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ
    (1 : Fin (n + 2)) fun _ => ((d : ℤ) : ℝ)]
  exact ite_eq_left (Finset.mem_univ _)

theorem exists_preconnected_chart {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) V] [IsManifold (manifoldModel (n + 1)) ∞ V]
    (x : V) :
    ∃ a ∈ IsManifold.maximalAtlas (manifoldModel (n + 1)) ∞ V,
      x ∈ a.source ∧ IsPreconnected a.source ∧ a x = chartAt (ManifoldHalfSpace (n + 1)) x x := by
  set e := chartAt (ManifoldHalfSpace (n + 1)) x with he
  set v₀ := e x with hv₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target v₀ (mem_chart_target _ x)
  have ho : IsOpen (e.source ∩ e ⁻¹' Metric.ball v₀ r) :=
    e.isOpen_inter_preimage Metric.isOpen_ball
  have hs : (e.restr (e.source ∩ e ⁻¹' Metric.ball v₀ r)).source =
      e.symm '' Metric.ball v₀ r := by
    rw [e.restr_source' _ ho, ← Set.inter_assoc, Set.inter_self,
      e.symm_image_eq_source_inter_preimage hball]
  have hpre : IsPreconnected (Metric.ball v₀ r) := by
    have hc : Convex ℝ (Metric.ball v₀.1 r ∩
        {v : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ v i}) :=
      (convex_ball _ _).inter fun x hx y hy s t hs ht _ i hi =>
        add_nonneg (mul_nonneg hs (hx i hi)) (mul_nonneg ht (hy i hi))
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have himage : Subtype.val '' Metric.ball v₀ r = Metric.ball v₀.1 r ∩
        {v : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ v i} := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hw, w.2⟩
      · rintro ⟨hv, hv'⟩
        exact ⟨⟨v, hv'⟩, hv, rfl⟩
    exact (congrArg IsPreconnected himage).mpr hc.isPreconnected
  refine ⟨e.restr (e.source ∩ e ⁻¹' Metric.ball v₀ r), ?_, ?_, ?_, rfl⟩
  · exact restr_mem_maximalAtlas (contDiffGroupoid ∞ (manifoldModel (n + 1)))
      (IsManifold.chart_mem_maximalAtlas x) ho
  · rw [hs]
    exact ⟨v₀, Metric.mem_ball_self hr, e.left_inv (mem_chart_source _ x)⟩
  · rw [hs]
    exact hpre.image _ (e.continuousOn_symm.mono hball)

theorem exists_positivelyOriented_interior {V : Type u} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (n + 2)) V] [IsManifold (manifoldModel (n + 2)) ∞ V]
    [SimplyConnectedSpace V] {Y : Type} [TopologicalSpace Y] [T2Space Y] (g : Y ≃ₜ V)
    (Ω : Opens Y) (hΩ : ∀ y, y ∈ Ω ↔ (manifoldModel (n + 2)).IsInteriorPoint (g y)) :
    ∃ _ : ChartedSpace (Fin (n + 2) → ℝ) Ω, PositivelyOriented (n + 2) Ω := by
  have hex := fun x : V => exists_preconnected_chart (n := n + 1) x
  choose a ha hx hconn hval using hex
  obtain ⟨d, hd⟩ := exists_orientationSigns_of_simplyConnected a ha hx hconn
  have hpos : ∀ y : Ω, 0 < (a (g y.1) (g y.1)).1 0 := by
    intro y
    rw [hval]
    have h : extChartAt (manifoldModel (n + 2)) (g y.1) (g y.1) ∈
        interior (range (manifoldModel (n + 2))) := (hΩ y.1).1 y.2
    rw [range_manifoldModel (n + 1), interior_closedHalfSpace] at h
    exact h
  let E : Ω → OpenPartialHomeomorph Ω (Fin (n + 2) → ℝ) := fun y =>
    (((Ω.openPartialHomeomorphSubtypeCoe ⟨y⟩).trans g.toOpenPartialHomeomorph).trans
      ((a (g y.1)).trans (halfSpaceInterior (n + 1)))).trans
        (signFlip n (d (g y.1))).toHomeomorph.toOpenPartialHomeomorph
  have hsource : ∀ (y : Ω) (p : Ω), p ∈ (E y).source ↔
      g p.1 ∈ (a (g y.1)).source ∧ 0 < (a (g y.1) (g p.1)).1 0 := by
    intro y p
    refine ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩, fun h => ⟨⟨⟨mem_univ _, mem_univ _⟩, h.1, h.2⟩,
      mem_univ _⟩⟩
  let cs : ChartedSpace (Fin (n + 2) → ℝ) Ω :=
    { atlas := range E
      chartAt := E
      mem_chart_source := fun y => (hsource y y).2 ⟨hx _, hpos y⟩
      chart_mem_atlas := fun y => mem_range_self y }
  refine ⟨cs, ?_⟩
  rintro e ⟨y, rfl⟩ e' ⟨y', rfl⟩ z hz
  set p := (E y).symm z with hp
  have hzt : z ∈ (E y).target := hz.1
  have hpy : p ∈ (E y).source := (E y).map_target hzt
  have hpy' : p ∈ (E y').source := hz.2
  have hzp : E y p = z := (E y).right_inv hzt
  set A := a (g y.1) with hA
  set B := a (g y'.1) with hB
  set s := d (g y.1) with hs
  set t := d (g y'.1) with ht
  have h₁ := (hsource y p).1 hpy
  have h₂ := (hsource y' p).1 hpy'
  have hflip : ∀ (s : ℤˣ) v, (signFlip n s).symm v = signFlip n s v := fun _ _ => rfl
  have hflip2 : ∀ (s : ℤˣ) v, signFlip n s (signFlip n s v) = v := fun s v => by
    have h := (signFlip n s).symm_apply_apply v
    rwa [hflip] at h
  have hz' : signFlip n s z = (manifoldModel (n + 2)) (A (g p.1)) := by
    rw [← hzp]
    change signFlip n s (signFlip n s (A (g p.1)).1) = _
    rw [hflip2]
    rfl
  have hint : range (manifoldModel (n + 2)) ∈ 𝓝 ((manifoldModel (n + 2)) (A (g p.1))) := by
    rw [range_manifoldModel (n + 1)]
    refine Filter.mem_of_superset ((isOpen_lt continuous_const
      (continuous_apply (0 : Fin (n + 2)))).mem_nhds h₁.2) fun v hv => ?_
    exact le_of_lt (show (0 : ℝ) < v 0 from hv)
  have hderiv : HasFDerivAt (transitionMap A B) (transitionDerivative A B (g p.1))
      ((manifoldModel (n + 2)) (A (g p.1))) :=
    (hasFDerivWithinAt_transitionMap (ha _) (ha _) h₁.1 h₂.1).hasFDerivAt hint
  rw [← hz'] at hderiv
  have hcomp := ((signFlip n t : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).hasFDerivAt.comp z
    (hderiv.comp z (signFlip n s : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).hasFDerivAt))
  have heq : ((E y).symm.trans (E y')) =ᶠ[𝓝 z]
      (signFlip n t ∘ transitionMap A B ∘ signFlip n s) := by
    have hmem : ((E y).symm.trans (E y')).source ∈ 𝓝 z :=
      ((E y).symm.trans (E y')).open_source.mem_nhds hz
    filter_upwards [hmem] with w hw
    have hwt : w ∈ (E y).target := hw.1
    set q := (E y).symm w with hq
    have hqy : q ∈ (E y).source := (E y).map_target hwt
    have h := (hsource y q).1 hqy
    have hw' : signFlip n s w = (manifoldModel (n + 2)) (A (g q.1)) := by
      have e : E y q = w := (E y).right_inv hwt
      rw [← e]
      change signFlip n s (signFlip n s (A (g q.1)).1) = _
      rw [hflip2]
      rfl
    change E y' q = signFlip n t (transitionMap A B (signFlip n s w))
    rw [hw', transitionMap_apply h.1]
    rfl
  have hfd := (hcomp.congr_of_eventuallyEq heq).fderiv
  rw [hfd]
  change 0 < LinearMap.det ((signFlip n t : (Fin (n + 2) → ℝ) →L[ℝ] _).toLinearMap.comp
    ((transitionDerivative A B (g p.1)).toLinearMap.comp
      (signFlip n s : (Fin (n + 2) → ℝ) →L[ℝ] _).toLinearMap))
  rw [LinearMap.det_comp, LinearMap.det_comp]
  have e₁ := det_signFlip (n := n) t
  have e₂ := det_signFlip (n := n) s
  change LinearMap.det (signFlip n t : (Fin (n + 2) → ℝ) →L[ℝ] _).toLinearMap = _ at e₁
  change LinearMap.det (signFlip n s : (Fin (n + 2) → ℝ) →L[ℝ] _).toLinearMap = _ at e₂
  rw [e₁, e₂]
  have h := hd (g y.1) (g y'.1) (g p.1) h₁.1 h₂.1
  change 0 < ((t : ℤ) : ℝ) * ((transitionDerivative A B (g p.1)).det * ((s : ℤ) : ℝ))
  rw [show ((t : ℤ) : ℝ) * ((transitionDerivative A B (g p.1)).det * ((s : ℤ) : ℝ)) =
    ((s : ℤ) : ℝ) * ((t : ℤ) : ℝ) * (transitionDerivative A B (g p.1)).det by ring]
  exact h

theorem isLocalGenerator_push_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) (m : ℕ) (x : X) (z : Chains ℤ X m) (h : IsLocalGenerator m x z) :
    IsLocalGenerator m (g x) (push ℤ (g : C(X, Y)) m z) := by
  obtain ⟨hz, e, he⟩ := h
  have hmaps : MapsTo (g : C(X, Y)) ({x}ᶜ : Set X) ({g x}ᶜ : Set Y) :=
    fun y hy h => hy (g.injective h)
  have hmaps' : MapsTo (g.symm : C(Y, X)) ({g x}ᶜ : Set Y) ({x}ᶜ : Set X) := fun y hy h => by
    refine hy ?_
    have := congrArg g (show g.symm y = x from h)
    rwa [g.apply_symm_apply] at this
  set F := Relative.inducedMap ℤ ({x}ᶜ : Set X) ({g x}ᶜ : Set Y) (g : C(X, Y)) hmaps with hF
  set G := Relative.inducedMap ℤ ({g x}ᶜ : Set Y) ({x}ᶜ : Set X) (g.symm : C(Y, X)) hmaps'
    with hG
  have hGF : ∀ a, G.homologyMap m (F.homologyMap m a) = a := fun a => by
    obtain ⟨c, hc, rfl⟩ := (Relative.complex ℤ ({x}ᶜ : Set X)).exists_representative m a
    obtain ⟨w, rfl⟩ := (supportedComplex ℤ ({x}ᶜ : Set X)).shortExact.surjective m c
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    refine congrArg _ (Subtype.ext ?_)
    refine congrArg ((supportedComplex ℤ ({x}ᶜ : Set X)).projection.f m)
      ((push_comp ℤ (g : C(X, Y)) (g.symm : C(Y, X)) m w).trans ?_)
    rw [show (g.symm : C(Y, X)).comp (g : C(X, Y)) = ContinuousMap.id X from
      ContinuousMap.ext g.symm_apply_apply]
    exact push_id ℤ m w
  have hFG : ∀ a, F.homologyMap m (G.homologyMap m a) = a := fun a => by
    obtain ⟨c, hc, rfl⟩ := (Relative.complex ℤ ({g x}ᶜ : Set Y)).exists_representative m a
    obtain ⟨w, rfl⟩ := (supportedComplex ℤ ({g x}ᶜ : Set Y)).shortExact.surjective m c
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    refine congrArg _ (Subtype.ext ?_)
    refine congrArg ((supportedComplex ℤ ({g x}ᶜ : Set Y)).projection.f m)
      ((push_comp ℤ (g.symm : C(Y, X)) (g : C(X, Y)) m w).trans ?_)
    rw [show (g : C(X, Y)).comp (g.symm : C(Y, X)) = ContinuousMap.id Y from
      ContinuousMap.ext g.apply_symm_apply]
    exact push_id ℤ m w
  let Φ : Relative.Homology ℤ ({x}ᶜ : Set X) m ≃ₗ[ℤ] Relative.Homology ℤ ({g x}ᶜ : Set Y) m :=
    { F.homologyMap m with
      invFun := G.homologyMap m
      left_inv := hGF
      right_inv := hFG }
  have hc : (supportedComplex ℤ ({g x}ᶜ : Set Y)).projection.f m (push ℤ (g : C(X, Y)) m z) =
      F.f m ((supportedComplex ℤ ({x}ᶜ : Set X)).projection.f m z) := rfl
  have hz' : (supportedComplex ℤ ({g x}ᶜ : Set Y)).projection.f m (push ℤ (g : C(X, Y)) m z) ∈
      (Relative.complex ℤ ({g x}ᶜ : Set Y)).cycles m := hc ▸ F.maps_cycles hz
  refine ⟨hz', Φ.symm.trans e, ?_⟩
  have hclass : (Relative.complex ℤ ({g x}ᶜ : Set Y)).cycleClass _ hz' =
      Φ ((Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass _ hz) := rfl
  rw [hclass, LinearEquiv.trans_apply, Φ.symm_apply_apply]
  exact he

theorem exists_relativeFundamentalChain {V : CompactManifold.{u} (manifoldModel (n + 2))}
    {B : CompactManifold.{u} (closedModel (n + 1))} [Nonempty B] (β : BoundaryParametrization B V)
    [SimplyConnectedSpace V] :
    ∃ z : Chains ℤ V (n + 2), LefschetzDuality.IsFundamentalChain (range β.toFun) (n + 1) z := by
  have : Nonempty V := ⟨β (Classical.arbitrary B)⟩
  have := small_of_secondCountable V
  let Y := Shrink.{0} V
  let : TopologicalSpace Y := TopologicalSpace.induced (equivShrink V).symm inferInstance
  let g : Y ≃ₜ V := (equivShrink V).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space Y := g.symm.t2Space
  have : CompactSpace Y := g.symm.compactSpace
  have hβ : Continuous β.toFun := β.isSmoothEmbedding.isEmbedding.continuous
  let A : Set Y := g ⁻¹' range β.toFun
  have hA : IsClosed A := (isCompact_range hβ).isClosed.preimage g.continuous
  let Ω : Opens Y := ⟨Aᶜ, hA.isOpen_compl⟩
  have hΩ : ∀ y, y ∈ Ω ↔ (manifoldModel (n + 2)).IsInteriorPoint (g y) := fun y => by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    refine not_congr ?_
    change g y ∈ range β.toFun ↔ g y ∈ (manifoldModel (n + 2)).boundary V
    rw [β.range_eq]
  obtain ⟨cs, hpos⟩ := exists_positivelyOriented_interior g Ω hΩ
  obtain ⟨c, hc, hc0⟩ := exists_collar β.isSmoothEmbedding β.range_eq.le
  have hAB : ∀ a : A, g a.1 ∈ range β.toFun := fun a => a.2
  let ψ : B ≃ₜ range β.toFun := β.isSmoothEmbedding.isEmbedding.toHomeomorph
  let α : A ≃ₜ B := (g.sets (s := A) (t := range β.toFun) rfl).trans ψ.symm
  have hα : ∀ a : A, β (α a) = g a.1 := fun a => by
    change (ψ (ψ.symm ⟨g a.1, a.2⟩)).1 = _
    rw [ψ.apply_symm_apply]
  have htime : ∀ t : unitInterval, (halfLine t.1 t.2.1).1 0 = t.1 := fun t => rfl
  let κ : A × unitInterval → Y := fun p => g.symm (c (α p.1, halfLine p.2.1 p.2.2.1))
  have hhalf : Continuous fun t : unitInterval => halfLine t.1 t.2.1 := by
    refine Continuous.subtype_mk ?_ _
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_subtype_val)
  have hκ : Continuous κ := g.symm.continuous.comp
    (hc.isOpenEmbedding.continuous.comp ((α.continuous.comp continuous_fst).prodMk
      (hhalf.comp continuous_snd)))
  have hκinj : Injective κ := by
    intro p q h
    have h' := hc.isOpenEmbedding.injective (g.symm.injective h)
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
    refine Prod.ext (α.injective h₁) (Subtype.ext ?_)
    exact congrArg (fun v : EuclideanHalfSpace 1 => v.1 0) h₂
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  let K : ManifoldCollar (TopCat.of Y) A :=
    { carrier := range κ
      closed_carrier := (isCompact_range hκ).isClosed
      chart := (hκ.isClosedEmbedding hκinj).isEmbedding.toHomeomorph
      zero_apply := fun a => by
        change g.symm (c (α a, halfLine 0 le_rfl)) = a.1
        rw [hc0, hα, g.symm_apply_apply]
      open_initial := by
        have himage : (Subtype.val ∘ (hκ.isClosedEmbedding hκinj).isEmbedding.toHomeomorph) ''
            {p : A × unitInterval | (p.2 : ℝ) < 1} =
            g.symm '' (c '' (univ ×ˢ {v : EuclideanHalfSpace 1 | v.1 0 < 1})) := by
          ext y
          constructor
          · rintro ⟨p, hp, rfl⟩
            exact ⟨_, ⟨(α p.1, halfLine p.2.1 p.2.2.1), ⟨mem_univ _, hp⟩, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨⟨b, v⟩, ⟨-, hv⟩, rfl⟩, rfl⟩
            have h0 : 0 ≤ v.1 0 := v.2
            refine ⟨(α.symm b, ⟨v.1 0, h0, le_of_lt hv⟩), hv, ?_⟩
            change g.symm (c (α (α.symm b), halfLine (v.1 0) h0)) = _
            rw [α.apply_symm_apply, halfLine_coordinate]
        rw [himage]
        refine g.symm.isOpenMap _ (hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod ?_))
        exact isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
          continuous_subtype_val) continuous_const }
  let : ChartedSpace (Fin (n + 1 + 1) → ℝ) (↥(Aᶜ) : Type) := cs
  obtain ⟨D, -⟩ := K.exists_collaredFundamentalCycle hA (n + 1) hpos
  refine ⟨push ℤ (g : C(Y, V)) (n + 2) D.chain, ?_, fun x hx => ?_⟩
  · have h : Chains.boundary ℤ (n + 1) D.chain ∈ supportedIn ℤ A (n + 1) := by
      rw [D.edge_eq]
      exact push_inclusion_mem ℤ A _
    rw [← push_boundary]
    exact push_supportedIn ℤ (g : C(Y, V)) (fun y hy => hy) _ h
  · have hy : g.symm x ∉ A := fun h => hx (by
      change g (g.symm x) ∈ range β.toFun at h
      rwa [g.apply_symm_apply] at h)
    obtain ⟨e, he⟩ := D.localOrientation (g.symm x) hy
    have hgen : IsLocalGenerator (n + 2) (g.symm x) D.chain :=
      ⟨(supportedComplex ℤ ({g.symm x}ᶜ : Set Y)).projection_mem_cycles.mpr
        (ManifoldCollar.integralRelativeChainClass_cycle D.chain D.edge D.edge_eq _ hy), e, he⟩
    have h := isLocalGenerator_push_homeomorph g (n + 2) (g.symm x) D.chain hgen
    rwa [g.apply_symm_apply] at h

end Novikov.HomotopySphere.EvenSurgery
