module

public import Novikov.SmoothStructure.Handle.Inverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

open Set Function Topology Filter Metric
open scoped Manifold ContDiff NNReal

namespace Novikov.Collaring

variable {p : ℕ}

def halfSpace (p : ℕ) : Set (Fin p → ℝ) := {v | ∀ i : Fin p, i.val = 0 → 0 ≤ v i}

theorem range_manifoldModel_eq (p : ℕ) : range (manifoldModel p) = halfSpace p := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact w.2
  · intro h
    exact ⟨⟨v, h⟩, rfl⟩

theorem convex_halfSpace (p : ℕ) : Convex ℝ (halfSpace p) := fun _ hu _ hv _ _ ha hb _ i hi =>
  add_nonneg (mul_nonneg ha (hu i hi)) (mul_nonneg hb (hv i hi))

theorem isClosed_halfSpace (p : ℕ) : IsClosed (halfSpace p) := by
  have e : halfSpace p = ⋂ i : Fin p, ⋂ (_ : i.val = 0), {v : Fin p → ℝ | 0 ≤ v i} := by
    ext v
    simp [halfSpace]
  rw [e]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_apply i)

def clamp (v : Fin p → ℝ) : Fin p → ℝ := fun i => if i.val = 0 then max (v i) 0 else v i

theorem clamp_mem (v : Fin p → ℝ) : clamp v ∈ halfSpace p := fun i hi => by simp [clamp, hi]

theorem clamp_eq_self {v : Fin p → ℝ} (h : v ∈ halfSpace p) : clamp v = v := funext fun i => by
  unfold clamp
  split_ifs with hi
  exacts [max_eq_left (h i hi), rfl]

theorem dist_clamp_le (v w : Fin p → ℝ) : dist (clamp v) (clamp w) ≤ dist v w := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => le_trans ?_ (dist_le_pi_dist v w i)
  unfold clamp
  split_ifs
  · rw [Real.dist_eq, Real.dist_eq]
    exact abs_max_sub_max_le_abs _ _ _
  · exact le_rfl

def box (v₀ : Fin p → ℝ) (ρ : ℝ) : Set (Fin p → ℝ) := closedBall v₀ ρ ∩ halfSpace p

def openBox (v₀ : Fin p → ℝ) (ρ : ℝ) : Set (Fin p → ℝ) := ball v₀ ρ ∩ halfSpace p

theorem isCompact_box (v₀ : Fin p → ℝ) (ρ : ℝ) : IsCompact (box v₀ ρ) :=
  (isCompact_closedBall _ _).inter_right (isClosed_halfSpace p)

theorem convex_box (v₀ : Fin p → ℝ) (ρ : ℝ) : Convex ℝ (box v₀ ρ) :=
  (convex_closedBall _ _).inter (convex_halfSpace p)

theorem uniqueDiffOn_openBox (v₀ : Fin p → ℝ) (ρ : ℝ) : UniqueDiffOn ℝ (openBox v₀ ρ) := by
  have h : UniqueDiffOn ℝ (halfSpace p) := by
    rw [← range_manifoldModel_eq]
    exact (manifoldModel p).uniqueDiffOn
  rw [openBox, inter_comm]
  exact h.inter isOpen_ball

theorem openBox_subset_box (v₀ : Fin p → ℝ) (ρ : ℝ) : openBox v₀ ρ ⊆ box v₀ ρ :=
  inter_subset_inter_left _ ball_subset_closedBall

structure NearIdentity (v₀ : Fin p → ℝ) (ρ : ℝ) (H : (Fin p → ℝ) → (Fin p → ℝ)) : Prop where
  lipschitz : ∀ u ∈ box v₀ (4 * ρ), ∀ v ∈ box v₀ (4 * ρ),
    dist (H u - u) (H v - v) ≤ 1 / 2 * dist u v
  close : ∀ v ∈ box v₀ (4 * ρ), dist (H v) v ≤ ρ / 4
  mapsTo : ∀ v ∈ box v₀ (4 * ρ), H v ∈ halfSpace p
  boundary : ∀ v ∈ box v₀ (4 * ρ), ∀ i : Fin p, i.val = 0 → v i = 0 → H v i = 0

namespace NearIdentity

variable {v₀ : Fin p → ℝ} {ρ : ℝ} {H : (Fin p → ℝ) → (Fin p → ℝ)}

theorem antilipschitz (h : NearIdentity v₀ ρ H) {u v : Fin p → ℝ} (hu : u ∈ box v₀ (4 * ρ))
    (hv : v ∈ box v₀ (4 * ρ)) : dist u v ≤ 2 * dist (H u) (H v) := by
  have h1 := h.lipschitz u hu v hv
  have h2 : dist u v ≤ dist (H u) (H v) + dist (H u - u) (H v - v) := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have e : u - v = (H u - H v) - ((H u - u) - (H v - v)) := by abel
    rw [e]
    exact norm_sub_le _ _
  linarith

theorem injOn (h : NearIdentity v₀ ρ H) : InjOn H (box v₀ (4 * ρ)) := fun u hu v hv e => by
  have := h.antilipschitz hu hv
  rw [e, dist_self, mul_zero] at this
  exact dist_le_zero.1 this

theorem exists_eq (h : NearIdentity v₀ ρ H) (hρ : 0 < ρ) (hv₀ : v₀ ∈ halfSpace p)
    {w : Fin p → ℝ} (hw : w ∈ box v₀ (3 * ρ)) : ∃ u ∈ box v₀ (4 * ρ), H u = w := by
  set B := box v₀ (4 * ρ) with hB
  let T : (Fin p → ℝ) → (Fin p → ℝ) := fun u => clamp (u + w - H u)
  have hm : MapsTo T B B := by
    intro u hu
    refine ⟨mem_closedBall.2 ?_, clamp_mem _⟩
    have h1 := dist_clamp_le (u + w - H u) v₀
    rw [clamp_eq_self hv₀] at h1
    have h2 : dist (u + w - H u) v₀ ≤ dist (u + w - H u) w + dist w v₀ := dist_triangle _ _ _
    have h3 : dist (u + w - H u) w = dist (H u) u := by
      rw [dist_eq_norm, dist_comm, dist_eq_norm]
      congr 1
      abel
    have h4 := h.close u hu
    have h5 := mem_closedBall.1 hw.1
    change dist (clamp (u + w - H u)) v₀ ≤ 4 * ρ
    linarith
  have hc : ContractingWith (1 / 2) (hm.restrict T B B) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    change dist (clamp (a.1 + w - H a.1)) (clamp (b.1 + w - H b.1)) ≤ _
    refine (dist_clamp_le _ _).trans ?_
    have e : dist (a.1 + w - H a.1) (b.1 + w - H b.1) = dist (H a.1 - a.1) (H b.1 - b.1) := by
      rw [dist_eq_norm, dist_comm (H a.1 - a.1), dist_eq_norm]
      congr 1
      abel
    rw [e]
    exact (h.lipschitz a.1 a.2 b.1 b.2).trans_eq (by norm_num [Subtype.dist_eq])
  have h0 : v₀ ∈ B := ⟨mem_closedBall_self (by positivity), hv₀⟩
  obtain ⟨u, hu, hfix, -⟩ := hc.exists_fixedPoint' (isCompact_box v₀ (4 * ρ)).isComplete hm h0
    (edist_ne_top _ _)
  refine ⟨u, hu, funext fun i => ?_⟩
  have e : clamp (u + w - H u) i = u i := congrFun hfix i
  unfold clamp at e
  split_ifs at e with hi
  · rcases (hu.2 i hi).lt_or_eq' with hpos | hzero
    · rcases le_total ((u + w - H u) i) 0 with hle | hle
      · rw [max_eq_right hle] at e
        exact (hpos.ne e).elim
      · rw [max_eq_left hle] at e
        simp only [Pi.sub_apply, Pi.add_apply] at e
        linarith
    · have h1 := h.boundary u hu i hi hzero
      have h2 := hw.2 i hi
      rw [hzero] at e
      have h3 := le_max_left ((u + w - H u) i) 0
      rw [e] at h3
      simp only [Pi.sub_apply, Pi.add_apply] at h3
      linarith
  · simp only [Pi.sub_apply, Pi.add_apply] at e
    linarith

theorem isInvertible_fderivWithin (h : NearIdentity v₀ ρ H) {v : Fin p → ℝ}
    (hv : v ∈ openBox v₀ (4 * ρ)) {A : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)}
    (hA : HasFDerivWithinAt H A (openBox v₀ (4 * ρ)) v) : Injective A := by
  have hd : HasFDerivWithinAt (fun u => H u - u) (A - ContinuousLinearMap.id ℝ _)
      (openBox v₀ (4 * ρ)) v := hA.sub (hasFDerivWithinAt_id _ _)
  have hl : LipschitzOnWith (1 / 2) (fun u => H u - u) (openBox v₀ (4 * ρ)) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb =>
      (h.lipschitz a (openBox_subset_box _ _ ha) b (openBox_subset_box _ _ hb)).trans_eq
        (by norm_num)
  have half : ∀ a ∈ halfSpace p, ‖(A - ContinuousLinearMap.id ℝ (Fin p → ℝ)) a‖
      ≤ 1 / 2 * ‖a‖ := by
    intro a ha
    have mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), v + t • a ∈ openBox v₀ (4 * ρ) := by
      have c : Continuous fun t : ℝ => v + t • a := by fun_prop
      have hb : ∀ᶠ t in 𝓝 (0 : ℝ), v + t • a ∈ ball v₀ (4 * ρ) :=
        c.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by simpa using hv.1))
      filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      refine ⟨ht, fun i hi => ?_⟩
      exact add_nonneg (hv.2 i hi) (mul_nonneg (le_of_lt ht0) (ha i hi))
    have line : HasDerivWithinAt (fun t : ℝ => v + t • a) a
        {t | 0 ≤ t ∧ v + t • a ∈ openBox v₀ (4 * ρ)} 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add v).hasDerivWithinAt
    have hd0 : HasFDerivWithinAt (fun u => H u - u) (A - ContinuousLinearMap.id ℝ _)
        (openBox v₀ (4 * ρ)) (v + (0 : ℝ) • a) := by simpa using hd
    have comp := hd0.comp_hasDerivWithinAt (0 : ℝ) line fun t ht => ht.2
    rw [hasDerivWithinAt_iff_tendsto_slope] at comp
    have le : 𝓝[>] (0 : ℝ) ≤ 𝓝[{t | 0 ≤ t ∧ v + t • a ∈ openBox v₀ (4 * ρ)} \ {0}] 0 := by
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
      filter_upwards [mem, self_mem_nhdsWithin] with t ht ht0
      exact ⟨⟨le_of_lt ht0, ht⟩, ne_of_gt ht0⟩
    refine le_of_tendsto (comp.mono_left le).norm ?_
    filter_upwards [mem, self_mem_nhdsWithin] with t ht ht0
    have hl := h.lipschitz (v + t • a) (openBox_subset_box _ _ ht) v (openBox_subset_box _ _ hv)
    have hd1 : dist (v + t • a) v = t * ‖a‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht0)]
    rw [hd1, dist_eq_norm] at hl
    rw [slope_def_module]
    simp only [comp_apply, zero_smul, add_zero, sub_zero]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_of_lt ht0),
      inv_mul_le_iff₀ (show (0 : ℝ) < t from ht0)]
    linarith
  have hn : ∀ a : Fin p → ℝ, ‖(A - ContinuousLinearMap.id ℝ (Fin p → ℝ)) a‖ ≤ 1 / 2 * ‖a‖ := by
    intro a
    by_cases ha : a ∈ halfSpace p
    · exact half a ha
    · have : -a ∈ halfSpace p := by
        intro i hi
        obtain ⟨j, hj⟩ := not_forall.1 ha
        obtain ⟨hj0, hj⟩ := Classical.not_imp.1 hj
        obtain rfl : i = j := Fin.ext (hi.trans hj0.symm)
        exact neg_nonneg.2 (le_of_lt (not_le.1 hj))
      have := half (-a) this
      rwa [map_neg, norm_neg, norm_neg] at this
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have h1 := hn a
  have e : (A - ContinuousLinearMap.id ℝ (Fin p → ℝ)) a = -a := by
    simp [ha]
  rw [e, norm_neg] at h1
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg a])

end NearIdentity

theorem exists_inverse_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {S : Set P} (hS : UniqueDiffOn ℝ S) {v₀ : Fin p → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hv₀ : v₀ ∈ halfSpace p) {H : P × (Fin p → ℝ) → (Fin p → ℝ)}
    (hH : ContDiffOn ℝ ∞ H (S ×ˢ box v₀ (4 * ρ)))
    (hn : ∀ π ∈ S, NearIdentity v₀ ρ fun v => H (π, v)) :
    ∃ g : P × (Fin p → ℝ) → (Fin p → ℝ),
      ContDiffOn ℝ ∞ g (S ×ˢ openBox v₀ (3 * ρ)) ∧
      (∀ π ∈ S, ∀ w ∈ box v₀ (3 * ρ), g (π, w) ∈ box v₀ (4 * ρ) ∧ H (π, g (π, w)) = w) ∧
      ∀ π ∈ S, ∀ u ∈ box v₀ (4 * ρ), H (π, u) ∈ box v₀ (3 * ρ) → g (π, H (π, u)) = u := by
  classical
  let g : P × (Fin p → ℝ) → (Fin p → ℝ) := fun z =>
    if h : ∃ u ∈ box v₀ (4 * ρ), H (z.1, u) = z.2 then h.choose else v₀
  have hg : ∀ π ∈ S, ∀ w ∈ box v₀ (3 * ρ), g (π, w) ∈ box v₀ (4 * ρ) ∧ H (π, g (π, w)) = w := by
    intro π hπ w hw
    have h := (hn π hπ).exists_eq hρ hv₀ hw
    simp only [g, dite_eq_left h]
    exact h.choose_spec
  have uniq : ∀ π ∈ S, ∀ u ∈ box v₀ (4 * ρ), H (π, u) ∈ box v₀ (3 * ρ) →
      g (π, H (π, u)) = u := fun π hπ u hu hw =>
    (hn π hπ).injOn (hg π hπ _ hw).1 hu (hg π hπ _ hw).2
  refine ⟨g, ?_, hg, uniq⟩
  set T : Set (P × (Fin p → ℝ)) := S ×ˢ openBox v₀ (3 * ρ) with hT
  have sub3 : openBox v₀ (3 * ρ) ⊆ box v₀ (3 * ρ) := openBox_subset_box _ _
  have gc : ContinuousOn g T := by
    intro z hz
    have hz' := hg z.1 hz.1 z.2 (sub3 hz.2)
    have hc : ContinuousOn (fun y : P × (Fin p → ℝ) => H (y.1, g z)) (Prod.fst ⁻¹' S) :=
      hH.continuousOn.comp (by fun_prop) fun y hy => ⟨hy, hz'.1⟩
    have h1 : Tendsto (fun y => H (y.1, g z)) (𝓝[T] z) (𝓝 z.2) := by
      have := ((hc z hz.1).mono (show T ⊆ Prod.fst ⁻¹' S from fun y hy => hy.1)).tendsto
      rwa [show H (z.1, g z) = z.2 from hz'.2] at this
    have h2 : Tendsto (fun y => dist y.2 (H (y.1, g z))) (𝓝[T] z) (𝓝 0) := by
      have := (continuous_snd.continuousAt.continuousWithinAt (s := T) (x := z)).tendsto.dist h1
      rwa [dist_self] at this
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ?_ (by simpa using h2.const_mul 2))
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' := hg y.1 hy.1 y.2 (sub3 hy.2)
    have := (hn y.1 hy.1).antilipschitz hy'.1 hz'.1
    rwa [show H (y.1, g (y.1, y.2)) = y.2 from hy'.2] at this
  have box4 : openBox v₀ (4 * ρ) ⊆ box v₀ (4 * ρ) := openBox_subset_box _ _
  have gopen : ∀ z ∈ T, g z ∈ openBox v₀ (4 * ρ) := by
    intro z hz
    have hz' := hg z.1 hz.1 z.2 (sub3 hz.2)
    refine ⟨mem_ball.2 ?_, hz'.1.2⟩
    have h1 := (hn z.1 hz.1).close (g z) hz'.1
    rw [show H (z.1, g z) = z.2 from hz'.2, dist_comm] at h1
    have h2 := mem_ball.1 hz.2.1
    have := dist_triangle (g z) z.2 v₀
    linarith
  let F : P × (Fin p → ℝ) → P × (Fin p → ℝ) := fun z => (z.1, H z)
  let G : P × (Fin p → ℝ) → P × (Fin p → ℝ) := fun z => (z.1, g z)
  set D : Set (P × (Fin p → ℝ)) := S ×ˢ openBox v₀ (4 * ρ) with hD
  have hDu : UniqueDiffOn ℝ D := hS.prod (uniqueDiffOn_openBox _ _)
  have hTu : UniqueDiffOn ℝ T := hS.prod (uniqueDiffOn_openBox _ _)
  have hFD : ContDiffOn ℝ ∞ F D :=
    contDiffOn_fst.prodMk (hH.mono (prod_mono Subset.rfl box4))
  have hGT : ContDiffOn ℝ ∞ G T := by
    refine contDiffOn_of_rightInverse hDu hTu hFD (continuousOn_fst.prodMk gc)
      (fun z hz => ⟨hz.1, gopen z hz⟩) (fun z hz => ?_) fun z hz => ?_
    · exact Prod.ext rfl (hg z.1 hz.1 z.2 (sub3 hz.2)).2
    · have hGz : G z ∈ D := ⟨hz.1, gopen z hz⟩
      have hd := ((hFD _ hGz).differentiableWithinAt (by simp)).hasFDerivWithinAt
      set A := fderivWithin ℝ F D (G z) with hA
      have inj : Injective A := by
        refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
        have h1 : a.1 = 0 := by
          have e : HasFDerivWithinAt (fun y => (F y).1) (ContinuousLinearMap.fst ℝ P (Fin p → ℝ))
              D (G z) := hasFDerivWithinAt_fst
          have := (hDu _ hGz).eq hd.fst e
          have k := DFunLike.congr_fun this a
          simp only [ContinuousLinearMap.comp_apply, ha, map_zero] at k
          exact k.symm
        have i : HasFDerivWithinAt (fun v : Fin p → ℝ => ((G z).1, v))
            (ContinuousLinearMap.inr ℝ P (Fin p → ℝ)) (openBox v₀ (4 * ρ)) (G z).2 :=
          (hasFDerivAt_prodMk_right _ _).hasFDerivWithinAt
        have c := hd.snd.comp (G z).2 i fun v hv => ⟨hz.1, hv⟩
        have inj2 := (hn z.1 hz.1).isInvertible_fderivWithin (gopen z hz) c
        have h2 : a.2 = 0 := by
          refine inj2 ?_
          rw [map_zero]
          have e : ContinuousLinearMap.inr ℝ P (Fin p → ℝ) a.2 = a := Prod.ext h1.symm rfl
          simp only [ContinuousLinearMap.comp_apply, e, ha, map_zero]
        exact Prod.ext h1 h2
      have bij : Bijective (A : P × (Fin p → ℝ) →ₗ[ℝ] P × (Fin p → ℝ)) :=
        ⟨inj, LinearMap.surjective_of_injective inj⟩
      exact ⟨(LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv,
        ContinuousLinearMap.ext fun a => rfl⟩
  exact (contDiffOn_snd.comp hGT (mapsTo_univ _ _)).congr fun z _ => rfl

end Novikov.Collaring
