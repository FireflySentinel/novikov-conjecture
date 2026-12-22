module

public import Novikov.WallSurgery.Tori.PastingChain
public import Novikov.WallSurgery.Tori.Signature.ClosureFoldData

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n : ℕ} {y y' : StructureRep k n}

def HasRetractNeighbourhoods {X Y : Type*} [TopologicalSpace X] (face : Y → X) : Prop :=
  ∀ W : Set X, IsOpen W → range face ⊆ W → ∃ N : Set X, IsOpen N ∧ range face ⊆ N ∧ N ⊆ W ∧
    ∃ H : C(unitInterval × N, N), (∀ x, H (0, x) = x) ∧
      (∀ (t : unitInterval) (x : N), (x : X) ∈ range face → H (t, x) = x) ∧
        ∀ x, (H (1, x) : X) ∈ range face

def flattenVector (t : ℝ) (u : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => u i.castSucc) ((1 - t) * u (Fin.last k)))

theorem flattenVector_last (t : ℝ) (u : EuclideanSpace ℝ (Fin (k + 1))) :
    flattenVector t u (Fin.last k) = (1 - t) * u (Fin.last k) := by
  unfold flattenVector
  rw [PiLp.toLp_apply, Fin.snoc_last]

theorem norm_sq_flattenVector (t : ℝ) (u : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖flattenVector t u‖ ^ 2 = ‖u‖ ^ 2 - u (Fin.last k) ^ 2 + ((1 - t) * u (Fin.last k)) ^ 2 := by
  have e : capBase (flattenVector t u) = capBase u := by
    refine PiLp.ext fun i => ?_
    change flattenVector t u i.castSucc = u i.castSucc
    unfold flattenVector
    rw [PiLp.toLp_apply, Fin.snoc_castSucc]
  have h₁ := norm_sq_capBase (flattenVector t u)
  have h₂ := norm_sq_capBase u
  rw [e, flattenVector_last] at h₁
  linarith

theorem norm_flattenVector_pos (t : ℝ) {u : EuclideanSpace ℝ (Fin (k + 1))} (hu : ‖u‖ = 1)
    (hl : |u (Fin.last k)| < 1) : 0 < ‖flattenVector t u‖ := by
  have h := norm_sq_flattenVector t u
  rw [hu] at h
  have : u (Fin.last k) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 hl
  refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
  rw [← h0] at h
  nlinarith [sq_nonneg ((1 - t) * u (Fin.last k))]

def flattenSphere (t : ℝ) (u : HandleSphere (k + 1))
    (hl : |(u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < 1) : HandleSphere (k + 1) :=
  ⟨‖flattenVector t (u : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ • flattenVector t u, by
    have h := norm_flattenVector_pos t (mem_sphere_zero_iff_norm.1 u.2) hl
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']⟩

theorem flattenSphere_last (t : ℝ) (u : HandleSphere (k + 1))
    (hl : |(u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < 1) :
    (flattenSphere t u hl : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) =
      ‖flattenVector t (u : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ *
        ((1 - t) * (u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) := by
  change ‖flattenVector t (u : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ *
    flattenVector t (u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = _
  rw [flattenVector_last]

theorem abs_flattenSphere_last_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : HandleSphere (k + 1))
    (hl : |(u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < 1) :
    |(flattenSphere t u hl : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| ≤
      |(u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| := by
  have hp := norm_flattenVector_pos t (mem_sphere_zero_iff_norm.1 u.2) hl
  have h := norm_sq_flattenVector t (u : EuclideanSpace ℝ (Fin (k + 1)))
  rw [mem_sphere_zero_iff_norm.1 u.2] at h
  set a := (u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) with ha
  have a1 : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 hl
  have t2 : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have key : |(1 - t) * a| ≤ |a| * ‖flattenVector t (u : EuclideanSpace ℝ (Fin (k + 1)))‖ := by
    have sq : ((1 - t) * a) ^ 2 ≤
        (|a| * ‖flattenVector t (u : EuclideanSpace ℝ (Fin (k + 1)))‖) ^ 2 := by
      rw [mul_pow |a|, sq_abs, h]
      nlinarith [mul_le_mul_of_nonneg_left t2 (mul_nonneg (sq_nonneg a) (sub_nonneg.2 a1.le))]
    have := sq_le_sq.1 sq
    rwa [abs_of_nonneg (mul_nonneg (abs_nonneg a) hp.le)] at this
  rw [flattenSphere_last, abs_mul, abs_inv, abs_norm, inv_mul_le_iff₀ hp]
  exact key.trans_eq (mul_comm _ _)

theorem flattenSphere_eq_self (t : ℝ) (u : HandleSphere (k + 1))
    (hl : |(u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < 1)
    (h : t = 0 ∨ (u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = 0) :
    flattenSphere t u hl = u := by
  have e : flattenVector t (u : EuclideanSpace ℝ (Fin (k + 1))) = u := by
    refine PiLp.ext fun i => ?_
    unfold flattenVector
    rw [PiLp.toLp_apply]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      rcases h with h | h
      · rw [h, sub_zero, one_mul]
      · rw [h, mul_zero]
    | cast i => rw [Fin.snoc_castSucc]
  refine Subtype.ext ?_
  change ‖flattenVector t (u : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
    flattenVector t (u : EuclideanSpace ℝ (Fin (k + 1))) = (u : EuclideanSpace ℝ (Fin (k + 1)))
  rw [e, mem_sphere_zero_iff_norm.1 u.2, inv_one, one_smul]

theorem Cobordism.exists_equatorRetraction (c : Cobordism y y') {ε : ℝ}
    (hε : ε ≤ Real.sin (Real.pi / 8)) :
    let W : Set c.data.2.manifold := {p | p ∈ c.boundarySet ∧
      -ε < ((c.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)}
    ∃ h : C(unitInterval × W, W), (∀ x, h (0, x) = x) ∧
      (∀ t (x : W), 0 ≤ ((c.data.2.map x.1).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) →
        h (t, x) = x) ∧
      ∀ x, 0 ≤ ((c.data.2.map (h (1, x)).1).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) := by
  intro W
  set C := c.data.2.collar with hC
  set last : c.data.2.manifold → ℝ := fun p =>
    ((c.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) with hlast
  have lc : Continuous last := (PiLp.continuous_apply 2 _ (Fin.last k)).comp
    (continuous_subtype_val.comp (continuous_fst.comp c.data.2.map.continuous))
  have s1 : Real.sin (Real.pi / 8) < 1 := by
    have h := Real.sin_lt (x := Real.pi / 8) (by positivity)
    linarith [Real.pi_lt_four]
  have band : ∀ a : collarDomain (k + 1) n (equatorBand k),
      |(a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < 1 := fun a =>
    lt_trans a.2.1 s1
  have mem : ∀ (t : unitInterval) (a : collarDomain (k + 1) n (equatorBand k)),
      (flattenSphere t a.1.1 (band a), a.1.2) ∈ collarDomain (k + 1) n (equatorBand k) :=
    fun t a => ⟨lt_of_le_of_lt (abs_flattenSphere_last_le t.2 a.1.1 (band a)) a.2.1, a.2.2⟩
  let R : unitInterval × collarDomain (k + 1) n (equatorBand k) →
      collarDomain (k + 1) n (equatorBand k) := fun q =>
    ⟨(flattenSphere q.1 q.2.1.1 (band q.2), q.2.1.2), mem q.1 q.2⟩
  have uc : Continuous fun q : unitInterval × collarDomain (k + 1) n (equatorBand k) =>
      (q.2.1.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have vc : Continuous fun q : unitInterval × collarDomain (k + 1) n (equatorBand k) =>
      flattenVector (q.1 : ℝ) (q.2.1.1 : EuclideanSpace ℝ (Fin (k + 1))) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((PiLp.continuous_apply 2 _ (Fin.last k)).comp uc)
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (PiLp.continuous_apply 2 _ i.castSucc).comp uc
  have Rc : Continuous R := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))) _
    exact (vc.norm.inv₀ fun q =>
      (norm_flattenVector_pos _ (mem_sphere_zero_iff_norm.1 q.2.1.1.2) (band q.2)).ne').smul vc
  have value : ∀ a : collarDomain (k + 1) n (equatorBand k), (a.1.2.2 : ℝ) = 0 →
      ((c.data.2.map (C.toFun a)).1 : EuclideanSpace ℝ (Fin (k + 1))) = a.1.1 := fun a ha => by
    rw [C.map_toFun]
    change (1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) = _
    rw [ha, zero_div, sub_zero, one_smul]
  have lift : ∀ p ∈ W, last p ≤ 0 → ∃ a : collarDomain (k + 1) n (equatorBand k),
      C.toFun a = p ∧ (a.1.2.2 : ℝ) = 0 := by
    intro p hp hl
    have hn := c.data.2.norm_map p hp.1
    have hm : p ∈ range C.toFun := by
      rw [C.range_toFun]
      refine ⟨⟨((c.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1))),
        mem_sphere_zero_iff_norm.2 hn⟩, ?_, 1, by norm_num, (one_smul _ _).symm⟩
      change |last p| < Real.sin (Real.pi / 8)
      rw [abs_of_nonpos hl]
      have := hp.2
      change -ε < last p at this
      linarith
    obtain ⟨a, rfl⟩ := hm
    exact ⟨a, rfl, (C.mem_boundary_iff a).1 hp.1⟩
  have indep : ∀ (t : unitInterval) (a b : collarDomain (k + 1) n (equatorBand k)),
      C.toFun a = C.toFun b → C.toFun (R (t, a)) = C.toFun (R (t, b)) := by
    intro t a b h
    obtain ⟨h₁, h₂, h₃⟩ := (C.eq_iff a b).1 h
    refine (C.eq_iff _ _).2 ⟨?_, h₂, h₃⟩
    refine Subtype.ext ?_
    change ‖flattenVector (t : ℝ) (a.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
        flattenVector (t : ℝ) (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) =
      ‖flattenVector (t : ℝ) (b.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
        flattenVector (t : ℝ) (b.1.1 : EuclideanSpace ℝ (Fin (k + 1)))
    rw [h₁]
  have still : ∀ (t : unitInterval) (a : collarDomain (k + 1) n (equatorBand k)),
      ((t : ℝ) = 0 ∨ (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = 0) → R (t, a) = a :=
    fun t a h => Subtype.ext (Prod.ext (flattenSphere_eq_self _ a.1.1 (band a) h) rfl)
  classical
  let G : unitInterval × W → c.data.2.manifold := fun q =>
    if h : last q.2.1 ≤ 0 then C.toFun (R (q.1, (lift q.2.1 q.2.2 h).choose)) else q.2.1
  have Gv : ∀ (q : unitInterval × W) (a : collarDomain (k + 1) n (equatorBand k)),
      last q.2.1 ≤ 0 → C.toFun a = q.2.1 → G q = C.toFun (R (q.1, a)) := by
    intro q a h ha
    change dite _ _ _ = _
    rw [dite_eq_left h]
    exact indep _ _ _ ((lift q.2.1 q.2.2 h).choose_spec.1.trans ha.symm)
  have Gp : ∀ q : unitInterval × W, 0 ≤ last q.2.1 → G q = q.2.1 := by
    intro q h
    by_cases h' : last q.2.1 ≤ 0
    · obtain ⟨a, ha, ha0⟩ := lift q.2.1 q.2.2 h'
      rw [Gv q a h' ha, still q.1 a (Or.inr ?_), ha]
      rw [← value a ha0, ha]
      exact le_antisymm h' h
    · exact dite_eq_right h'
  have lq : Continuous fun q : unitInterval × W => last q.2.1 :=
    lc.comp (continuous_subtype_val.comp continuous_snd)
  have G₁ : ContinuousOn G {q | 0 ≤ last q.2.1} :=
    (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun q hq => Gp q hq
  have G₂ : ContinuousOn G {q | last q.2.1 ≤ 0} := by
    intro q₀ hq₀
    obtain ⟨a₀, ha₀, -⟩ := lift q₀.2.1 q₀.2.2 hq₀
    have loc := C.isLocalDiffeomorph a₀
    set Φ := loc.localInverse with hΦ
    have src : q₀.2.1 ∈ Φ.source := ha₀ ▸ loc.localInverse_mem_source
    have back : ∀ p ∈ Φ.source, C.toFun (Φ p) = p := fun p hp => loc.localInverse_right_inv hp
    have ev : ∀ᶠ q : unitInterval × W in 𝓝 q₀, q.2.1 ∈ Φ.source :=
      (continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Φ.open_source.mem_nhds src)
    have cont : ContinuousAt (fun q : unitInterval × W => C.toFun (R (q.1, Φ q.2.1))) q₀ := by
      have Φc : ContinuousAt (fun q : unitInterval × W => Φ q.2.1) q₀ :=
        ContinuousAt.comp (g := Φ) (f := fun q : unitInterval × W => q.2.1)
          (Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds src))
          (continuous_subtype_val.comp continuous_snd).continuousAt
      exact C.isLocalDiffeomorph.contMDiff.continuous.continuousAt.comp
        (Rc.continuousAt.comp (continuousAt_fst.prodMk Φc))
    refine cont.continuousWithinAt.congr_of_eventuallyEq ?_ (Gv q₀ (Φ q₀.2.1) hq₀ (back _ src))
    filter_upwards [nhdsWithin_le_nhds ev, self_mem_nhdsWithin] with q hq hl
    exact Gv q (Φ q.2.1) hl (back _ hq)
  have Gc : Continuous G := by
    rw [← continuousOn_univ]
    have u : (univ : Set (unitInterval × W)) = {q | 0 ≤ last q.2.1} ∪ {q | last q.2.1 ≤ 0} := by
      refine (eq_univ_of_forall fun q => ?_).symm
      rcases le_total 0 (last q.2.1) with h | h
      exacts [Or.inl h, Or.inr h]
    rw [u]
    exact G₁.union_of_isClosed G₂ (isClosed_le continuous_const lq)
      (isClosed_le lq continuous_const)
  have inW : ∀ q, G q ∈ W := by
    intro q
    by_cases h : last q.2.1 ≤ 0
    · obtain ⟨a, ha, ha0⟩ := lift q.2.1 q.2.2 h
      rw [Gv q a h ha]
      have s0 : ((R (q.1, a)).1.2.2 : ℝ) = 0 := ha0
      refine ⟨(C.mem_boundary_iff _).2 s0, ?_⟩
      rw [value _ s0]
      have le := abs_flattenSphere_last_le q.1.2 a.1.1 (band a)
      have e : (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = last q.2.1 := by
        rw [← value a ha0, ha]
      rw [e, abs_of_nonpos h] at le
      have := q.2.2.2
      change -ε < last q.2.1 at this
      exact lt_of_lt_of_le (by linarith) (neg_le_of_abs_le le)
    · change dite _ _ _ ∈ W
      rw [dite_eq_right h]
      exact q.2.2
  refine ⟨⟨fun q => ⟨G q, inW q⟩, Gc.subtype_mk inW⟩, fun x => Subtype.ext ?_,
    fun t x hx => Subtype.ext (Gp (t, x) hx), fun x => ?_⟩
  · change G (0, x) = x.1
    by_cases h : last x.1 ≤ 0
    · obtain ⟨a, ha, -⟩ := lift x.1 x.2 h
      rw [Gv (0, x) a h ha, still 0 a (Or.inl rfl), ha]
    · exact dite_eq_right h
  · change 0 ≤ last (G (1, x))
    by_cases h : last x.1 ≤ 0
    · obtain ⟨a, ha, ha0⟩ := lift x.1 x.2 h
      rw [Gv (1, x) a h ha]
      have s0 : ((R (1, a)).1.2.2 : ℝ) = 0 := ha0
      change 0 ≤ ((c.data.2.map (C.toFun (R (1, a)))).1 : EuclideanSpace ℝ (Fin (k + 1)))
        (Fin.last k)
      rw [value _ s0]
      change 0 ≤ (flattenSphere ((1 : unitInterval) : ℝ) a.1.1 (band a) :
        EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)
      rw [flattenSphere_last, Set.Icc.coe_one, sub_self, zero_mul, mul_zero]
    · rw [Gp (1, x) (not_le.1 h).le]
      exact (not_le.1 h).le

theorem Cobordism.Marking.hasRetractNeighbourhoods_upper {c : Cobordism y y'} (m : c.Marking) :
    HasRetractNeighbourhoods m.upper := by
  intro O hO hfO
  set last : c.data.2.manifold → ℝ := fun p =>
    ((c.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) with hlast
  have lc : Continuous last := (PiLp.continuous_apply 2 _ (Fin.last k)).comp
    (continuous_subtype_val.comp (continuous_fst.comp c.data.2.map.continuous))
  have face : ∀ p, p ∈ range m.upper ↔ p ∈ c.boundarySet ∧ 0 ≤ last p := by
    intro p
    rw [m.range_upper]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, c.data.2.norm_map p h.1, h.2⟩⟩
  have cclosed : IsClosed c.boundarySet :=
    (manifoldModel (k + 1 + n)).isClosed_boundary (M := c.data.2.manifold) (n := ∞) (by simp)
  have : CompactSpace c.boundarySet := isCompact_iff_compactSpace.1 cclosed.isCompact
  have s0 : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨ε, ε0, εs, εO⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ Real.sin (Real.pi / 8) ∧
      ∀ p ∈ c.boundarySet, -ε ≤ last p → p ∈ O := by
    have cpt : IsCompact (c.boundarySet ∩ Oᶜ) := (cclosed.inter hO.isClosed_compl).isCompact
    rcases (c.boundarySet ∩ Oᶜ).eq_empty_or_nonempty with h | h
    · refine ⟨_, s0, le_rfl, fun p hp _ => ?_⟩
      by_contra hpO
      exact (h ▸ (⟨hp, hpO⟩ : p ∈ c.boundarySet ∩ Oᶜ) : p ∈ (∅ : Set _))
    · obtain ⟨p₀, hp₀, hmax⟩ := cpt.exists_isMaxOn h lc.continuousOn
      have neg : last p₀ < 0 := not_le.1 fun h0 => hp₀.2 (hfO ((face p₀).2 ⟨hp₀.1, h0⟩))
      refine ⟨min (-last p₀ / 2) (Real.sin (Real.pi / 8)), lt_min (by linarith) s0,
        min_le_right _ _, fun p hp hl => ?_⟩
      by_contra hpO
      have h₁ : last p ≤ last p₀ := hmax ⟨hp, hpO⟩
      have h₂ := min_le_left (-last p₀ / 2) (Real.sin (Real.pi / 8))
      linarith
  obtain ⟨⟨Cc⟩, -⟩ := (isCollaredManifold_boundary_of_eq (by omega : k + 1 + n = k + n + 1)
    c.data.2.manifold).exists_collar
  change _root_.Novikov.LefschetzDuality.Collar c.boundarySet at Cc
  obtain ⟨r, r0, r1, rO⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ (a : c.boundarySet) (τ : unitInterval),
      -ε ≤ last a.1 → (τ : ℝ) < r → Cc.map (a, τ) ∈ O := by
    set K : Set c.boundarySet := {a | -ε ≤ last a.1} with hK
    have Kc : IsCompact K := (isClosed_le continuous_const
      (lc.comp continuous_subtype_val)).isCompact
    have sub : K ×ˢ ({0} : Set unitInterval) ⊆ Cc.map ⁻¹' O := by
      rintro ⟨a, τ⟩ ⟨ha, rfl⟩
      change Cc.map (a, 0) ∈ O
      rw [Cc.zero]
      exact εO a.1 a.2 ha
    obtain ⟨u, v, -, vo, Ku, v0, uv⟩ := generalized_tube_lemma Kc isCompact_singleton
      (hO.preimage Cc.closedEmbedding.continuous) sub
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 vo 0 (v0 rfl)
    refine ⟨min r 1, lt_min r0 one_pos, min_le_right _ _, fun a τ ha hτ => ?_⟩
    refine uv (show (a, τ) ∈ u ×ˢ v from ⟨Ku ha, hr ?_⟩)
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |(τ : ℝ) - 0| < r
    rw [sub_zero, abs_of_nonneg τ.2.1]
    exact lt_of_lt_of_le hτ (min_le_left _ _)
  set W : Set c.data.2.manifold := {p | p ∈ c.boundarySet ∧ -ε < last p} with hW
  obtain ⟨h, h0, hfix, h1⟩ : ∃ h : C(unitInterval × W, W), (∀ x, h (0, x) = x) ∧
      (∀ t (x : W), 0 ≤ last x.1 → h (t, x) = x) ∧ ∀ x, 0 ≤ last (h (1, x)).1 :=
    c.exists_equatorRetraction εs
  set P : Set (c.boundarySet × unitInterval) := {q | -ε < last q.1.1 ∧ (q.2 : ℝ) < r} with hP
  have Po : IsOpen P := (isOpen_lt continuous_const
    (lc.comp (continuous_subtype_val.comp continuous_fst))).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  set N : Set c.data.2.manifold := Cc.map '' P with hN
  have No : IsOpen N := by
    obtain ⟨V, hV, he⟩ := Cc.closedEmbedding.isInducing.isOpen_iff.mp Po
    have e : N = Cc.below 1 ∩ V := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨⟨q, lt_of_lt_of_le hq.2 r1, rfl⟩, ?_⟩
        change q ∈ Cc.map ⁻¹' V
        rwa [he]
      · rintro ⟨⟨q, -, rfl⟩, hq⟩
        refine ⟨q, ?_, rfl⟩
        have hq' : q ∈ Cc.map ⁻¹' V := hq
        rwa [he] at hq'
    rw [e]
    exact (Cc.isOpen_below le_rfl).inter hV
  have faceN : range m.upper ⊆ N := by
    intro p hp
    obtain ⟨hb, hl⟩ := (face p).1 hp
    refine ⟨(⟨p, hb⟩, 0), ⟨?_, r0⟩, Cc.zero _⟩
    change -ε < last p
    linarith
  have NO : N ⊆ O := by
    rintro _ ⟨q, hq, rfl⟩
    exact rO q.1 q.2 hq.1.le hq.2
  let e := Cc.closedEmbedding.isEmbedding.toHomeomorph
  have inr : ∀ x : N, x.1 ∈ range Cc.map := fun x => image_subset_range _ _ x.2
  let pre : N → c.boundarySet × unitInterval := fun x => e.symm ⟨x.1, inr x⟩
  have prec : Continuous pre := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have Cpre : ∀ x, Cc.map (pre x) = x.1 := fun x =>
    congrArg Subtype.val (e.apply_symm_apply ⟨x.1, inr x⟩)
  have preP : ∀ x, pre x ∈ P := fun x => by
    obtain ⟨q, hq, eq⟩ := x.2
    rw [show pre x = q from Cc.closedEmbedding.injective ((Cpre x).trans eq.symm)]
    exact hq
  have preW : ∀ x, (pre x).1.1 ∈ W := fun x => ⟨(pre x).1.2, (preP x).1⟩
  have sm : ∀ (t : unitInterval) (τ : unitInterval), (1 - (t : ℝ)) * τ ∈ unitInterval := by
    intro t τ
    exact ⟨mul_nonneg (by linarith [t.2.2]) τ.2.1,
      by nlinarith [t.2.1, t.2.2, τ.2.1, τ.2.2]⟩
  let g : unitInterval × N → W := fun q => h (q.1, ⟨(pre q.2).1.1, preW q.2⟩)
  have gc : Continuous g := h.continuous.comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp (prec.comp continuous_snd))).subtype_mk _))
  let F : unitInterval × N → c.boundarySet × unitInterval := fun q =>
    (⟨(g q).1, (g q).2.1⟩, ⟨(1 - (q.1 : ℝ)) * (pre q.2).2, sm q.1 (pre q.2).2⟩)
  have Fc : Continuous F := ((continuous_subtype_val.comp gc).subtype_mk _).prodMk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_snd.comp (prec.comp continuous_snd)))).subtype_mk _)
  have FP : ∀ q, F q ∈ P := fun q => by
    refine ⟨(g q).2.2, ?_⟩
    change (1 - (q.1 : ℝ)) * ((pre q.2).2 : ℝ) < r
    have h₁ := q.1.2.1
    have h₂ := q.1.2.2
    exact lt_of_le_of_lt (mul_le_of_le_one_left (pre q.2).2.2.1 (by linarith)) (preP q.2).2
  refine ⟨N, No, faceN, NO, ⟨fun q => ⟨Cc.map (F q), F q, FP q, rfl⟩,
    (Cc.closedEmbedding.continuous.comp Fc).subtype_mk _⟩, fun x => Subtype.ext ?_,
    fun t x hx => Subtype.ext ?_, fun x => ?_⟩
  · change Cc.map (F (0, x)) = x.1
    refine Eq.trans (congrArg Cc.map (Prod.ext ?_ ?_)) (Cpre x)
    · exact Subtype.ext (congrArg (Subtype.val : W → c.data.2.manifold) (h0 ⟨(pre x).1.1, preW x⟩))
    · refine Subtype.ext ?_
      change (1 - ((0 : unitInterval) : ℝ)) * ((pre x).2 : ℝ) = ((pre x).2 : ℝ)
      rw [Set.Icc.coe_zero, sub_zero, one_mul]
  · change Cc.map (F (t, x)) = x.1
    obtain ⟨hb, hl⟩ := (face x.1).1 hx
    have ex : pre x = (⟨x.1, hb⟩, 0) :=
      Cc.closedEmbedding.injective ((Cpre x).trans (Cc.zero ⟨x.1, hb⟩).symm)
    refine Eq.trans (congrArg Cc.map (Prod.ext ?_ ?_)) (Cpre x)
    · have low : 0 ≤ last (pre x).1.1 := by
        rw [ex]
        exact hl
      exact Subtype.ext (congrArg (Subtype.val : W → c.data.2.manifold)
        (hfix t ⟨(pre x).1.1, preW x⟩ low))
    · refine Subtype.ext ?_
      change (1 - (t : ℝ)) * ((pre x).2 : ℝ) = ((pre x).2 : ℝ)
      rw [ex]
      exact mul_zero _
  · change Cc.map (F (1, x)) ∈ range m.upper
    have z : (F (1, x)).2 = 0 := by
      refine Subtype.ext ?_
      change (1 - ((1 : unitInterval) : ℝ)) * ((pre x).2 : ℝ) = 0
      rw [Set.Icc.coe_one, sub_self, zero_mul]
    rw [show F (1, x) = ((F (1, x)).1, 0) from Prod.ext rfl z, Cc.zero]
    refine (face _).2 ⟨(F (1, x)).1.2, ?_⟩
    change 0 ≤ last (h (1, ⟨(pre x).1.1, preW x⟩)).1
    exact h1 ⟨(pre x).1.1, preW x⟩

theorem Cobordism.Marking.hasRetractNeighbourhoods_lower {c : Cobordism y y'} (m : c.Marking) :
    HasRetractNeighbourhoods m.lower :=
  m.reverse.hasRetractNeighbourhoods_upper

end Novikov.WallSurgery.Tori
