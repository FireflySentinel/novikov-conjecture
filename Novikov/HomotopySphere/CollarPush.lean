module

public import Novikov.HomotopySphere.BoundaryGluing

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)

variable {n : ℕ}

def pushBump (r : ℝ) : ℝ :=
  3 / 5 * Real.smoothTransition ((49 / 100 - r ^ 2) / (49 / 100 - 121 / 400))

theorem pushBump_nonneg (r : ℝ) : 0 ≤ pushBump r :=
  mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)

theorem pushBump_le (r : ℝ) : pushBump r ≤ 3 / 5 := by
  have := Real.smoothTransition.le_one ((49 / 100 - r ^ 2) / (49 / 100 - 121 / 400))
  unfold pushBump
  linarith

theorem pushBump_of_le {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ 11 / 20) : pushBump r = 3 / 5 := by
  unfold pushBump
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem pushBump_of_ge {r : ℝ} (h : 7 / 10 ≤ r) : pushBump r = 0 := by
  unfold pushBump
  rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
  nlinarith

def pushFall (s : ℝ) : ℝ := Real.smoothTransition (1 - s)

theorem contDiff_pushFall : ContDiff ℝ ∞ pushFall :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem exists_pushScale : ∃ T : ℝ, 0 < T ∧ ∀ s, 0 ≤ s → 3 / 5 * |deriv pushFall s| < T := by
  have hc : Continuous fun s => |deriv pushFall s| :=
    ((contDiff_pushFall.of_le (by exact_mod_cast le_top : (1 : ℕ∞ω) ≤ ∞)).continuous_deriv
      le_rfl).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 (by norm_num)))
  refine ⟨C + 1, by linarith, fun s hs => ?_⟩
  have h : |deriv pushFall s| ≤ C := by
    rcases le_or_gt s 2 with h | h
    · have := hC s ⟨hs, h⟩
      rwa [Real.norm_of_nonneg (abs_nonneg _)] at this
    · have e : pushFall =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < s by linarith)] with x hx
        exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Ioi.1 hx])
      rw [e.deriv_eq, deriv_const, abs_zero]
      exact hC0
  have := abs_nonneg (deriv pushFall s)
  linarith

theorem contMDiffAt_halfLine {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {F : X → EuclideanHalfSpace 1} {x : X}
    (h : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (fun x => (F x).1) x) :
    ContMDiffAt J (𝓡∂ 1) ∞ F x := by
  refine contMDiffAt_iff_target.2 ⟨IsInducing.subtypeVal.continuousAt_iff.2 h.continuousAt, ?_⟩
  have e : extChartAt (𝓡∂ 1) (F x) ∘ F = fun x => (F x).1 := funext fun y => by
    simp [extChartAt, mfld_simps]
  rw [e]
  exact h

theorem exists_collarPush {M V : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M] [TopologicalSpace V]
    [T2Space V] [CompactSpace V] [ChartedSpace (ManifoldHalfSpace (n + 1)) V]
    [IsManifold (manifoldModel (n + 1)) ∞ V] (c : M × EuclideanHalfSpace 1 → V)
    (hc : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) c)
    (d : openUnitBall n → M) (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d) :
    ∃ (κ : M → ℝ) (φ : I × V → V), (∀ y, κ y ≤ 3 / 5) ∧
      (∀ w : openUnitBall n, κ (d w) = pushBump ‖w.1‖) ∧ Continuous φ ∧ (∀ v, φ (0, v) = v) ∧
      (∀ s v, v ∉ range c → φ (s, v) = v) ∧
      (∀ s y t, ∃ t' : EuclideanHalfSpace 1, φ (s, c (y, t)) = c (y, t') ∧ t.1 0 ≤ t'.1 0) ∧
      (∀ v, φ (1, v) ∉ c '' {q | q.2.1 0 < κ q.1}) ∧
      (∀ y, ∃ t : EuclideanHalfSpace 1,
        φ (1, c (y, halfLine 0 le_rfl)) = c (y, t) ∧ t.1 0 = κ y) ∧
      ∃ U : Opens V, (U : Set V) = (manifoldModel (n + 1)).interior V ∧
        IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1))
          fun v : U => φ (1, v.1) := by
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  obtain ⟨gd, hgd, hgds⟩ := exists_smooth_inverse hd
  have : Nonempty (M × EuclideanHalfSpace 1) := ⟨(d (ballCenter n), halfLine 0 le_rfl)⟩
  obtain ⟨gc, hgc, hgcs⟩ := exists_smooth_inverse hc
  classical
  set κ : M → ℝ := fun y => if y ∈ range d then pushBump ‖(gd y).1‖ else 0 with hκ
  have hκd : ∀ w : openUnitBall n, κ (d w) = pushBump ‖w.1‖ := fun w => by
    refine (ite_eq_left (mem_range_self w)).trans ?_
    rw [hgd]
  have hκ0 : ∀ y ∉ range d, κ y = 0 := fun y hy => ite_eq_right hy
  have hκb : ∀ y, 0 ≤ κ y ∧ κ y ≤ 3 / 5 := fun y => by
    change 0 ≤ ite _ _ _ ∧ ite _ _ _ ≤ _
    split
    · exact ⟨pushBump_nonneg _, pushBump_le _⟩
    · exact ⟨le_rfl, by norm_num⟩
  set K : Set M := d '' {w | ‖w.1‖ ≤ 7 / 10} with hK
  have hKc : IsCompact K := by
    refine IsCompact.image ?_ hd.isOpenEmbedding.continuous
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    have e : Subtype.val '' {w : openUnitBall n | ‖w.1‖ ≤ 7 / 10} =
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 10) := by
      ext x
      rw [mem_closedBall_zero_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · exact fun hx => ⟨⟨x, mem_ball_zero_iff.2 (lt_of_le_of_lt hx (by norm_num))⟩, hx, rfl⟩
    rw [e]
    exact isCompact_closedBall _ _
  have hκK : ∀ y ∉ K, κ y = 0 := fun y hy => by
    by_cases h : y ∈ range d
    · obtain ⟨w, rfl⟩ := h
      rw [hκd]
      exact pushBump_of_ge (le_of_lt (not_le.1 fun hw => hy ⟨w, hw, rfl⟩))
    · exact hκ0 y h
  have hκs : ContMDiff (closedModel n) 𝓘(ℝ, ℝ) ∞ κ := fun y => by
    by_cases h : y ∈ range d
    · obtain ⟨w, rfl⟩ := h
      have h₁ : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) => pushBump ‖x‖ := by
        unfold pushBump
        exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
          ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _))
      have h₂ : ContMDiffAt (closedModel n) 𝓘(ℝ, ℝ) ∞ (fun y => pushBump ‖(gd y).1‖) (d w) := by
        have h₃ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
            fun w : openUnitBall n => w.1 := contMDiff_subtype_val
        exact h₁.contMDiff.contMDiffAt.comp (d w) (h₃.contMDiffAt.comp (d w) (hgds w))
      refine h₂.congr_of_eventuallyEq ?_
      filter_upwards [hd.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self w)] with x hx
      exact ite_eq_left hx
    · have hy : y ∉ K := fun hy => h (image_subset_range d _ hy)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hy] with x hx
      exact hκK x hx
  obtain ⟨T, hT0, hT⟩ := exists_pushScale
  set h : ℝ → ℝ → ℝ := fun a t => t + a * pushFall (t / T) with hh
  have hh0 : ∀ a, h a 0 = a := fun a => by
    change 0 + a * pushFall (0 / T) = a
    rw [zero_div, zero_add, pushFall, sub_zero, Real.smoothTransition.one, mul_one]
  have hhT : ∀ a t, T ≤ t → h a t = t := fun a t ht => by
    have : pushFall (t / T) = 0 :=
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((one_le_div hT0).2 ht))
    change t + a * pushFall (t / T) = t
    rw [this, mul_zero, add_zero]
  have hhd : ∀ a t : ℝ, HasDerivAt (h a) (1 + a * (deriv pushFall (t / T) * (1 / T))) t :=
    fun a t => by
    have h₁ : HasDerivAt pushFall (deriv pushFall (t / T)) (t / T) :=
      ((contDiff_pushFall.differentiable (by simp)) _).hasDerivAt
    have h₂ : HasDerivAt (fun x : ℝ => x / T) (1 / T) t := (hasDerivAt_id t).div_const T
    have h₃ : HasDerivAt (fun x => pushFall (x / T)) (deriv pushFall (t / T) * (1 / T)) t :=
      HasDerivAt.comp (h₂ := pushFall) (h := fun x : ℝ => x / T) t h₁ h₂
    exact (hasDerivAt_id t).add (h₃.const_mul a)
  have hhpos : ∀ a t : ℝ, 0 ≤ a → a ≤ 3 / 5 → 0 ≤ t →
      0 < 1 + a * (deriv pushFall (t / T) * (1 / T)) := fun a t ha ha' ht => by
    have h₁ := hT (t / T) (div_nonneg ht hT0.le)
    have h₂ : |a * (deriv pushFall (t / T) * (1 / T))| < 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / T)]
      have h₃ := mul_le_mul_of_nonneg_right ha' (abs_nonneg (deriv pushFall (t / T)))
      rw [← mul_assoc, mul_one_div, div_lt_one hT0]
      exact lt_of_le_of_lt h₃ h₁
    have := (abs_lt.1 h₂).1
    linarith
  have hhc : Continuous fun p : ℝ × ℝ => h p.1 p.2 :=
    continuous_snd.add (continuous_fst.mul
      (contDiff_pushFall.continuous.comp (continuous_snd.div_const T)))
  have hhmono : ∀ a, 0 ≤ a → a ≤ 3 / 5 → StrictMonoOn (h a) (Ici 0) := fun a ha ha' => by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (hhc.comp (continuous_const.prodMk continuous_id)).continuousOn fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hhd a t).deriv]
    exact hhpos a t ha ha' (le_of_lt ht)
  have hhge : ∀ a t, 0 ≤ a → 0 ≤ t → t ≤ h a t := fun a t ha _ =>
    le_add_of_nonneg_right (mul_nonneg ha (Real.smoothTransition.nonneg _))
  have hsκ : ∀ (s : I) y, 0 ≤ (s : ℝ) * κ y ∧ (s : ℝ) * κ y ≤ 3 / 5 := fun s y =>
    ⟨mul_nonneg s.2.1 (hκb y).1, (mul_le_of_le_one_left (hκb y).1 s.2.2).trans (hκb y).2⟩
  have hκc : Continuous κ := hκs.continuous
  set lift : I × M × EuclideanHalfSpace 1 → M × EuclideanHalfSpace 1 := fun p =>
    (p.2.1, halfLine (h ((p.1 : ℝ) * κ p.2.1) (p.2.2.1 0))
      ((p.2.2.2).trans (hhge _ _ (hsκ p.1 p.2.1).1 p.2.2.2))) with hlift
  have hcoord : Continuous fun t : EuclideanHalfSpace 1 => t.1 0 :=
    contMDiff_halfLineCoordinate.continuous
  have hliftT : ∀ p : I × M × EuclideanHalfSpace 1, T ≤ p.2.2.1 0 → lift p = p.2 := fun p hp => by
    refine Prod.ext rfl ?_
    change halfLine (h _ (p.2.2.1 0)) _ = p.2.2
    refine Subtype.ext ?_
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hhT _ _ hp
  have hliftc : Continuous lift := by
    refine (continuous_fst.comp continuous_snd).prodMk ?_
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => ?_)
    exact hhc.comp (((continuous_subtype_val.comp continuous_fst).mul
      (hκc.comp (continuous_fst.comp continuous_snd))).prodMk
      (hcoord.comp (continuous_snd.comp continuous_snd)))
  set φ : I × V → V := fun p => if p.2 ∈ range c then c (lift (p.1, gc p.2)) else p.2 with hφ
  have hφc : ∀ s q, φ (s, c q) = c (lift (s, q)) := fun s q => by
    refine (ite_eq_left (mem_range_self q)).trans ?_
    change c (lift (s, gc (c q))) = _
    rw [hgc]
  have hφn : ∀ s v, v ∉ range c → φ (s, v) = v := fun s v hv => ite_eq_right hv
  set KT : Set V := c '' {q | q.2.1 0 ≤ T} with hKT
  have hKTc : IsCompact KT := by
    have e : {q : M × EuclideanHalfSpace 1 | q.2.1 0 ≤ T} =
        univ ×ˢ (halfLineHomeomorph '' Iic T.toNNReal) := by
      ext q
      constructor
      · intro hq
        refine ⟨mem_univ _, halfLineHomeomorph.symm q.2,
          (Real.le_toNNReal_iff_coe_le hT0.le).2 hq, halfLineHomeomorph.apply_symm_apply _⟩
      · rintro ⟨-, t, ht, h'⟩
        change q.2.1 0 ≤ T
        rw [← h']
        exact (Real.le_toNNReal_iff_coe_le hT0.le).1 ht
    refine IsCompact.image ?_ hc.isOpenEmbedding.continuous
    rw [e]
    refine isCompact_univ.prod (IsCompact.image ?_ halfLineHomeomorph.continuous)
    rw [← Icc_bot]
    exact isCompact_Icc
  have hφT : ∀ s v, v ∉ KT → φ (s, v) = v := fun s v hv => by
    by_cases hvc : v ∈ range c
    · obtain ⟨q, rfl⟩ := hvc
      rw [hφc, hliftT]
      exact le_of_lt (not_le.1 fun h' => hv ⟨q, h', rfl⟩)
    · exact hφn s v hvc
  have hφcont : Continuous φ := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2 ∈ range c
    · have h₁ : ∀ᶠ q in 𝓝 p, q.2 ∈ range c :=
        continuousAt_snd.preimage_mem_nhds (hc.isOpenEmbedding.isOpen_range.mem_nhds hp)
      have h₂ : ContinuousAt (fun q : I × V => c (lift (q.1, gc q.2))) p := by
        obtain ⟨w, hw⟩ := hp
        have h₃ : ContinuousAt gc p.2 := hw ▸ (hgcs w).continuousAt
        exact (hc.isOpenEmbedding.continuous.comp hliftc).continuousAt.comp
          (continuousAt_fst.prodMk (h₃.comp continuousAt_snd))
      refine h₂.congr_of_eventuallyEq ?_
      filter_upwards [h₁] with q hq
      exact ite_eq_left hq
    · have hpK : p.2 ∉ KT := fun h' => hp (image_subset_range c _ h')
      refine continuousAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        (hKTc.isClosed.isOpen_compl.mem_nhds hpK)] with q hq
      exact hφT q.1 q.2 hq
  have hliftrange : ∀ s q, φ (s, c q) ∈ range c := fun s q => by
    rw [hφc]
    exact mem_range_self _
  have hliftinj : ∀ s : I, Injective fun q => lift (s, q) := fun s a b hab => by
    change lift (s, a) = lift (s, b) at hab
    have h₁ : (lift (s, a)).1 = (lift (s, b)).1 := congrArg Prod.fst hab
    change a.1 = b.1 at h₁
    have h₂ : (lift (s, a)).2.1 0 = (lift (s, b)).2.1 0 :=
      congrArg (fun q : M × EuclideanHalfSpace 1 => q.2.1 0) hab
    change h ((s : ℝ) * κ a.1) (a.2.1 0) = h ((s : ℝ) * κ b.1) (b.2.1 0) at h₂
    rw [← h₁] at h₂
    have h₃ := (hhmono _ (hsκ s a.1).1 (hsκ s a.1).2).injOn a.2.2 b.2.2 h₂
    refine Prod.ext h₁ (Subtype.ext ?_)
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h₃
  have hinj : ∀ s, Injective fun v => φ (s, v) := fun s a b hab => by
    change φ (s, a) = φ (s, b) at hab
    by_cases ha : a ∈ range c <;> by_cases hb : b ∈ range c
    · obtain ⟨qa, rfl⟩ := ha
      obtain ⟨qb, rfl⟩ := hb
      rw [hφc, hφc] at hab
      exact congrArg c (hliftinj s (hc.isOpenEmbedding.injective hab))
    · obtain ⟨qa, rfl⟩ := ha
      rw [hφn s b hb] at hab
      exact absurd (hab ▸ hliftrange s qa) hb
    · obtain ⟨qb, rfl⟩ := hb
      rw [hφn s a ha] at hab
      exact absurd (hab ▸ hliftrange s qb) ha
    · rwa [hφn s a ha, hφn s b hb] at hab
  have hsurj : ∀ (a : ℝ), 0 ≤ a → a ≤ 3 / 5 → ∀ r, a ≤ r → ∃ t, 0 ≤ t ∧ h a t = r := by
    intro a ha _ r hr
    set B := max T r with hB
    have hBT : T ≤ B := le_max_left _ _
    have h₁ : r ∈ Icc (h a 0) (h a B) := by
      rw [hh0, hhT a B hBT]
      exact ⟨hr, le_max_right _ _⟩
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc (hT0.le.trans hBT)
      (hhc.comp (continuous_const.prodMk continuous_id)).continuousOn h₁
    exact ⟨t, ht.1, e⟩
  have hrange : ∀ v, φ (1, v) ∉ c '' {q | q.2.1 0 < κ q.1} := by
    rintro v ⟨q, hq, e⟩
    change q.2.1 0 < κ q.1 at hq
    change c q = φ (1, v) at e
    by_cases hvc : v ∈ range c
    · obtain ⟨w, rfl⟩ := hvc
      rw [hφc] at e
      have h₁ := hc.isOpenEmbedding.injective e
      have h₂ : q.1 = (lift (1, w)).1 := congrArg Prod.fst h₁
      change q.1 = w.1 at h₂
      have h₃ : q.2.1 0 = (lift (1, w)).2.1 0 :=
        congrArg (fun q : M × EuclideanHalfSpace 1 => q.2.1 0) h₁
      change q.2.1 0 = h (((1 : I) : ℝ) * κ w.1) (w.2.1 0) at h₃
      rw [Set.Icc.coe_one, one_mul] at h₃
      have h₄ := (hhmono _ (hκb w.1).1 (hκb w.1).2).monotoneOn (self_mem_Ici : (0 : ℝ) ∈ Ici 0)
        w.2.2 w.2.2
      rw [hh0, ← h₃, ← h₂] at h₄
      linarith
    · rw [hφn 1 v hvc] at e
      exact hvc (e ▸ mem_range_self q)
  have hzero : ∀ v, φ (0, v) = v := fun v => by
    by_cases hvc : v ∈ range c
    · obtain ⟨q, rfl⟩ := hvc
      rw [hφc]
      refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
      ext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change q.2.1 0 + ((0 : I) : ℝ) * κ q.1 * pushFall (q.2.1 0 / T) = q.2.1 0
      rw [Set.Icc.coe_zero, zero_mul, zero_mul, add_zero]
    · exact hφn 0 v hvc
  have hmove : ∀ (s : I) (y : M) (t : EuclideanHalfSpace 1),
      ∃ t' : EuclideanHalfSpace 1, φ (s, c (y, t)) = c (y, t') ∧ t.1 0 ≤ t'.1 0 := fun s y t =>
    ⟨(lift (s, y, t)).2, hφc s (y, t), hhge _ _ (hsκ s y).1 t.2⟩
  have hbase : ∀ y : M, ∃ t : EuclideanHalfSpace 1,
      φ (1, c (y, halfLine 0 le_rfl)) = c (y, t) ∧ t.1 0 = κ y := fun y => by
    refine ⟨(lift (1, y, halfLine 0 le_rfl)).2, hφc 1 (y, _), ?_⟩
    change h (((1 : I) : ℝ) * κ y) 0 = κ y
    rw [hh0, Set.Icc.coe_one, one_mul]
  refine ⟨κ, φ, fun y => (hκb y).2, hκd, hφcont, hzero, hφn, hmove, hrange, hbase, ?_⟩
  have hint : IsOpen ((manifoldModel (n + 1)).interior V) :=
    (manifoldModel (n + 1)).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)
  refine ⟨⟨_, hint⟩, rfl, ?_⟩
  have hcint : ∀ q, c q ∈ (manifoldModel (n + 1)).interior V ↔ 0 < q.2.1 0 := fun q => by
    have h₁ := (hc.isLocalDiffeomorph q).isInteriorPoint_iff (by simp : (∞ : ℕ∞ω) ≠ 0)
    change (manifoldModel (n + 1)).IsInteriorPoint (c q) ↔ _
    rw [← h₁]
    have h₂ : ((closedModel n).prod (𝓡∂ 1)).IsInteriorPoint q ↔
        q ∈ ((closedModel n).prod (𝓡∂ 1)).interior (M × EuclideanHalfSpace 1) := Iff.rfl
    rw [h₂, ModelWithCorners.interior_prod]
    have h₃ : q.2 ∈ (𝓡∂ 1).interior (EuclideanHalfSpace 1) ↔ 0 < q.2.1 0 := by
      change (𝓡∂ 1) (chartAt (EuclideanHalfSpace 1) q.2 q.2) ∈ interior (range (𝓡∂ 1)) ↔ _
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      rfl
    have h₄ : q.1 ∈ (closedModel n).interior M := by
      rw [ModelWithCorners.interior_eq_univ]
      exact mem_univ _
    exact ⟨fun h => h₃.1 h.2, fun h => ⟨h₄, h₃.2 h⟩⟩
  have : Nonempty V := ⟨c (d (ballCenter n), halfLine 0 le_rfl)⟩
  have hhd' : ∀ a t : ℝ, 0 ≤ a → a ≤ 3 / 5 → 0 < 1 + a * (deriv pushFall (t / T) * (1 / T)) :=
    fun a t ha ha' => by
    rcases le_or_gt 0 t with ht | ht
    · exact hhpos a t ha ha' ht
    · have e : pushFall =ᶠ[𝓝 (t / T)] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds (div_neg_of_neg_of_pos ht hT0)] with x hx
        exact Real.smoothTransition.one_of_one_le (by linarith [mem_Iio.1 hx])
      rw [e.deriv_eq, deriv_const, zero_mul, mul_zero, add_zero]
      exact one_pos
  have hmono : ∀ a, 0 ≤ a → a ≤ 3 / 5 → StrictMono (h a) := fun a ha ha' =>
    strictMono_of_deriv_pos fun t => by
      rw [(hhd a t).deriv]
      exact hhd' a t ha ha'
  set ginv : ℝ → ℝ → ℝ := fun a r => invFun (h a) r with hginv
  have hgr : ∀ a r, 0 ≤ a → a ≤ 3 / 5 → a ≤ r → h a (ginv a r) = r := fun a r ha ha' hr => by
    obtain ⟨t, -, e⟩ := hsurj a ha ha' r hr
    exact invFun_eq ⟨t, e⟩
  have hgpos : ∀ a r, 0 ≤ a → a ≤ 3 / 5 → a < r → 0 < ginv a r := fun a r ha ha' hr => by
    refine (hmono a ha ha').lt_iff_lt.1 ?_
    rw [hh0, hgr a r ha ha' hr.le]
    exact hr
  have hhs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2 :=
    contDiff_snd.add (contDiff_fst.mul (contDiff_pushFall.comp (contDiff_snd.div_const T)))
  have hgs : ∀ a₀ t₀ : ℝ, 0 ≤ a₀ → a₀ ≤ 3 / 5 → ∃ Li : ℝ × ℝ → ℝ × ℝ,
      ContDiffAt ℝ ∞ Li (a₀, h a₀ t₀) ∧
        ∀ᶠ p in 𝓝 (a₀, h a₀ t₀), (Li p).1 = p.1 ∧ h (Li p).1 (Li p).2 = p.2 := by
    intro a₀ t₀ ha ha'
    set H : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, h p.1 p.2) with hH
    have hHs : ContDiff ℝ ∞ H := contDiff_fst.prodMk hhs
    set D : ℝ := 1 + a₀ * (deriv pushFall (t₀ / T) * (1 / T)) with hD
    have hD0 : D ≠ 0 := (hhd' a₀ t₀ ha ha').ne'
    set e₀ : ℝ := pushFall (t₀ / T) with he₀
    set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (e₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + D • ContinuousLinearMap.snd ℝ ℝ ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (D⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - e₀ • ContinuousLinearMap.fst ℝ ℝ ℝ)))
      (fun p => by
        refine Prod.ext rfl ?_
        change D⁻¹ * ((e₀ * p.1 + D * p.2) - e₀ * p.1) = p.2
        rw [add_sub_cancel_left, inv_mul_cancel_left₀ hD0])
      (fun p => by
        refine Prod.ext rfl ?_
        change e₀ * p.1 + D * (D⁻¹ * (p.2 - e₀ * p.1)) = p.2
        rw [mul_inv_cancel_left₀ hD0, add_sub_cancel]) with hL
    have hHd : HasFDerivAt H (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (a₀, t₀) := by
      have h₁ : HasDerivAt pushFall (deriv pushFall (t₀ / T)) (t₀ / T) :=
        ((contDiff_pushFall.differentiable (by simp)) _).hasDerivAt
      have h₂ : HasFDerivAt (fun p : ℝ × ℝ => p.2 / T)
          ((1 / T) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a₀, t₀) := by
        simpa [div_eq_inv_mul] using
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (a₀, t₀))).const_mul T⁻¹
      have h₃ := h₁.comp_hasFDerivAt (a₀, t₀) h₂
      have h₄ := (hasFDerivAt_snd (𝕜 := ℝ) (p := (a₀, t₀))).add
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := (a₀, t₀))).mul h₃)
      refine (hasFDerivAt_fst.prodMk h₄).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
      change p.2 + (a₀ * (deriv pushFall (t₀ / T) * ((1 / T) * p.2)) + pushFall (t₀ / T) * p.1) =
        e₀ * p.1 + D * p.2
      rw [he₀, hD]
      ring
    have hn0 : (∞ : ℕ∞ω) ≠ 0 := by simp
    refine ⟨hHs.contDiffAt.localInverse hHd hn0, hHs.contDiffAt.to_localInverse hHd hn0, ?_⟩
    filter_upwards [(hHs.contDiffAt.hasStrictFDerivAt' hHd hn0).eventually_right_inverse] with p hp
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    exact ⟨h₁, h₂⟩
  set U : Opens V := ⟨_, hint⟩ with hU
  have : Nonempty U := ⟨⟨c (d (ballCenter n), halfLine 1 zero_le_one),
    (hcint _).2 (show (0 : ℝ) < 1 from one_pos)⟩⟩
  have hl2 : ∀ q, (lift (1, q)).2.1 0 = h (κ q.1) (q.2.1 0) := fun q => by
    change h (((1 : I) : ℝ) * κ q.1) (q.2.1 0) = _
    rw [Set.Icc.coe_one, one_mul]
  have hfc : ∀ q (e : 0 ≤ h (κ q.1) (q.2.1 0)), φ (1, c q) = c (q.1, halfLine _ e) := by
    intro q e
    rw [hφc]
    refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hl2 q
  set f : U → V := fun v => φ (1, v.1) with hf
  have hfi : Injective f := fun a b hab => Subtype.ext (hinj 1 hab)
  set R : Set V := (manifoldModel (n + 1)).interior V ∩ (c '' {q | q.2.1 0 ≤ κ q.1})ᶜ with hR
  have hRo : IsOpen R := by
    refine hint.inter (isOpen_compl_iff.2 ?_)
    have e : c '' {q | q.2.1 0 ≤ κ q.1} = range fun p : M × I =>
        c (p.1, halfLine ((p.2 : ℝ) * κ p.1) (mul_nonneg p.2.2.1 (hκb p.1).1)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, hq, rfl⟩
        change q.2.1 0 ≤ κ q.1 at hq
        have h0 : 0 ≤ q.2.1 0 := q.2.2
        have hs : q.2.1 0 / κ q.1 * κ q.1 = q.2.1 0 := by
          rcases eq_or_ne (κ q.1) 0 with hk | hk
          · rw [hk, mul_zero]
            exact le_antisymm h0 (hq.trans_eq hk)
          · exact div_mul_cancel₀ _ hk
        refine ⟨(q.1, ⟨q.2.1 0 / κ q.1, div_nonneg h0 (hκb q.1).1,
          div_le_one_of_le₀ hq (hκb q.1).1⟩), congrArg c (Prod.ext rfl (Subtype.ext ?_))⟩
        ext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact hs
      · rintro _ ⟨p, rfl⟩
        exact ⟨_, mul_le_of_le_one_left (hκb p.1).1 p.2.2.2, rfl⟩
    rw [e]
    refine (isCompact_range (hc.isOpenEmbedding.continuous.comp ?_)).isClosed
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
      (continuous_subtype_val.comp continuous_snd).mul (hκc.comp continuous_fst))
  have hrf : range f = R := by
    refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨⟨v, hv⟩, rfl⟩
      change φ (1, v) ∈ R
      by_cases hvc : v ∈ range c
      · obtain ⟨q, rfl⟩ := hvc
        have hq : 0 < q.2.1 0 := (hcint q).1 hv
        have hlt : κ q.1 < h (κ q.1) (q.2.1 0) := by
          have := hmono _ (hκb q.1).1 (hκb q.1).2 hq
          rwa [hh0] at this
        have h0 : 0 ≤ h (κ q.1) (q.2.1 0) := (hκb q.1).1.trans hlt.le
        rw [hfc q h0]
        refine ⟨(hcint _).2 ((hκb q.1).1.trans_lt hlt), ?_⟩
        rintro ⟨w, hw, e⟩
        have e' := hc.isOpenEmbedding.injective e
        rw [e'] at hw
        exact not_le.2 hlt hw
      · rw [hφn 1 v hvc]
        exact ⟨hv, fun h' => hvc (image_subset_range c _ h')⟩
    obtain ⟨hvi, hvn⟩ := hv
    by_cases hvc : v ∈ range c
    · obtain ⟨q, rfl⟩ := hvc
      have hq : κ q.1 < q.2.1 0 := not_le.1 fun h' => hvn ⟨q, h', rfl⟩
      have ht : 0 < ginv (κ q.1) (q.2.1 0) := hgpos _ _ (hκb _).1 (hκb _).2 hq
      have e : h (κ q.1) (ginv (κ q.1) (q.2.1 0)) = q.2.1 0 :=
        hgr _ _ (hκb _).1 (hκb _).2 hq.le
      refine ⟨⟨c (q.1, halfLine _ ht.le), (hcint _).2 ht⟩, ?_⟩
      change φ (1, c (q.1, halfLine _ ht.le)) = c q
      rw [hfc _ (((hκb q.1).1.trans hq.le).trans_eq e.symm)]
      refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
      ext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact e
    · exact ⟨⟨v, hvi⟩, hφn 1 v hvc⟩
  have hcgc : ∀ w ∈ range c, c (gc w) = w := by
    rintro w ⟨q, rfl⟩
    rw [hgc]
  have hreal : ContMDiff ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun q : M × EuclideanHalfSpace 1 => (κ q.1, q.2.1 0) :=
    (hκs.comp contMDiff_fst).prodMk_space (contMDiff_halfLineCoordinate.comp contMDiff_snd)
  have hlifts : ContMDiff ((closedModel n).prod (𝓡∂ 1)) ((closedModel n).prod (𝓡∂ 1)) ∞
      fun q => lift (1, q) := by
    refine contMDiff_fst.prodMk fun q => ?_
    refine contMDiffAt_halfLine ?_
    have e : (fun q => (lift (1, q)).2.1) = fun q => timeCoordinate (h (κ q.1) (q.2.1 0)) := by
      funext q
      ext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hl2 q
    rw [e]
    exact (contMDiff_timeCoordinate.comp (hhs.contMDiff.comp hreal)) q
  have hfs : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ f := by
    intro v
    refine ContMDiffAt.comp v (g := fun w => φ (1, w)) ?_ contMDiff_subtype_val.contMDiffAt
    by_cases hvc : v.1 ∈ range c
    · obtain ⟨q, hq⟩ := hvc
      have h₁ : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
          (fun w => c (lift (1, gc w))) (c q) :=
        (hc.isLocalDiffeomorph.contMDiff _).comp (c q)
          ((hlifts (gc (c q))).comp (c q) (hgcs q))
      rw [hq] at h₁
      refine h₁.congr_of_eventuallyEq ?_
      filter_upwards [hc.isOpenEmbedding.isOpen_range.mem_nhds ⟨q, hq⟩] with w hw
      rw [← hφc 1 (gc w), hcgc w hw]
    · have hvK : v.1 ∉ KT := fun h' => hvc (image_subset_range c _ h')
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hKTc.isClosed.isOpen_compl.mem_nhds hvK] with w hw
      exact hφT 1 w hw
  set g : V → U := invFun f with hg
  have hgf : ∀ a, g (f a) = a := leftInverse_invFun hfi
  have hgsm : ∀ a, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
      (fun v => (g v).1) (f a) := by
    intro a
    by_cases hac : a.1 ∈ range c
    · obtain ⟨q, hq⟩ := hac
      have hq0 : 0 < q.2.1 0 := (hcint q).1 (by rw [hq]; exact a.2)
      have hlt : κ q.1 < h (κ q.1) (q.2.1 0) := by
        have := hmono _ (hκb q.1).1 (hκb q.1).2 hq0
        rwa [hh0] at this
      have h0 : 0 ≤ h (κ q.1) (q.2.1 0) := (hκb q.1).1.trans hlt.le
      set p : M × EuclideanHalfSpace 1 := (q.1, halfLine _ h0) with hp
      have hfa : f a = c p := by
        change φ (1, a.1) = c p
        rw [← hq]
        exact hfc q h0
      obtain ⟨Li, hLi, hLie⟩ := hgs (κ q.1) (q.2.1 0) (hκb _).1 (hκb _).2
      set m : M × EuclideanHalfSpace 1 → ℝ × ℝ := fun r => (κ r.1, r.2.1 0) with hm
      have hmp : m p = (κ q.1, h (κ q.1) (q.2.1 0)) := rfl
      set G : M × EuclideanHalfSpace 1 → M × EuclideanHalfSpace 1 := fun r =>
        (r.1, halfLine (max 0 (Li (m r)).2) (le_max_left _ _)) with hG
      have hLm : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun r => Li (m r)) p := by
        rw [← hmp] at hLi
        exact hLi.contMDiffAt.comp p (hreal p)
      have hpos : 0 < (Li (m p)).2 := by
        have h₁ := hLie.self_of_nhds
        rw [← hmp] at h₁
        have h₂ : (Li (m p)).1 = κ q.1 := h₁.1
        have h₃ : h (Li (m p)).1 (Li (m p)).2 = h (κ q.1) (q.2.1 0) := h₁.2
        rw [h₂] at h₃
        rw [(hmono _ (hκb q.1).1 (hκb q.1).2).injective h₃]
        exact hq0
      have hGs : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) ((closedModel n).prod (𝓡∂ 1)) ∞
          G p := by
        refine contMDiffAt_fst.prodMk (contMDiffAt_halfLine ?_)
        have h₁ : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
            (fun r => (Li (m r)).2) p :=
          (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞)).contMDiff.contMDiffAt.comp p hLm
        refine (contMDiff_timeCoordinate.contMDiffAt.comp p h₁).congr_of_eventuallyEq ?_
        filter_upwards [h₁.continuousAt.eventually (lt_mem_nhds hpos)] with r hr
        change timeCoordinate (max 0 (Li (m r)).2) = timeCoordinate (Li (m r)).2
        rw [max_eq_right hr.le]
      have hgcp : gc (c p) = p := hgc p
      have h₁ : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
          (fun v => c (G (gc v))) (c p) := by
        refine (hc.isLocalDiffeomorph.contMDiff _).comp (c p)
          (ContMDiffAt.comp (c p) (g := G) ?_ (hgcs p))
        rw [hgcp]
        exact hGs
      rw [hfa]
      refine h₁.congr_of_eventuallyEq ?_
      have hgct : Tendsto gc (𝓝 (c p)) (𝓝 p) := by
        have := (hgcs p).continuousAt.tendsto
        rwa [hgcp] at this
      have hev : ∀ᶠ r in 𝓝 p, (Li (m r)).1 = κ r.1 ∧ h (Li (m r)).1 (Li (m r)).2 = r.2.1 0 := by
        have hmc : ContinuousAt m p := (hreal p).continuousAt
        rw [← hmp] at hLie
        exact hmc.eventually hLie
      have hev' : ∀ᶠ r : M × EuclideanHalfSpace 1 in 𝓝 p, κ r.1 < r.2.1 0 := by
        refine ((hκc.comp continuous_fst).continuousAt).eventually_lt
          ((hcoord.comp continuous_snd).continuousAt) ?_
        exact hlt
      filter_upwards [hgct.eventually (hev.and hev'),
        hc.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self p)] with v hv hvc
      obtain ⟨⟨h₂, h₃⟩, h₄⟩ := hv
      set r := gc v with hr
      have e : h (κ r.1) (Li (m r)).2 = r.2.1 0 := h₂ ▸ h₃
      have ht : 0 < (Li (m r)).2 := by
        refine (hmono _ (hκb r.1).1 (hκb r.1).2).lt_iff_lt.1 ?_
        rw [hh0, e]
        exact h₄
      set b : U := ⟨c (r.1, halfLine _ ht.le), (hcint _).2 ht⟩ with hb
      have hfb : f b = v := by
        change φ (1, c (r.1, halfLine _ ht.le)) = v
        rw [hfc _ (((hκb r.1).1.trans h₄.le).trans_eq e.symm), ← hcgc v hvc, ← hr]
        refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
        ext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact e
      have hgv : g v = b := by rw [← hfb, hgf]
      change (g v).1 = c (G r)
      rw [hgv]
      refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
      ext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (max_eq_right ht.le).symm
    · have haK : a.1 ∉ KT := fun h' => hac (image_subset_range c _ h')
      have hfa : f a = a.1 := hφT 1 _ haK
      rw [hfa]
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hint.mem_nhds a.2, hKTc.isClosed.isOpen_compl.mem_nhds haK] with w hw hwK
      have e : f ⟨w, hw⟩ = w := hφT 1 w hwK
      have e' := hgf ⟨w, hw⟩
      rw [e] at e'
      exact congrArg Subtype.val e'
  have hgc' : ContinuousOn g R := by
    intro w hw
    rw [← hrf] at hw
    obtain ⟨a, rfl⟩ := hw
    exact (IsInducing.subtypeVal.continuousAt_iff.2 (hgsm a).continuousAt).continuousWithinAt
  have hfe : IsOpenEmbedding f := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hfs.continuous hfi fun S hS => ?_
    have e : f '' S = R ∩ g ⁻¹' S := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨hrf ▸ mem_range_self a, Eq.mpr (congrArg (· ∈ S) (hgf a)) ha⟩
      · rintro w ⟨hw, hwS⟩
        rw [← hrf] at hw
        obtain ⟨a, rfl⟩ := hw
        exact ⟨a, Eq.mp (congrArg (· ∈ S) (hgf a)) hwS, rfl⟩
    rw [e]
    exact hgc'.isOpen_inter_preimage hRo hS
  exact isSmoothOpenEmbedding_of_inverse hfe hfs g hgf fun a => contMDiffAt_opens (hgsm a)

end Novikov.HomotopySphere
