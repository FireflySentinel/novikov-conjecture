module

public import Novikov.Fibering.ChapterVI.Pi1
public import Novikov.Fibering.CircleCover
public import Novikov.SmoothCobordism.Slide.CoverHomology
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

noncomputable section

open Set Function Topology Filter
open Novikov.SmoothCobordism Novikov.HomotopySphere Novikov.Fibering.ChapterII
open scoped Manifold ContDiff

namespace Novikov.Fibering.ChapterVI

universe u

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 2))}
  {B : CompactManifold.{u} (closedModel (k + 1))} {β : BoundaryParametrization B M}
  {f : C(M, Circle)} {C : CircleCover f} (S : Splitting β C)

theorem exists_fibreFlow (hg : RegularAtOne β S.map)
    (hbs : ∀ b, Surjective (mfderiv (closedModel (k + 1)) (𝓡 1) (S.map ∘ β) b)) :
    ∃ Φ : BoundaryFlow S.map, {m : M | S.map m = 1} ⊆ Φ.S := by
  set g := S.map with hg'
  have hsub : IsOpen {x : M | Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) g x)} := by
    have h := isOpen_setOf_surjective_perturb (k := k + 1) (g := g) (ρ := 0) hg.smooth
      contMDiff_const
    have e : perturb g 0 0 = g := ContinuousMap.ext fun x => by
      change g x * Circle.exp (0 * 0) = g x
      rw [zero_mul, Circle.exp_zero, mul_one]
    have h2 := h.preimage (Continuous.prodMk_right (X := ℝ) (0 : ℝ))
    change IsOpen {x : M | Surjective
      (mfderiv (manifoldModel (k + 2)) (𝓡 1) (perturb g 0 0) x)} at h2
    rwa [e] at h2
  have hbsurj (b : B) : Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) g (β b)) := by
    have h1 := mfderiv_comp b (I := closedModel (k + 1)) (I' := manifoldModel (k + 2))
      (I'' := 𝓡 1) (hg.smooth.mdifferentiableAt (by simp))
      (β.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
    have h2 := hbs b
    rw [h1] at h2
    exact Surjective.of_comp h2
  have hZsub : (manifoldModel (k + 2)).boundary M ∪ {m | g m = 1} ⊆
      {x : M | Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) g x)} := by
    rintro x (hx | hx)
    · rw [← β.range_eq] at hx
      obtain ⟨b, rfl⟩ := hx
      exact hbsurj b
    · exact hg.regular x hx
  have hZc : IsClosed ((manifoldModel (k + 2)).boundary M ∪ {m | g m = 1}) :=
    ((manifoldModel (k + 2)).isClosed_boundary (M := M) (n := ∞) (by simp)).union
      (isClosed_fibre g)
  obtain ⟨T, hTo, hZT, hTc⟩ := normal_exists_closure_subset hZc hsub hZsub
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := exists_angularFlow (β := β) hg.smooth hTo fun x => by
    by_cases hx : x ∈ closure T
    · exact Or.inl ⟨hTc hx, fun b _ => hbs b⟩
    · exact Or.inr ⟨(closure T)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hx,
        fun y hy => ⟨fun h => hy (subset_closure h),
          fun h => hy (subset_closure (hZT (Or.inl h)))⟩⟩
  exact ⟨⟨T, hTo, fun x hx => hZT (Or.inl hx), Φ, h1, h2, h3, h4, h5⟩,
    fun x hx => hZT (Or.inr hx)⟩

theorem exists_flow_width (Φ : BoundaryFlow S.map) (hN : {m : M | S.map m = 1} ⊆ Φ.S) :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∀ m : M, |angle S.map 1 m| < δ → ∀ s : ℝ, |s| ≤ 2 * δ →
      Φ.map m s ∈ Φ.S := by
  obtain ⟨ρ, hρ, hρN⟩ : ∃ ρ > (0 : ℝ), ∀ᶠ m in 𝓝ˢ {m : M | S.map m = 1}, ∀ s : ℝ, |s| < ρ →
      Φ.map m s ∈ Φ.S := by
    have h : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ m ∈ {m : M | S.map m = 1}, ∀ᶠ m' in 𝓝 m,
        ∀ r ∈ uIcc (0 : ℝ) s, Φ.map m' r ∈ Φ.S := by
      have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q ∈ {m : M | S.map m = 1} ×ˢ ({0} : Set ℝ),
          Φ.map q.1 s ∈ Φ.S := by
        refine ((isClosed_fibre S.map).isCompact.prod isCompact_singleton
          ).eventually_forall_of_forall_eventually fun q hq => ?_
        have hc : Continuous fun z : ℝ × (M × ℝ) => Φ.map z.2.1 z.1 :=
          Φ.continuous.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
        refine hc.continuousAt.preimage_mem_nhds (Φ.isOpen.mem_nhds ?_)
        change Φ.map q.1 0 ∈ Φ.S
        rw [Φ.zero]
        exact hN hq.1
      obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 h1
      refine Metric.eventually_nhds_iff.2 ⟨r / 2, by positivity, fun s hs m hm => ?_⟩
      have hs' : |s| < r / 2 := by rwa [Real.dist_eq, sub_zero] at hs
      have h2 : ∀ᶠ m' in 𝓝 m, ∀ t ∈ Icc (-(r / 2)) (r / 2), Φ.map m' t ∈ Φ.S := by
        refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
        have hc : Continuous fun z : M × ℝ => Φ.map z.1 z.2 := Φ.continuous
        refine hc.continuousAt.preimage_mem_nhds (Φ.isOpen.mem_nhds ?_)
        refine hr' (y := t) ?_ (m, 0) ⟨hm, rfl⟩
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt (abs_le.2 ht) (by linarith)
      refine h2.mono fun m' hm' t ht => hm' t ?_
      have h3 := abs_lt.1 hs'
      rcases le_total 0 s with h4 | h4
      · rw [uIcc_of_le h4] at ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rw [uIcc_of_ge h4] at ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨r / 2, by positivity, eventually_nhdsSet_iff_forall.2 fun m hm => ?_⟩
    have hp := hr' (y := r / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < r / 2)]
      linarith) m hm
    have hn := hr' (y := -(r / 2)) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < r / 2)]
      linarith) m hm
    filter_upwards [hp, hn] with m' h1 h2 s hs
    have h3 := abs_lt.1 hs
    rcases le_total 0 s with h4 | h4
    · refine h1 s ?_
      rw [uIcc_of_le (by positivity)]
      exact ⟨h4, h3.2.le⟩
    · refine h2 s ?_
      rw [uIcc_of_ge (by linarith)]
      exact ⟨h3.1.le, h4⟩
  obtain ⟨O, hO, hNO, hOs⟩ := eventually_nhdsSet_iff_exists.1 hρN
  obtain ⟨c, hc, hcO⟩ : ∃ c > (0 : ℝ), ∀ m ∉ O, c ≤ ‖(S.map m : ℂ) - 1‖ := by
    rcases Oᶜ.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun m hm => (h.subset hm).elim⟩
    · have hcont : Continuous fun m : M => ‖(S.map m : ℂ) - 1‖ :=
        ((continuous_subtype_val.comp S.map.continuous).sub continuous_const).norm
      obtain ⟨m₀, hm₀, hmin⟩ := hO.isClosed_compl.isCompact.exists_isMinOn h hcont.continuousOn
      refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun h1 => ?_), fun m hm => hmin hm⟩
      exact hm₀ (hNO (show S.map m₀ = 1 from Circle.ext h1))
  refine ⟨min (min c (ρ / 3)) (1 / 2), lt_min (lt_min hc (by positivity)) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun m hm s hs => ?_⟩
  have hmO : m ∈ O := by
    by_contra h
    have h1 := hcO m h
    have h2 : ‖(S.map m : ℂ) - 1‖ ≤ |angle S.map 1 m| := by
      have e : (S.map m : ℂ) = Complex.exp (Complex.I * (angle S.map 1 m : ℂ)) := by
        conv_lhs => rw [eq_mul_exp_angle S.map 1 m, one_mul]
        rw [Circle.coe_exp, mul_comm]
      rw [e]
      exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs _)
    have h3 : |angle S.map 1 m| < c := hm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    exact absurd (h1.trans h2) (not_le.2 h3)
  refine hOs m hmO s (hs.trans_lt ?_)
  have h1 : min (min c (ρ / 3)) (1 / 2) ≤ ρ / 3 := (min_le_left _ _).trans (min_le_right _ _)
  linarith

theorem locallyPathConnectedSpace_total : LocallyPathConnectedSpace C.total := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (ManifoldHalfSpace (k + 2)) M
  exact Novikov.SmoothCobordism.Slide.locallyPathConnectedSpace_of_isLocalHomeomorph
    C.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph

include S in
theorem exists_liftedFlow (Φ : BoundaryFlow S.map) :
    ∃ F : ℝ × C.total → C.total, Continuous F ∧ (∀ x, F (0, x) = x) ∧
      ∀ t x, C.proj (F (t, x)) = Φ.map (C.proj x) t := by
  have := locallyPathConnectedSpace_total (k := k) (C := C)
  have cov : IsCoveringMap C.proj := C.isQuotientCoveringMap.isCoveringMap
  obtain ⟨x₀⟩ : Nonempty C.total := PathConnectedSpace.nonempty
  have : SimplyConnectedSpace (ℝ × C.total) := by
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit ℝ
    exact ((e.prodCongr (ContinuousMap.HomotopyEquiv.refl C.total)).trans
      (Homeomorph.punitProd C.total).toHomotopyEquiv).simplyConnectedSpace
  set φ : C(ℝ × C.total, M) := ⟨fun p => Φ.map (C.proj p.2) p.1,
    Φ.continuous.comp ((C.proj.continuous.comp continuous_snd).prodMk continuous_fst)⟩ with hφ
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts φ (0, x₀) x₀
    (by change C.proj x₀ = Φ.map (C.proj x₀) 0
        rw [Φ.zero])
  have hproj (t : ℝ) (x : C.total) : C.proj (F (t, x)) = Φ.map (C.proj x) t :=
    congrFun hF (t, x)
  refine ⟨F, F.continuous, fun x => ?_, hproj⟩
  have h := cov.eq_of_comp_eq (g₁ := fun x => F (0, x)) (g₂ := id)
    (F.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id
    (funext fun y => by
      change C.proj (F (0, y)) = C.proj y
      rw [hproj, Φ.zero]) x₀ hF0
  exact congrFun h x

theorem height_liftedFlow (Φ : BoundaryFlow S.map) {F : ℝ × C.total → C.total}
    (hF : Continuous F) (hF0 : ∀ x, F (0, x) = x)
    (hproj : ∀ t x, C.proj (F (t, x)) = Φ.map (C.proj x) t) (t : ℝ) (x : C.total)
    (h : ∀ s ∈ uIcc 0 t, Φ.map (C.proj x) s ∈ Φ.S) :
    S.height (F (t, x)) = S.height x + t := by
  set d : ℝ → ℝ := fun s => S.height (F (s, x)) - S.height x - s with hd
  have hdc : Continuous d :=
    ((S.height.continuous.comp (hF.comp (continuous_id.prodMk continuous_const))).sub
      continuous_const).sub continuous_id
  have hmem (s : ℝ) (hs : s ∈ uIcc 0 t) : ∃ n : ℤ, d s = n * (2 * Real.pi) := by
    have he : Circle.exp (S.height (F (s, x))) = Circle.exp (S.height x + s) := by
      rw [S.exp_height, hproj, Circle.exp_add, S.exp_height]
      exact Φ.angle_map _ _ fun r hr => h r (uIcc_subset_uIcc_left hs hr)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
    exact ⟨n, by simp only [hd]; rw [hn]; ring⟩
  have hd0 : d 0 = 0 := by simp [hd, hF0]
  have hz : d t = 0 := by
    obtain ⟨n, hn⟩ := hmem t right_mem_uIcc
    by_contra hne
    have hpi := Real.pi_pos
    have hn0 : n ≠ 0 := fun h0 => hne (by rw [hn, h0, Int.cast_zero, zero_mul])
    have hlarge : 2 * Real.pi ≤ |d t| := by
      rw [hn, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      exact le_mul_of_one_le_left (by positivity) this
    have hmid : Real.pi ∈ uIcc |d 0| |d t| := by
      rw [hd0, abs_zero, uIcc_of_le (abs_nonneg _)]
      exact ⟨hpi.le, by linarith⟩
    obtain ⟨s, hs, hsd⟩ := intermediate_value_uIcc (a := 0) (b := t) hdc.abs.continuousOn hmid
    obtain ⟨m, hm⟩ := hmem s hs
    change |d s| = Real.pi at hsd
    rw [hm, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at hsd
    have h1 : |(m : ℝ)| * 2 = 1 := by
      have := Real.pi_ne_zero
      field_simp at hsd
      linarith
    have h2 : |m| * 2 = 1 := by exact_mod_cast h1
    omega
  have := hz
  simp only [hd] at this
  linarith

theorem angle_proj_eq {x : C.total} {n : ℤ}
    (h : |S.height x - n * (2 * Real.pi)| < Real.pi) :
    angle S.map 1 (C.proj x) = S.height x - n * (2 * Real.pi) := by
  have e : (S.map (C.proj x) : ℂ) =
      Complex.exp (((S.height x - n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
    rw [← S.exp_height, ← Circle.coe_exp]
    congr 1
    refine Circle.exp_eq_exp.2 ⟨n, by ring⟩
  have h1 := abs_lt.1 h
  have h2 : Circle.exp (S.height x - n * (2 * Real.pi)) = S.map (C.proj x) :=
    Circle.ext (by rw [Circle.coe_exp, e])
  rw [angle, inv_one, one_mul, ← h2]
  exact Circle.arg_exp h1.1 h1.2.le

variable (Φ : BoundaryFlow S.map) {F : ℝ × C.total → C.total} (hF : Continuous F)
  (hF0 : ∀ x, F (0, x) = x) (hproj : ∀ t x, C.proj (F (t, x)) = Φ.map (C.proj x) t)
  {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
  (hwidth : ∀ m : M, |angle S.map 1 m| < δ → ∀ s : ℝ, |s| ≤ 2 * δ → Φ.map m s ∈ Φ.S)

include hF hF0 hproj hδ1 hwidth in
theorem height_retraction {x : C.total} {n : ℤ} (hx : |S.height x - n * (2 * Real.pi)| < δ)
    {t : ℝ} (ht : |t| ≤ 2 * δ) : S.height (F (t, x)) = S.height x + t := by
  have h3 := Real.pi_gt_three
  refine height_liftedFlow S Φ hF hF0 hproj t x fun s hs => ?_
  refine hwidth _ ?_ s ?_
  · rw [angle_proj_eq S (n := n) (hx.trans (by linarith))]
    exact hx
  · have h1 := abs_le.1 ht
    refine abs_le.2 ?_
    rcases le_total 0 t with h2 | h2
    · rw [uIcc_of_le h2] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [uIcc_of_ge h2] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

include hF hF0 hproj hδ hδ1 hwidth in
theorem simplyConnectedSpace_band (n : ℤ)
    [SimplyConnectedSpace {x : C.total | S.height x = n * (2 * Real.pi)}] :
    SimplyConnectedSpace {x : C.total | |S.height x - n * (2 * Real.pi)| < δ} := by
  set c : ℝ := n * (2 * Real.pi) with hc
  set A : Set C.total := {x | |S.height x - c| < δ} with hA
  have key (s : unitInterval) (x : A) :
      S.height (F (-(s : ℝ) * (S.height x.1 - c), x.1)) =
        S.height x.1 - s * (S.height x.1 - c) := by
    have hx : |S.height x.1 - c| < δ := x.2
    have hs : |-(s : ℝ) * (S.height x.1 - c)| ≤ 2 * δ := by
      rw [abs_mul, abs_neg, abs_of_nonneg s.2.1]
      have := mul_le_mul s.2.2 hx.le (abs_nonneg _) zero_le_one
      linarith
    rw [height_retraction S Φ hF hF0 hproj hδ1 hwidth (n := n) hx hs]
    ring
  have hmem (s : unitInterval) (x : A) : F (-(s : ℝ) * (S.height x.1 - c), x.1) ∈ A := by
    change |S.height (F _) - c| < δ
    rw [key]
    have hx : |S.height x.1 - c| < δ := x.2
    have e : S.height x.1 - s * (S.height x.1 - c) - c = (1 - s) * (S.height x.1 - c) := by ring
    rw [e, abs_mul, abs_of_nonneg (sub_nonneg.2 s.2.2)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith [s.2.1])) hx
  let H : C(unitInterval × A, A) := ⟨fun p => ⟨_, hmem p.1 p.2⟩, by
    refine Continuous.subtype_mk (hF.comp ?_) _
    exact (((continuous_subtype_val.comp continuous_fst).neg.mul
      ((S.height.continuous.comp (continuous_subtype_val.comp continuous_snd)).sub
        continuous_const)).prodMk (continuous_subtype_val.comp continuous_snd))⟩
  refine simplyConnectedSpace_of_retraction (A := A) (F := {x | S.height x = c})
    (fun x (hx : S.height x = c) => show |S.height x - c| < δ by
      rw [hx, sub_self, abs_zero]
      exact hδ) H (fun x => Subtype.ext ?_) (fun x => ?_) fun x hx => Subtype.ext ?_
  · change F (-((0 : unitInterval) : ℝ) * (S.height x.1 - c), x.1) = x.1
    rw [Set.Icc.coe_zero, neg_zero, zero_mul, hF0]
  · change S.height (F (-((1 : unitInterval) : ℝ) * (S.height x.1 - c), x.1)) = c
    rw [key, Set.Icc.coe_one, one_mul, sub_sub_cancel]
  · change F (-((1 : unitInterval) : ℝ) * (S.height x.1 - c), x.1) = x.1
    rw [show S.height x.1 = c from hx, sub_self, mul_zero, hF0]

include hF hF0 hproj hδ hδ1 hwidth in
theorem simplyConnectedSpace_slab [SimplyConnectedSpace S.fibre] :
    SimplyConnectedSpace {x : C.total | 0 ≤ S.height x ∧ S.height x ≤ 2 * Real.pi} := by
  have h3 := Real.pi_gt_three
  have h0 : SimplyConnectedSpace {x : C.total | S.height x = ((0 : ℤ) : ℝ) * (2 * Real.pi)} := by
    have e : {x : C.total | S.height x = ((0 : ℤ) : ℝ) * (2 * Real.pi)} = S.fibre := by
      ext x
      change S.height x = ((0 : ℤ) : ℝ) * (2 * Real.pi) ↔ S.height x = 0
      rw [Int.cast_zero, zero_mul]
    rw [e]
    infer_instance
  have h1 : SimplyConnectedSpace {x : C.total | S.height x = ((1 : ℤ) : ℝ) * (2 * Real.pi)} := by
    have hinv : C.t⁻¹ = C.tinv := C.tinv_eq.symm
    let e : S.fibre ≃ₜ {x : C.total | S.height x = ((1 : ℤ) : ℝ) * (2 * Real.pi)} :=
      (Homeomorph.smul C.t).subtype fun x => by
        change S.height x = 0 ↔ S.height (C.t • x) = ((1 : ℤ) : ℝ) * (2 * Real.pi)
        rw [S.height_smul, C.degree_t, toAdd_ofAdd, Int.cast_one, mul_one, one_mul]
        exact ⟨fun h => by rw [h, zero_add], fun h => by linarith⟩
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  have hb0 := simplyConnectedSpace_band S Φ hF hF0 hproj hδ hδ1 hwidth 0
  have hb1 := simplyConnectedSpace_band S Φ hF hF0 hproj hδ hδ1 hwidth 1
  have hh : Continuous S.height := S.height.continuous
  set U : Set C.total := {x | -δ < S.height x} with hU
  set V : Set C.total := {x | S.height x < δ} with hV
  have hUo : IsOpen U := isOpen_lt continuous_const hh
  have hVo : IsOpen V := isOpen_lt hh continuous_const
  have hc : U ∪ V = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases lt_or_ge (S.height x) δ with h | h
    · exact Or.inr h
    · exact Or.inl (show -δ < S.height x by linarith)
  have hUV : SimplyConnectedSpace (U ∩ V : Set C.total) := by
    have e : U ∩ V = {x : C.total | |S.height x - ((0 : ℤ) : ℝ) * (2 * Real.pi)| < δ} := by
      ext x
      change -δ < S.height x ∧ S.height x < δ ↔ |S.height x - ((0 : ℤ) : ℝ) * (2 * Real.pi)| < δ
      rw [Int.cast_zero, zero_mul, sub_zero, abs_lt]
    rw [e]
    exact hb0
  have hUs : SimplyConnectedSpace U := simplyConnectedSpace_of_cover hUo hVo hc
  set U' : Set U := {x | S.height x.1 < 2 * Real.pi + δ} with hU'
  set V' : Set U := {x | 2 * Real.pi - δ < S.height x.1} with hV'
  have hU'o : IsOpen U' := isOpen_lt (hh.comp continuous_subtype_val) continuous_const
  have hV'o : IsOpen V' := isOpen_lt continuous_const (hh.comp continuous_subtype_val)
  have hc' : U' ∪ V' = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases lt_or_ge (S.height x.1) (2 * Real.pi + δ) with h | h
    · exact Or.inl h
    · exact Or.inr (show 2 * Real.pi - δ < S.height x.1 by linarith)
  have hUV' : SimplyConnectedSpace (U' ∩ V' : Set U) := by
    set R : Set C.total := {x | |S.height x - ((1 : ℤ) : ℝ) * (2 * Real.pi)| < δ} with hR
    have hRm (y : C.total) : y ∈ R ↔ 2 * Real.pi - δ < S.height y ∧
        S.height y < 2 * Real.pi + δ := by
      change |S.height y - ((1 : ℤ) : ℝ) * (2 * Real.pi)| < δ ↔ _
      rw [Int.cast_one, one_mul, abs_lt]
      exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    have hRU (x : R) : (x : C.total) ∈ U := by
      have := ((hRm x.1).1 x.2).1
      change -δ < S.height x.1
      linarith
    let j : R → (U' ∩ V' : Set U) := fun x =>
      ⟨⟨x.1, hRU x⟩, ((hRm x.1).1 x.2).2, ((hRm x.1).1 x.2).1⟩
    let i : (U' ∩ V' : Set U) → R := fun x => ⟨x.1.1, (hRm _).2 ⟨x.2.2, x.2.1⟩⟩
    have hi : Continuous i := continuous_induced_rng.2
      (show Continuous fun x : (U' ∩ V' : Set U) => (x.1.1 : C.total) from
        continuous_subtype_val.comp continuous_subtype_val)
    have hj : Continuous j := continuous_induced_rng.2 (continuous_induced_rng.2
      (show Continuous fun x : R => (x.1 : C.total) from continuous_subtype_val))
    let e : (U' ∩ V' : Set U) ≃ₜ R :=
      { toFun := i
        invFun := j
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        continuous_toFun := hi
        continuous_invFun := hj }
    have : SimplyConnectedSpace R := hb1
    exact e.toHomotopyEquiv.simplyConnectedSpace
  have hW : SimplyConnectedSpace U' := simplyConnectedSpace_of_cover hU'o hV'o hc'
  set A : Set C.total := {x | -δ < S.height x ∧ S.height x < 2 * Real.pi + δ} with hA
  have hAs : SimplyConnectedSpace A := by
    let i : U' → A := fun x => ⟨x.1.1, x.1.2, x.2⟩
    let j : A → U' := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
    have hi : Continuous i := continuous_induced_rng.2
      (show Continuous fun x : U' => (x.1.1 : C.total) from
        continuous_subtype_val.comp continuous_subtype_val)
    have hj : Continuous j := continuous_induced_rng.2 (continuous_induced_rng.2
      (show Continuous fun x : A => (x.1 : C.total) from continuous_subtype_val))
    let e : U' ≃ₜ A :=
      { toFun := i
        invFun := j
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        continuous_toFun := hi
        continuous_invFun := hj }
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  set cl : ℝ → ℝ := fun t => max 0 (min t (2 * Real.pi)) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclmem (t : ℝ) : 0 ≤ cl t ∧ cl t ≤ 2 * Real.pi :=
    ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩
  have hclid (t : ℝ) (h1 : 0 ≤ t) (h2 : t ≤ 2 * Real.pi) : cl t = t := by
    simp only [hcl]
    rw [min_eq_left h2, max_eq_right h1]
  have key (s : unitInterval) (x : A) :
      S.height (F ((s : ℝ) * (cl (S.height x.1) - S.height x.1), x.1)) =
        S.height x.1 + s * (cl (S.height x.1) - S.height x.1) := by
    have hx : -δ < S.height x.1 ∧ S.height x.1 < 2 * Real.pi + δ := x.2
    rcases lt_or_ge (S.height x.1) 0 with hlo | hlo
    · have e : cl (S.height x.1) = 0 := by
        simp only [hcl]
        exact max_eq_left ((min_le_left _ _).trans hlo.le)
      refine height_retraction S Φ hF hF0 hproj hδ1 hwidth (n := 0) (by
        rw [Int.cast_zero, zero_mul, sub_zero, abs_lt]
        exact ⟨hx.1, by linarith⟩) ?_
      rw [e, zero_sub, abs_mul, abs_of_nonneg s.2.1, abs_neg, abs_of_neg hlo]
      have := mul_le_of_le_one_left (show 0 ≤ -S.height x.1 by linarith) s.2.2
      linarith [hx.1]
    rcases le_or_gt (S.height x.1) (2 * Real.pi) with hhi | hhi
    · rw [hclid _ hlo hhi, sub_self, mul_zero, add_zero, hF0]
    · have e : cl (S.height x.1) = 2 * Real.pi := by
        simp only [hcl]
        rw [min_eq_right hhi.le, max_eq_right (by positivity)]
      refine height_retraction S Φ hF hF0 hproj hδ1 hwidth (n := 1) (by
        rw [Int.cast_one, one_mul, abs_lt]
        exact ⟨by linarith, by linarith [hx.2]⟩) ?_
      rw [e, abs_mul, abs_of_nonneg s.2.1, abs_of_neg (show 2 * Real.pi - S.height x.1 < 0 by
        linarith)]
      have := mul_le_of_le_one_left (show 0 ≤ -(2 * Real.pi - S.height x.1) by linarith) s.2.2
      linarith [hx.2]
  have hmem (s : unitInterval) (x : A) :
      F ((s : ℝ) * (cl (S.height x.1) - S.height x.1), x.1) ∈ A := by
    have hx : -δ < S.height x.1 ∧ S.height x.1 < 2 * Real.pi + δ := x.2
    change -δ < S.height (F _) ∧ S.height (F _) < 2 * Real.pi + δ
    rw [key]
    have hc1 := hclmem (S.height x.1)
    have e : S.height x.1 + s * (cl (S.height x.1) - S.height x.1) =
        (1 - s) * S.height x.1 + s * cl (S.height x.1) := by ring
    rw [e]
    have hI : (1 - (s : ℝ)) * S.height x.1 + s * cl (S.height x.1) ∈
        Ioo (-δ) (2 * Real.pi + δ) :=
      (convex_Ioo (-δ) (2 * Real.pi + δ)) ⟨hx.1, hx.2⟩
        ⟨by linarith [hc1.1], by linarith [hc1.2]⟩ (sub_nonneg.2 s.2.2) s.2.1 (by ring)
    exact hI
  let H : C(unitInterval × A, A) := ⟨fun p => ⟨_, hmem p.1 p.2⟩, by
    refine Continuous.subtype_mk (hF.comp ?_) _
    exact ((continuous_subtype_val.comp continuous_fst).mul
      ((hclc.comp (hh.comp (continuous_subtype_val.comp continuous_snd))).sub
        (hh.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
      (continuous_subtype_val.comp continuous_snd)⟩
  set W : Set C.total := {x | 0 ≤ S.height x ∧ S.height x ≤ 2 * Real.pi} with hW'
  have hWA : W ⊆ A := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let i : C(W, A) := ⟨fun x => ⟨x.1, hWA x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hend (x : A) : (H (1, x)).1 ∈ W := by
    change 0 ≤ S.height (F (((1 : unitInterval) : ℝ) * (cl (S.height x.1) - S.height x.1), x.1)) ∧
      S.height (F (((1 : unitInterval) : ℝ) * (cl (S.height x.1) - S.height x.1), x.1)) ≤
        2 * Real.pi
    rw [key, Set.Icc.coe_one, one_mul, add_sub_cancel]
    exact hclmem _
  let r : C(A, W) := ⟨fun x => ⟨(H (1, x)).1, hend x⟩,
    (continuous_subtype_val.comp (H.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hri : r.comp i = ContinuousMap.id W := ContinuousMap.ext fun x => Subtype.ext <| by
    change F (((1 : unitInterval) : ℝ) * (cl (S.height x.1) - S.height x.1), x.1) = x.1
    rw [hclid _ x.2.1 x.2.2, sub_self, mul_zero, hF0]
  have hir : (ContinuousMap.id A).Homotopic (i.comp r) :=
    ⟨{ toContinuousMap := H
       map_zero_left := fun x => Subtype.ext <| by
         change F (((0 : unitInterval) : ℝ) * (cl (S.height x.1) - S.height x.1), x.1) = x.1
         rw [Set.Icc.coe_zero, zero_mul, hF0]
       map_one_left := fun x => rfl }⟩
  have e : ContinuousMap.HomotopyEquiv W A :=
    { toFun := i
      invFun := r
      left_inv := by rw [hri]
      right_inv := hir.symm }
  exact e.simplyConnectedSpace

def slab : Set C.total := {x | 0 ≤ S.height x ∧ S.height x ≤ 2 * Real.pi}

instance : MulAction C.G (slab S) where
  smul γ x := ⟨(γ : C.group) • x.1, by
    have h : S.height ((γ : C.group) • x.1) = S.height x.1 := S.height_smul_ker γ x.1
    change 0 ≤ S.height ((γ : C.group) • x.1) ∧ S.height ((γ : C.group) • x.1) ≤ 2 * Real.pi
    rw [h]
    exact x.2⟩
  one_smul x := Subtype.ext (one_smul C.group x.1)
  mul_smul a b x := Subtype.ext (mul_smul (a : C.group) (b : C.group) x.1)

instance : ContinuousConstSMul C.G (slab S) :=
  ⟨fun γ => continuous_induced_rng.2
    ((continuous_const_smul (γ : C.group)).comp continuous_subtype_val)⟩

theorem mem_cutSet_of_slab (x : slab S) : (C.proj x.1, S.height x.1) ∈ cutSet S.map :=
  ⟨S.exp_height x.1, x.2⟩

def slabMap (x : slab S) : Cut S.map := ⟨_, mem_cutSet_of_slab S x⟩

theorem continuous_slabMap : Continuous (slabMap S) :=
  Continuous.subtype_mk ((C.proj.continuous.comp continuous_subtype_val).prodMk
    (S.height.continuous.comp continuous_subtype_val)) _

theorem surjective_slabMap : Surjective (slabMap S) := by
  rintro ⟨⟨m, t⟩, he, ht⟩
  obtain ⟨x, rfl⟩ : ∃ x, C.proj x = m := C.isQuotientCoveringMap.toIsQuotientMap.surjective m
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (he.trans (S.exp_height x).symm)
  have hh : S.height (C.t ^ n • x) = t := by
    rw [S.height_smul, map_zpow, C.degree_t, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one,
      show t = S.height x + n * (2 * Real.pi) from hn]
    ring
  have hp : C.proj (C.t ^ n • x) = C.proj x :=
    C.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨C.t ^ n, rfl⟩
  have ht' : 0 ≤ t ∧ t ≤ 2 * Real.pi := ht
  refine ⟨⟨C.t ^ n • x, by
    change 0 ≤ S.height _ ∧ S.height _ ≤ 2 * Real.pi
    rw [hh]
    exact ht'⟩, Subtype.ext (Prod.ext hp hh)⟩

theorem slabMap_eq_iff (x y : slab S) : slabMap S x = slabMap S y ↔ x ∈ MulAction.orbit C.G y := by
  constructor
  · intro h
    have h1 := congrArg (fun w : Cut S.map => w.1.1) h
    have h2 := congrArg (fun w : Cut S.map => w.1.2) h
    change C.proj x.1 = C.proj y.1 at h1
    change S.height x.1 = S.height y.1 at h2
    obtain ⟨γ, hγ⟩ := C.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 h1
    have hγ' : γ • y.1 = x.1 := hγ
    rw [← hγ', S.height_smul] at h2
    have h3 : (2 * Real.pi) * ((Multiplicative.toAdd (C.degree γ) : ℤ) : ℝ) = 0 :=
      add_eq_left.1 h2
    have h4 : Multiplicative.toAdd (C.degree γ) = 0 := by
      have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
      exact_mod_cast (mul_eq_zero.1 h3).resolve_left hpi
    exact ⟨⟨γ, (C.mem_G γ).2 (toAdd_eq_zero.1 h4)⟩, Subtype.ext hγ'⟩
  · rintro ⟨γ, rfl⟩
    refine Subtype.ext (Prod.ext ?_ (S.height_smul_ker γ y.1))
    exact C.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨(γ : C.group), rfl⟩

include S in
theorem isOpenMap_slabMap : IsOpenMap (slabMap S) := by
  intro W hW
  obtain ⟨W', hW', hWW⟩ := isOpen_induced_iff.1 hW
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, hxe, he⟩ := C.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph x.1
  set m := C.proj x.1 with hm
  have hesymm : e.symm m = x.1 := by
    rw [hm, he]
    exact e.left_inv hxe
  have hmt : m ∈ e.target := by
    rw [hm, he]
    exact e.map_source hxe
  set z := S.map m with hz
  set t := S.height x.1 with ht
  set sec : M → ℝ := fun m' => S.height (e.symm m') with hsec
  have hsecc : ContinuousAt sec m :=
    S.height.continuous.continuousAt.comp (e.continuousAt_symm hmt)
  have hac : ContinuousOn (angle S.map z) (angleDomain S.map z) :=
    (contMDiffOn_angle S.smooth z).continuousOn
  have hθc : ContinuousAt (angle S.map z) m :=
    hac.continuousAt ((isOpen_angleDomain S.map.continuous z).mem_nhds
      (hz ▸ mem_angleDomain S.map m))
  have hθ0 : angle S.map z m = 0 := by rw [hz, angle_self_value]
  have hsec0 : sec m = t := by
    change S.height (e.symm m) = t
    rw [hesymm]
  have hmd' : ∀ᶠ m' in 𝓝 m, m' ∈ angleDomain S.map z :=
    (isOpen_angleDomain S.map.continuous z).mem_nhds (hz ▸ mem_angleDomain S.map m)
  have h1 : ∀ᶠ m' in 𝓝 m, m' ∈ e.target ∧ e.symm m' ∈ W' ∧ sec m' = t + angle S.map z m' ∧
      m' ∈ angleDomain S.map z := by
    have hW'm : ∀ᶠ m' in 𝓝 m, e.symm m' ∈ W' := by
      refine (e.continuousAt_symm hmt).preimage_mem_nhds (hW'.mem_nhds ?_)
      rw [hesymm]
      exact (Set.ext_iff.1 hWW x).2 hx
    have hclose : ∀ᶠ m' in 𝓝 m, |sec m' - (t + angle S.map z m')| < Real.pi := by
      have hc : ContinuousAt (fun m' => |sec m' - (t + angle S.map z m')|) m :=
        (hsecc.sub (continuousAt_const.add hθc)).abs
      refine hc.eventually (gt_mem_nhds ?_)
      change |sec m - (t + angle S.map z m)| < Real.pi
      rw [hsec0, hθ0, add_zero, sub_self, abs_zero]
      exact Real.pi_pos
    filter_upwards [e.open_target.mem_nhds hmt, hW'm, hclose, hmd'] with m' h1 h2 h3 h4'
    refine ⟨h1, h2, ?_, h4'⟩
    have hp : C.proj (e.symm m') = m' := by
      rw [he]
      exact e.right_inv h1
    have hexp : Circle.exp (sec m') = Circle.exp (t + angle S.map z m') := by
      change Circle.exp (S.height (e.symm m')) = _
      rw [S.exp_height, hp, Circle.exp_add, ht, S.exp_height, ← hm, ← hz]
      exact eq_mul_exp_angle S.map z m'
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hexp
    have h4 : n = 0 := by
      rw [hn, add_sub_cancel_left, abs_mul,
        abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity [Real.pi_pos])] at h3
      have h5 : |(n : ℝ)| < 1 := by
        by_contra hcon
        have := mul_le_mul_of_nonneg_right (not_lt.1 hcon)
          (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
        linarith [Real.pi_pos]
      have : |n| < 1 := by exact_mod_cast h5
      exact Int.abs_lt_one_iff.1 this
    rw [hn, h4, Int.cast_zero, zero_mul, add_zero]
  obtain ⟨O, hO, hOo, hmO⟩ := _root_.eventually_nhds_iff.1 h1
  set N : Set (Cut S.map) := {w | w.1.1 ∈ O ∧ |w.1.2 - (t + angle S.map z w.1.1)| < Real.pi}
    with hN
  have hNo : IsOpen N := by
    have hfst : Continuous fun w : Cut S.map => w.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hdom : O ⊆ angleDomain S.map z := fun m' hm' => (hO m' hm').2.2.2
    have hc : ContinuousOn (fun w : Cut S.map => |w.1.2 - (t + angle S.map z w.1.1)|)
        {w | w.1.1 ∈ O} := by
      refine (((continuous_snd.comp continuous_subtype_val).continuousOn).sub
        (continuousOn_const.add ?_)).abs
      exact hac.comp hfst.continuousOn fun w hw => hdom hw
    exact hc.isOpen_inter_preimage (hOo.preimage hfst) isOpen_Iio
  refine ⟨N, ?_, hNo, hmO, by
    change |S.height x.1 - (t + angle S.map z m)| < Real.pi
    rw [hθ0, add_zero, ← ht, sub_self, abs_zero]
    exact Real.pi_pos⟩
  intro w hw
  obtain ⟨h2, h3, h4, -⟩ := hO _ hw.1
  have hexp : Circle.exp w.1.2 = Circle.exp (t + angle S.map z w.1.1) := by
    rw [w.2.1, Circle.exp_add, ht, S.exp_height, ← hm, ← hz]
    exact eq_mul_exp_angle S.map z _
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hexp
  have hn0 : n = 0 := by
    have h5 := hw.2
    rw [hn, add_sub_cancel_left, abs_mul,
      abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity [Real.pi_pos])] at h5
    have h6 : |(n : ℝ)| < 1 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon)
        (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      linarith [Real.pi_pos]
    have : |n| < 1 := by exact_mod_cast h6
    exact Int.abs_lt_one_iff.1 this
  have hwt : sec w.1.1 = w.1.2 := by
    rw [h4, hn, hn0, Int.cast_zero, zero_mul, add_zero]
  have hslab : e.symm w.1.1 ∈ slab S := by
    change 0 ≤ sec w.1.1 ∧ sec w.1.1 ≤ 2 * Real.pi
    rw [hwt]
    exact w.2.2
  refine ⟨⟨_, hslab⟩, (Set.ext_iff.1 hWW ⟨_, hslab⟩).1 h3, Subtype.ext (Prod.ext ?_ hwt)⟩
  change C.proj (e.symm w.1.1) = w.1.1
  rw [he]
  exact e.right_inv h2

theorem isQuotientCoveringMap_slabMap : IsQuotientCoveringMap (slabMap S) C.G where
  toIsQuotientMap := (isOpenMap_slabMap S).isQuotientMap (continuous_slabMap S)
    (surjective_slabMap S)
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := fun {x y} => slabMap_eq_iff S x y
  disjoint x := by
    obtain ⟨U, hU, h⟩ := C.isQuotientCoveringMap.disjoint x.1
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
      fun γ hγ => ?_⟩
    obtain ⟨y, ⟨z, hz, hzy⟩, hy⟩ := hγ
    have h1 : (γ : C.group) = 1 := by
      refine h (γ : C.group) ⟨y.1, ⟨z.1, hz, ?_⟩, hy⟩
      exact congrArg Subtype.val hzy
    exact Subtype.ext h1

end Novikov.Fibering.ChapterVI
