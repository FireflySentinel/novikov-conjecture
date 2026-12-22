module

public import Novikov.WallSurgery.Immersion.DiscDefs
public import Novikov.WallSurgery.Immersion.CubeCell
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery

variable {i n : ℕ}

theorem exists_cellExtension_zero (hin : 0 < n) {h b : 𝔼 n → 𝔼 n}
    {L : 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n} {A U : Set (𝔼 n)} (hU : IsOpen U) (hcore : roundCore 0 n ⊆ U)
    (hb : ContinuousOn b U) (hL : ContinuousOn L U) (hLi : ∀ x ∈ U, Injective (L x)) :
    Nonempty (CellExtension 0 n hin.le h b L A U) := by
  have h0 : (0 : 𝔼 n) ∈ U := hcore ⟨0, mem_closedBall_self zero_le_one, map_zero _⟩
  set g : 𝔼 n → 𝔼 n := fun x => b 0 + L 0 x with hg
  have hDg : ∀ x, fderiv ℝ g x = L 0 := fun x =>
    (((L 0).hasFDerivAt (x := x)).const_add (b 0)).fderiv
  set S : Set (𝔼 n) := {x | x ∈ U ∧ ∀ s : I,
    Injective ⇑((1 - (s : ℝ)) • L x + (s : ℝ) • L 0 : 𝔼 n →L[ℝ] 𝔼 n)} with hS
  have hS0 : S ∈ 𝓝 (0 : 𝔼 n) := by
    have h1 : ∀ᶠ x in 𝓝 (0 : 𝔼 n), ∀ s ∈ (univ : Set I),
        Injective ⇑((1 - (s : ℝ)) • L x + (s : ℝ) • L 0 : 𝔼 n →L[ℝ] 𝔼 n) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
      have h2 : ContinuousAt (fun q : 𝔼 n × I => L q.1) (0, s) :=
        (hL.continuousAt (hU.mem_nhds h0)).comp_of_eq continuous_fst.continuousAt rfl
      have h3 : ContinuousAt (fun q : 𝔼 n × I => (q.2 : ℝ)) (0, s) :=
        (continuous_subtype_val.comp continuous_snd).continuousAt
      have hc : ContinuousAt (fun q : 𝔼 n × I =>
          ((1 - (q.2 : ℝ)) • L q.1 + (q.2 : ℝ) • L 0 : 𝔼 n →L[ℝ] 𝔼 n)) (0, s) :=
        ((continuousAt_const.sub h3).smul h2).add (h3.smul continuousAt_const)
      refine hc.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
      have h4 : ((1 - (s : ℝ)) • L 0 + (s : ℝ) • L 0 : 𝔼 n →L[ℝ] 𝔼 n) = L 0 := by module
      change Injective ⇑((1 - (s : ℝ)) • L 0 + (s : ℝ) • L 0 : 𝔼 n →L[ℝ] 𝔼 n)
      rw [h4]
      exact hLi 0 h0
    filter_upwards [hU.mem_nhds h0, h1] with x h2 h3
    exact ⟨h2, fun s => h3 s (mem_univ _)⟩
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.1 hS0
  have hrU : ball (0 : 𝔼 n) r ⊆ U := fun x hx => (hrS hx).1
  have htc : Continuous fun w : I × 𝔼 n => (w.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hgc : Continuous fun w : I × 𝔼 n => g w.2 :=
    continuous_const.add ((L 0).continuous.comp continuous_snd)
  refine ⟨⟨ball 0 r, ∅, g, fun t x => (1 - (t : ℝ)) • b x + (t : ℝ) • g x,
    fun t x => (1 - (t : ℝ)) • L x + (t : ℝ) • L 0, isOpen_ball, ?_, hrU, isOpen_empty, ?_,
    empty_subset _, fun x _ h1 => ?_, ?_, fun x _ => ?_, eqOn_empty _ _, ?_, ?_,
    fun t x hx => (hrS hx).2 t, fun x _ => ?_, fun x _ => ?_, fun x _ => ?_, fun x _ => ?_,
    fun _ => eqOn_empty _ _, fun _ => eqOn_empty _ _⟩⟩
  · rintro _ ⟨y, -, rfl⟩
    rw [Subsingleton.elim y 0, map_zero]
    exact mem_ball_self hr
  · rintro _ ⟨y, hy, rfl⟩
    rw [Subsingleton.elim y 0, mem_sphere_zero_iff_norm, norm_zero] at hy
    exact absurd hy zero_ne_one
  · rw [Subsingleton.elim (prCoords hin.le x) 0, norm_zero] at h1
    exact absurd h1 (by norm_num)
  · exact (contDiff_const.add (L 0).contDiff).contDiffOn
  · rw [hDg]
    exact hLi 0 h0
  · exact ((continuous_const.sub htc).continuousOn.smul
      (hb.comp continuousOn_snd fun w hw => hrU hw.2)).add
      (htc.continuousOn.smul hgc.continuousOn)
  · exact ((continuous_const.sub htc).continuousOn.smul
      (hL.comp continuousOn_snd fun w hw => hrU hw.2)).add
      (htc.continuousOn.smul continuousOn_const)
  · change (1 - ((0 : I) : ℝ)) • b x + ((0 : I) : ℝ) • g x = b x
    rw [Set.Icc.coe_zero]
    module
  · change (1 - ((1 : I) : ℝ)) • b x + ((1 : I) : ℝ) • g x = g x
    rw [Set.Icc.coe_one]
    module
  · change (1 - ((0 : I) : ℝ)) • L x + ((0 : I) : ℝ) • L 0 = L x
    rw [Set.Icc.coe_zero]
    module
  · change (1 - ((1 : I) : ℝ)) • L x + ((1 : I) : ℝ) • L 0 = fderiv ℝ g x
    rw [Set.Icc.coe_one, hDg]
    module

theorem exists_cellExtension_of_lt (hin : i < n) {h b : 𝔼 n → 𝔼 n}
    {L : 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n} {A U : Set (𝔼 n)} (hA : IsOpen A) (hrim : roundRim i n ⊆ A)
    (hU : IsOpen U) (hcore : roundCore i n ⊆ U) (hh : ContDiffOn ℝ ∞ h A)
    (hhi : ∀ x ∈ A, Injective (fderiv ℝ h x)) (hb : ContinuousOn b U) (hL : ContinuousOn L U)
    (hLi : ∀ x ∈ U, Injective (L x)) (hbh : ∀ x ∈ A ∩ U, b x = h x ∧ L x = fderiv ℝ h x) :
    Nonempty (CellExtension i n hin.le h b L A U) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact exists_cellExtension_zero hin hU hcore hb hL hLi
  · exact exists_cellExtension hi hin hA hrim hU hcore hh hhi hb hL hLi hbh

variable {q p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

structure Parametrisation (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] where
  toFun : 𝔼 n → M
  inv : M → 𝔼 n
  isOpen_range : IsOpen (range toFun)
  contMDiff : ContMDiff 𝓘(ℝ, 𝔼 n) (closedModel n) ∞ toFun
  contMDiffOn_inv : ContMDiffOn (closedModel n) 𝓘(ℝ, 𝔼 n) ∞ inv (range toFun)
  left_inv : ∀ z, inv (toFun z) = z

theorem Parametrisation.right_inv (P : Parametrisation n M) {y : M} (hy : y ∈ range P.toFun) :
    P.toFun (P.inv y) = y := by
  obtain ⟨z, rfl⟩ := hy
  rw [P.left_inv]

theorem Parametrisation.mdifferentiableAt_inv (P : Parametrisation n M) {y : M}
    (hy : y ∈ range P.toFun) : MDifferentiableAt (closedModel n) 𝓘(ℝ, 𝔼 n) P.inv y :=
  (P.contMDiffOn_inv.contMDiffAt (P.isOpen_range.mem_nhds hy)).mdifferentiableAt (by simp)

theorem Parametrisation.mdifferentiableAt (P : Parametrisation n M) (z : 𝔼 n) :
    MDifferentiableAt 𝓘(ℝ, 𝔼 n) (closedModel n) P.toFun z :=
  (P.contMDiff z).mdifferentiableAt (by simp)

theorem Parametrisation.tangentMap_tangentMap_inv (P : Parametrisation n M)
    {v : TangentBundle (closedModel n) M} (hv : v.proj ∈ range P.toFun) :
    tangentMap 𝓘(ℝ, 𝔼 n) (closedModel n) P.toFun
      (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) P.inv v) = v := by
  obtain ⟨y, w⟩ := v
  have h1 := P.right_inv hv
  have h2 : (P.toFun ∘ P.inv) =ᶠ[𝓝 y] id :=
    Filter.eventually_of_mem (P.isOpen_range.mem_nhds hv) fun a ha => P.right_inv ha
  have h3 := mfderiv_comp y (P.mdifferentiableAt (P.inv y)) (P.mdifferentiableAt_inv hv)
  rw [h2.mfderiv_eq, mfderiv_id] at h3
  have h4 := DFunLike.congr_fun h3 w
  exact Bundle.TotalSpace.ext h1 (heq_of_eq h4.symm)

theorem Parametrisation.injective_mfderiv (P : Parametrisation n M) (z : 𝔼 n) :
    Injective (mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) P.toFun z) := by
  have h1 : (P.inv ∘ P.toFun) = id := funext P.left_inv
  have h2 := mfderiv_comp z (P.mdifferentiableAt_inv (mem_range_self z)) (P.mdifferentiableAt z)
  rw [h1, mfderiv_id] at h2
  intro a b hab
  have h3 := DFunLike.congr_fun h2 a
  have h4 := DFunLike.congr_fun h2 b
  change a = _ at h3
  change b = _ at h4
  rw [h3, h4]
  change mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) P.inv (P.toFun z) _ =
    mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) P.inv (P.toFun z) _
  exact congrArg _ hab

theorem exists_parametrisation [IsManifold (closedModel n) ∞ M] (z : M) (c : 𝔼 n) {R : ℝ}
    (hR : 0 < R) (hsub : ∀ a ∈ ball c R,
      (EuclideanSpace.equiv (Fin n) ℝ) a ∈ (extChartAt (closedModel n) z).target) :
    ∃ P : Parametrisation n M, range P.toFun = (extChartAt (closedModel n) z).source ∩
      (fun y => (EuclideanSpace.equiv (Fin n) ℝ).symm (extChartAt (closedModel n) z y)) ⁻¹'
        ball c R := by
  set e := EuclideanSpace.equiv (Fin n) ℝ with he
  set φ := extChartAt (closedModel n) z with hφ
  set β := OpenPartialHomeomorph.univBall c R with hβ
  have hβs : β.source = univ := OpenPartialHomeomorph.univBall_source c R
  have hβt : β.target = ball c R := OpenPartialHomeomorph.univBall_target c hR
  have hβm : ∀ w, β w ∈ ball c R := fun w => hβt ▸ β.map_source (hβs ▸ mem_univ w)
  set f : 𝔼 n → M := fun w => φ.symm (e (β w)) with hf
  set g : M → 𝔼 n := fun y => β.symm (e.symm (φ y)) with hg
  have hrange : range f = φ.source ∩ (fun y => e.symm (φ y)) ⁻¹' ball c R := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      have h1 := hsub _ (hβm w)
      refine ⟨φ.map_target h1, ?_⟩
      change e.symm (φ (φ.symm (e (β w)))) ∈ ball c R
      rw [φ.right_inv h1, e.symm_apply_apply]
      exact hβm w
    · rintro ⟨h1, h2⟩
      refine ⟨β.symm (e.symm (φ y)), ?_⟩
      change φ.symm (e (β (β.symm (e.symm (φ y))))) = y
      rw [β.right_inv (hβt.symm ▸ h2), e.apply_symm_apply, φ.left_inv h1]
  have hopen : IsOpen (range f) := by
    rw [hrange]
    exact (e.symm.continuous.comp_continuousOn (continuousOn_extChartAt z)).isOpen_inter_preimage
      (isOpen_extChartAt_source z) isOpen_ball
  have hfs : ContMDiff 𝓘(ℝ, 𝔼 n) (closedModel n) ∞ f := by
    have h1 : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, Fin n → ℝ) ∞ fun w => e (β w) :=
      (e.contDiff.comp OpenPartialHomeomorph.contDiff_univBall).contMDiff
    exact (contMDiffOn_extChartAt_symm z).comp_contMDiff h1 fun w => hsub _ (hβm w)
  have hgs : ContMDiffOn (closedModel n) 𝓘(ℝ, 𝔼 n) ∞ g (range f) := by
    have h1 : ContMDiffOn (closedModel n) 𝓘(ℝ, 𝔼 n) ∞ (fun y => e.symm (φ y)) (range f) := by
      refine e.symm.contDiff.contMDiff.comp_contMDiffOn
        ((contMDiffOn_extChartAt (x := z)).mono fun y hy => ?_)
      rw [hrange] at hy
      rw [← extChartAt_source (closedModel n)]
      exact hy.1
    refine (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := c) (r := R)).contMDiffOn.comp h1
      fun y hy => ?_
    rw [hrange] at hy
    exact hy.2
  refine ⟨⟨f, g, hopen, hfs, hgs, fun w => ?_⟩, hrange⟩
  have h1 := hsub _ (hβm w)
  change β.symm (e.symm (φ (φ.symm (e (β w))))) = w
  rw [φ.right_inv h1, e.symm_apply_apply, β.left_inv (hβs ▸ mem_univ w)]

variable [IsManifold (closedModel n) ∞ M] {U : Set (EuclideanSpace ℝ (Fin q) ×
  EuclideanSpace ℝ (Fin p))}

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

def fieldBase (F : FrameFieldOn (q := q) (p := p) n (M := M) U) (x : 𝔽) : M :=
  (F.toFun (x, 0)).proj

theorem toFun_proj (F : FrameFieldOn n (M := M) U) {x : 𝔽} (hx : x ∈ U) (v : 𝔽) :
    (F.toFun (x, v)).proj = fieldBase F x := by
  obtain ⟨y, L, -, h⟩ := F.linear x hx
  rw [fieldBase, h, h]

theorem continuousOn_fieldBase (F : FrameFieldOn n (M := M) U) :
    ContinuousOn (fieldBase F) U :=
  (FiberBundle.continuous_proj (Fin n → ℝ) (TangentSpace (closedModel n))).comp_continuousOn
    (F.continuousOn_toFun.comp (f := fun x : 𝔽 => (x, (0 : 𝔽))) (by fun_prop)
      fun _ hx => ⟨hx, mem_univ _⟩)

structure Holonomic (F : FrameFieldOn n (M := M) U) (A : Set 𝔽) : Prop where
  isImmersionOn : IsImmersionOn n (fieldBase F) A
  eqOn : EqOn F.toFun (derivativeField (fieldBase F)) (A ×ˢ univ)

theorem holonomic_of_local {F : FrameFieldOn n (M := M) U} {A : Set 𝔽}
    (h : ∀ x ∈ A, ∃ g : 𝔽 → M, ∃ O : Set 𝔽, IsOpen O ∧ x ∈ O ∧ IsImmersionOn n g O ∧
      EqOn F.toFun (derivativeField g) (O ×ˢ univ)) : Holonomic F A := by
  have key : ∀ x ∈ A, ∃ g : 𝔽 → M, ContMDiffAt 𝓘(ℝ, 𝔽) (closedModel n) ∞ g x ∧
      Injective (mfderiv 𝓘(ℝ, 𝔽) (closedModel n) g x) ∧ fieldBase F =ᶠ[𝓝 x] g ∧
      ∀ v, F.toFun (x, v) = derivativeField g (x, v) := by
    intro x hx
    obtain ⟨g, O, hO, hxO, hg, he⟩ := h x hx
    have h1 : fieldBase F =ᶠ[𝓝 x] g := by
      refine Filter.eventually_of_mem (hO.mem_nhds hxO) fun y hy => ?_
      exact congrArg Bundle.TotalSpace.proj (he (show (y, (0 : 𝔽)) ∈ O ×ˢ univ from
        ⟨hy, mem_univ _⟩))
    exact ⟨g, (hg.contMDiffOn x hxO).contMDiffAt (hO.mem_nhds hxO), hg.injective_mfderiv x hxO,
      h1, fun v => he ⟨hxO, mem_univ _⟩⟩
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨g, hg, -, h1, -⟩ := key x hx
    exact (hg.congr_of_eventuallyEq h1).contMDiffWithinAt
  · obtain ⟨g, -, hg, h1, -⟩ := key x hx
    rw [h1.mfderiv_eq]
    exact hg
  · rintro ⟨x, v⟩ ⟨hx, -⟩
    obtain ⟨g, -, -, h1, h2⟩ := key x hx
    rw [h2]
    change tangentMap 𝓘(ℝ, 𝔽) (closedModel n) g ⟨x, v⟩ =
      tangentMap 𝓘(ℝ, 𝔽) (closedModel n) (fieldBase F) ⟨x, v⟩
    refine Bundle.TotalSpace.ext h1.eq_of_nhds.symm (heq_of_eq ?_)
    exact (DFunLike.congr_fun h1.mfderiv_eq v).symm

structure FieldDeformation (F G : FrameFieldOn n (M := M) U) (K : Set 𝔽) where
  family : I → FrameFieldOn n (M := M) U
  continuousOn : ContinuousOn (fun w : I × (𝔽 × 𝔽) => (family w.1).toFun w.2)
    (univ ×ˢ (U ×ˢ univ))
  zero : (family 0).toFun = F.toFun
  one : (family 1).toFun = G.toFun
  outside : ∀ t x v, x ∉ K → (family t).toFun (x, v) = F.toFun (x, v)

def FieldDeformation.refl (F : FrameFieldOn n (M := M) U) : FieldDeformation F F ∅ :=
  ⟨fun _ => F, F.continuousOn_toFun.comp continuousOn_snd fun _ hw => hw.2, rfl, rfl,
    fun _ _ _ _ => rfl⟩

theorem nonempty_fieldDeformation_trans {F G H : FrameFieldOn n (M := M) U} {K K' : Set 𝔽}
    (a : FieldDeformation F G K) (b : FieldDeformation G H K') :
    Nonempty (FieldDeformation F H (K ∪ K')) := by
  set c : I → FrameFieldOn n (M := M) U := fun t =>
    if (t : ℝ) ≤ 1 / 2 then a.family (projIcc 0 1 zero_le_one (2 * t))
    else b.family (projIcc 0 1 zero_le_one (2 * t - 1)) with hc
  have htc : Continuous fun w : I × (𝔽 × 𝔽) => (w.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hp0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  have hcf : ∀ t : I, (c t).toFun = if (t : ℝ) ≤ 1 / 2 then
      (a.family (projIcc 0 1 zero_le_one (2 * t))).toFun
      else (b.family (projIcc 0 1 zero_le_one (2 * t - 1))).toFun := fun t =>
    apply_ite FrameFieldOn.toFun _ _ _
  refine ⟨⟨c, ?_, ?_, ?_, fun t x v hx => ?_⟩⟩
  · have h1 : ContinuousOn (fun w : I × (𝔽 × 𝔽) =>
        (a.family (projIcc 0 1 zero_le_one (2 * (w.1 : ℝ)))).toFun w.2) (univ ×ˢ (U ×ˢ univ)) :=
      a.continuousOn.comp (f := fun w : I × (𝔽 × 𝔽) =>
        (projIcc 0 1 zero_le_one (2 * (w.1 : ℝ)), w.2)) (Continuous.continuousOn
        ((continuous_projIcc.comp (continuous_const.mul htc)).prodMk continuous_snd))
        fun w hw => ⟨mem_univ _, hw.2⟩
    have h2 : ContinuousOn (fun w : I × (𝔽 × 𝔽) =>
        (b.family (projIcc 0 1 zero_le_one (2 * (w.1 : ℝ) - 1))).toFun w.2)
        (univ ×ˢ (U ×ˢ univ)) :=
      b.continuousOn.comp (f := fun w : I × (𝔽 × 𝔽) =>
        (projIcc 0 1 zero_le_one (2 * (w.1 : ℝ) - 1), w.2)) (Continuous.continuousOn
        ((continuous_projIcc.comp ((continuous_const.mul htc).sub continuous_const)).prodMk
          continuous_snd)) fun w hw => ⟨mem_univ _, hw.2⟩
    have h3 : ContinuousOn (fun w : I × (𝔽 × 𝔽) => if (w.1 : ℝ) ≤ 1 / 2 then
        (a.family (projIcc 0 1 zero_le_one (2 * (w.1 : ℝ)))).toFun w.2
        else (b.family (projIcc 0 1 zero_le_one (2 * (w.1 : ℝ) - 1))).toFun w.2)
        (univ ×ˢ (U ×ˢ univ)) := by
      refine ContinuousOn.if (fun w hw => ?_) (h1.mono inter_subset_left)
        (h2.mono inter_subset_left)
      have h4 : (w.1 : ℝ) = 1 / 2 := frontier_le_subset_eq htc continuous_const hw.2
      rw [h4, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, hp0, hp1, a.one, b.zero]
    refine h3.congr fun w _ => ?_
    rw [hcf, ite_apply]
  · have h1 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    rw [hcf, ite_eq_left h1, Set.Icc.coe_zero, mul_zero, hp0, a.zero]
  · have h1 : ¬((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    rw [hcf, ite_eq_right h1, Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, hp1, b.one]
  · rw [mem_union, not_or] at hx
    rw [hcf]
    split_ifs
    · exact a.outside _ x v hx.1
    · rw [b.outside _ x v hx.2, ← a.one, a.outside _ x v hx.1]

structure CellStep (F : FrameFieldOn n (M := M) U) (A : Set 𝔽) (Θ : 𝔼 n → 𝔽) (i : ℕ)
    (hin : i ≤ n) (P : Parametrisation n M) (E₀ : Set 𝔽) where
  result : FrameFieldOn n (M := M) U
  support : Set 𝔽
  near : Set 𝔽
  rim : Set 𝔽
  deformation : FieldDeformation F result support
  isCompact_support : IsCompact support
  disjoint_support : Disjoint support E₀
  isOpen_near : IsOpen near
  core_near : Θ '' roundCore i n ⊆ near
  isOpen_rim : IsOpen rim
  rim_subset : rim ⊆ A
  holonomic_near : Holonomic result near
  unchanged_rim : ∀ x ∈ rim, ∀ v, result.toFun (x, v) = F.toFun (x, v)
  outer : ∀ u, 1 ≤ ‖prCoords hin u‖ → Θ u ∈ support → Θ u ∈ rim
  base_mem : ∀ x ∈ U, fieldBase result x = fieldBase F x ∨ fieldBase result x ∈ range P.toFun

theorem nonempty_cellStep {F : FrameFieldOn n (M := M) U} (hU : IsOpen U) {A : Set 𝔽}
    (hA : IsOpen A) (hAU : A ⊆ U) (hF : Holonomic F A) {Θ : 𝔼 n → 𝔽} {Θi : 𝔽 → 𝔼 n}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘi : ContDiff ℝ ∞ Θi) (hl : LeftInverse Θi Θ)
    (hr : RightInverse Θi Θ) (hin : i < n) (P : Parametrisation n M)
    (hcoreU : Θ '' roundCore i n ⊆ U)
    (hcoreP : ∀ x ∈ Θ '' roundCore i n, fieldBase F x ∈ range P.toFun)
    (hrim : Θ '' roundRim i n ⊆ A) {E₀ : Set 𝔽} (hE : IsClosed E₀)
    (hdis : Disjoint E₀ (Θ '' roundCore i n)) :
    Nonempty (CellStep F A Θ i hin.le P E₀) := by
  set Uc : Set (𝔼 n) := Θ ⁻¹' (U ∩ fieldBase F ⁻¹' range P.toFun) with hUc
  set Ac : Set (𝔼 n) := Θ ⁻¹' (A ∩ fieldBase F ⁻¹' range P.toFun) with hAc
  have hWo : IsOpen (U ∩ fieldBase F ⁻¹' range P.toFun) :=
    (continuousOn_fieldBase F).isOpen_inter_preimage hU P.isOpen_range
  have hUco : IsOpen Uc := hWo.preimage hΘ.continuous
  have hAco : IsOpen Ac := by
    refine IsOpen.preimage hΘ.continuous ?_
    exact ((continuousOn_fieldBase F).mono hAU).isOpen_inter_preimage hA P.isOpen_range
  set b : 𝔼 n → 𝔼 n := fun u => P.inv (fieldBase F (Θ u)) with hb
  set val : 𝔼 n → 𝔼 n → 𝔼 n := fun u v =>
    (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) P.inv (F.toFun (Θ u, fderiv ℝ Θ u v))).2 with hval
  set L : 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n := fun u =>
    ∑ j, (EuclideanSpace.proj j).smulRight (val u (EuclideanSpace.single j 1)) with hL
  have hΘd : ∀ u, HasFDerivAt Θ (fderiv ℝ Θ u) u := fun u =>
    (hΘ.differentiable (by simp) u).hasFDerivAt
  have hΘid : ∀ x, HasFDerivAt Θi (fderiv ℝ Θi x) x := fun x =>
    (hΘi.differentiable (by simp) x).hasFDerivAt
  have hDD : ∀ u v, fderiv ℝ Θ u (fderiv ℝ Θi (Θ u) v) = v := by
    intro u v
    have h1 : HasFDerivAt (Θ ∘ Θi) ((fderiv ℝ Θ (Θi (Θ u))).comp (fderiv ℝ Θi (Θ u))) (Θ u) :=
      (hΘd _).comp _ (hΘid _)
    rw [show Θ ∘ Θi = id from funext hr, hl u] at h1
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id _)) v
  have hDD' : ∀ u v, fderiv ℝ Θi (Θ u) (fderiv ℝ Θ u v) = v := by
    intro u v
    have h1 : HasFDerivAt (Θi ∘ Θ) ((fderiv ℝ Θi (Θ u)).comp (fderiv ℝ Θ u)) u :=
      (hΘid _).comp _ (hΘd _)
    rw [show Θi ∘ Θ = id from funext hl] at h1
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id _)) v
  have hlin : ∀ u ∈ Uc, ∃ Lm : 𝔼 n →ₗ[ℝ] 𝔼 n, Injective Lm ∧ ∀ v, val u v = Lm v := by
    intro u hu
    obtain ⟨y, Lf, hLf, hf⟩ := F.linear (Θ u) hu.1
    have hy : y = fieldBase F (Θ u) := by rw [fieldBase, hf]
    have hyr : y ∈ range P.toFun := hy ▸ hu.2
    set D : (Fin n → ℝ) →L[ℝ] 𝔼 n := mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) P.inv y with hD
    have hDi : Injective D := by
      have h2 : (P.toFun ∘ P.inv) =ᶠ[𝓝 y] id :=
        Filter.eventually_of_mem (P.isOpen_range.mem_nhds hyr) fun a ha => P.right_inv ha
      have h3 := mfderiv_comp y (P.mdifferentiableAt (P.inv y)) (P.mdifferentiableAt_inv hyr)
      rw [h2.mfderiv_eq, mfderiv_id] at h3
      intro a c hac
      have h4 := DFunLike.congr_fun h3 a
      have h5 := DFunLike.congr_fun h3 c
      change a = _ at h4
      change c = _ at h5
      rw [h4, h5]
      change mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) P.toFun (P.inv y) (D a) =
        mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) P.toFun (P.inv y) (D c)
      rw [hac]
    refine ⟨D.toLinearMap ∘ₗ Lf ∘ₗ (fderiv ℝ Θ u).toLinearMap, ?_, fun v => ?_⟩
    · refine hDi.comp (hLf.comp fun a c hac => ?_)
      rw [← hDD' u a, ← hDD' u c]
      exact congrArg _ hac
    · change (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) P.inv (F.toFun (Θ u, fderiv ℝ Θ u v))).2 = _
      rw [hf]
      rfl
  have hLval : ∀ u ∈ Uc, ∀ v, L u v = val u v := by
    intro u hu v
    obtain ⟨Lm, -, hm⟩ := hlin u hu
    have h1 : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
      simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    conv_rhs => rw [hm, h1, map_sum]
    rw [hL]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      map_smul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hm]
      rfl
  have htm : ContinuousOn (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) P.inv)
      (Bundle.TotalSpace.proj ⁻¹' range P.toFun) := by
    refine (P.contMDiffOn_inv.continuousOn_tangentMapWithin (by simp)
      P.isOpen_range.uniqueMDiffOn).congr fun v hv => ?_
    exact (tangentMapWithin_eq_tangentMap (P.isOpen_range.uniqueMDiffWithinAt hv)
      (P.mdifferentiableAt_inv hv)).symm
  have hsnd : Continuous fun v : TangentBundle 𝓘(ℝ, 𝔼 n) (𝔼 n) => (v.2 : 𝔼 n) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔼 n)).continuous
  have hvalc : ∀ v, ContinuousOn (fun u => val u v) Uc := by
    intro v
    have h1 : ContinuousOn (fun u => F.toFun (Θ u, fderiv ℝ Θ u v)) Uc :=
      F.continuousOn_toFun.comp (f := fun u => (Θ u, fderiv ℝ Θ u v))
        (hΘ.continuous.prodMk ((hΘ.continuous_fderiv (by simp)).clm_apply
          continuous_const)).continuousOn fun u hu => ⟨hu.1, mem_univ _⟩
    refine hsnd.comp_continuousOn (htm.comp h1 fun u hu => ?_)
    change (F.toFun _).proj ∈ range P.toFun
    rw [toFun_proj F hu.1]
    exact hu.2
  have hbc : ContinuousOn b Uc :=
    P.contMDiffOn_inv.continuousOn.comp
      ((continuousOn_fieldBase F).comp hΘ.continuous.continuousOn fun u hu => hu.1) fun u hu => hu.2
  have hLc : ContinuousOn L Uc := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ (𝔼 n) (𝔼 n)
      (EuclideanSpace.proj j)).continuous.comp_continuousOn (hvalc _)
  have hbsm : ∀ u ∈ Ac, ContDiffAt ℝ ∞ b u ∧ ∀ v, fderiv ℝ b u v = val u v ∧
      Injective (fderiv ℝ b u) := by
    intro u hu
    have h1 : ContMDiffAt 𝓘(ℝ, 𝔽) (closedModel n) ∞ (fieldBase F) (Θ u) :=
      (hF.isImmersionOn.contMDiffOn _ hu.1).contMDiffAt (hA.mem_nhds hu.1)
    have h2 : ContMDiffAt (closedModel n) 𝓘(ℝ, 𝔼 n) ∞ P.inv (fieldBase F (Θ u)) :=
      P.contMDiffOn_inv.contMDiffAt (P.isOpen_range.mem_nhds hu.2)
    have h3 : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ b u :=
      h2.comp u (h1.comp u hΘ.contMDiff.contMDiffAt)
    refine ⟨h3.contDiffAt, fun v => ?_⟩
    have hm1 : MDifferentiableAt 𝓘(ℝ, 𝔽) (closedModel n) (fieldBase F) (Θ u) :=
      h1.mdifferentiableAt (by simp)
    have hm2 : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔽) Θ u :=
      (hΘ.differentiable (by simp) u).mdifferentiableAt
    have h4 := mfderiv_comp u (h2.mdifferentiableAt (by simp)) (hm1.comp u hm2)
    have h5 := mfderiv_comp u hm1 hm2
    have h6 : ∀ w, fderiv ℝ b u w = val u w := by
      intro w
      change fderiv ℝ b u w =
        (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) P.inv (F.toFun (Θ u, fderiv ℝ Θ u w))).2
      rw [hF.eqOn (show (Θ u, fderiv ℝ Θ u w) ∈ A ×ˢ univ from ⟨hu.1, mem_univ _⟩)]
      have e1 : fderiv ℝ b u w = mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) b u w := by
        rw [mfderiv_eq_fderiv]
        rfl
      rw [e1]
      refine (DFunLike.congr_fun h4 w).trans ?_
      have e3 := DFunLike.congr_fun h5 w
      change mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) P.inv (fieldBase F (Θ u))
          (mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) (fieldBase F ∘ Θ) u w) =
        mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) P.inv (fieldBase F (Θ u))
          (mfderiv 𝓘(ℝ, 𝔽) (closedModel n) (fieldBase F) (Θ u) (fderiv ℝ Θ u w))
      refine congrArg _ (e3.trans ?_)
      rw [mfderiv_eq_fderiv]
      rfl
    refine ⟨h6 v, ?_⟩
    have huU : u ∈ Uc := ⟨hAU hu.1, hu.2⟩
    obtain ⟨Lm, hLm, hm⟩ := hlin u huU
    intro x y hxy
    refine hLm ?_
    rw [← hm, ← hm, ← h6, ← h6, hxy]
  have hcore : roundCore i n ⊆ Uc := fun u hu =>
    ⟨hcoreU (mem_image_of_mem _ hu), hcoreP _ (mem_image_of_mem _ hu)⟩
  have hrimA : roundRim i n ⊆ Ac := by
    rintro u ⟨y, hy, rfl⟩
    have h1 : coordinateInclusion i n y ∈ roundCore i n :=
      ⟨y, sphere_subset_closedBall hy, rfl⟩
    exact ⟨hrim (mem_image_of_mem _ ⟨y, hy, rfl⟩), (hcore h1).2⟩
  obtain ⟨Z⟩ := exists_cellExtension_of_lt (h := b) (b := b) (L := L) (A := Ac) (U := Uc) hin
    hAco hrimA hUco hcore (fun u hu => (hbsm u hu).1.contDiffWithinAt)
    (fun u hu => ((hbsm u hu).2 0).2) hbc hLc (fun u hu => by
      obtain ⟨Lm, hLm, hm⟩ := hlin u hu
      intro x y hxy
      refine hLm ?_
      rw [← hm, ← hm, ← hLval u hu, ← hLval u hu, hxy])
    (fun u hu => ⟨rfl, by
      ext1 v
      rw [hLval u hu.2, ((hbsm u hu.1).2 v).1]⟩)
  have hcc : IsCompact (roundCore i n) :=
    (isCompact_closedBall _ _).image (coordinateInclusion i n).continuous
  set Ω : Set (𝔼 n) := Z.domain ∩ Θ ⁻¹' E₀ᶜ with hΩ
  have hΩo : IsOpen Ω := Z.isOpen_domain.inter (hE.isOpen_compl.preimage hΘ.continuous)
  have hcΩ : roundCore i n ⊆ Ω := fun u hu =>
    ⟨Z.core_subset hu, fun h => hdis.le_bot ⟨h, mem_image_of_mem _ hu⟩⟩
  obtain ⟨δ, hδ, hsub⟩ := hcc.exists_cthickening_subset_open hΩo hcΩ
  set K₁ : Set (𝔼 n) := cthickening (δ / 2) (roundCore i n) with hK₁
  set K₂ : Set (𝔼 n) := cthickening δ (roundCore i n) with hK₂
  have hK₁c : IsCompact K₁ := hcc.cthickening
  have hK₂c : IsCompact K₂ := hcc.cthickening
  have hcne : (roundCore i n).Nonempty :=
    ⟨0, 0, mem_closedBall_self zero_le_one, map_zero _⟩
  set lam : 𝔼 n → ℝ := fun u => max 0 (min 1 (2 - infDist u (roundCore i n) * (2 / δ)))
    with hlam
  have hlamc : Continuous lam :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_infDist_pt _).mul continuous_const)))
  have hlam01 : ∀ u, lam u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hmemK : ∀ (r : ℝ), 0 ≤ r → ∀ u, u ∈ cthickening r (roundCore i n) ↔
      infDist u (roundCore i n) ≤ r := by
    intro r hr0 u
    rw [mem_cthickening_iff, infDist, ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hcne) hr0]
  have hlam1 : ∀ u ∈ K₁, lam u = 1 := by
    intro u hu
    have h1 := (hmemK _ (by linarith) u).1 hu
    have h2 : infDist u (roundCore i n) * (2 / δ) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hδ]
      linarith
    simp only [hlam]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hlam0 : ∀ u ∉ K₂, lam u = 0 := by
    intro u hu
    have h1 : δ < infDist u (roundCore i n) := not_le.1 fun h => hu ((hmemK _ hδ.le u).2 h)
    have h2 : 2 < infDist u (roundCore i n) * (2 / δ) := by
      rw [← mul_div_assoc, lt_div_iff₀ hδ]
      linarith
    simp only [hlam]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  set τ : I → 𝔼 n → I := fun t u => ⟨t * lam u, mul_nonneg t.2.1 (hlam01 u).1,
    (mul_le_mul t.2.2 (hlam01 u).2 (hlam01 u).1 zero_le_one).trans_eq (one_mul 1)⟩ with hτ
  have hτ0 : ∀ u, τ 0 u = 0 := fun u => Subtype.ext (zero_mul _)
  have hτ1 : ∀ u, lam u = 1 → τ 1 u = 1 := fun u h =>
    Subtype.ext (show (1 : ℝ) * lam u = 1 by rw [h, one_mul])
  have hτz : ∀ t u, lam u = 0 → τ t u = 0 := fun t u h =>
    Subtype.ext (show (t : ℝ) * lam u = 0 by rw [h, mul_zero])
  have hτc : Continuous fun w : I × 𝔼 n => τ w.1 w.2 :=
    ((continuous_subtype_val.comp continuous_fst).mul (hlamc.comp continuous_snd)).subtype_mk _
  set push : I → 𝔽 → 𝔽 → TangentBundle (closedModel n) M := fun t x v =>
    tangentMap 𝓘(ℝ, 𝔼 n) (closedModel n) P.toFun
      ⟨Z.base (τ t (Θi x)) (Θi x), Z.frame (τ t (Θi x)) (Θi x) (fderiv ℝ Θi x v)⟩ with hpush
  have hpush0 : ∀ t x v, Θi x ∈ Z.domain → τ t (Θi x) = 0 → push t x v = F.toFun (x, v) := by
    intro t x v hx ht
    have huU := Z.domain_subset hx
    have hxU : x ∈ U := hr x ▸ huU.1
    have hyr : fieldBase F x ∈ range P.toFun := hr x ▸ huU.2
    have h1 : Z.base 0 (Θi x) = b (Θi x) := Z.base_zero hx
    have h2 : Z.frame 0 (Θi x) = L (Θi x) := Z.frame_zero hx
    have h3 : (F.toFun (x, v)).proj ∈ range P.toFun := by
      rw [toFun_proj F hxU]
      exact hyr
    have h4 : (⟨Z.base (τ t (Θi x)) (Θi x), Z.frame (τ t (Θi x)) (Θi x) (fderiv ℝ Θi x v)⟩ :
        TangentBundle 𝓘(ℝ, 𝔼 n) (𝔼 n)) =
        tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) P.inv (F.toFun (x, v)) := by
      rw [ht, h1, h2, hLval _ huU]
      have h5 : fderiv ℝ Θ (Θi x) (fderiv ℝ Θi x v) = v := by
        have h6 := hDD (Θi x) v
        rwa [hr x] at h6
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
      · change P.inv (fieldBase F (Θ (Θi x))) = P.inv (F.toFun (x, v)).proj
        rw [hr x, toFun_proj F hxU]
      · change (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) P.inv
          (F.toFun (Θ (Θi x), fderiv ℝ Θ (Θi x) (fderiv ℝ Θi x v)))).2 = _
        rw [h5, hr x]
    change tangentMap 𝓘(ℝ, 𝔼 n) (closedModel n) P.toFun _ = _
    rw [h4]
    exact P.tangentMap_tangentMap_inv h3
  set S : Set 𝔽 := Θ '' K₂ with hS
  have hSc : IsCompact S := hK₂c.image hΘ.continuous
  set D : Set 𝔽 := Θi ⁻¹' Z.domain with hD
  have hDo : IsOpen D := Z.isOpen_domain.preimage hΘi.continuous
  have hSD : S ⊆ D := by
    rintro _ ⟨u, hu, rfl⟩
    change Θi (Θ u) ∈ Z.domain
    rw [hl u]
    exact (hsub hu).1
  have hDU : D ⊆ U := fun x hx => hr x ▸ (Z.domain_subset hx).1
  have houtS : ∀ x, x ∉ S → lam (Θi x) = 0 := fun x hx =>
    hlam0 _ fun h => hx ⟨Θi x, h, hr x⟩
  classical
  set G : I → 𝔽 × 𝔽 → TangentBundle (closedModel n) M := fun t w =>
    if w.1 ∈ D then push t w.1 w.2 else F.toFun w with hG
  have hGS : ∀ t x v, x ∉ S → G t (x, v) = F.toFun (x, v) := by
    intro t x v hx
    change (if x ∈ D then push t x v else F.toFun (x, v)) = _
    split_ifs with h
    · exact hpush0 t x v h (hτz t _ (houtS x hx))
    · rfl
  have hGD : ∀ t x v, x ∈ D → G t (x, v) = push t x v := fun t x v h => ite_eq_left h
  have hpc : ContinuousOn (fun w : I × (𝔽 × 𝔽) => push w.1 w.2.1 w.2.2)
      {w | w.2.1 ∈ D} := by
    have h1 : Continuous fun w : I × (𝔽 × 𝔽) => Θi w.2.1 :=
      hΘi.continuous.comp (continuous_fst.comp continuous_snd)
    have h2 : Continuous fun w : I × (𝔽 × 𝔽) => (τ w.1 (Θi w.2.1), Θi w.2.1) :=
      (hτc.comp (continuous_fst.prodMk h1)).prodMk h1
    have h3 : ContinuousOn (fun w : I × (𝔽 × 𝔽) => Z.base (τ w.1 (Θi w.2.1)) (Θi w.2.1))
        {w | w.2.1 ∈ D} :=
      Z.continuousOn_base.comp h2.continuousOn fun w hw => ⟨mem_univ _, hw⟩
    have h4 : ContinuousOn (fun w : I × (𝔽 × 𝔽) => Z.frame (τ w.1 (Θi w.2.1)) (Θi w.2.1))
        {w | w.2.1 ∈ D} :=
      Z.continuousOn_frame.comp h2.continuousOn fun w hw => ⟨mem_univ _, hw⟩
    have h5 : Continuous fun w : I × (𝔽 × 𝔽) => fderiv ℝ Θi w.2.1 w.2.2 :=
      ((hΘi.continuous_fderiv (by simp)).comp (continuous_fst.comp continuous_snd)).clm_apply
        (continuous_snd.comp continuous_snd)
    have h6 := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔼 n)).symm.continuous.comp_continuousOn
      (h3.prodMk (h4.clm_apply h5.continuousOn))
    exact (P.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn h6
  have hGc : ContinuousOn (fun w : I × (𝔽 × 𝔽) => G w.1 w.2) (univ ×ˢ (U ×ˢ univ)) := by
    intro w hw
    by_cases h : w.2.1 ∈ D
    · have ho : IsOpen {w : I × (𝔽 × 𝔽) | w.2.1 ∈ D} :=
        hDo.preimage (continuous_fst.comp continuous_snd)
      refine ((hpc.continuousAt (ho.mem_nhds h)).congr ?_).continuousWithinAt
      filter_upwards [ho.mem_nhds h] with q hq
      exact (hGD q.1 q.2.1 q.2.2 hq).symm
    · have ho : IsOpen {w : I × (𝔽 × 𝔽) | w.2.1 ∉ S} :=
        hSc.isClosed.isOpen_compl.preimage (continuous_fst.comp continuous_snd)
      have hwS : w.2.1 ∉ S := fun h' => h (hSD h')
      have h1 : ContinuousWithinAt (fun w : I × (𝔽 × 𝔽) => F.toFun w.2)
          (univ ×ˢ (U ×ˢ univ)) w :=
        (F.continuousOn_toFun.comp continuousOn_snd fun q hq => hq.2) w hw
      refine h1.congr_of_eventuallyEq ?_ (hGS w.1 w.2.1 w.2.2 hwS)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hwS)] with q hq
      exact hGS q.1 q.2.1 q.2.2 hq
  have hfield : ∀ t, ∃ H : FrameFieldOn n (M := M) U, H.toFun = G t := by
    intro t
    refine ⟨⟨G t, ?_, fun x hx => ?_⟩, rfl⟩
    · exact hGc.comp (f := fun w : 𝔽 × 𝔽 => (t, w)) (by fun_prop)
        fun w hw => ⟨mem_univ _, hw⟩
    by_cases h : x ∈ D
    · set u := Θi x with hu
      have hum : u ∈ Z.domain := h
      refine ⟨P.toFun (Z.base (τ t u) u),
        (mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) P.toFun (Z.base (τ t u) u)).toLinearMap ∘ₗ
          (Z.frame (τ t u) u).toLinearMap ∘ₗ (fderiv ℝ Θi x).toLinearMap, ?_, fun v => ?_⟩
      · refine (P.injective_mfderiv _).comp ((Z.injective_frame _ _ hum).comp fun a c hac => ?_)
        have h1 : ∀ d, fderiv ℝ Θ u (fderiv ℝ Θi x d) = d := by
          intro d
          have h2 := hDD u d
          rwa [hu, hr x] at h2
        rw [← h1 a, ← h1 c]
        exact congrArg _ hac
      · rw [hGD t x v h]
        rfl
    · obtain ⟨y, Lf, hLf, hf⟩ := F.linear x hx
      exact ⟨y, Lf, hLf, fun v => by
        rw [hGS t x v fun h' => h (hSD h'), hf]⟩
  choose H hH using hfield
  have hH0 : (H 0).toFun = F.toFun := by
    rw [hH]
    funext ⟨x, v⟩
    change (if x ∈ D then push 0 x v else F.toFun (x, v)) = _
    split_ifs with h
    · exact hpush0 0 x v h (hτ0 _)
    · rfl
  set E : Set 𝔽 := Θi ⁻¹' interior K₁ with hE'
  have hEo : IsOpen E := isOpen_interior.preimage hΘi.continuous
  have hcE : roundCore i n ⊆ interior K₁ := fun u hu =>
    interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening
      (self_subset_thickening (by linarith) _ hu)
  have hED : E ⊆ D := fun x hx =>
    (hsub (cthickening_mono (by linarith) _ (interior_subset (s := K₁) hx))).1
  set B : Set 𝔽 := Θi ⁻¹' Z.rimDomain with hB
  have hBA : B ⊆ A := fun x hx => hr x ▸ (Z.rimDomain_subset hx).1.1
  have hBF : ∀ t, ∀ x ∈ B, ∀ v, (H t).toFun (x, v) = F.toFun (x, v) := by
    intro t x hx v
    rw [hH]
    have hxD : x ∈ D := (Z.rimDomain_subset hx).2
    rw [hGD t x v hxD, ← hpush0 0 x v hxD (hτ0 _)]
    have h1 : ∀ s, Z.base s (Θi x) = b (Θi x) := fun s => Z.base_rim s hx
    have h2 : ∀ s, Z.frame s (Θi x) = L (Θi x) := fun s => Z.frame_rim s hx
    simp only [hpush]
    rw [h1 (τ t (Θi x)), h2 (τ t (Θi x)), h1 (τ 0 (Θi x)), h2 (τ 0 (Θi x))]
  refine ⟨⟨H 1, S, E, B, ⟨H, ?_, hH0, rfl, fun t x v hx => ?_⟩, hSc, ?_, hEo, ?_,
    Z.isOpen_rimDomain.preimage hΘi.continuous, hBA, ?_, hBF 1, fun u hu huS => ?_,
    fun x hx => ?_⟩⟩
  · refine hGc.congr fun w _ => ?_
    change (H w.1).toFun w.2 = G w.1 w.2
    rw [hH]
  · rw [hH]
    exact hGS t x v hx
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ h
    exact (hsub hu).2 h
  · rintro _ ⟨u, hu, rfl⟩
    change Θi (Θ u) ∈ interior K₁
    rw [hl u]
    exact hcE hu
  · refine holonomic_of_local fun x hx => ?_
    set g : 𝔽 → M := P.toFun ∘ Z.toFun ∘ Θi with hg
    have hZs : ∀ u ∈ Z.domain, ContDiffAt ℝ ∞ Z.toFun u := fun u hu =>
      Z.contDiffOn.contDiffAt (Z.isOpen_domain.mem_nhds hu)
    have hgs : ∀ y ∈ E, ContMDiffAt 𝓘(ℝ, 𝔽) (closedModel n) ∞ g y := fun y hy =>
      P.contMDiff.contMDiffAt.comp y
        (((hZs _ (hED hy)).comp y hΘi.contDiffAt).contMDiffAt)
    have hgd : ∀ y ∈ E, ∀ v, mfderiv 𝓘(ℝ, 𝔽) (closedModel n) g y v =
        mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) P.toFun (Z.toFun (Θi y))
          (fderiv ℝ Z.toFun (Θi y) (fderiv ℝ Θi y v)) := by
      intro y hy v
      have h1 : HasFDerivAt (Z.toFun ∘ Θi) ((fderiv ℝ Z.toFun (Θi y)).comp (fderiv ℝ Θi y)) y :=
        ((hZs _ (hED hy)).differentiableAt (by simp)).hasFDerivAt.comp y (hΘid y)
      have h2 := mfderiv_comp y (P.mdifferentiableAt ((Z.toFun ∘ Θi) y))
        h1.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, h1.fderiv] at h2
      exact DFunLike.congr_fun h2 v
    refine ⟨g, E, hEo, hx, ⟨fun y hy => (hgs y hy).contMDiffWithinAt, fun y hy => ?_⟩, ?_⟩
    · intro a c hac
      rw [hgd y hy, hgd y hy] at hac
      have h1 := Z.injective_fderiv _ (hED hy) (P.injective_mfderiv _ hac)
      have h2 : ∀ d, fderiv ℝ Θ (Θi y) (fderiv ℝ Θi y d) = d := by
        intro d
        have h3 := hDD (Θi y) d
        rwa [hr y] at h3
      rw [← h2 a, ← h2 c]
      exact congrArg _ h1
    · rintro ⟨y, v⟩ ⟨hy, -⟩
      have h1 : τ 1 (Θi y) = 1 := hτ1 _ (hlam1 _ (interior_subset (s := K₁) hy))
      have h2 : Z.base 1 (Θi y) = Z.toFun (Θi y) := Z.base_one (hED hy)
      have h3 : Z.frame 1 (Θi y) = fderiv ℝ Z.toFun (Θi y) := Z.frame_one (hED hy)
      change (H 1).toFun (y, v) = tangentMap 𝓘(ℝ, 𝔽) (closedModel n) g ⟨y, v⟩
      rw [hH, hGD 1 y v (hED hy)]
      change tangentMap 𝓘(ℝ, 𝔼 n) (closedModel n) P.toFun
        ⟨Z.base (τ 1 (Θi y)) (Θi y), Z.frame (τ 1 (Θi y)) (Θi y) (fderiv ℝ Θi y v)⟩ = _
      rw [h1, h2, h3]
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (hgd y hy v).symm)
  · have h1 : Θ u ∈ S := huS
    obtain ⟨u', hu', he⟩ := h1
    have h2 : u' = u := by rw [← hl u', he, hl u]
    change Θi (Θ u) ∈ Z.rimDomain
    rw [hl u]
    exact Z.outer_subset u (h2 ▸ (hsub hu').1) hu
  · by_cases h : x ∈ D
    · refine Or.inr ?_
      have h1 : fieldBase (H 1) x = P.toFun (Z.base (τ 1 (Θi x)) (Θi x)) := by
        rw [fieldBase, hH, hGD 1 x 0 h]
        rfl
      rw [h1]
      exact mem_range_self _
    · refine Or.inl ?_
      rw [fieldBase, hH, hGS 1 x 0 fun h' => h (hSD h'), fieldBase]

end Novikov.WallSurgery
