module

public import Novikov.WallSurgery.Realization.FaceCollar
public import Novikov.WallSurgery.Normal.Pieces
public import Mathlib.Geometry.Manifold.Instances.Icc

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Realization

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism)
open Novikov.SmoothCobordism.MorseExistence

universe u

section LocalOpen

variable {k : ℕ} {X Y : Type*} [TopologicalSpace X]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) X]
  [IsManifold (cobordismModel (k + 1)) ∞ X] [TopologicalSpace Y]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) Y]
  [IsManifold (cobordismModel (k + 1)) ∞ Y]

local notation "IW" => cobordismModel (k + 1)

def faces (k : ℕ) (σ : Equiv.Perm (Fin 2)) : Novikov.Faces (Fin 2) (Model k) where
  coord i := coord k (σ i)
  axis i := axis k (σ i)
  self i := coord_axis_self k (σ i)
  other i j h := by
    rw [coord_axis]
    exact ite_eq_right fun e => h (σ.injective e)

omit [IsManifold IW ∞ Y] in
theorem exists_local_open_nhds (Φ : X → Y) {W : Set X} (hW : IsOpen W)
    (hΦ : ContMDiffOn IW IW ∞ Φ W) {z₀ : X} (hz : z₀ ∈ W)
    {e : OpenPartialHomeomorph X (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))}
    (he : e ∈ IsManifold.maximalAtlas IW ∞ X) (hze : z₀ ∈ e.source)
    {d : OpenPartialHomeomorph Y (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))}
    (hd : d ∈ IsManifold.maximalAtlas IW ∞ Y) (hzd : Φ z₀ ∈ d.source) (σ : Equiv.Perm (Fin 2))
    (hface : ∀ᶠ x in 𝓝 z₀, ∀ i, coord k (σ i) (d.extend IW (Φ x)) = 0 ↔
      coord k i (e.extend IW x) = 0)
    (hD : Injective (fderivWithin ℝ (d.extend IW ∘ Φ ∘ (e.extend IW).symm) (range IW)
      (e.extend IW z₀))) :
    ∃ V : Set X, IsOpen V ∧ z₀ ∈ V ∧ V ⊆ W ∧ InjOn Φ V ∧ (∀ O ⊆ V, IsOpen O → IsOpen (Φ '' O)) ∧
      ∀ z ∈ V, Injective (mfderiv IW IW Φ z) := by
  classical
  set v₀ := e.extend IW z₀ with hv₀
  set F : Model k → Model k := d.extend IW ∘ Φ ∘ (e.extend IW).symm with hF
  have Φc : ContinuousOn Φ W := hΦ.continuousOn
  obtain ⟨N₀, hN₀, N₀o, zN₀⟩ := eventually_nhds_iff.1 hface
  set N : Set X := e.source ∩ (W ∩ Φ ⁻¹' d.source) ∩ N₀ with hN
  have No : IsOpen N := (e.open_source.inter (Φc.isOpen_inter_preimage hW d.open_source)).inter N₀o
  have zN : z₀ ∈ N := ⟨⟨hze, hz, hzd⟩, zN₀⟩
  have vz : (e.extend IW).symm v₀ = z₀ := e.extend_left_inv hze
  have v0r : v₀ ∈ range IW := mem_range_self _
  have pre : (e.extend IW).target ∩ (e.extend IW).symm ⁻¹' N ∈ 𝓝[range IW] v₀ := by
    refine inter_mem (e.extend_target_mem_nhdsWithin hze) ?_
    exact mem_nhdsWithin_of_mem_nhds (e.extend_preimage_mem_nhds (I := IW) hze (No.mem_nhds zN))
  obtain ⟨r0, r00, sub0⟩ := Metric.mem_nhdsWithin_iff.1 pre
  set B0 : Set (Model k) := ball v₀ r0 ∩ range IW with hB0
  have B0c : Convex ℝ B0 := (convex_ball _ _).inter (IW).convex_range
  have B0u : UniqueDiffOn ℝ B0 := by
    have := (IW).uniqueDiffOn.inter (isOpen_ball (x := v₀) (ε := r0))
    rwa [inter_comm] at this
  have v0B : v₀ ∈ B0 := ⟨mem_ball_self r00, v0r⟩
  have data : ∀ v ∈ B0, v ∈ (e.extend IW).target ∧ (e.extend IW).symm v ∈ N ∧
      e.extend IW ((e.extend IW).symm v) = v := by
    intro v hv
    have m := sub0 hv
    exact ⟨m.1, m.2, (e.extend IW).right_inv m.1⟩
  have Fs : ContDiffOn ℝ ∞ F B0 := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    have a : ContMDiffOn 𝓘(ℝ, Model k) IW ∞ (e.extend IW).symm B0 := by
      refine (contMDiffOn_extend_symm he).mono fun v hv => ?_
      have m := (data v hv).1
      rwa [e.extend_target'] at m
    have b : ContMDiffOn IW IW ∞ Φ N := hΦ.mono fun p hp => hp.1.2.1
    have c' : ContMDiffOn IW 𝓘(ℝ, Model k) ∞ (d.extend IW) d.source :=
      ((IW).contMDiff (n := ∞)).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hd)
    exact c'.comp (b.comp a fun v hv => (data v hv).2.1) fun v hv => (data v hv).2.1.1.2.2
  have B0n : B0 ∈ 𝓝[range IW] v₀ := by
    rw [hB0, inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ r00)
  have Dinj : Injective (fderivWithin ℝ F B0 v₀) := by
    rw [hB0, inter_comm, fderivWithin_inter (ball_mem_nhds _ r00)]
    exact hD
  obtain ⟨r1, r10, inj1⟩ := Novikov.exists_injOn_of_fderivWithin B0c B0u Fs v0B Dinj
  have Dopen : ∀ᶠ v in 𝓝[B0] v₀, Injective (fderivWithin ℝ F B0 v) := by
    have cd : ContinuousOn (fderivWithin ℝ F B0) B0 := Fs.continuousOn_fderivWithin B0u (by simp)
    exact (cd v₀ v0B).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds Dinj)
  obtain ⟨r2, r20, inj2⟩ := Metric.mem_nhdsWithin_iff.1 Dopen
  set ρ := min r0 (min r1 r2) with hρ
  have ρ0 : 0 < ρ := lt_min r00 (lt_min r10 r20)
  have B1 : ∀ v ∈ ball v₀ ρ ∩ range IW, v ∈ B0 := fun v hv =>
    ⟨ball_subset_ball (min_le_left _ _) hv.1, hv.2⟩
  set V : Set X := N ∩ (e.extend IW) ⁻¹' ball v₀ ρ with hV
  have ec : ContinuousOn (e.extend IW) e.source := by
    have := e.continuousOn_extend (I := IW)
    rwa [e.extend_source] at this
  have Vo : IsOpen V := (ec.mono fun p hp => hp.1.1).isOpen_inter_preimage No isOpen_ball
  have vdata : ∀ z ∈ V, e.extend IW z ∈ ball v₀ ρ ∩ range IW ∧
      (e.extend IW).symm (e.extend IW z) = z ∧ F (e.extend IW z) = d.extend IW (Φ z) := by
    intro z hz
    have l : (e.extend IW).symm (e.extend IW z) = z := e.extend_left_inv hz.1.1.1
    exact ⟨⟨hz.2, mem_range_self _⟩, l, congrArg (d.extend IW ∘ Φ) l⟩
  refine ⟨V, Vo, ⟨zN, mem_ball_self ρ0⟩, fun z hz => hz.1.1.2.1, ?_, ?_, ?_⟩
  · intro a ha b hb eq
    have va := vdata a ha
    have vb := vdata b hb
    have m : ∀ v ∈ ball v₀ ρ ∩ range IW, v ∈ ball v₀ r1 ∩ B0 := fun v hv =>
      ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hv.1, B1 v hv⟩
    have q := inj1 (m _ va.1) (m _ vb.1) (by rw [va.2.2, vb.2.2, eq])
    rw [← va.2.1, ← vb.2.1, q]
  · intro O sub Oo
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have zV := sub hz
    have vz' := vdata z zV
    set v := e.extend IW z with hv
    have img : e.extend IW '' O ∈ 𝓝[range IW] v := by
      rw [← e.map_extend_nhds (I := IW) zV.1.1.1]
      exact image_mem_map (Oo.mem_nhds hz)
    obtain ⟨s, s0, ssub⟩ := Metric.mem_nhdsWithin_iff.1 img
    set S : Finset (Fin 2) := Finset.univ.filter fun i => coord k i v = 0 with hS
    set O2 : Set (Model k) := ball v s ∩ ball v₀ ρ ∩ ⋂ i, {u | coord k i v = 0 ∨ 0 < coord k i u}
      with hO2
    have O2o : IsOpen O2 := by
      refine (isOpen_ball.inter isOpen_ball).inter (isOpen_iInter_of_finite fun i => ?_)
      by_cases h : coord k i v = 0
      · simp only [h, true_or, ofPred_true, isOpen_univ]
      · simp only [h, false_or]
        exact isOpen_lt continuous_const (coord k i).continuous
    have vnonneg : ∀ i, 0 ≤ coord k i v := fun i => coord_extend_nonneg i z
    have vO : v ∈ O2 := by
      refine ⟨⟨mem_ball_self s0, vz'.1.1⟩, mem_iInter.2 fun i => ?_⟩
      exact (vnonneg i).eq_or_lt.imp Eq.symm id
    have sub2 : ∀ u ∈ O2 ∩ (faces k 1).corner S, u ∈ ball v₀ ρ ∩ range IW ∧ u ∈ ball v s := by
      intro u hu
      refine ⟨⟨hu.1.1.2, ?_⟩, hu.1.1.1⟩
      rw [range_cobordismModel]
      intro i
      rcases mem_iInter.1 hu.1.2 i with h | h
      · exact hu.2 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      · exact h.le
    have O2B : ∀ u ∈ O2 ∩ (faces k 1).corner S, u ∈ B0 := fun u hu => B1 u (sub2 u hu).1
    have key := Novikov.Faces.image_mem_nhdsWithin (faces k 1) (faces k σ) rfl S F O2o vO
      (fun i hi => (Finset.mem_filter.1 hi).2) (Fs.continuousOn.mono O2B)
      (fun a ha b hb eq => inj1
        ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (sub2 a ha).1.1, O2B a ha⟩
        ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (sub2 b hb).1.1, O2B b hb⟩
        eq)
      (fun u hu i _ => by
        have du := data u (O2B u hu)
        refine ⟨?_, ?_⟩
        · exact coord_extend_nonneg (e := d) (σ i) (Φ ((e.extend IW).symm u))
        · have := hN₀ _ du.2.1.2 i
          rw [du.2.2] at this
          exact this)
    have Fv : F v = d.extend IW (Φ z) := vz'.2.2
    have le : range IW ⊆ (faces k σ).corner S := fun u hu i _ => by
      rw [range_cobordismModel] at hu
      exact hu (σ i)
    have key' : F '' (O2 ∩ (faces k 1).corner S) ∈ 𝓝[range IW] (d.extend IW (Φ z)) :=
      Fv ▸ nhdsWithin_mono _ le key
    have zd : Φ z ∈ d.source := zV.1.1.2.2
    have back : ∀ᶠ y in 𝓝 (Φ z), y ∈ d.source ∧ d.extend IW y ∈ F '' (O2 ∩ (faces k 1).corner S) := by
      refine (d.open_source.eventually_mem zd).and ?_
      have : Tendsto (d.extend IW) (𝓝 (Φ z)) (𝓝[range IW] (d.extend IW (Φ z))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨d.continuousAt_extend (I := IW) zd, ?_⟩
        exact Eventually.of_forall fun y => mem_range_self _
      exact this.eventually key'
    filter_upwards [back] with y hy
    obtain ⟨hyd, u, hu, huy⟩ := hy
    obtain ⟨o, ho, hou⟩ := ssub ⟨(sub2 u hu).2, (sub2 u hu).1.2⟩
    have oV := sub ho
    have hsymm : (e.extend IW).symm u = o := by
      rw [← hou]
      exact e.extend_left_inv oV.1.1.1
    refine ⟨o, ho, d.extend (IW) |>.injOn ?_ ?_ ?_⟩
    · rw [d.extend_source]
      exact oV.1.1.2.2
    · rw [d.extend_source]
      exact hyd
    · rw [← huy, ← (vdata o oV).2.2, hou]
  · intro z hz
    have vz' := vdata z hz
    have hde : (d.extend IW ∘ Φ) =ᶠ[𝓝 z] F ∘ e.extend IW := by
      filter_upwards [e.open_source.mem_nhds hz.1.1.1] with x hx
      exact congrArg (d.extend IW ∘ Φ) (e.extend_left_inv hx).symm
    have zB : e.extend IW z ∈ B0 := B1 _ vz'.1
    have nb : B0 ∈ 𝓝[range IW] (e.extend IW z) := by
      rw [hB0, inter_comm]
      exact inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds
        (ball_subset_ball (min_le_left _ _) hz.2))
    have hDz : Injective (fderivWithin ℝ F B0 (e.extend IW z)) :=
      inj2 ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz.2, zB⟩
    have hF' : HasMFDerivWithinAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) F (range IW) (e.extend IW z)
        (fderivWithin ℝ F B0 (e.extend IW z)) :=
      ((((Fs _ zB).differentiableWithinAt (by simp)).hasFDerivWithinAt).mono_of_mem_nhdsWithin
        nb).hasMFDerivWithinAt
    have hed : MDifferentiableAt IW 𝓘(ℝ, Model k) (e.extend IW) z :=
      ((e.contMDiffOn_extend he).contMDiffAt (e.open_source.mem_nhds hz.1.1.1)).mdifferentiableAt
        (by simp)
    have hcomp : HasMFDerivAt IW 𝓘(ℝ, Model k) (F ∘ e.extend IW) z
        ((fderivWithin ℝ F B0 (e.extend IW z)).comp
          (mfderiv IW 𝓘(ℝ, Model k) (e.extend IW) z)) := by
      have := HasMFDerivWithinAt.comp (I' := 𝓘(ℝ, Model k)) z (s := univ) hF'
        hed.hasMFDerivAt.hasMFDerivWithinAt fun x _ => mem_range_self _
      exact this.hasMFDerivAt univ_mem
    have hdd : MDifferentiableAt IW 𝓘(ℝ, Model k) (d.extend IW) (Φ z) :=
      ((d.contMDiffOn_extend hd).contMDiffAt (d.open_source.mem_nhds hz.1.1.2.2)).mdifferentiableAt
        (by simp)
    have hΦd : MDifferentiableAt IW IW Φ z :=
      (hΦ.contMDiffAt (hW.mem_nhds hz.1.1.2.1)).mdifferentiableAt (by simp)
    have h2 := (hdd.hasMFDerivAt.comp z hΦd.hasMFDerivAt).congr_of_eventuallyEq hde.symm
    have eq := h2.mfderiv.symm.trans hcomp.mfderiv
    have inj : Injective ((fderivWithin ℝ F B0 (e.extend IW z)).comp
        (mfderiv IW 𝓘(ℝ, Model k) (e.extend IW) z)) :=
      hDz.comp (injective_mfderiv_extend he hz.1.1.1)
    intro a b h
    refine inj ?_
    have ha := DFunLike.congr_fun eq a
    have hb := DFunLike.congr_fun eq b
    exact ha.symm.trans ((congrArg (mfderiv IW 𝓘(ℝ, Model k) (d.extend IW) (Φ z)) h).trans hb)

end LocalOpen

theorem exists_small_time {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {T : Type*} [PseudoMetricSpace T] (t₀ : T) {U : Set (K × T)} (hU : IsOpen U)
    (h : ∀ x, (x, t₀) ∈ U) : ∃ ε > 0, ∀ x t, dist t t₀ < ε → (x, t) ∈ U := by
  obtain ⟨u, v, -, hv, hu, ht, huv⟩ := generalized_tube_lemma (s := (univ : Set K))
    (t := {t₀}) isCompact_univ isCompact_singleton hU
    (fun p hp => by
      obtain ⟨x, t⟩ := p
      obtain rfl : t = t₀ := hp.2
      exact h x)
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 hv t₀ (ht rfl)
  exact ⟨ε, ε0, fun x t h => huv ⟨hu (mem_univ x), hε h⟩⟩

def scaleTime (δ : ℝ) (t : unitInterval) : Collaring.Time := Collaring.atTime (δ * t)

theorem time_scaleTime {δ : ℝ} (hδ : 0 ≤ δ) (t : unitInterval) :
    Collaring.time (scaleTime δ t) = δ * t :=
  Collaring.time_atTime_of_nonneg (mul_nonneg hδ t.2.1)

theorem continuous_scaleTime (δ : ℝ) : Continuous (scaleTime δ) :=
  Collaring.continuous_atTime.comp (continuous_const.mul continuous_subtype_val)

theorem isLocalDiffeomorphAt_scaleTime {δ : ℝ} (hδ : 0 < δ) (t : unitInterval)
    (ht : (t : ℝ) < 1) : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (scaleTime δ) t := by
  let back : Collaring.Time → unitInterval := fun s =>
    projIcc 0 1 zero_le_one (Collaring.time s / δ)
  have hback : ∀ s, Collaring.time s < δ → (back s : ℝ) = Collaring.time s / δ := fun s hs => by
    have h : Collaring.time s / δ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Collaring.time_nonneg s) hδ.le, (div_le_one hδ).2 hs.le⟩
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one h)
  let Φ : PartialDiffeomorph (𝓡∂ 1) (𝓡∂ 1) unitInterval Collaring.Time ∞ := {
    toFun := scaleTime δ
    invFun := back
    source := {t | (t : ℝ) < 1}
    target := {s | Collaring.time s < δ}
    map_source' := fun t ht => by
      change Collaring.time (scaleTime δ t) < δ
      rw [time_scaleTime hδ.le]
      exact mul_lt_of_lt_one_right hδ ht
    map_target' := fun s hs => by
      change (back s : ℝ) < 1
      rw [hback s hs, div_lt_one hδ]
      exact hs
    left_inv' := fun t ht => by
      refine Subtype.ext ?_
      have h : Collaring.time (scaleTime δ t) < δ := by
        rw [time_scaleTime hδ.le]
        exact mul_lt_of_lt_one_right hδ ht
      rw [hback _ h, time_scaleTime hδ.le, mul_div_cancel_left₀ _ hδ.ne']
    right_inv' := fun s hs => by
      change Collaring.atTime (δ * back s) = s
      rw [hback s hs, mul_div_cancel₀ _ hδ.ne', Collaring.atTime_time]
    open_source := isOpen_lt continuous_subtype_val continuous_const
    open_target := isOpen_lt Collaring.continuous_time continuous_const
    contMDiffOn_toFun := by
      have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun t : unitInterval => δ * (t : ℝ) :=
        contMDiff_const.mul contMDiff_subtypeVal_Icc
      exact (Collaring.contMDiffOn_atTime.comp_contMDiff h
        fun t => mul_nonneg hδ.le t.2.1).contMDiffOn
    contMDiffOn_invFun := by
      have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun s : Collaring.Time => Collaring.time s / δ :=
        Collaring.contMDiff_time.div_const δ
      refine contMDiffOn_projIcc.comp h.contMDiffOn fun s hs => ?_
      exact ⟨div_nonneg (Collaring.time_nonneg s) hδ.le, (div_le_one hδ).2 (le_of_lt hs)⟩ }
  exact Φ.isLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ ht

section Charted

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] {f : M → N} {s : Set M}

theorem smoothOn_charted_of_contMDiffOn (hs : IsOpen s) (h : ContMDiffOn I J ∞ f s) :
    (DiffStructure.ofChartedSpace I M).SmoothOn (DiffStructure.ofChartedSpace J N) f s := by
  refine (DiffStructure.smoothOn_iff _ _ _ _ hs).2 ⟨h.continuousOn, fun a ha b hb => ?_⟩
  refine ((contMDiffOn_iff_of_mem_maximalAtlas' (I := I) (I' := J) (n := ∞) ha hb
    (s := a.source ∩ (s ∩ f ⁻¹' b.source)) inter_subset_left (fun x hx => hx.2.2)).1
    (h.mono (inter_subset_right.trans inter_subset_left))).mono ?_
  rintro y ⟨hy, hyr⟩
  have h1 : I.symm y ∈ a.target := hy.1
  refine ⟨a.symm (I.symm y), ⟨a.map_target h1, hy.2⟩, ?_⟩
  rw [OpenPartialHomeomorph.extend_coe, comp_apply, a.right_inv h1, I.right_inv hyr]

theorem contMDiffOn_of_smoothOn_charted (hs : IsOpen s)
    (h : (DiffStructure.ofChartedSpace I M).SmoothOn (DiffStructure.ofChartedSpace J N) f s) :
    ContMDiffOn I J ∞ f s := by
  obtain ⟨hc, k⟩ := (DiffStructure.smoothOn_iff _ _ _ _ hs).1 h
  intro x hx
  set e := chartAt H x with he
  set e' := chartAt H' (f x) with he'
  have me : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas x
  have me' : e' ∈ IsManifold.maximalAtlas J ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hxe : x ∈ e.source := mem_chart_source H x
  have hxe' : f x ∈ e'.source := mem_chart_source H' (f x)
  have hu : IsOpen (e.source ∩ (s ∩ f ⁻¹' e'.source)) :=
    e.open_source.inter (hc.isOpen_inter_preimage hs e'.open_source)
  have d : ContMDiffOn I J ∞ f (e.source ∩ (s ∩ f ⁻¹' e'.source)) := by
    refine (contMDiffOn_iff_of_mem_maximalAtlas' me me' inter_subset_left
      (fun x hx => hx.2.2)).2 ((k e me e' me').mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, mem_range_self (e z)⟩
    rw [mem_preimage, OpenPartialHomeomorph.extend_coe, comp_apply, I.left_inv]
    exact ⟨e.map_source hz.1, by
      rw [mem_preimage, e.left_inv hz.1]
      exact hz.2⟩
  exact (d.contMDiffAt (hu.mem_nhds ⟨hxe, hx, hxe'⟩)).contMDiffWithinAt

end Charted

theorem exists_endCollar {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B) :
    ∃ (κ : V × unitInterval → c.total) (δ : ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧ Continuous κ ∧ Injective κ ∧
      (∀ v, κ (v, 0) = c.lower v) ∧
      (∀ b (t s : unitInterval), (s : ℝ) = δ * t → κ (c.boundary₀ b, t) = c.side (b, s)) ∧
      (∀ p : V × unitInterval, (p.2 : ℝ) < 1 →
        IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ p) ∧
      (∀ p, κ p ∉ range c.upper) ∧ (∀ p, κ p ∈ range c.lower → p.2 = 0) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
    have hB : IsEmpty B := ⟨fun b => hV.false (c.boundary₀ b)⟩
    exact ⟨fun p => (hV.false p.1).elim, 1 / 2, by norm_num, le_rfl,
      continuous_of_const fun p _ => (hV.false p.1).elim, fun p _ _ => (hV.false p.1).elim,
      fun v => (hV.false v).elim, fun b => (hB.false b).elim,
      fun p => (hV.false p.1).elim, fun p => (hV.false p.1).elim, fun p => (hV.false p.1).elim⟩
  | inr hV =>
  let IW := cobordismModel (k + 1)
  let IV := manifoldModel (k + 1)
  obtain ⟨ρ, hρ⟩ := exists_retraction c
  obtain ⟨W, Wo, hlW, hW⟩ := eventually_nhdsSet_iff_exists.1 hρ
  obtain ⟨f, hf, hIcc, hzero, hone, hside, hbd⟩ := exists_collarFunction c
  set Φ : c.total → V × Collaring.Time := fun w => (ρ w, Collaring.atTime (f w)) with hΦ
  have hΦt : ∀ w, Collaring.time (Φ w).2 = f w := fun w =>
    Collaring.time_atTime_of_nonneg (hIcc w).1
  have Φs : ContMDiffOn IW IW ∞ Φ W := fun w hw =>
    ((hW w hw).1.prodMk ((Collaring.contMDiffOn_atTime.comp_contMDiff hf
      fun x => (hIcc x).1).contMDiffAt)).contMDiffWithinAt
  have h0 : ∀ y, Φ (c.lower y) = (y, 0) := fun y => by
    have hw : c.lower y ∈ W := hlW (mem_range_self _)
    refine Prod.ext ((hW _ hw).2.1 y rfl) ?_
    change Collaring.atTime (f (c.lower y)) = 0
    rw [(hzero _).2 (mem_range_self _)]
    exact Collaring.atTime_time (0 : Collaring.Time)
  set Θ := DiffStructure.ofChartedSpace IW c.total with hΘ
  set η := DiffStructure.ofChartedSpace IW (V × Collaring.Time) with hη
  have loc : ∀ y, ∃ O : Set c.total, IsOpen O ∧ c.lower y ∈ O ∧ Θ.SmoothOn η Φ O ∧ InjOn Φ O ∧
      (∀ O' ⊆ O, IsOpen O' → IsOpen (Φ '' O')) ∧
      ∀ z ∈ O, letI := Θ.chartedSpace; letI := η.chartedSpace
        Injective (mfderiv IW IW Φ z) := by
    intro y
    obtain ⟨χ, ψ, L, P, j, hχ, hψ, hyχ, hsrc, hchart, hj, hPL, hLP, hcorner⟩ :=
      exists_faceChart c y
    set z₀ := c.lower y with hz₀
    have z₀W : z₀ ∈ W := hlW (mem_range_self _)
    have z₀ψ : z₀ ∈ ψ.source := hsrc hyχ
    have ρz : ρ z₀ = y := (hW _ z₀W).2.1 y rfl
    set d := χ.prod (chartAt (EuclideanHalfSpace 1) (0 : Collaring.Time)) with hd
    have hdm : d ∈ IsManifold.maximalAtlas IW ∞ (V × Collaring.Time) :=
      IsManifold.mem_maximalAtlas_prod hχ (IsManifold.chart_mem_maximalAtlas _)
    have z₀d : Φ z₀ ∈ d.source := by
      rw [h0]
      exact ⟨hyχ, mem_chart_source _ _⟩
    set u₀ := χ.extend IV y with hu₀
    have u₀T : u₀ ∈ (χ.extend IV).target := (χ.extend IV).map_source (by rwa [χ.extend_source])
    have u₀y : (χ.extend IV).symm u₀ = y := χ.extend_left_inv hyχ
    set v₀ := ψ.extend IW z₀ with hv₀
    have v₀L : v₀ = L u₀ := by
      rw [← hchart u₀ u₀T, u₀y]
    have hback : (ψ.extend IW).symm v₀ = z₀ := ψ.extend_left_inv z₀ψ
    set F : Model k → Model k := d.extend IW ∘ Φ ∘ (ψ.extend IW).symm with hF
    have Φc : ContinuousOn Φ W := Φs.continuousOn
    set N : Set c.total := ψ.source ∩ (W ∩ Φ ⁻¹' d.source) with hN
    have No : IsOpen N := ψ.open_source.inter (Φc.isOpen_inter_preimage Wo d.open_source)
    have zN : z₀ ∈ N := ⟨z₀ψ, z₀W, z₀d⟩
    have pre : (ψ.extend IW).target ∩ (ψ.extend IW).symm ⁻¹' N ∈ 𝓝[range IW] v₀ := by
      refine inter_mem (ψ.extend_target_mem_nhdsWithin z₀ψ) ?_
      exact mem_nhdsWithin_of_mem_nhds (ψ.extend_preimage_mem_nhds (I := IW) z₀ψ (No.mem_nhds zN))
    obtain ⟨r, r0, sub⟩ := Metric.mem_nhdsWithin_iff.1 pre
    set B0 : Set (Model k) := ball v₀ r ∩ range IW with hB0
    have B0c : Convex ℝ B0 := (convex_ball _ _).inter (IW).convex_range
    have B0u : UniqueDiffOn ℝ B0 := by
      have := (IW).uniqueDiffOn.inter (isOpen_ball (x := v₀) (ε := r))
      rwa [inter_comm] at this
    have v₀r : v₀ ∈ range IW := mem_range_self _
    have v₀B : v₀ ∈ B0 := ⟨mem_ball_self r0, v₀r⟩
    have Fs : ContDiffOn ℝ ∞ F B0 := by
      refine contMDiffOn_iff_contDiffOn.1 ?_
      have a : ContMDiffOn 𝓘(ℝ, Model k) IW ∞ (ψ.extend IW).symm B0 := by
        refine (contMDiffOn_extend_symm hψ).mono fun v hv => ?_
        have m := (sub hv).1
        rwa [ψ.extend_target'] at m
      have b : ContMDiffOn IW IW ∞ Φ N := Φs.mono fun p hp => hp.2.1
      have c' : ContMDiffOn IW 𝓘(ℝ, Model k) ∞ (d.extend IW) d.source :=
        ((IW).contMDiff (n := ∞)).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hdm)
      exact c'.comp (b.comp a fun v hv => (sub hv).2) fun v hv => (sub hv).2.2.2
    have B0n : B0 ∈ 𝓝[range IW] v₀ := by
      rw [hB0, inter_comm]
      exact inter_mem_nhdsWithin _ (ball_mem_nhds _ r0)
    set D := fderivWithin ℝ F B0 v₀ with hDdef
    have Dd : HasFDerivWithinAt F D (range IW) v₀ :=
      (((Fs _ v₀B).differentiableWithinAt (by simp)).hasFDerivWithinAt).mono_of_mem_nhdsWithin B0n
    have Ft : ∀ x ∈ ψ.source, coord k 1 (F (ψ.extend IW x)) = f x := fun x hx => by
      have e : (ψ.extend IW).symm (ψ.extend IW x) = x := ψ.extend_left_inv hx
      change coord k 1 (d.extend IW (Φ ((ψ.extend IW).symm (ψ.extend IW x)))) = f x
      rw [e]
      exact hΦt x
    have DL : ∀ w, D (L w) = (w, 0) := by
      have hmaps : MapsTo L (χ.extend IV).target (range IW) := fun w hw => by
        rw [← hchart w hw]
        exact mem_range_self _
      have Dd' : HasFDerivWithinAt F D (range IW) (L u₀) := v₀L ▸ Dd
      have h₁ := Dd'.comp u₀ L.hasFDerivAt.hasFDerivWithinAt hmaps
      have eq : ∀ w ∈ (χ.extend IV).target, F (L w) = (w, 0) := fun w hw => by
        have hy' : (χ.extend IV).symm w ∈ χ.source := by
          rw [← χ.extend_source (I := IV)]
          exact (χ.extend IV).map_target hw
        have e : (ψ.extend IW).symm (L w) = c.lower ((χ.extend IV).symm w) := by
          rw [← hchart w hw]
          exact ψ.extend_left_inv (hsrc hy')
        change d.extend IW (Φ ((ψ.extend IW).symm (L w))) = (w, 0)
        rw [e, h0]
        exact Prod.ext ((χ.extend IV).right_inv hw) rfl
      have h₂ : HasFDerivWithinAt (F ∘ L)
          (ContinuousLinearMap.inl ℝ (Fin (k + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)))
          (χ.extend IV).target u₀ :=
        (ContinuousLinearMap.inl ℝ (Fin (k + 1) → ℝ)
          (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.hasFDerivWithinAt.congr eq (eq u₀ u₀T)
      have hu : UniqueDiffWithinAt ℝ (χ.extend IV).target u₀ := by
        have h := χ.extend_target_mem_nhdsWithin (I := IV) hyχ
        obtain ⟨O, Oo, uO, hO⟩ := mem_nhdsWithin.1 h
        have h₃ : UniqueDiffWithinAt ℝ (range IV ∩ O) u₀ :=
          (IV).uniqueDiffOn.inter Oo u₀ ⟨mem_range_self _, uO⟩
        rw [inter_comm] at h₃
        exact h₃.mono hO
      have h₃ := hu.eq h₁ h₂
      intro w
      exact DFunLike.congr_fun h₃ w
    have hed : MDifferentiableAt IW 𝓘(ℝ, Model k) (ψ.extend IW) z₀ :=
      ((ψ.contMDiffOn_extend hψ).contMDiffAt (ψ.open_source.mem_nhds z₀ψ)).mdifferentiableAt
        (by simp)
    have D1 : (coord k 1).comp D ≠ 0 := by
      intro h
      have z₀bd : z₀ ∈ (IW).boundary c.total := by
        rw [c.boundary_total]
        exact Or.inl (Or.inl (mem_range_self _))
      have hG : HasFDerivWithinAt (fun v => coord k 1 (F v)) ((coord k 1).comp D) (range IW) v₀ :=
        (coord k 1).hasFDerivAt.comp_hasFDerivWithinAt v₀ Dd
      have h₂ := HasMFDerivWithinAt.comp (I' := 𝓘(ℝ, Model k)) z₀ (s := univ)
        hG.hasMFDerivWithinAt hed.hasMFDerivAt.hasMFDerivWithinAt fun x _ => mem_range_self _
      have h₃ := (h₂.hasMFDerivAt univ_mem).congr_of_eventuallyEq (f₁ := f) (by
        filter_upwards [ψ.open_source.mem_nhds z₀ψ] with x hx
        exact (Ft x hx).symm)
      refine hbd z₀ z₀bd (h₃.mfderiv.trans ?_)
      rw [h]
      rfl
    have D1L : ∀ w, coord k 1 (D (L w)) = 0 := fun w => by
      rw [DL]
      rfl
    have split : ∀ (i : Fin 2) (ℓ : Model k →L[ℝ] ℝ), (∀ w, coord k i w = 0 → ℓ w = 0) →
        ∀ w, ℓ w = coord k i w * ℓ (axis k i) := by
      intro i ℓ h w
      have := h (w - coord k i w • axis k i) (by
        rw [map_sub, map_smul, coord_axis_self, smul_eq_mul, mul_one, sub_self])
      rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    have D1split : ∀ w, coord k 1 (D w) = coord k j w * coord k 1 (D (axis k j)) :=
      split j ((coord k 1).comp D) fun w hw => by
        change coord k 1 (D w) = 0
        rw [← hLP w hw]
        exact D1L _
    have D1c : coord k 1 (D (axis k j)) ≠ 0 := fun h => D1 (by
      refine ContinuousLinearMap.ext fun w => ?_
      change coord k 1 (D w) = 0
      rw [D1split, h, mul_zero])
    have Dinj : Injective D := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have h₁ : coord k j w = 0 := by
        have := D1split w
        rw [hw, map_zero] at this
        exact (mul_eq_zero.1 this.symm).resolve_right D1c
      have h₂ := DL (P w)
      rw [hLP w h₁, hw] at h₂
      have h₃ : P w = 0 := (congrArg Prod.fst h₂).symm
      rw [← hLP w h₁, h₃, map_zero]
    have hD : Injective (fderivWithin ℝ F (range IW) v₀) := by
      rw [Dd.fderivWithin ((IW).uniqueDiffOn v₀ v₀r)]
      exact Dinj
    have ρc : ContinuousAt ρ z₀ := (hW _ z₀W).1.continuousAt
    have ec : ContinuousAt (ψ.extend IW) z₀ := ψ.continuousAt_extend (I := IW) z₀ψ
    have χρ : Tendsto (fun x => χ.extend IV (ρ x)) (𝓝 z₀) (𝓝 u₀) := by
      have h : ContinuousAt (χ.extend IV) (ρ z₀) := by
        rw [ρz]
        exact χ.continuousAt_extend (I := IV) hyχ
      have := (h.comp ρc).tendsto
      rwa [comp_apply, ρz] at this
    have ρsrc : ∀ᶠ x in 𝓝 z₀, ρ x ∈ χ.source :=
      ρc.preimage_mem_nhds (χ.open_source.mem_nhds (ρz.symm ▸ hyχ))
    have u₀0 : 0 ≤ u₀ 0 := by
      have h : u₀ ∈ range IV := ⟨χ y, rfl⟩
      rw [range_manifoldModel] at h
      exact h
    have hA : ∀ᶠ x in 𝓝 z₀, f x = 0 ↔ coord k j (ψ.extend IW x) = 0 := by
      obtain ⟨O, Oo, uO, hO⟩ := mem_nhdsWithin.1 (χ.extend_target_mem_nhdsWithin (I := IV) hyχ)
      have hP : Tendsto (fun x => P (ψ.extend IW x)) (𝓝 z₀) (𝓝 u₀) := by
        have h := (P.continuous.continuousAt.comp ec).tendsto
        rwa [comp_apply, ← hv₀, v₀L, hPL] at h
      have hpos : ∀ᶠ x in 𝓝 z₀, coord k j (ψ.extend IW x) = 0 → 0 ≤ P (ψ.extend IW x) 0 := by
        rcases u₀0.eq_or_lt with h | h
        · obtain ⟨a, a0, ha⟩ := hcorner h.symm
          refine Eventually.of_forall fun x hx => ?_
          have h₁ : 0 ≤ coord k j.rev (ψ.extend IW x) := coord_extend_nonneg _ _
          rw [← hLP _ hx, ha] at h₁
          exact nonneg_of_mul_nonneg_right h₁ a0
        · have : ∀ᶠ x in 𝓝 z₀, 0 < P (ψ.extend IW x) 0 :=
            (((continuous_apply 0).tendsto u₀).comp hP).eventually (lt_mem_nhds h)
          exact this.mono fun x hx _ => hx.le
      filter_upwards [ρsrc, Wo.mem_nhds z₀W, ψ.open_source.mem_nhds z₀ψ,
        hP.eventually (Oo.mem_nhds uO), hpos] with x h₁ h₂ h₃ h₄ h₅
      constructor
      · intro h
        obtain ⟨v, hv⟩ := (hzero x).1 h
        have ρx : ρ x = v := (hW x h₂).2.1 v hv
        rw [ρx] at h₁
        have vT : χ.extend IV v ∈ (χ.extend IV).target :=
          (χ.extend IV).map_source (by rwa [χ.extend_source])
        have e : ψ.extend IW x = L (χ.extend IV v) := by
          rw [← hchart _ vT, χ.extend_left_inv h₁, hv]
        rw [e]
        exact hj _
      · intro h
        set w := P (ψ.extend IW x) with hw
        have wT : w ∈ (χ.extend IV).target := hO ⟨h₄, by
          rw [range_manifoldModel]
          exact h₅ h⟩
        have hy' : (χ.extend IV).symm w ∈ χ.source := by
          rw [← χ.extend_source (I := IV)]
          exact (χ.extend IV).map_target wT
        have e : ψ.extend IW (c.lower ((χ.extend IV).symm w)) = ψ.extend IW x := by
          rw [hchart w wT, hw, hLP _ h]
        have e' : c.lower ((χ.extend IV).symm w) = x :=
          (ψ.extend IW).injOn (by rw [ψ.extend_source]; exact hsrc hy')
            (by rwa [ψ.extend_source]) e
        exact (hzero x).2 (e' ▸ mem_range_self _)
    have dΦ : ∀ x, coord k 0 (d.extend IW (Φ x)) = χ.extend IV (ρ x) 0 := fun x => rfl
    have hB : ∀ᶠ x in 𝓝 z₀,
        χ.extend IV (ρ x) 0 = 0 ↔ coord k j.rev (ψ.extend IW x) = 0 := by
      rcases u₀0.eq_or_lt with h00 | h00
      swap
      · have h₁ : ∀ᶠ x in 𝓝 z₀, 0 < χ.extend IV (ρ x) 0 :=
          (((continuous_apply 0).tendsto u₀).comp χρ).eventually (lt_mem_nhds h00)
        have h₂ : 0 < coord k j.rev v₀ := by
          refine lt_of_le_of_ne (coord_extend_nonneg _ _) fun h => ?_
          set ℓ := (coord k j.rev).comp L with hℓ
          have hmin : IsLocalMin ℓ u₀ := by
            obtain ⟨O, Oo, uO, hO⟩ :=
              mem_nhdsWithin.1 (χ.extend_target_mem_nhdsWithin (I := IV) hyχ)
            have h₀ : ℓ u₀ = 0 := by
              change coord k j.rev (L u₀) = 0
              rw [← v₀L]
              exact h.symm
            filter_upwards [Oo.mem_nhds uO,
              (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds h00] with w hw hw0
            have wT : w ∈ (χ.extend IV).target := hO ⟨hw, by
              rw [range_manifoldModel]
              exact le_of_lt (show 0 < w 0 from hw0)⟩
            rw [h₀]
            change 0 ≤ coord k j.rev (L w)
            rw [← hchart w wT]
            exact coord_extend_nonneg _ _
          have hzero' : ℓ = 0 := by
            have := hmin.fderiv_eq_zero
            rwa [ℓ.fderiv] at this
          refine not_forall_coord_eq_zero (k := k) (V := Fin (k + 1) → ℝ) (by simp) L.toLinearMap
            (LeftInverse.injective (g := P) hPL) fun w i => ?_
          obtain rfl | rfl : i = j ∨ i = j.rev := by
            fin_cases i <;> fin_cases j <;> decide
          · exact hj w
          · exact DFunLike.congr_fun hzero' w
        have h₃ : ∀ᶠ x in 𝓝 z₀, 0 < coord k j.rev (ψ.extend IW x) :=
          (((coord k j.rev).continuous.continuousAt.comp ec).tendsto).eventually (lt_mem_nhds h₂)
        filter_upwards [h₁, h₃] with x a b
        exact ⟨fun h => absurd h a.ne', fun h => absurd h b.ne'⟩
      obtain ⟨a, a0, ha⟩ := hcorner h00.symm
      have v₀j : coord k j v₀ = 0 := by
        rw [v₀L]
        exact hj _
      have v₀r' : coord k j.rev v₀ = 0 := by
        rw [v₀L, ha, ← h00, mul_zero]
      have upper : ∀ᶠ x in 𝓝 z₀, x ∉ range c.upper := by
        have hc : IsClosed (range c.upper) :=
          (isCompact_range c.upper_isSmoothEmbedding.isEmbedding.continuous).isClosed
        exact hc.isOpen_compl.mem_nhds fun h =>
          Set.disjoint_left.1 c.disjoint_lower_upper (mem_range_self y) h
      have back : ∀ᶠ x in 𝓝 z₀, coord k j.rev (ψ.extend IW x) = 0 →
          χ.extend IV (ρ x) 0 = 0 := by
        filter_upwards [ρsrc, Wo.mem_nhds z₀W, ψ.open_source.mem_nhds z₀ψ, upper] with x h₁ h₂ h₃ h₄
        intro h
        have xbd : x ∈ (IW).boundary c.total := (mem_boundary_iff hψ h₃).2 ⟨_, h⟩
        rw [c.boundary_total] at xbd
        rcases xbd with (⟨v, hv⟩ | ⟨⟨b, t⟩, hb⟩) | hu
        · have ρx : ρ x = v := (hW x h₂).2.1 v hv
          rw [ρx] at h₁ ⊢
          have vT : χ.extend IV v ∈ (χ.extend IV).target :=
            (χ.extend IV).map_source (by rwa [χ.extend_source])
          have e : ψ.extend IW x = L (χ.extend IV v) := by
            rw [← hchart _ vT, χ.extend_left_inv h₁, hv]
          rw [e, ha] at h
          exact (mul_eq_zero.1 h).resolve_left a0.ne'
        · have ρx : ρ x = c.boundary₀ b := (hW x h₂).2.2 b t hb
          refine (mem_boundary_iff_extend_zero hχ h₁).1 ?_
          rw [ρx]
          rw [← c.boundary₀.range_eq]
          exact mem_range_self _
        · exact absurd hu h₄
      set g : Model k → ℝ := fun v => coord k 0 (F v) with hg
      have gψ : ∀ x ∈ ψ.source, g (ψ.extend IW x) = χ.extend IV (ρ x) 0 := fun x hx => by
        have e : (ψ.extend IW).symm (ψ.extend IW x) = x := ψ.extend_left_inv hx
        change coord k 0 (d.extend IW (Φ ((ψ.extend IW).symm (ψ.extend IW x)))) = _
        rw [e]
        rfl
      have gnonneg : ∀ v, 0 ≤ g v := fun v => by
        change 0 ≤ coord k 0 (d.extend IW (Φ ((ψ.extend IW).symm v)))
        exact coord_extend_nonneg (e := d) 0 _
      have gface : ∀ᶠ v in 𝓝[range IW] v₀, coord k j.rev v = 0 → g v = 0 := by
        have hs : Tendsto (ψ.extend IW).symm (𝓝[range IW] v₀) (𝓝 z₀) := by
          have h : ContinuousWithinAt (ψ.extend IW).symm (range IW) v₀ :=
            (ψ.continuousAt_extend_symm (I := IW) z₀ψ).continuousWithinAt
          have := h.tendsto
          rwa [hback] at this
        filter_upwards [hs.eventually back, B0n] with v hv hvB
        intro h
        have e : ψ.extend IW ((ψ.extend IW).symm v) = v := (ψ.extend IW).right_inv (sub hvB).1
        have m : (ψ.extend IW).symm v ∈ ψ.source := (sub hvB).2.1
        have := hv (by rwa [e])
        rwa [← gψ _ m, e] at this
      have gv₀ : g v₀ = 0 := by
        rw [hv₀, gψ z₀ z₀ψ, ρz]
        exact h00.symm
      have hline : ∀ w : Model k, 0 ≤ coord k j w → 0 ≤ coord k j.rev w →
          ∀ t : ℝ, 0 ≤ t → v₀ + t • w ∈ range IW := fun w h₁ h₂ t ht => by
        rw [range_cobordismModel]
        intro i
        rw [map_add, map_smul, smul_eq_mul]
        obtain rfl | rfl : i = j ∨ i = j.rev := by fin_cases i <;> fin_cases j <;> decide
        · rw [v₀j, zero_add]
          exact mul_nonneg ht h₁
        · rw [v₀r', zero_add]
          exact mul_nonneg ht h₂
      have gd : ∀ w : Model k, 0 ≤ coord k j w → 0 ≤ coord k j.rev w →
          HasDerivWithinAt (fun t : ℝ => g (v₀ + t • w)) (coord k 0 (D w)) (Ici 0) 0 ∧
            Tendsto (fun t : ℝ => v₀ + t • w) (𝓝[Ici 0] 0) (𝓝[range IW] v₀) := by
        intro w h₁ h₂
        have hl : HasDerivWithinAt (fun t : ℝ => v₀ + t • w) w (Ici 0) 0 := by
          have := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v₀
          rw [one_smul] at this
          exact this.hasDerivWithinAt
        have hm : MapsTo (fun t : ℝ => v₀ + t • w) (Ici 0) (range IW) :=
          fun t ht => hline w h₁ h₂ t ht
        refine ⟨?_, ?_⟩
        · have Dg : HasFDerivWithinAt g ((coord k 0).comp D) (range IW) (v₀ + (0 : ℝ) • w) := by
            rw [zero_smul, add_zero]
            exact (coord k 0).hasFDerivAt.comp_hasFDerivWithinAt v₀ Dd
          exact Dg.comp_hasDerivWithinAt (f := fun t : ℝ => v₀ + t • w) (0 : ℝ) hl hm
        · have := hl.continuousWithinAt.tendsto_nhdsWithin hm
          rwa [zero_smul, add_zero] at this
      have D0face : ∀ w : Model k, 0 ≤ coord k j w → coord k j.rev w = 0 → coord k 0 (D w) = 0 := by
        intro w h₁ h₂
        obtain ⟨hd', ht⟩ := gd w h₁ h₂.ge
        have hz' : HasDerivWithinAt (fun t : ℝ => g (v₀ + t • w)) 0 (Ici 0) 0 := by
          refine (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq ?_
            (by rw [zero_smul, add_zero]; exact gv₀)
          filter_upwards [ht.eventually gface] with t h
          exact h (by rw [map_add, map_smul, v₀r', h₂, smul_zero, add_zero])
        exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd' hz'
      have D0split : ∀ w, coord k 0 (D w) = coord k j.rev w * coord k 0 (D (axis k j.rev)) := by
        refine split j.rev ((coord k 0).comp D) fun w hw => ?_
        change coord k 0 (D w) = 0
        have hjj : j.rev ≠ j := by fin_cases j <;> decide
        have h₁ : coord k j (axis k j) = 1 := coord_axis_self _ _
        have h₂ : coord k j.rev (axis k j) = 0 := by rw [coord_axis, ite_eq_right hjj]
        have a₁ := D0face (w + |coord k j w| • axis k j) (by
          rw [map_add, map_smul, h₁, smul_eq_mul, mul_one]
          linarith [neg_abs_le (coord k j w)]) (by
          rw [map_add, map_smul, h₂, hw, smul_zero, add_zero])
        have a₂ := D0face (|coord k j w| • axis k j) (by
          rw [map_smul, h₁, smul_eq_mul, mul_one]
          exact abs_nonneg _) (by rw [map_smul, h₂, smul_zero])
        rw [map_add, map_add, a₂, add_zero] at a₁
        exact a₁
      have D0c : 0 < coord k 0 (D (axis k j.rev)) := by
        have hjj : j.rev ≠ j := by fin_cases j <;> decide
        refine lt_of_le_of_ne ?_ fun h => ?_
        · obtain ⟨hd', -⟩ := gd (axis k j.rev)
            (by rw [coord_axis, ite_eq_right hjj.symm]) (by rw [coord_axis_self]; exact zero_le_one)
          have : (𝓝[Ici (0 : ℝ) \ {0}] 0).NeBot := by
            rw [Ici_sdiff_left]
            infer_instance
          refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hd') ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have t0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
          rw [slope_def_field, sub_zero, zero_smul, add_zero, gv₀, sub_zero]
          exact div_nonneg (gnonneg _) t0.le
        · have surj : Surjective D :=
            (LinearMap.injective_iff_surjective (f := (D : Model k →ₗ[ℝ] Model k))).1 Dinj
          obtain ⟨w, hw⟩ := surj (axis k 0)
          have := D0split w
          rw [hw, ← h, mul_zero, coord_axis_self] at this
          exact one_ne_zero this
      have gpos : ∀ᶠ v in 𝓝[range IW] v₀, 0 < coord k j.rev v → 0 < g v := by
        have cd : ContinuousOn (fderivWithin ℝ F B0) B0 :=
          Fs.continuousOn_fderivWithin B0u (by simp)
        have cd' : ContinuousWithinAt
            (fun v => coord k 0 (fderivWithin ℝ F B0 v (axis k j.rev))) B0 v₀ :=
          (coord k 0).continuous.continuousAt.comp_continuousWithinAt
            ((cd v₀ v₀B).clm_apply continuousWithinAt_const)
        obtain ⟨s, s0, hs⟩ := Metric.mem_nhdsWithin_iff.1 (cd'.eventually (lt_mem_nhds D0c))
        set C : ℝ := ‖coord k j.rev‖ * ‖axis k j.rev‖ with hC
        have C0 : 0 ≤ C := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have ρ0 : 0 < min r s / (C + 1) := div_pos (lt_min r0 s0) (by linarith)
        filter_upwards [inter_mem_nhdsWithin (range IW) (ball_mem_nhds v₀ ρ0)] with v hv
        intro hpos
        set α := coord k j.rev v with hα
        set v' := v - α • axis k j.rev with hv'
        have hρ : min r s / (C + 1) ≤ min r s :=
          div_le_self (lt_min r0 s0).le (by linarith)
        have dv : dist v v₀ < min r s / (C + 1) := hv.2
        have dv' : dist v' v₀ < min r s := by
          have h₁ : ‖α • axis k j.rev‖ ≤ C * dist v v₀ := by
            have h₂ : α = coord k j.rev (v - v₀) := by rw [map_sub, v₀r', sub_zero]
            have h₃ : ‖α‖ ≤ ‖coord k j.rev‖ * dist v v₀ := by
              rw [h₂, dist_eq_norm]
              exact (coord k j.rev).le_opNorm _
            rw [norm_smul, hC, mul_right_comm]
            exact mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)
          have h₄ : dist v' v₀ ≤ (C + 1) * dist v v₀ := by
            have h₅ : dist v' v = ‖α • axis k j.rev‖ := by
              rw [hv', dist_eq_norm, sub_sub_cancel_left, norm_neg]
            refine (dist_triangle v' v v₀).trans ?_
            rw [h₅, add_mul, one_mul]
            exact add_le_add h₁ le_rfl
          refine h₄.trans_lt ?_
          rw [mul_comm]
          exact (lt_div_iff₀ (by linarith)).1 dv
        have v'r : v' ∈ range IW := by
          rw [range_cobordismModel]
          intro i
          rw [hv', map_sub, map_smul, smul_eq_mul]
          obtain rfl | rfl : i = j ∨ i = j.rev := by fin_cases i <;> fin_cases j <;> decide
          · have hjj : i ≠ i.rev := by fin_cases i <;> decide
            rw [coord_axis, ite_eq_right hjj, mul_zero, sub_zero]
            have h := hv.1
            rw [range_cobordismModel] at h
            exact h i
          · rw [coord_axis_self, mul_one, ← hα, sub_self]
        have vB : v ∈ ball v₀ (min r s) ∩ range IW :=
          ⟨mem_ball.2 (dv.trans_le hρ), hv.1⟩
        have v'B : v' ∈ ball v₀ (min r s) ∩ range IW := ⟨mem_ball.2 dv', v'r⟩
        have seg : ∀ t ∈ Icc (0 : ℝ) 1, v' + t • (α • axis k j.rev) ∈
            ball v₀ (min r s) ∩ range IW := fun t ht => by
          have h := ((convex_ball v₀ (min r s)).inter (IW).convex_range).add_smul_sub_mem v'B vB ht
          rwa [show v - v' = α • axis k j.rev by rw [hv', sub_sub_cancel]] at h
        have sub1 : ∀ u ∈ ball v₀ (min r s) ∩ range IW, u ∈ B0 := fun u hu =>
          ⟨ball_subset_ball (min_le_left _ _) hu.1, hu.2⟩
        have hder : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt (fun t : ℝ => g (v' + t • (α • axis k j.rev)))
              (coord k 0 (fderivWithin ℝ F B0 (v' + t • (α • axis k j.rev))
                (α • axis k j.rev))) (Icc 0 1) t := by
          intro t ht
          have hu := sub1 _ (seg t ht)
          have Dg : HasFDerivWithinAt g ((coord k 0).comp
              (fderivWithin ℝ F B0 (v' + t • (α • axis k j.rev)))) B0
              (v' + t • (α • axis k j.rev)) :=
            (coord k 0).hasFDerivAt.comp_hasFDerivWithinAt _
              (((Fs _ hu).differentiableWithinAt (by simp)).hasFDerivWithinAt)
          have hl : HasDerivWithinAt (fun t : ℝ => v' + t • (α • axis k j.rev))
              (α • axis k j.rev) (Icc 0 1) t := by
            have := ((hasDerivAt_id' t).smul_const (α • axis k j.rev)).const_add v'
            rw [one_smul] at this
            exact this.hasDerivWithinAt
          exact Dg.comp_hasDerivWithinAt (f := fun t : ℝ => v' + t • (α • axis k j.rev)) t hl
            fun t ht => sub1 _ (seg t ht)
        have mono : StrictMonoOn (fun t : ℝ => g (v' + t • (α • axis k j.rev))) (Icc 0 1) := by
          refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
            (fun t ht => (hder t ht).continuousWithinAt)
            (fun t ht => (hder t (interior_subset ht)).mono interior_subset) fun t ht => ?_
          have h := hs ⟨ball_subset_ball (min_le_right _ _) (seg t (interior_subset ht)).1,
            sub1 _ (seg t (interior_subset ht))⟩
          rw [map_smul, map_smul, smul_eq_mul]
          exact mul_pos hpos h
        have := mono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
        dsimp only at this
        rw [zero_smul, add_zero, one_smul, hv', sub_add_cancel] at this
        exact (gnonneg _).trans_lt this
      have forth : ∀ᶠ x in 𝓝 z₀, χ.extend IV (ρ x) 0 = 0 →
          coord k j.rev (ψ.extend IW x) = 0 := by
        have h : Tendsto (ψ.extend IW) (𝓝 z₀) (𝓝[range IW] v₀) :=
          tendsto_nhdsWithin_iff.2 ⟨ec, Eventually.of_forall fun x => mem_range_self _⟩
        filter_upwards [h.eventually gpos, ψ.open_source.mem_nhds z₀ψ] with x hx hxs
        intro h₀
        by_contra hne
        have := hx (lt_of_le_of_ne (coord_extend_nonneg _ _) (Ne.symm hne))
        rw [gψ x hxs, h₀] at this
        exact lt_irrefl _ this
      filter_upwards [forth, back] with x h₁ h₂
      exact ⟨h₁, h₂⟩
    set σ : Equiv.Perm (Fin 2) := if j = 1 then 1 else Equiv.swap 0 1 with hσ
    have σj : σ j = 1 ∧ σ j.rev = 0 := by
      rw [hσ]
      fin_cases j <;> decide
    have hface : ∀ᶠ x in 𝓝 z₀, ∀ i, coord k (σ i) (d.extend IW (Φ x)) = 0 ↔
        coord k i (ψ.extend IW x) = 0 := by
      filter_upwards [hA, hB] with x a b
      intro i
      obtain rfl | rfl : i = j ∨ i = j.rev := by fin_cases i <;> fin_cases j <;> decide
      · rw [σj.1]
        change Collaring.time (Φ x).2 = 0 ↔ _
        rw [hΦt]
        exact a
      · rw [σj.2]
        exact b
    obtain ⟨O, Oo, zO, OW, inj, opn, der⟩ :=
      exists_local_open_nhds Φ Wo Φs z₀W hψ z₀ψ hdm z₀d σ hface hD
    refine ⟨O, Oo, zO, smoothOn_charted_of_contMDiffOn Oo (Φs.mono OW), inj, opn,
      fun z hz => ?_⟩
    exact injective_mfderiv_ofChartedSpace Oo hz (Φs.mono OW) (der z hz)
  let _ : MetricSpace V := TopologicalSpace.metrizableSpaceMetric V
  obtain ⟨g, U, Uo, U0, emb, g0, gs, Φg, hΦg, gUo⟩ :=
    DiffStructure.exists_collaring_of_retraction Θ η Φ c.lower
      c.lower_isSmoothEmbedding.isEmbedding.continuous h0 loc
  have gsm : ContMDiffOn IW IW ∞ g U :=
    contMDiffOn_of_smoothOn_charted Uo gs
  have Φsm : ContMDiffOn IW IW ∞ Φ (g '' U) :=
    contMDiffOn_of_smoothOn_charted gUo Φg
  obtain ⟨ε, ε0, hε⟩ := exists_small_time (K := V) (T := ℝ) 0
    (U := (fun p : V × ℝ => (p.1, Collaring.atTime p.2)) ⁻¹' U)
    (Uo.preimage (continuous_fst.prodMk (Collaring.continuous_atTime.comp continuous_snd)))
    fun x => by
      have z0 : Collaring.atTime 0 = 0 := Collaring.atTime_time (0 : Collaring.Time)
      change (x, Collaring.atTime 0) ∈ U
      rw [z0]
      exact U0 x
  have Gmem : ∀ b, (b, (0 : unitInterval)) ∈ c.side ⁻¹' (g '' U ∩ W) := fun b => by
    change c.side (b, 0) ∈ g '' U ∩ W
    rw [c.side_zero]
    exact ⟨⟨_, U0 _, g0 _⟩, hlW (mem_range_self _)⟩
  obtain ⟨ε₁, ε₁0, hε₁⟩ := exists_small_time (K := B) (T := unitInterval) 0
    ((gUo.inter Wo).preimage c.side_isSmoothEmbedding.isEmbedding.continuous) Gmem
  set δ : ℝ := min (min (ε / 2) (ε₁ / 2)) (1 / 2) with hδ
  have δ0 : 0 < δ := lt_min (lt_min (half_pos ε0) (half_pos ε₁0)) (by norm_num)
  have δε : δ < ε :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ε0)
  have δε₁ : δ < ε₁ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self ε₁0)
  have δ1 : δ ≤ 1 / 2 := min_le_right _ _
  have δt : ∀ t : unitInterval, δ * t ≤ δ := fun t => mul_le_of_le_one_right δ0.le t.2.2
  set μ : V × unitInterval → V × Collaring.Time := Prod.map id (scaleTime δ) with hμ
  have μU : ∀ p, μ p ∈ U := fun p => by
    refine hε p.1 (δ * p.2) ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg δ0.le p.2.2.1)]
    exact (δt _).trans_lt δε
  have μc : Continuous μ := continuous_id.prodMap (continuous_scaleTime δ)
  set κ : V × unitInterval → c.total := g ∘ μ with hκ
  have fκ : ∀ p, f (κ p) = δ * p.2 := fun p => by
    have h := congrArg (fun q : V × Collaring.Time => Collaring.time q.2) (hΦg _ (μU p))
    rw [hΦt] at h
    exact h.trans (time_scaleTime δ0.le _)
  refine ⟨κ, δ, δ0, δ1, gsm.continuousOn.comp_continuous μc μU, fun p q h => ?_, fun v => ?_,
    fun b t s hs => ?_, fun p hp => ?_, fun p h => ?_, fun p h => ?_⟩
  · have h₁ := congrArg Subtype.val (emb.injective (a₁ := ⟨μ p, μU p⟩) (a₂ := ⟨μ q, μU q⟩) h)
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₁
    have h₄ := congrArg Collaring.time h₃
    change Collaring.time (scaleTime δ p.2) = Collaring.time (scaleTime δ q.2) at h₄
    rw [time_scaleTime δ0.le, time_scaleTime δ0.le] at h₄
    exact Prod.ext h₂ (Subtype.ext (mul_left_cancel₀ δ0.ne' h₄))
  · have e : scaleTime δ 0 = 0 := by
      unfold scaleTime
      rw [Set.Icc.coe_zero, mul_zero]
      exact Collaring.atTime_time (0 : Collaring.Time)
    change g (v, scaleTime δ 0) = c.lower v
    rw [e]
    exact g0 v
  · have hs' : dist s 0 < ε₁ := by
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg s.2.1, hs]
      exact (δt _).trans_lt δε₁
    obtain ⟨⟨q, hqU, hq⟩, hzW⟩ := hε₁ b s hs'
    have hΦz : Φ (c.side (b, s)) = (c.boundary₀ b, scaleTime δ t) := by
      refine Prod.ext ((hW _ hzW).2.2 b s rfl) ?_
      change Collaring.atTime (f (c.side (b, s))) = Collaring.atTime (δ * t)
      rw [hside, hs]
    have e : (c.boundary₀ b, scaleTime δ t) = q := by
      rw [← hΦz, ← hq, hΦg q hqU]
    change g (c.boundary₀ b, scaleTime δ t) = c.side (b, s)
    rw [e]
    exact hq
  · have hμd : IsLocalDiffeomorphAt IW IW ∞ μ p :=
      Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_prodMap
        (show IsLocalDiffeomorphAt IV IV ∞ (id : V → V) p.1 from
          (Diffeomorph.refl IV V ∞).isLocalDiffeomorph p.1)
        (isLocalDiffeomorphAt_scaleTime δ0 p.2 hp)
    let G : PartialDiffeomorph IW IW (V × Collaring.Time) c.total ∞ := {
      toFun := g
      invFun := Φ
      source := U
      target := g '' U
      map_source' := fun q hq => mem_image_of_mem _ hq
      map_target' := fun w hw => by
        obtain ⟨q, hq, rfl⟩ := hw
        rw [hΦg q hq]
        exact hq
      left_inv' := fun q hq => hΦg q hq
      right_inv' := fun w hw => by
        obtain ⟨q, hq, rfl⟩ := hw
        rw [hΦg q hq]
      open_source := Uo
      open_target := gUo
      contMDiffOn_toFun := gsm
      contMDiffOn_invFun := Φsm }
    exact IsLocalDiffeomorphAt.comp (hf := hμd) (hg := G.isLocalDiffeomorphAt IW IW ∞ (μU p))
  · have h₁ := (hone _).2 h
    rw [fκ] at h₁
    linarith [δt p.2]
  · have h₁ := (hzero _).2 h
    rw [fκ] at h₁
    exact Subtype.ext ((mul_eq_zero.1 h₁).resolve_left δ0.ne')

end Novikov.WallSurgery.Realization
