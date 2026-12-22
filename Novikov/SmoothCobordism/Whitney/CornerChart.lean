module

public import Novikov.SmoothCobordism.Whitney.LocalEmbedding

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

variable {EV EM EN EP EQ V M N : Type*}
  [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  [TopologicalSpace M] [ChartedSpace EM M] [TopologicalSpace N] [ChartedSpace EN N]

structure IsCornerChart (i : M → V) (j : N → V) (a : EP → M) (b : EQ → N) (h : EP × EQ → V)
    (k : V → EP × EQ) (W : Set (EP × EQ)) : Prop where
  isChartEmbedding : IsChartEmbedding (EV := EV) h k W
  zero_mem : (0 : EP × EQ) ∈ W
  apply_left : ∀ X, (X, (0 : EQ)) ∈ W → h (X, 0) = i (a X)
  apply_right : ∀ Y, ((0 : EP), Y) ∈ W → h (0, Y) = j (b Y)
  mem_range_left : ∀ z ∈ W, h z ∈ range i ↔ z.2 = 0
  mem_range_right : ∀ z ∈ W, h z ∈ range j ↔ z.1 = 0

theorem exists_cornerChart {i : M → V} {j : N → V}
    (hi : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ i) (hie : IsEmbedding i)
    (hj : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, EV) ∞ j) (hje : IsEmbedding j)
    {a : EP → M} {a' : M → EP} {A : Set EP} (ha : IsChartEmbedding (EV := EM) a a' A)
    (hA : (0 : EP) ∈ A)
    {b : EQ → N} {b' : N → EQ} {B : Set EQ} (hb : IsChartEmbedding (EV := EN) b b' B)
    (hB : (0 : EQ) ∈ B)
    (hab : i (a 0) = j (b 0))
    (hdim : finrank ℝ (EP × EQ) = finrank ℝ EV)
    (htr : ∀ (u : EM) (v : EN),
      (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) i (a 0)) u +
        (show EN →L[ℝ] EV from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (b 0)) v = 0 → u = 0 ∧ v = 0) :
    ∃ (h : EP × EQ → V) (k : V → EP × EQ) (W : Set (EP × EQ)),
      IsCornerChart (EV := EV) i j a b h k W ∧ W ⊆ A ×ˢ B := by
  set p := i (a 0) with hp
  set c := chartAt EV p with hc
  set F : EP × EQ → EV := fun z => c (i (a z.1)) + c (j (b z.2)) - c p with hF
  set U : Set (EP × EQ) := (A ∩ (fun X => i (a X)) ⁻¹' c.source) ×ˢ
    (B ∩ (fun Y => j (b Y)) ⁻¹' c.source) with hU
  have hia : ContMDiffOn 𝓘(ℝ, EP) 𝓘(ℝ, EV) ∞ (fun X => i (a X)) A :=
    hi.comp_contMDiffOn ha.contMDiffOn
  have hjb : ContMDiffOn 𝓘(ℝ, EQ) 𝓘(ℝ, EV) ∞ (fun Y => j (b Y)) B :=
    hj.comp_contMDiffOn hb.contMDiffOn
  have hUA : IsOpen (A ∩ (fun X => i (a X)) ⁻¹' c.source) :=
    hia.continuousOn.isOpen_inter_preimage ha.isOpen c.open_source
  have hUB : IsOpen (B ∩ (fun Y => j (b Y)) ⁻¹' c.source) :=
    hjb.continuousOn.isOpen_inter_preimage hb.isOpen c.open_source
  have hUo : IsOpen U := hUA.prod hUB
  have hcia : ContDiffOn ℝ ∞ (fun X => c (i (a X))) (A ∩ (fun X => i (a X)) ⁻¹' c.source) :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (x := p)).comp
      (hia.mono inter_subset_left) fun X hX => hX.2)
  have hcjb : ContDiffOn ℝ ∞ (fun Y => c (j (b Y))) (B ∩ (fun Y => j (b Y)) ⁻¹' c.source) :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (x := p)).comp
      (hjb.mono inter_subset_left) fun Y hY => hY.2)
  have hFc : ContDiffOn ℝ ∞ F U :=
    ((hcia.comp contDiffOn_fst fun z hz => hz.1).add
      (hcjb.comp contDiffOn_snd fun z hz => hz.2)).sub contDiffOn_const
  have hpc : p ∈ c.source := mem_chart_source EV p
  have h0U : (0 : EP × EQ) ∈ U :=
    ⟨⟨hA, hpc⟩, ⟨hB, show j (b 0) ∈ c.source from hab ▸ hpc⟩⟩
  have hF0 : F 0 = c p := by
    change c (i (a 0)) + c (j (b 0)) - c p = c p
    rw [← hab, ← hp, add_sub_cancel_right]
  set W0 : Set (EP × EQ) := U ∩ F ⁻¹' c.target with hW0
  have hW0o : IsOpen W0 := hFc.continuousOn.isOpen_inter_preimage hUo c.open_target
  have h0W : (0 : EP × EQ) ∈ W0 := ⟨h0U, by rw [mem_preimage, hF0]; exact c.map_source hpc⟩
  set h : EP × EQ → V := c.symm ∘ F with hh
  have hhc : ContMDiffOn 𝓘(ℝ, EP × EQ) 𝓘(ℝ, EV) ∞ h W0 :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, EV)) (x := p)).comp
      (hFc.mono inter_subset_left).contMDiffOn fun z hz => hz.2
  have hinj : Injective (mfderiv 𝓘(ℝ, EP × EQ) 𝓘(ℝ, EV) h 0) := by
    set La : EP →L[ℝ] EM := mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EM) a 0 with hLa
    set Lb : EQ →L[ℝ] EN := mfderiv 𝓘(ℝ, EQ) 𝓘(ℝ, EN) b 0 with hLb
    set Di : EM →L[ℝ] EV := mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) i (a 0) with hDi
    set Dj : EN →L[ℝ] EV := mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (b 0) with hDj
    set Dc : EV →L[ℝ] EV := mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) c p with hDc
    have had : MDifferentiableAt 𝓘(ℝ, EP) 𝓘(ℝ, EM) a 0 :=
      (ha.contMDiffOn.contMDiffAt (ha.isOpen.mem_nhds hA)).mdifferentiableAt (by simp)
    have hbd : MDifferentiableAt 𝓘(ℝ, EQ) 𝓘(ℝ, EN) b 0 :=
      (hb.contMDiffOn.contMDiffAt (hb.isOpen.mem_nhds hB)).mdifferentiableAt (by simp)
    have hcd : HasMFDerivAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) c p Dc :=
      (((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (n := ∞) (x := p)).contMDiffAt
        (c.open_source.mem_nhds hpc)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 : HasFDerivAt (fun X => c (i (a X))) (Dc.comp (Di.comp La)) 0 := by
      refine hasMFDerivAt_iff_hasFDerivAt.mp (HasMFDerivAt.comp (0 : EP) (g := c)
        (f := fun X => i (a X)) hcd ?_)
      exact HasMFDerivAt.comp (0 : EP) (hi.mdifferentiableAt (by simp)).hasMFDerivAt
        had.hasMFDerivAt
    have h2 : HasFDerivAt (fun Y => c (j (b Y))) (Dc.comp (Dj.comp Lb)) 0 := by
      have hcd' : HasMFDerivAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) c (j (b 0)) Dc := hab ▸ hcd
      refine hasMFDerivAt_iff_hasFDerivAt.mp (HasMFDerivAt.comp (0 : EQ) (g := c)
        (f := fun Y => j (b Y)) hcd' ?_)
      exact HasMFDerivAt.comp (0 : EQ) (hj.mdifferentiableAt (by simp)).hasMFDerivAt
        hbd.hasMFDerivAt
    have hFd : HasFDerivAt F ((Dc.comp (Di.comp La)).comp (ContinuousLinearMap.fst ℝ EP EQ) +
        (Dc.comp (Dj.comp Lb)).comp (ContinuousLinearMap.snd ℝ EP EQ)) 0 :=
      ((HasFDerivAt.comp (0 : EP × EQ) (f := Prod.fst) h1 hasFDerivAt_fst).add
        (HasFDerivAt.comp (0 : EP × EQ) (f := Prod.snd) h2 hasFDerivAt_snd)).sub_const _
    set Dcs : EV →L[ℝ] EV := mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) c.symm (F 0) with hDcs
    have hcs : HasMFDerivAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) c.symm (F 0) Dcs :=
      (((contMDiffOn_chart_symm (I := 𝓘(ℝ, EV)) (n := ∞) (x := p)).contMDiffAt
        (c.open_target.mem_nhds h0W.2)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hm := HasMFDerivAt.comp (0 : EP × EQ) hcs hFd.hasMFDerivAt
    change Injective (mfderiv 𝓘(ℝ, EP × EQ) 𝓘(ℝ, EV) (c.symm ∘ F) 0)
    rw [hm.mfderiv]
    have hcinv : ∀ v : EV, Dcs (Dc v) = v := by
      intro v
      have hcs' : HasMFDerivAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) c.symm (c p) Dcs := hF0 ▸ hcs
      have hcomp := HasMFDerivAt.comp p hcs' hcd
      have hid : HasMFDerivAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (c.symm ∘ c) p
          (ContinuousLinearMap.id ℝ EV) :=
        (hasMFDerivAt_id p).congr_of_eventuallyEq (by
          filter_upwards [c.open_source.mem_nhds hpc] with w hw
          exact c.left_inv hw)
      exact (DFunLike.congr_fun (hasMFDerivAt_unique hcomp hid) v :)
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    change Dcs (Dc (Di (La z.1)) + Dc (Dj (Lb z.2))) = 0 at hz
    rw [← map_add, hcinv] at hz
    obtain ⟨hu, hv⟩ := htr _ _ hz
    have hLa0 : Injective La := by
      have hl : ∀ X ∈ A, a' (a X) = X := ha.left_inv
      have ha'd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EP) a' (a 0) :=
        (ha.contMDiffOn_inv.contMDiffAt
          (ha.isOpen_image.mem_nhds ⟨0, hA, rfl⟩)).mdifferentiableAt (by simp)
      have hcomp := HasMFDerivAt.comp (0 : EP) ha'd.hasMFDerivAt had.hasMFDerivAt
      have hid : HasMFDerivAt 𝓘(ℝ, EP) 𝓘(ℝ, EP) (a' ∘ a) 0 (ContinuousLinearMap.id ℝ EP) :=
        (hasMFDerivAt_id (0 : EP)).congr_of_eventuallyEq (by
          filter_upwards [ha.isOpen.mem_nhds hA] with w hw
          exact hl w hw)
      exact Function.LeftInverse.injective
        (g := show EM →L[ℝ] EP from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EP) a' (a 0))
        fun v => (DFunLike.congr_fun (hasMFDerivAt_unique hcomp hid) v :)
    have hLb0 : Injective Lb := by
      have hl : ∀ Y ∈ B, b' (b Y) = Y := hb.left_inv
      have hb'd : MDifferentiableAt 𝓘(ℝ, EN) 𝓘(ℝ, EQ) b' (b 0) :=
        (hb.contMDiffOn_inv.contMDiffAt
          (hb.isOpen_image.mem_nhds ⟨0, hB, rfl⟩)).mdifferentiableAt (by simp)
      have hcomp := HasMFDerivAt.comp (0 : EQ) hb'd.hasMFDerivAt hbd.hasMFDerivAt
      have hid : HasMFDerivAt 𝓘(ℝ, EQ) 𝓘(ℝ, EQ) (b' ∘ b) 0 (ContinuousLinearMap.id ℝ EQ) :=
        (hasMFDerivAt_id (0 : EQ)).congr_of_eventuallyEq (by
          filter_upwards [hb.isOpen.mem_nhds hB] with w hw
          exact hl w hw)
      exact Function.LeftInverse.injective
        (g := show EN →L[ℝ] EQ from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EQ) b' (b 0))
        fun v => (DFunLike.congr_fun (hasMFDerivAt_unique hcomp hid) v :)
    exact Prod.ext (hLa0 (hu.trans (map_zero La).symm)) (hLb0 (hv.trans (map_zero Lb).symm))
  obtain ⟨W1, k, h0W1, hW1U, hW1⟩ := exists_local_inverse hW0o hhc hdim h0W hinj
  have hha : ∀ X, (X, (0 : EQ)) ∈ W0 → h (X, 0) = i (a X) := by
    intro X hX
    change c.symm (c (i (a X)) + c (j (b 0)) - c p) = _
    rw [← hab, add_sub_cancel_right, c.left_inv hX.1.1.2]
  have hhb : ∀ Y, ((0 : EP), Y) ∈ W0 → h (0, Y) = j (b Y) := by
    intro Y hY
    change c.symm (c (i (a 0)) + c (j (b Y)) - c p) = _
    rw [add_sub_cancel_left, c.left_inv hY.1.2.2]
  have hnbhd_i : ∀ᶠ x in 𝓝 p, x ∈ range i → ∃ X, (X, (0 : EQ)) ∈ W1 ∧ i (a X) = x := by
    have hopen : IsOpen (a '' (A ∩ {X | (X, (0 : EQ)) ∈ W1})) :=
      ha.isOpen_image_of_subset (ha.isOpen.inter (hW1.isOpen.preimage
        (continuous_id.prodMk continuous_const))) inter_subset_left
    have hmem : a 0 ∈ a '' (A ∩ {X | (X, (0 : EQ)) ∈ W1}) := ⟨0, ⟨hA, h0W1⟩, rfl⟩
    obtain ⟨O, hO, hOi⟩ := hie.isOpen_iff.mp hopen
    have hpO : p ∈ O := by
      have : a 0 ∈ i ⁻¹' O := hOi.symm ▸ hmem
      exact this
    filter_upwards [hO.mem_nhds hpO] with x hx
    rintro ⟨m, rfl⟩
    have : m ∈ i ⁻¹' O := hx
    rw [hOi] at this
    obtain ⟨X, hX, rfl⟩ := this
    exact ⟨X, hX.2, rfl⟩
  have hnbhd_j : ∀ᶠ x in 𝓝 p, x ∈ range j → ∃ Y, ((0 : EP), Y) ∈ W1 ∧ j (b Y) = x := by
    have hopen : IsOpen (b '' (B ∩ {Y | ((0 : EP), Y) ∈ W1})) :=
      hb.isOpen_image_of_subset (hb.isOpen.inter (hW1.isOpen.preimage
        (continuous_const.prodMk continuous_id))) inter_subset_left
    have hmem : b 0 ∈ b '' (B ∩ {Y | ((0 : EP), Y) ∈ W1}) := ⟨0, ⟨hB, h0W1⟩, rfl⟩
    obtain ⟨O, hO, hOj⟩ := hje.isOpen_iff.mp hopen
    have hpO : p ∈ O := by
      have : b 0 ∈ j ⁻¹' O := hOj.symm ▸ hmem
      change j (b 0) ∈ O at this
      rwa [← hab] at this
    filter_upwards [hO.mem_nhds hpO] with x hx
    rintro ⟨m, rfl⟩
    have : m ∈ j ⁻¹' O := hx
    rw [hOj] at this
    obtain ⟨Y, hY, rfl⟩ := this
    exact ⟨Y, hY.2, rfl⟩
  have hh0 : h 0 = p := by
    change c.symm (F 0) = p
    rw [hF0, c.left_inv hpc]
  have hcont : ContinuousAt h 0 := hhc.continuousOn.continuousAt (hW0o.mem_nhds h0W)
  have hev : ∀ᶠ z in 𝓝 (0 : EP × EQ), z ∈ W1 ∧
      (h z ∈ range i → ∃ X, (X, (0 : EQ)) ∈ W1 ∧ i (a X) = h z) ∧
      (h z ∈ range j → ∃ Y, ((0 : EP), Y) ∈ W1 ∧ j (b Y) = h z) := by
    have hci := hcont.tendsto
    rw [hh0] at hci
    filter_upwards [hW1.isOpen.mem_nhds h0W1, hci.eventually hnbhd_i, hci.eventually hnbhd_j]
      with z a1 a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨W, hWsub, hWo, h0W'⟩ := _root_.mem_nhds_iff.mp hev
  have hWW1 : W ⊆ W1 := fun z hz => (hWsub hz).1
  refine ⟨h, k, W, ⟨hW1.mono hWo hWW1, h0W', fun X hX => hha X (hW1U (hWW1 hX)),
    fun Y hY => hhb Y (hW1U (hWW1 hY)), fun z hz => ?_, fun z hz => ?_⟩, fun z hz => ?_⟩
  · constructor
    · intro hzi
      obtain ⟨X, hX, hXz⟩ := (hWsub hz).2.1 hzi
      have h1 : h (X, 0) = h z := (hha X (hW1U hX)).trans hXz
      exact (congrArg Prod.snd (hW1.injOn hX (hWW1 hz) h1)).symm
    · intro hz0
      have hz' : z = (z.1, 0) := Prod.ext rfl hz0
      have h1 := hha z.1 (hz' ▸ hW1U (hWW1 hz))
      rw [hz', h1]
      exact mem_range_self _
  · constructor
    · intro hzj
      obtain ⟨Y, hY, hYz⟩ := (hWsub hz).2.2 hzj
      have h1 : h (0, Y) = h z := (hhb Y (hW1U hY)).trans hYz
      exact (congrArg Prod.fst (hW1.injOn hY (hWW1 hz) h1)).symm
    · intro hz0
      have hz' : z = (0, z.2) := Prod.ext hz0 rfl
      have h1 := hhb z.2 (hz' ▸ hW1U (hWW1 hz))
      rw [hz', h1]
      exact mem_range_self _
  · have h1 := hW1U (hWW1 hz)
    exact ⟨h1.1.1.1, h1.1.2.1⟩

end Novikov.SmoothCobordism.Whitney
