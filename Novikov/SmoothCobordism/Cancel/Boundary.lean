module

public import Novikov.SmoothCobordism.Level.Sphere
public import Novikov.SmoothCobordism.Trajectory
import Novikov.SmoothCobordism.Cancel.Model
import Novikov.SmoothCobordism.Cancel.Product
import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Cancel

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem notMem_side_of_mem_criticalPoints' {h : c.MorseFunction} {r : c.total}
    (hr : r ∈ h.criticalPoints) : r ∉ range c.side := by
  intro hs
  refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mp
    (h.isInteriorPoint_of_isCriticalPoint r hr) ?_
  change r ∈ (cobordismModel (k + 1)).boundary c.total
  rw [c.boundary_total]
  exact Or.inl (Or.inr hs)

theorem exists_agree_nhds_boundary {f g : c.MorseFunction} (ξ : f.GradientLikeField)
    (η : g.GradientLikeField) {b₀ b₁ : ℝ} (hb₀ : 0 < b₀) (hb₁ : b₁ < 1)
    (heq : EqOn g.toFun f.toFun (f ⁻¹' Ioo b₀ b₁)ᶜ)
    (hη : ∀ x ∈ range c.side,
      (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from η.toFun x) = ξ.toFun x) :
    ∃ (g' : c.MorseFunction) (η' : g'.GradientLikeField), η'.toFun = η.toFun ∧
      g'.criticalPoints = g.criticalPoints ∧ (∀ l, η'.criticalOfIndex l = η.criticalOfIndex l) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g' x = f x := by
  classical
  have hfc : Continuous f := f.contMDiff.continuous
  have hgc : Continuous g := g.contMDiff.continuous
  have hscl : IsClosed (range c.side) :=
    (isCompact_range c.side_isSmoothEmbedding.contMDiff.continuous).isClosed
  set Sa : Set c.total := range c.side ∩ g ⁻¹' {1 / 2} with hSa
  have hSac : IsCompact Sa := (hscl.inter (isClosed_singleton.preimage hgc)).isCompact
  have hside : ∀ y ∈ range c.side, ∀ s, flow η s y ∈ range c.side := by
    rintro _ ⟨⟨b, t⟩, rfl⟩ s
    exact flow_side η b t s
  have hend : ∀ x, f x ∈ Icc b₀ b₁ → g x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    refine ⟨lt_of_le_of_ne (g.mem_Icc x).1 fun h => ?_, lt_of_le_of_ne (g.mem_Icc x).2 fun h => ?_⟩
    · have h0 : f x = 0 := (f.eq_zero_iff x).mpr ((g.eq_zero_iff x).mp h.symm)
      linarith [hx.1]
    · have h1 : f x = 1 := (f.eq_one_iff x).mpr ((g.eq_one_iff x).mp h)
      linarith [hx.2]
  obtain ⟨δ, hδ0, hδ2, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ x, f x ∈ Icc b₀ b₁ → g x ∈ Ioo δ (1 - δ) := by
    have hK : IsCompact (f ⁻¹' Icc b₀ b₁) := (isClosed_Icc.preimage hfc).isCompact
    rcases (f ⁻¹' Icc b₀ b₁).eq_empty_or_nonempty with he | hne
    · refine ⟨1 / 4, by norm_num, by norm_num, fun x hx => ?_⟩
      exact absurd (show x ∈ f ⁻¹' Icc b₀ b₁ from hx) (he ▸ notMem_empty x)
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
      (hgc.min (continuous_const.sub hgc)).continuousOn (f := fun x => min (g x) (1 - g x))
    have h₀ := hend x₀ hx₀
    set m := min (g x₀) (1 - g x₀) with hm
    have hm0 : 0 < m := lt_min h₀.1 (sub_pos.mpr h₀.2)
    refine ⟨min (m / 2) (1 / 4), lt_min (half_pos hm0) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun x hx => ?_⟩
    have hle : m ≤ min (g x) (1 - g x) := hmin hx
    have h₁ := (le_min_iff.mp hle).1
    have h₂ := (le_min_iff.mp hle).2
    have h₃ := min_le_left (m / 2) (1 / 4)
    exact ⟨by linarith, by linarith⟩
  set U : ℕ → Set c.total := fun n =>
    {y | 1 - δ < g (flow η n y) ∧ g (flow η (-n) y) < δ} with hU
  have hUo : ∀ n, IsOpen (U n) := fun n =>
    (isOpen_lt continuous_const (hgc.comp (continuous_flow_point η _))).inter
      (isOpen_lt (hgc.comp (continuous_flow_point η _)) continuous_const)
  have hUmono : Monotone U := by
    intro n m hnm y hy
    have h : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact ⟨hy.1.trans_le (monotone_value_flow η y h),
      (monotone_value_flow η y (neg_le_neg h)).trans_lt hy.2⟩
  obtain ⟨N, hN⟩ : ∃ N, Sa ⊆ U N := by
    refine hSac.elim_directed_cover U hUo (fun y hy => ?_) hUmono.directed_le
    have hyI : g y ∈ Ioo (0 : ℝ) 1 := by
      rw [show g y = 1 / 2 from hy.2]
      norm_num
    have h1 : Tendsto (fun t => g (flow η t y)) atTop (𝓝 1) := by
      rcases tendsto_criticalPoint_or_tendsto_one η hyI with ⟨p, hp, hlim⟩ | h
      · exact absurd (hscl.mem_of_tendsto hlim (Eventually.of_forall (hside y hy.1)))
          (notMem_side_of_mem_criticalPoints' hp)
      · exact h
    have h0 : Tendsto (fun t => g (flow η t y)) atBot (𝓝 0) := by
      rcases tendsto_criticalPoint_or_tendsto_zero η hyI with ⟨p, hp, hlim⟩ | h
      · exact absurd (hscl.mem_of_tendsto hlim (Eventually.of_forall (hside y hy.1)))
          (notMem_side_of_mem_criticalPoints' hp)
      · exact h
    have e1 := (h1.comp tendsto_natCast_atTop_atTop).eventually
      (lt_mem_nhds (show 1 - δ < 1 by linarith))
    have e0 := (h0.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually
      (gt_mem_nhds hδ0)
    obtain ⟨n, hn1, hn0⟩ := (e1.and e0).exists
    exact mem_iUnion.mpr ⟨n, hn1, hn0⟩
  set T : ℝ := (N : ℝ) with hT
  set G : Set c.total := {x | (0 : ℝ) < mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x (η.toFun x)}
    with hG
  have hGo : IsOpen G := by
    have h1 := (f.contMDiff.contMDiff_tangentMap (m := ∞) (by exact_mod_cast le_rfl)).comp
      η.contMDiff
    exact isOpen_lt continuous_const
      ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp h1).continuous
  have hsideG : ∀ y ∈ range c.side, g y ∈ Ioo (0 : ℝ) 1 → y ∈ G := by
    intro y hy hyI
    have hfg : f y = g y := by
      obtain ⟨⟨b, t⟩, rfl⟩ := hy
      exact (f.apply_side b t).trans (g.apply_side b t).symm
    have hyc : y ∉ f.criticalPoints := fun h => notMem_side_of_mem_criticalPoints' h hy
    change (0 : ℝ) < (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f y (η.toFun y))
    rw [show (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f y (η.toFun y)) =
      (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f y (ξ.toFun y)) from
        congrArg (fun v => (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f y v)) (hη y hy)]
    exact ξ.pos y hyc
  set D : Set c.total := {y | ∀ s ∈ Icc (-T) T, flow η s y ∈ G} with hD
  have hDo : IsOpen D := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : Continuous fun z : c.total × ℝ => flow η z.2 z.1 :=
      (continuous_flow η).comp (continuous_snd.prodMk continuous_fst)
    exact (hGo.preimage hc).mem_nhds (hy s hs)
  have hSaD : Sa ⊆ D := by
    intro y hy s _
    refine hsideG _ (hside y hy.1 s) (value_flow_mem_Ioo η ?_ s)
    rw [show g y = 1 / 2 from hy.2]
    norm_num
  have hOo : IsOpen (U N ∩ D) := (hUo N).inter hDo
  obtain ⟨lam, hlam0, hlam1, hlam⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (cobordismModel (k + 1)) (n := (⊤ : ℕ∞)) hOo.isClosed_compl hSac.isClosed
    (disjoint_compl_left_iff_subset.mpr (subset_inter hN hSaD))
  set K : Set c.total :=
    {y | g y = 1 / 2 ∧ g (flow η (-T) y) ≤ δ ∧ 1 - δ ≤ g (flow η T y)} with hK
  have hKc : IsCompact K := ((isClosed_eq hgc continuous_const).inter
    ((isClosed_le (hgc.comp (continuous_flow_point η _)) continuous_const).inter
      (isClosed_le continuous_const (hgc.comp (continuous_flow_point η _))))).isCompact
  set M : Set c.total := (fun z : ℝ × c.total => flow η z.1 z.2) '' (Icc (-T) T ×ˢ K) with hM
  have hMc : IsClosed M := ((isCompact_Icc.prod hKc).image (continuous_flow η)).isClosed
  set H : Set c.total := hitSet η (1 / 2) with hH
  have hHo : IsOpen H := isOpen_hitSet η _
  set ρ : c.total → ℝ := fun x => if x ∈ H then lam (hitPoint η (1 / 2) x) else 0 with hρ
  have hρI : ∀ x, ρ x ∈ Icc (0 : ℝ) 1 := by
    intro x
    change (if x ∈ H then lam (hitPoint η (1 / 2) x) else 0) ∈ Icc (0 : ℝ) 1
    split_ifs
    · exact hlam _
    · exact ⟨le_rfl, zero_le_one⟩
  have fact1 : ∀ x, g x ∈ Ioo δ (1 - δ) → ρ x ≠ 0 → x ∈ M ∧ x ∈ G := by
    intro x hx hne
    have hxH : x ∈ H := by
      by_contra h
      exact hne (ite_eq_right h)
    set y := hitPoint η (1 / 2) x with hy
    set τ := hitTime η (1 / 2) x with hτ
    have hyO : y ∈ U N ∩ D := by
      by_contra h
      exact hne ((ite_eq_left hxH).trans (hlam0.self_of_nhdsSet y h))
    have hyv : g y = 1 / 2 := value_hitPoint hxH
    have hxy : flow η (-τ) y = x := flow_neg_flow η τ x
    have hτT : -τ ∈ Icc (-T) T := by
      constructor
      · by_contra h
        have h' := monotone_value_flow η y (le_of_not_ge h)
        change g (flow η (-τ) y) ≤ g (flow η (-T) y) at h'
        rw [hxy] at h'
        exact absurd (h'.trans_lt hyO.1.2) (not_lt.mpr hx.1.le)
      · by_contra h
        have h' := monotone_value_flow η y (le_of_not_ge h)
        change g (flow η T y) ≤ g (flow η (-τ) y) at h'
        rw [hxy] at h'
        exact absurd (hyO.1.1.trans_le h') (not_lt.mpr hx.2.le)
    refine ⟨⟨(-τ, y), ⟨hτT, hyv, hyO.1.2.le, hyO.1.1.le⟩, hxy⟩, ?_⟩
    have h := hyO.2 (-τ) hτT
    rwa [hxy] at h
  have fact2 : ∀ x, g x ∈ Ioo (0 : ℝ) 1 → x ∈ M → x ∈ H := by
    rintro x hx ⟨⟨s, y⟩, ⟨-, hy⟩, rfl⟩
    have hyc : y ∉ g.criticalPoints := by
      intro h
      have h1 := hy.2.1
      have h2 := hy.2.2
      rw [flow_criticalPoint η h] at h1 h2
      linarith
    refine ⟨hx, flow_notMem_criticalPoints η hyc s, -s, ?_⟩
    change g (flow η (-s) (flow η s y)) = 1 / 2
    rw [flow_neg_flow]
    exact hy.1
  have hρ0 : ∀ x, g x ∈ Ioo δ (1 - δ) → x ∉ H → ρ =ᶠ[𝓝 x] 0 := by
    intro x hx hxH
    have hxI : g x ∈ Ioo (0 : ℝ) 1 := ⟨hδ0.trans hx.1, by linarith [hx.2]⟩
    have hxM : x ∉ M := fun h => hxH (fact2 x hxI h)
    filter_upwards [hMc.isOpen_compl.mem_nhds hxM,
      (isOpen_Ioo.preimage hgc).mem_nhds (show x ∈ g ⁻¹' Ioo δ (1 - δ) from hx)] with y hyM hy
    by_contra h
    exact hyM (fact1 y hy h).1
  have hρs : ∀ x, g x ∈ Ioo δ (1 - δ) → ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞ ρ x := by
    intro x hx
    by_cases hxH : x ∈ H
    · have h1 : ContMDiffOn (cobordismModel (k + 1)) 𝓘(ℝ) ∞
          (fun y => lam (hitPoint η (1 / 2) y)) H :=
        lam.contMDiff.comp_contMDiffOn (contMDiffOn_hitPoint η _)
      refine (h1.contMDiffAt (hHo.mem_nhds hxH)).congr_of_eventuallyEq ?_
      filter_upwards [hHo.mem_nhds hxH] with y hy
      exact ite_eq_left hy
    · exact contMDiffAt_const.congr_of_eventuallyEq (hρ0 x hx hxH)
  set g1 : c.total → ℝ := fun x => g x + ρ x * (f x - g x) with hg1
  have hout : ∀ x, f x ∉ Icc b₀ b₁ → ∀ᶠ y in 𝓝 x, g y = f y ∧ g1 y = g y := by
    intro x hx
    filter_upwards [(isClosed_Icc.isOpen_compl.preimage hfc).mem_nhds
      (show x ∈ f ⁻¹' (Icc b₀ b₁)ᶜ from hx)] with y hy
    have e : g y = f y := heq fun h => hy (Ioo_subset_Icc_self h)
    refine ⟨e, ?_⟩
    change g y + ρ y * (f y - g y) = g y
    rw [e, sub_self, mul_zero, add_zero]
  have hg1s : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ g1 := by
    intro x
    by_cases hx : f x ∈ Icc b₀ b₁
    · exact (g.contMDiff x).add ((hρs x (hδ x hx)).smul ((f.contMDiff x).sub (g.contMDiff x)))
    · exact (g.contMDiff x).congr_of_eventuallyEq ((hout x hx).mono fun y h => h.2)
  have hzero : ∀ x, g x ∈ Ioo δ (1 - δ) → x ∉ H → g1 =ᶠ[𝓝 x] g := by
    intro x hx hxH
    filter_upwards [hρ0 x hx hxH] with y hy
    change g y + ρ y * (f y - g y) = g y
    rw [hy, Pi.zero_apply, zero_mul, add_zero]
  have hcritg : ∀ x ∈ g.criticalPoints, g1 =ᶠ[𝓝 x] g := by
    intro x hx
    by_cases hf : f x ∈ Icc b₀ b₁
    · exact hzero x (hδ x hf) fun h => h.2.1 hx
    · exact (hout x hf).mono fun y h => h.2
  have dpos : ∀ x ∉ g.criticalPoints,
      (0 : ℝ) < mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g1 x (η.toFun x) := by
    intro x hxc
    have key : g1 =ᶠ[𝓝 x] g →
        (0 : ℝ) < mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g1 x (η.toFun x) := fun h => by
      rw [h.mfderiv_eq]
      exact η.pos x hxc
    by_cases hf : f x ∈ Icc b₀ b₁
    swap
    · exact key ((hout x hf).mono fun y h => h.2)
    have hx := hδ x hf
    by_cases hxH : x ∈ H
    swap
    · exact key (hzero x hx hxH)
    have hxI : g x ∈ Ioo (0 : ℝ) 1 := hxH.1
    have hinv : ∀ s, ρ (flow η s x) = ρ x := by
      intro s
      have hsH : flow η s x ∈ H := by
        refine ⟨value_flow_mem_Ioo η hxI s, flow_notMem_criticalPoints η hxc s,
          hitTime η (1 / 2) x - s, ?_⟩
        rw [flow_flow, sub_add_cancel]
        exact value_hitPoint hxH
      have e : hitTime η (1 / 2) (flow η s x) = hitTime η (1 / 2) x - s := by
        refine hitTime_eq hsH ?_
        rw [flow_flow, sub_add_cancel]
        exact value_hitPoint hxH
      have e' : hitPoint η (1 / 2) (flow η s x) = hitPoint η (1 / 2) x := by
        unfold hitPoint
        rw [e, flow_flow, sub_add_cancel]
      change (if flow η s x ∈ H then lam (hitPoint η (1 / 2) (flow η s x)) else 0) =
        if x ∈ H then lam (hitPoint η (1 / 2) x) else 0
      rw [ite_eq_left hsH, ite_eq_left hxH, e']
    have hγ := isMIntegralCurve_flow η x
    have h1 := hasDerivAt_comp_curve hg1s hγ 0
    have h2 := hasDerivAt_comp_curve g.contMDiff hγ 0
    have h3 := hasDerivAt_comp_curve f.contMDiff hγ 0
    have h4 : HasDerivAt (fun s => g1 (flow η s x))
        ((show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g (flow η 0 x)
            (field η (flow η 0 x))) +
          ρ x * ((show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f (flow η 0 x)
            (field η (flow η 0 x))) -
            (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g (flow η 0 x)
              (field η (flow η 0 x))))) 0 := by
      refine (h2.add ((h3.sub h2).const_mul (ρ x))).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      change g (flow η s x) + ρ (flow η s x) * (f (flow η s x) - g (flow η s x)) = _
      rw [hinv]
      rfl
    have h5 := h1.unique h4
    have hY : ∀ (h : c.total → ℝ) (y : c.total), y = x →
        (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) h y (field η y)) =
          speed (g x) *
            (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) h x (η.toFun x)) := by
      rintro h y rfl
      change (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) h y
        (speed (g y) • η.toFun y)) = _
      rw [map_smul]
      rfl
    rw [hY g1 _ (flow_zero η x), hY g _ (flow_zero η x), hY f _ (flow_zero η x), ← mul_sub,
      mul_left_comm, ← mul_add] at h5
    have h6 := mul_left_cancel₀ (speed_pos hxI).ne' h5
    change (0 : ℝ) < (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g1 x (η.toFun x))
    rw [h6]
    have hg := η.pos x hxc
    change (0 : ℝ) < (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g x (η.toFun x)) at hg
    set A : ℝ := show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g x (η.toFun x) with hA
    set B' : ℝ := show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x (η.toFun x) with hB
    rcases (hρI x).1.lt_or_eq with h | h
    swap
    · rw [← h, zero_mul, add_zero]
      exact hg
    have hfpos : 0 < B' := (fact1 x hx h.ne').2
    have h7 : A + ρ x * (B' - A) = (1 - ρ x) * A + ρ x * B' := by ring
    rw [h7]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hρI x).2) hg.le) (mul_pos h hfpos)
  have crit_iff : ∀ x, IsCriticalPoint (cobordismModel (k + 1)) g1 x ↔ x ∈ g.criticalPoints := by
    intro x
    constructor
    · intro h
      by_contra hx
      have h' := dpos x hx
      rw [show mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g1 x = 0 from h] at h'
      exact absurd h' (lt_irrefl _)
    · intro h
      change mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g1 x = 0
      rw [(hcritg x h).mfderiv_eq]
      exact h
  have hcomb : ∀ x, g1 x = (1 - ρ x) * g x + ρ x * f x := fun x => by
    change g x + ρ x * (f x - g x) = _
    ring
  let g' : c.MorseFunction :=
    { toFun := g1
      contMDiff := hg1s
      mem_Icc := fun x => by
        rw [hcomb]
        exact convex_Icc (0 : ℝ) 1 (g.mem_Icc x) (f.mem_Icc x) (sub_nonneg.mpr (hρI x).2)
          (hρI x).1 (sub_add_cancel _ _)
      eq_zero_iff := fun x => by
        constructor
        · intro h
          rw [hcomb] at h
          rcases (hρI x).2.lt_or_eq with h1 | h1
          · have h2 := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr h1.le)
              (g.mem_Icc x).1) (mul_nonneg (hρI x).1 (f.mem_Icc x).1)).mp h
            exact (g.eq_zero_iff x).mp ((mul_eq_zero.mp h2.1).resolve_left (sub_pos.mpr h1).ne')
          · rw [h1, sub_self, zero_mul, zero_add, one_mul] at h
            exact (f.eq_zero_iff x).mp h
        · intro h
          rw [hcomb, (g.eq_zero_iff x).mpr h, (f.eq_zero_iff x).mpr h, mul_zero, mul_zero,
            add_zero]
      eq_one_iff := fun x => by
        have hcomb' : 1 - g1 x = (1 - ρ x) * (1 - g x) + ρ x * (1 - f x) := by
          rw [hcomb]
          ring
        constructor
        · intro h
          rw [h, sub_self] at hcomb'
          have h' := hcomb'.symm
          rcases (hρI x).2.lt_or_eq with h1 | h1
          · have h2 := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr h1.le)
              (sub_nonneg.mpr (g.mem_Icc x).2))
              (mul_nonneg (hρI x).1 (sub_nonneg.mpr (f.mem_Icc x).2))).mp h'
            have h3 := (mul_eq_zero.mp h2.1).resolve_left (sub_pos.mpr h1).ne'
            exact (g.eq_one_iff x).mp (sub_eq_zero.mp h3).symm
          · rw [h1, sub_self, zero_mul, zero_add, one_mul] at h'
            exact (f.eq_one_iff x).mp (sub_eq_zero.mp h').symm
        · intro h
          rw [hcomb, (g.eq_one_iff x).mpr h, (f.eq_one_iff x).mpr h, mul_one, mul_one,
            sub_add_cancel]
      apply_side := fun b t => by
        change g (c.side (b, t)) + ρ _ * (f (c.side (b, t)) - g (c.side (b, t))) = _
        rw [show g (c.side (b, t)) = t from g.apply_side b t,
          show f (c.side (b, t)) = t from f.apply_side b t, sub_self, mul_zero, add_zero]
      isInteriorPoint_of_isCriticalPoint := fun x hx =>
        g.isInteriorPoint_of_isCriticalPoint x ((crit_iff x).mp hx)
      isNondegenerate := fun x hx => by
        have hx' := (crit_iff x).mp hx
        refine ⟨hx, ?_⟩
        have e : writtenInExtChartAt (cobordismModel (k + 1)) 𝓘(ℝ) x g1
            =ᶠ[𝓝 (extChartAt (cobordismModel (k + 1)) x x)]
            writtenInExtChartAt (cobordismModel (k + 1)) 𝓘(ℝ) x g.toFun := by
          have hsymm : Tendsto (extChartAt (cobordismModel (k + 1)) x).symm
              (𝓝 (extChartAt (cobordismModel (k + 1)) x x)) (𝓝 x) := by
            have h := continuousAt_extChartAt_symm'' (I := cobordismModel (k + 1)) (x := x)
              (y := extChartAt (cobordismModel (k + 1)) x x) (mem_extChartAt_target x)
            have e := extChartAt_to_inv (I := cobordismModel (k + 1)) x
            rw [ContinuousAt, e] at h
            exact h
          filter_upwards [hsymm.eventually (hcritg x hx')] with y hy
          change g1 ((extChartAt (cobordismModel (k + 1)) x).symm y) =
            g ((extChartAt (cobordismModel (k + 1)) x).symm y)
          exact hy
        rw [(e.fderiv).fderiv_eq]
        exact (g.isNondegenerate x hx').2 }
  have gcrit : g'.criticalPoints = g.criticalPoints := Set.ext crit_iff
  have hO : ∀ x ∈ g.criticalPoints, ∃ O : Set c.total, IsOpen O ∧ x ∈ O ∧ EqOn g' g O := by
    intro x hx
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.mp (hcritg x hx)
    exact ⟨O, hOo, hxO, hO⟩
  let η' : g'.GradientLikeField :=
    { toFun := η.toFun
      contMDiff := η.contMDiff
      pos := fun x hx => dpos x (gcrit ▸ hx)
      criticalChart := fun x hx => by
        have hx' : x ∈ g.criticalPoints := gcrit ▸ hx
        obtain ⟨C₀⟩ := η.criticalChart x hx'
        obtain ⟨O, hOo, hxO, hgO⟩ := hO x hx'
        obtain ⟨D₀, -⟩ := restrictChart (g := g') (X' := η.toFun) C₀ hOo hxO hgO fun _ _ => rfl
        exact ⟨D₀⟩
      side := η.side }
  refine ⟨g', η', rfl, gcrit, fun l => ?_, ?_⟩
  · have hidx : ∀ x (hx : x ∈ g.criticalPoints) (hx' : x ∈ g'.criticalPoints),
        η'.index x hx' = η.index x hx := by
      intro x hx hx'
      obtain ⟨O, hOo, hxO, hgO⟩ := hO x hx
      exact index_eq_of_eqOn η η' hx hx' hOo hxO hgO fun _ _ => rfl
    ext x
    constructor
    · rintro ⟨hx', h⟩
      have hx : x ∈ g.criticalPoints := gcrit ▸ hx'
      exact ⟨hx, (hidx x hx hx').symm.trans h⟩
    · rintro ⟨hx, h⟩
      have hx' : x ∈ g'.criticalPoints := gcrit.symm ▸ hx
      exact ⟨hx', (hidx x hx hx').trans h⟩
  · refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    change ∀ᶠ y in 𝓝 x, g1 y = f y
    by_cases hf : f x ∈ Icc b₀ b₁
    swap
    · exact (hout x hf).mono fun y h => h.2.trans h.1
    have hxs : x ∈ range c.side := by
      rw [c.boundary_total] at hx
      rcases hx with (h | h) | h
      · have h0 := (f.eq_zero_iff x).mpr h
        linarith [hf.1]
      · exact h
      · have h1 := (f.eq_one_iff x).mpr h
        linarith [hf.2]
    have hxg := hδ x hf
    have hxH : x ∈ H := by
      by_contra h
      have hxI : g x ∈ Ioo (0 : ℝ) 1 := hend x hf
      have hxc : x ∉ g.criticalPoints := fun h => notMem_side_of_mem_criticalPoints' h hxs
      refine h ⟨hxI, hxc, ?_⟩
      have h1 : Tendsto (fun t => g (flow η t x)) atTop (𝓝 1) := by
        rcases tendsto_criticalPoint_or_tendsto_one η hxI with ⟨p, hp, hlim⟩ | h
        · exact absurd (hscl.mem_of_tendsto hlim (Eventually.of_forall (hside x hxs)))
            (notMem_side_of_mem_criticalPoints' hp)
        · exact h
      have h0 : Tendsto (fun t => g (flow η t x)) atBot (𝓝 0) := by
        rcases tendsto_criticalPoint_or_tendsto_zero η hxI with ⟨p, hp, hlim⟩ | h
        · exact absurd (hscl.mem_of_tendsto hlim (Eventually.of_forall (hside x hxs)))
            (notMem_side_of_mem_criticalPoints' hp)
        · exact h
      obtain ⟨t₁, ht₁⟩ := (h0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
      obtain ⟨t₂, ht₂⟩ := (h1.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).exists
      exact exists_value_eq_of_lt ht₁.le ht₂.le
    have hπ : hitPoint η (1 / 2) x ∈ Sa := ⟨hside x hxs _, value_hitPoint hxH⟩
    have hcont : ContinuousAt (hitPoint η (1 / 2)) x :=
      (contMDiffOn_hitPoint η _).continuousOn.continuousAt (hHo.mem_nhds hxH)
    have h1 : ∀ᶠ y in 𝓝 x, lam (hitPoint η (1 / 2) y) = 1 :=
      hcont.eventually (hlam1.filter_mono (nhds_le_nhdsSet hπ))
    filter_upwards [h1, hHo.mem_nhds hxH] with y h1 h2
    have e : ρ y = 1 := (ite_eq_left h2).trans h1
    change g y + ρ y * (f y - g y) = f y
    rw [e, one_mul, add_sub_cancel]

end Novikov.SmoothCobordism.Cancel
