module

public import Novikov.WallSurgery.Odd.HandleHeight

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  HandleSphere SurgeryTube Surgery openUnitBall handleCollar rimPoint)
open Novikov.WallSurgery.Normal

universe u

variable {k : ℕ} {V₀ V₁ : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B₀ : CompactManifold.{u} (closedModel (2 * k))} {c : RelativeCobordism V₀ V₁ B₀}
  {g : c.MorseFunction} {η : g.GradientLikeField} {a b : ℝ}
  {V W : CompactManifold.{u} (manifoldModel (2 * k + 1))}

def slabWindow (D : SlabData g η a b) : Set c.total :=
  g ⁻¹' Icc (g D.p - D.d) (g D.p + D.d)

theorem window_subset (D : SlabData g η a b) {y : c.total} (hy : y ∈ slabWindow D) :
    g y ∈ Ioo a b :=
  ⟨lt_of_lt_of_le (gap D).1 hy.1, lt_of_le_of_lt hy.2 (gap D).2⟩

theorem window_mem_of_ne (D : SlabData g η a b) {y : c.total} (hy : g y ∈ Icc a b) {t : ℝ}
    (ht : t ∈ Icc a b) (h₁ : g y < g D.p → t < g D.p) (h₂ : g D.p < g y → g D.p < t)
    (hne : g y ≠ g D.p) : (y, t) ∈ levelFlowDomain g η a b D.p := by
  refine ⟨hy, ht, fun e => hne (congrArg g.toFun e), fun h => ?_, fun h => ?_⟩
  · have h' := Novikov.SmoothCobordism.Slide.apply_le_of_mem_leftHandSet' η h
    exact h₁ (lt_of_le_of_ne h' hne)
  · have h' := Novikov.SmoothCobordism.Slide.le_apply_of_mem_rightHandSet' η h
    exact h₂ (lt_of_le_of_ne h' hne.symm)

theorem contMDiffAt_flow_const (D : SlabData g η a b) {s : ℝ} {y : c.total}
    (h : ∀ᶠ z in 𝓝 y, (z, s) ∈ levelFlowDomain g η a b D.p) :
    ContMDiffAt (cobordismModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞
      (fun z => D.Ψ (z, s)) y := by
  obtain ⟨O, hO, hOo, hy⟩ := eventually_nhds_iff.1 h
  exact (contMDiff_flow_level D (contMDiffOn_id (s := O)) contMDiffOn_const hO).contMDiffAt
    (hOo.mem_nhds hy)

theorem exists_levelStretch (D : SlabData g η a b) :
    ∃ F : c.total → c.total,
      ContMDiffOn (cobordismModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ F
        (slabWindow D) ∧
      (∀ y ∈ slabWindow D, g (F y) ∈ Icc a b) ∧
      (∀ y, g y = g D.p - D.d → F y = D.Ψ (y, a)) ∧
      (∀ y, g y = g D.p + D.d → F y = D.Ψ (y, b)) ∧
      (∀ γ s, c.side (γ, s) ∈ slabWindow D → ∃ s', F (c.side (γ, s)) = c.side (γ, s')) ∧
      ∀ (M : Type u) [TopologicalSpace M]
        [ChartedSpace (ModelProd (ManifoldHalfSpace (2 * k + 1)) (EuclideanHalfSpace 1)) M]
        [IsManifold (cobordismModel (2 * k + 1)) ∞ M] (κ : M → c.total),
        ContMDiff (cobordismModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ κ →
        (∀ x, κ x ∈ slabWindow D) →
        (∀ x, Injective (mfderiv (cobordismModel (2 * k + 1)) (cobordismModel (2 * k + 1)) κ x)) →
        ∀ x, Injective
          (mfderiv (cobordismModel (2 * k + 1)) (cobordismModel (2 * k + 1)) (F ∘ κ) x) := by
  have hd := D.d_pos
  have hgap := gap D
  have haI := (low_mem_Icc D).1
  have hlI := (low_mem_Icc D).2
  have hbI := (high_mem_Icc D).1
  have huI := (high_mem_Icc D).2
  have hap : a < g D.p := by linarith
  have hpb : g D.p < b := by linarith
  set l : c.total → ℝ := fun y => (g y - g D.p) / D.d with hl
  set φ := levelStretch (g D.p) D.d a b with hφ
  have hφd : ∀ x, ∃ m, 0 < m ∧ HasDerivAt φ m x := fun x =>
    exists_hasDerivAt_levelStretch hd hgap.1.le hgap.2.le x
  have hφm : StrictMono φ := strictMono_of_deriv_pos fun x => by
    obtain ⟨m, hm, dm⟩ := hφd x
    rw [dm.deriv]
    exact hm
  have hφ1 : φ 1 = b := levelStretch_one _ _ _ _
  have hφn : φ (-1) = a := levelStretch_neg_one _ _ _ _
  have hφ0 : φ 0 = g D.p := by
    rw [hφ, levelStretch_of_abs_le (by norm_num)]
    ring
  have hlw : ∀ y ∈ slabWindow D, l y ∈ Icc (-1 : ℝ) 1 := by
    intro y hy
    constructor
    · rw [hl, le_div_iff₀ hd]
      linarith [hy.1]
    · rw [hl, div_le_one hd]
      linarith [hy.2]
  have hφI : ∀ y ∈ slabWindow D, φ (l y) ∈ Icc a b := by
    intro y hy
    have h := hlw y hy
    exact ⟨hφn ▸ hφm.monotone h.1, hφ1 ▸ hφm.monotone h.2⟩
  set F : c.total → c.total := fun y =>
    if |l y| < 1 / 2 then y else D.Ψ (y, φ (l y)) with hF
  have hgl : ∀ y, g y = g D.p + D.d * l y := fun y => by
    rw [hl]
    change g y = g D.p + D.d * ((g y - g D.p) / D.d)
    rw [mul_div_cancel₀ _ hd.ne']
    ring
  have hfar : ∀ y ∈ slabWindow D, l y ≠ 0 → (y, φ (l y)) ∈ levelFlowDomain g η a b D.p := by
    intro y hy h0
    have hy' := window_subset D hy
    refine window_mem_of_ne D ⟨hy'.1.le, hy'.2.le⟩ (hφI y hy) (fun h => ?_) (fun h => ?_)
      fun h => h0 ?_
    · have h' : l y < 0 := by
        rw [hgl y] at h
        by_contra hc
        have := mul_nonneg hd.le (not_lt.1 hc)
        linarith
      exact hφ0 ▸ hφm h'
    · have h' : 0 < l y := by
        rw [hgl y] at h
        by_contra hc
        have := mul_nonpos_of_nonneg_of_nonpos hd.le (not_lt.1 hc)
        linarith
      exact hφ0 ▸ hφm h'
    · change (g y - g D.p) / D.d = 0
      rw [h, sub_self, zero_div]
  have hflow : ∀ y ∈ slabWindow D, l y ≠ 0 → F y = D.Ψ (y, φ (l y)) := by
    intro y hy h0
    by_cases h : |l y| < 1 / 2
    · have e : φ (l y) = g y := by
        rw [hφ, levelStretch_of_abs_le h.le, ← hgl]
      have hm := hfar y hy h0
      rw [e] at hm ⊢
      change (if |l y| < 1 / 2 then y else D.Ψ (y, φ (l y))) = _
      rw [ite_eq_left h]
      exact (D.Ψ_self _ hm).symm
    · exact ite_eq_right h
  have hFg : ∀ y ∈ slabWindow D, g (F y) = φ (l y) := by
    intro y hy
    by_cases h0 : l y = 0
    · have h : |l y| < 1 / 2 := by
        rw [h0]
        norm_num
      change g (if |l y| < 1 / 2 then y else D.Ψ (y, φ (l y))) = _
      rw [ite_eq_left h, h0, hφ0, hgl, h0, mul_zero, add_zero]
    · rw [hflow y hy h0]
      exact D.value_Ψ _ (hfar y hy h0)
  have hlc : Continuous l := (g.contMDiff.continuous.sub continuous_const).div_const _
  have hls : ContMDiff (cobordismModel (2 * k + 1)) 𝓘(ℝ) ∞ l := by
    have h : ContDiff ℝ ∞ fun x : ℝ => (x - g D.p) / D.d :=
      (contDiff_id.sub contDiff_const).div_const _
    exact h.contMDiff.comp g.contMDiff
  have hΦs : ContMDiff (cobordismModel (2 * k + 1)) 𝓘(ℝ) ∞ fun y => φ (l y) :=
    (contDiff_levelStretch _ _ _ _).contMDiff.comp hls
  have hnear : ∀ y, |l y| < 1 / 2 → F =ᶠ[𝓝 y] id := by
    intro y hy
    have h : ∀ᶠ z in 𝓝 y, |l z| < 1 / 2 :=
      (continuous_abs.comp hlc).continuousAt.eventually (eventually_lt_nhds hy)
    filter_upwards [h] with z hz
    exact ite_eq_left hz
  have hFs : ContMDiffOn (cobordismModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ F
      (slabWindow D) := by
    intro y hy
    by_cases h : |l y| < 1 / 2
    · exact (contMDiffAt_id.congr_of_eventuallyEq (hnear y h)).contMDiffWithinAt
    · have h0 : l y ≠ 0 := fun e => h (by rw [e]; norm_num)
      have hO : IsOpen {z : c.total | l z ≠ 0} := isOpen_ne.preimage hlc
      have hΨ : ContMDiffOn (cobordismModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞
          (fun z => D.Ψ (z, φ (l z))) (slabWindow D ∩ {z | l z ≠ 0}) :=
        contMDiff_flow_level D contMDiffOn_id hΦs.contMDiffOn fun z hz => hfar z hz.1 hz.2
      have h₁ := (hΨ.congr fun z hz => hflow z hz.1 hz.2) y ⟨hy, h0⟩
      exact h₁.mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds h0)))
  refine ⟨F, hFs, fun y hy => (hFg y hy).symm ▸ hφI y hy, fun y hy => ?_, fun y hy => ?_,
    fun γ s hs => ?_, fun M _ _ _ κ hκs hκw hκd x => ?_⟩
  · have hw : y ∈ slabWindow D := ⟨hy.ge, by rw [hy]; linarith⟩
    have e : l y = -1 := by
      change (g y - g D.p) / D.d = -1
      rw [hy]
      field_simp
      ring
    rw [hflow y hw (by rw [e]; norm_num), e, hφn]
  · have hw : y ∈ slabWindow D := ⟨by rw [hy]; linarith, hy.le⟩
    have e : l y = 1 := by
      change (g y - g D.p) / D.d = 1
      rw [hy]
      field_simp
      ring
    rw [hflow y hw (by rw [e]; norm_num), e, hφ1]
  · by_cases h0 : l (c.side (γ, s)) = 0
    · have h : |l (c.side (γ, s))| < 1 / 2 := by
        rw [h0]
        norm_num
      exact ⟨s, ite_eq_left h⟩
    · rw [hflow _ hs h0]
      exact D.Ψ_side γ s _ (hfar _ hs h0)
  set I := cobordismModel (2 * k + 1) with hI
  have hκx := hκw x
  have hwx := window_subset D hκx
  have hκm : MDifferentiableAt I I κ x := hκs.mdifferentiableAt (by simp)
  have hFκs : ContMDiff I I ∞ (F ∘ κ) := hFs.comp_contMDiff hκs hκw
  have hFκm : MDifferentiableAt I I (F ∘ κ) x := hFκs.mdifferentiableAt (by simp)
  by_cases hmid : |l (κ x)| < 1 / 2
  · have e : F ∘ κ =ᶠ[𝓝 x] κ := by
      filter_upwards [hκs.continuous.continuousAt.eventually (hnear _ hmid)] with z hz
      exact hz
    rw [e.mfderiv_eq]
    exact hκd x
  have hfarx : 1 / 4 < |l (κ x)| := by
    have := not_lt.1 hmid
    linarith
  have h0x : l (κ x) ≠ 0 := by
    intro h
    rw [h, abs_zero] at hfarx
    linarith
  obtain ⟨e, heI, hside, heD⟩ : ∃ e : ℝ, e ∈ Ioo a b ∧
      (g (κ x) < g D.p ∧ e < g D.p ∨ g D.p < g (κ x) ∧ g D.p < e) ∧ ∀ᶠ z in 𝓝 (κ x),
      (z, e) ∈ levelFlowDomain g η a b D.p ∧ (g z ∈ Ioo a b) ∧ l z ≠ 0 ∧
        (z ∈ slabWindow D → (F z, e) ∈ levelFlowDomain g η a b D.p ∧
          D.Ψ (F z, e) = D.Ψ (z, e)) := by
    have key : ∀ z, g z ∈ Ioo a b → l z ≠ 0 → ∀ e ∈ Icc a b, (g z < g D.p → e < g D.p) →
        (g D.p < g z → g D.p < e) → (z, e) ∈ levelFlowDomain g η a b D.p ∧
          (z ∈ slabWindow D → (F z, e) ∈ levelFlowDomain g η a b D.p ∧
            D.Ψ (F z, e) = D.Ψ (z, e)) := by
      intro z hz h0 e he h₁ h₂
      have hne : g z ≠ g D.p := fun h => h0 (by
        change (g z - g D.p) / D.d = 0
        rw [h, sub_self, zero_div])
      have hm := window_mem_of_ne D (η := η) ⟨hz.1.le, hz.2.le⟩ he h₁ h₂ hne
      refine ⟨hm, fun hw => ?_⟩
      have hm' := hfar z hw h0
      rw [hflow z hw h0]
      exact ⟨(D.mem_Ψ _ hm' e).2 hm, D.Ψ_Ψ _ hm' e hm⟩
    have hlc' : ContinuousAt l (κ x) := hlc.continuousAt
    have hg' : ∀ᶠ z in 𝓝 (κ x), g z ∈ Ioo a b :=
      g.contMDiff.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds hwx)
    rcases lt_or_gt_of_ne h0x with hneg | hpos
    · refine ⟨g D.p - D.d, ⟨hgap.1, by linarith [hpb]⟩, Or.inl ⟨?_, by linarith⟩, ?_⟩
      · rw [hgl (κ x)]
        have := mul_neg_of_pos_of_neg hd hneg
        linarith
      filter_upwards [hg', hlc'.eventually (eventually_lt_nhds hneg)] with z hz hzn
      have hzp : g z < g D.p := by
        rw [hgl z]
        have := mul_neg_of_pos_of_neg hd hzn
        linarith
      have h := key z hz hzn.ne _ hlI (fun _ => by linarith) fun h => absurd hzp h.not_gt
      exact ⟨h.1, hz, hzn.ne, h.2⟩
    · refine ⟨g D.p + D.d, ⟨by linarith [hap], hgap.2⟩, Or.inr ⟨?_, by linarith⟩, ?_⟩
      · rw [hgl (κ x)]
        have := mul_pos hd hpos
        linarith
      filter_upwards [hg', hlc'.eventually (eventually_gt_nhds hpos)] with z hz hzp
      have hzq : g D.p < g z := by
        rw [hgl z]
        have := mul_pos hd hzp
        linarith
      have h := key z hz hzp.ne' _ huI (fun h => absurd hzq h.not_gt) fun _ => by linarith
      exact ⟨h.1, hz, hzp.ne', h.2⟩
  set G : c.total → c.total := fun z => D.Ψ (z, e) with hG
  have hmem := heD.self_of_nhds
  have hGs : ContMDiffAt I I ∞ G (κ x) :=
    contMDiffAt_flow_const D (heD.mono fun z hz => hz.1)
  have hGF : G ∘ (F ∘ κ) =ᶠ[𝓝 x] G ∘ κ := by
    filter_upwards [hκs.continuous.continuousAt.eventually heD] with z hz
    exact (hz.2.2.2 (hκw z)).2
  have hgF : g.toFun ∘ (F ∘ κ) = (fun t => φ ((t - g D.p) / D.d)) ∘ (g.toFun ∘ κ) :=
    funext fun z => hFg _ (hκw z)
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => hκd x ?_
  rw [map_zero]
  have hGκ : MDifferentiableAt I I (G ∘ κ) x :=
    (hGs.comp x (hκs x)).mdifferentiableAt (by simp)
  have hgs : ContMDiff I 𝓘(ℝ) ∞ g.toFun := g.contMDiff
  have hgκ : MDifferentiableAt I 𝓘(ℝ) (g.toFun ∘ κ) x :=
    (hgs.comp hκs).mdifferentiableAt (by simp)
  have h₁ : mfderiv I I (G ∘ κ) x ξ =
      (0 : (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) := by
    set t : Set c.total := {z | (z, e) ∈ levelFlowDomain g η a b D.p} with ht
    set U : Set M := {z | (F (κ z), e) ∈ levelFlowDomain g η a b D.p} with hU
    have hUn : U ∈ 𝓝 x := by
      filter_upwards [hκs.continuous.continuousAt.eventually heD] with z hz
      exact (hz.2.2.2 (hκw z)).1
    have hGon : ContMDiffOn I I ∞ G t :=
      contMDiff_flow_level D contMDiffOn_id contMDiffOn_const fun z hz => hz
    have hGwd : MDifferentiableWithinAt I I G t (F (κ x)) :=
      (hGon _ (hmem.2.2.2 hκx).1).mdifferentiableWithinAt (by simp)
    have hc := HasMFDerivWithinAt.comp x (s := U) (f := F ∘ κ) (g := G) (u := t)
      hGwd.hasMFDerivWithinAt hFκm.hasMFDerivAt.hasMFDerivWithinAt fun z hz => hz
    have h := ((hc.hasMFDerivAt hUn).congr_of_eventuallyEq hGF.symm).mfderiv
    refine (DFunLike.congr_fun h ξ).trans ?_
    change mfderivWithin I I G t (F (κ x)) (mfderiv I I (F ∘ κ) x ξ) = _
    rw [hξ]
    exact map_zero _
  have h₂ : mfderiv I 𝓘(ℝ) (g.toFun ∘ κ) x ξ = (0 : ℝ) := by
    obtain ⟨m, hm, dm⟩ := hφd (l (κ x))
    have di : HasDerivAt (fun t => (t - g D.p) / D.d) (1 / D.d) (g (κ x)) :=
      ((hasDerivAt_id' (g (κ x))).sub_const (g D.p)).div_const D.d
    have dψ : HasDerivAt (fun t => φ ((t - g D.p) / D.d)) (m * (1 / D.d)) (g (κ x)) :=
      HasDerivAt.comp (h₂ := φ) (h := fun t => (t - g D.p) / D.d) (g (κ x)) dm di
    have c₁ := HasMFDerivAt.comp x (g := g.toFun) (f := F ∘ κ)
      ((hgs.mdifferentiableAt (x := F (κ x)) (by simp)).hasMFDerivAt) hFκm.hasMFDerivAt
    have c₂ := HasMFDerivAt.comp x (g := fun t => φ ((t - g D.p) / D.d)) (f := g.toFun ∘ κ)
      dψ.hasFDerivAt.hasMFDerivAt hgκ.hasMFDerivAt
    rw [hgF] at c₁
    have h := DFunLike.congr_fun (c₁.mfderiv.symm.trans c₂.mfderiv) ξ
    change mfderiv I 𝓘(ℝ) g.toFun (F (κ x)) (mfderiv I I (F ∘ κ) x ξ) =
      (show ℝ from mfderiv I 𝓘(ℝ) (g.toFun ∘ κ) x ξ) * (m * (1 / D.d)) at h
    rw [hξ, map_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_right (mul_pos hm (one_div_pos.2 hd)).ne'
  have hrec : κ =ᶠ[𝓝 x] fun z => D.Ψ ((G ∘ κ) z, (g.toFun ∘ κ) z) := by
    filter_upwards [hκs.continuous.continuousAt.eventually heD] with z hz
    have hm := hz.1
    have hzg : (κ z, g (κ z)) ∈ levelFlowDomain g η a b D.p := by
      have hzne : g (κ z) ≠ g D.p := fun h => hz.2.2.1 (by
        change (g (κ z) - g D.p) / D.d = 0
        rw [h, sub_self, zero_div])
      exact window_mem_of_ne D ⟨hz.2.1.1.le, hz.2.1.2.le⟩ ⟨hz.2.1.1.le, hz.2.1.2.le⟩
        (fun h => h) (fun h => h) hzne
    change κ z = D.Ψ (D.Ψ (κ z, e), g (κ z))
    rw [D.Ψ_Ψ _ hm _ hzg]
    exact (D.Ψ_self _ hzg).symm
  have hΨd : MDifferentiableAt (I.prod 𝓘(ℝ)) I D.Ψ ((G ∘ κ) x, (g.toFun ∘ κ) x) := by
    have hGx : g (G (κ x)) = e := D.value_Ψ _ hmem.1
    have hn : levelFlowDomain g η a b D.p ∈ 𝓝 (G (κ x), g (κ x)) := by
      have hc₁ : Continuous fun z : c.total × ℝ => g z.1 := g.contMDiff.continuous.comp
        continuous_fst
      rcases hside with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
      · have ho : IsOpen {z : c.total × ℝ | g z.1 ∈ Ioo a (g D.p) ∧ z.2 ∈ Ioo a (g D.p)} :=
          (isOpen_Ioo.preimage hc₁).inter (isOpen_Ioo.preimage continuous_snd)
        refine mem_of_superset (ho.mem_nhds ?_) fun z hz => ?_
        · exact ⟨by
            change g (G (κ x)) ∈ Ioo a (g D.p)
            rw [hGx]
            exact ⟨heI.1, h₄⟩, hwx.1, h₃⟩
        · exact mem_low D ⟨hz.1.1.le, hz.1.2.le.trans hpb.le⟩
            (fun e' => by
              have := hz.1.2
              rw [e'] at this
              exact lt_irrefl _ this)
            (fun h => hz.1.2.not_ge (Novikov.SmoothCobordism.Slide.le_apply_of_mem_rightHandSet'
              η h)) ⟨hz.2.1.le, hz.2.2.le.trans hpb.le⟩ hz.2.2
      · have ho : IsOpen {z : c.total × ℝ | g z.1 ∈ Ioo (g D.p) b ∧ z.2 ∈ Ioo (g D.p) b} :=
          (isOpen_Ioo.preimage hc₁).inter (isOpen_Ioo.preimage continuous_snd)
        refine mem_of_superset (ho.mem_nhds ?_) fun z hz => ?_
        · exact ⟨by
            change g (G (κ x)) ∈ Ioo (g D.p) b
            rw [hGx]
            exact ⟨h₄, heI.2⟩, h₃, hwx.2⟩
        · exact mem_high D ⟨hap.le.trans hz.1.1.le, hz.1.2.le⟩
            (fun e' => by
              have := hz.1.1
              rw [e'] at this
              exact lt_irrefl _ this)
            (fun h => hz.1.1.not_ge (Novikov.SmoothCobordism.Slide.apply_le_of_mem_leftHandSet'
              η h)) ⟨hap.le.trans hz.2.1.le, hz.2.2.le⟩ hz.2.1
    exact (D.smooth_Ψ.contMDiffAt hn).mdifferentiableAt (by simp)
  have hpair := HasMFDerivAt.prodMk hGκ.hasMFDerivAt hgκ.hasMFDerivAt
  have hc := HasMFDerivAt.comp x (g := D.Ψ)
    (f := fun z => ((G ∘ κ) z, (g.toFun ∘ κ) z)) hΨd.hasMFDerivAt hpair
  rw [hrec.mfderiv_eq]
  refine (DFunLike.congr_fun hc.mfderiv ξ).trans ?_
  change mfderiv (I.prod 𝓘(ℝ)) I D.Ψ ((G ∘ κ) x, (g.toFun ∘ κ) x)
    (mfderiv I I (G ∘ κ) x ξ, mfderiv I 𝓘(ℝ) (g.toFun ∘ κ) x ξ) = _
  rw [h₁, h₂]
  exact map_zero _

end Novikov.WallSurgery.Odd
