module

public import Novikov.Fibering.ChapterVI.CutCobordism
public import Novikov.HomotopySphere.Collar
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Topology Filter
open Novikov.SmoothCobordism Novikov.Fibering.ChapterII
open scoped Manifold ContDiff

namespace Novikov.Fibering.ChapterVI

variable {k : ℕ} {M : CompactManifold.{0} (manifoldModel (k + 2))}
  {B : CompactManifold.{0} (closedModel (k + 1))} {β : BoundaryParametrization B M}
  {g : C(M, Circle)}

theorem exists_boundaryZero :
    ∃ h : M → ℝ, ContMDiff (manifoldModel (k + 2)) 𝓘(ℝ) ∞ h ∧ (∀ x, 0 ≤ h x) ∧
      ∀ x, h x = 0 ↔ x ∈ (manifoldModel (k + 2)).boundary M := by
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source
    (I := manifoldModel (k + 2)) (M := M)
  set c : M → M → ℝ := fun a x => (chartAt (ManifoldHalfSpace (k + 2)) a x).1 0 with hc
  have hc0 (a x : M) : 0 ≤ c a x := (chartAt (ManifoldHalfSpace (k + 2)) a x).2 0 rfl
  have hcs (a x : M) (hx : x ∈ (chartAt (ManifoldHalfSpace (k + 2)) a).source) :
      ContMDiffAt (manifoldModel (k + 2)) 𝓘(ℝ) ∞ (c a) x := by
    have h1 : ContMDiffAt (manifoldModel (k + 2)) 𝓘(ℝ, Fin (k + 2) → ℝ) ∞
        (extChartAt (manifoldModel (k + 2)) a) x := contMDiffAt_extChartAt' hx
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) => ℝ)
      0).contDiff.contMDiff.contMDiffAt).comp x h1
  have hfin (x : M) : (support fun a => p a x * c a x).Finite := by
    refine (p.locallyFinite.point_finite x).subset fun a ha => ?_
    exact left_ne_zero_of_mul ha
  refine ⟨fun x => ∑ᶠ a, p a x * c a x, ?_, fun x => ?_, fun x => ?_⟩
  · exact p.contMDiff_finsum_smul fun a x hx => hcs a x (hp a hx)
  · exact finsum_nonneg fun a => mul_nonneg (p.nonneg a x) (hc0 a x)
  · have hiff (a : M) (ha : p a x ≠ 0) :
        c a x = 0 ↔ x ∈ (manifoldModel (k + 2)).boundary M :=
      (Novikov.HomotopySphere.mem_boundary_iff_coordinate (chart_mem_atlas _ a)
        (hp a (subset_tsupport _ ha))).symm
    obtain ⟨a, ha⟩ : ∃ a, p a x ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := p.sum_eq_one (mem_univ x)
      rw [finsum_eq_zero_of_forall_eq_zero h] at h1
      exact zero_ne_one h1
    constructor
    · intro h
      refine (hiff a ha).1 (le_antisymm ?_ (hc0 a x))
      by_contra hpos
      have h1 : 0 < ∑ᶠ a, p a x * c a x :=
        (mul_pos ((p.nonneg a x).lt_of_ne' ha) (not_le.1 hpos)).trans_le
          (single_le_finsum a (hfin x) fun b => mul_nonneg (p.nonneg b x) (hc0 b x))
      exact h1.ne' h
    · intro hx
      refine finsum_eq_zero_of_forall_eq_zero fun b => ?_
      by_cases hb : p b x = 0
      · rw [hb, zero_mul]
      · rw [(hiff b hb).2 hx, mul_zero]

theorem abs_angle_eq_arccos (z : Circle) (y : M) :
    |angle g z y| = Real.arccos (((z⁻¹ * g y : Circle) : ℂ)).re := by
  have he : ((z⁻¹ * g y : Circle) : ℂ) = Circle.exp (angle g z y) := by
    conv_lhs => rw [eq_mul_exp_angle g z y, inv_mul_cancel_left]
  have h1 : (((z⁻¹ * g y : Circle) : ℂ)).re = Real.cos |angle g z y| := by
    rw [he, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_abs]
  rw [h1, Real.arccos_cos (abs_nonneg _) (abs_le.2
    ⟨(neg_pi_lt_angle g z y).le, Complex.arg_le_pi _⟩)]

theorem continuous_abs_angle (z : Circle) : Continuous fun y : M => |angle g z y| := by
  have h : (fun y : M => |angle g z y|) =
      fun y => Real.arccos (((z⁻¹ * g y : Circle) : ℂ)).re := funext (abs_angle_eq_arccos z)
  rw [h]
  exact Real.continuous_arccos.comp (Complex.continuous_re.comp
    (continuous_subtype_val.comp (continuous_const.mul g.continuous)))

theorem mem_angleDomain_of_abs_lt {z : Circle} {y : M} (h : |angle g z y| < Real.pi) :
    y ∈ angleDomain g z := by
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun e => ?_, Circle.coe_ne_zero _⟩
  change angle g z y = Real.pi at e
  rw [e, abs_of_pos Real.pi_pos] at h
  exact lt_irrefl _ h

theorem angle_flow (Φ : BoundaryFlow g) (z : Circle) {x : M} {t : ℝ}
    (h : ∀ s ∈ uIcc 0 t, Φ.map x s ∈ Φ.S) (ht : angle g z x + t ∈ Ioc (-Real.pi) Real.pi) :
    angle g z (Φ.map x t) = angle g z x + t := by
  have h1 : z⁻¹ * g (Φ.map x t) = Circle.exp (angle g z x + t) := by
    rw [Φ.angle_map x t h, Circle.exp_add]
    conv_lhs => rw [eq_mul_exp_angle g z x]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  change Complex.arg ((z⁻¹ * g (Φ.map x t) : Circle) : ℂ) = _
  rw [h1, Circle.arg_exp ht.1 ht.2]

theorem exists_invariantCutoff (hg : RegularAtOne β g) (Φ : BoundaryFlow g) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∃ δ > 0, Real.pi * b + δ < Real.pi ∧ ∀ K : Set M, IsCompact K →
      Disjoint K ((manifoldModel (k + 2)).boundary M) →
      ∃ ρ : C(M, ℝ), ContMDiff (manifoldModel (k + 2)) 𝓘(ℝ) ∞ ρ ∧ (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ (manifoldModel (k + 2)).boundary M, ρ x = 0) ∧ (∀ x ∈ K, ρ x = 1) ∧
        ∀ x, |angle g (Circle.exp (Real.pi * b)) x| ≤ Real.pi * b + δ → ρ x < 1 →
          ∀ t, |angle g (Circle.exp (Real.pi * b)) x + t| ≤ Real.pi * b + δ →
            (∀ s ∈ uIcc 0 t, Φ.map x s ∈ Φ.S) ∧ ρ (Φ.map x t) = ρ x := by
  have hpi := Real.pi_pos
  set R := Real.pi * b with hR
  set z := Circle.exp R with hz
  set δ := (Real.pi - R) / 4 with hδdef
  have hR0 : 0 ≤ R := mul_nonneg hpi.le hb0
  have hRpi : R < Real.pi := mul_lt_of_lt_one_right hpi hb1
  have hδ : 0 < δ := by
    rw [hδdef]
    linarith
  have hRδ : R + 2 * δ < Real.pi := by
    rw [hδdef]
    linarith
  refine ⟨δ, hδ, by linarith, fun K hK hKb => ?_⟩
  set bd := (manifoldModel (k + 2)).boundary M with hbd
  have hbc : IsClosed bd := (manifoldModel (k + 2)).isClosed_boundary (M := M) (n := ∞) (by simp)
  set α : M → ℝ := fun x => |angle g z x| with hα
  have hαc : Continuous α := continuous_abs_angle z
  set F : Set M := bd ∩ {x | α x ≤ R + δ} with hF
  have hFc : IsClosed F := hbc.inter (isClosed_le hαc continuous_const)
  set O : Set M := Φ.S ∩ {x | α x < R + 2 * δ} with hO
  have hOo : IsOpen O := Φ.isOpen.inter (isOpen_lt hαc continuous_const)
  have hFO : F ⊆ O := fun x hx => ⟨Φ.boundary_subset hx.1,
    show α x < R + 2 * δ from lt_of_le_of_lt hx.2 (by linarith)⟩
  obtain ⟨lam, hlam0, hlam1, hlamI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (manifoldModel (k + 2)) (n := ⊤) hOo.isClosed_compl hFc (disjoint_compl_left_iff_subset.2 hFO)
  have hsupp (x : M) (hx : lam x = 1) : x ∈ O := by
    by_contra h
    exact zero_ne_one ((hlam0.self_of_nhdsSet x h).symm.trans hx)
  obtain ⟨h₁, h₁s, h₁0, h₁z⟩ := exists_boundaryZero (M := M)
  let y : M → M := fun x => Φ.map x (-angle g z x - R)
  have hys (x : M) (hx : x ∈ O) :
      ContMDiffAt (manifoldModel (k + 2)) (manifoldModel (k + 2)) ∞ y x := by
    have hdom : x ∈ angleDomain g z :=
      mem_angleDomain_of_abs_lt (lt_trans (show α x < R + 2 * δ from hx.2) hRδ)
    have h2 : ContMDiffAt (manifoldModel (k + 2)) 𝓘(ℝ) ∞ (angle g z) x :=
      (contMDiffOn_angle hg.smooth z).contMDiffAt
        ((isOpen_angleDomain g.continuous z).mem_nhds hdom)
    have h3 : ContMDiffAt (manifoldModel (k + 2)) 𝓘(ℝ) ∞ (fun x => -angle g z x - R) x :=
      (contDiff_id.neg.sub contDiff_const).contMDiff.contMDiffAt.comp x h2
    exact (Φ.contMDiff _).comp x (contMDiffAt_id.prodMk h3)
  let h : M → ℝ := fun x => lam x * h₁ (y x) + (1 - lam x) * h₁ x
  have hls : ContMDiff (manifoldModel (k + 2)) 𝓘(ℝ) ∞ lam := lam.contMDiff
  have hprod : ContMDiff (manifoldModel (k + 2)) 𝓘(ℝ) ∞ fun x => lam x * h₁ (y x) := by
    intro x
    by_cases hx : x ∈ O
    · exact ((contDiff_fst.mul contDiff_snd).contMDiff.contMDiffAt).comp x
        ((hls x).prodMk_space ((h₁s _).comp x (hys x hx)))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hlam0.filter_mono (nhds_le_nhdsSet hx) : ∀ᶠ z in 𝓝 x, lam z = 0)] with w hw
      rw [hw, zero_mul]
  have hs : ContMDiff (manifoldModel (k + 2)) 𝓘(ℝ) ∞ h := by
    intro x
    have h2 : ContMDiffAt (manifoldModel (k + 2)) 𝓘(ℝ) ∞ (fun w => (1 - lam w) * h₁ w) x :=
      ((contDiff_fst.mul contDiff_snd).contMDiff.contMDiffAt).comp x
        (((contDiff_const.sub contDiff_id).contMDiff.contMDiffAt.comp x (hls x)).prodMk_space
          (h₁s x))
    exact ((contDiff_fst.add contDiff_snd).contMDiff.contMDiffAt).comp x
      ((hprod x).prodMk_space h2)
  have hzero (x : M) (hx : x ∈ bd) : h x = 0 := by
    change lam x * h₁ (y x) + (1 - lam x) * h₁ x = 0
    rw [(h₁z x).2 hx, (h₁z _).2 ((Φ.mem_boundary _ _).2 hx), mul_zero, mul_zero, add_zero]
  have hpos (x : M) (hx : x ∉ bd) : 0 < h x := by
    have p : 0 < h₁ x := (h₁0 x).lt_of_ne' fun e => hx ((h₁z x).1 e)
    have q : 0 < h₁ (y x) :=
      (h₁0 _).lt_of_ne' fun e => hx ((Φ.mem_boundary _ _).1 ((h₁z _).1 e))
    have hl := hlamI x
    change 0 < lam x * h₁ (y x) + (1 - lam x) * h₁ x
    rcases hl.1.lt_or_eq with hl0 | hl0
    · exact add_pos_of_pos_of_nonneg (mul_pos hl0 q) (mul_nonneg (sub_nonneg.2 hl.2) p.le)
    · rw [← hl0, zero_mul, zero_add, sub_zero, one_mul]
      exact p
  set W : Set M := interior {x | lam x = 1} with hW
  have hFW : F ⊆ W := fun x hx =>
    mem_interior_iff_mem_nhds.2 (hlam1.filter_mono (nhds_le_nhdsSet hx))
  have hWlam (x : M) (hx : x ∈ W) : lam x = 1 := interior_subset (s := {w | lam w = 1}) hx
  set D : Set (M × ℝ) := {p | α p.1 ≤ R + δ ∧ p.2 ∈ Icc (-(2 * Real.pi)) (2 * Real.pi)} with hD
  have hDc : IsCompact D :=
    ((isClosed_le hαc continuous_const).isCompact.prod isCompact_Icc).of_isClosed_subset
      ((isClosed_le (hαc.comp continuous_fst) continuous_const).inter
        (isClosed_Icc.preimage continuous_snd)) fun p hp => ⟨hp.1, hp.2⟩
  have hang : ContinuousOn (fun p : M × ℝ => angle g z p.1 + p.2) D :=
    (((contMDiffOn_angle hg.smooth z).continuousOn.comp continuous_fst.continuousOn
      fun p hp => mem_angleDomain_of_abs_lt
        (lt_of_le_of_lt (show α p.1 ≤ R + δ from hp.1) (by linarith))).add
      continuous_snd.continuousOn)
  set E : Set (M × ℝ) :=
    D ∩ (fun p => angle g z p.1 + p.2) ⁻¹' Icc (-(R + δ)) (R + δ) ∩
      (fun p => Φ.map p.1 p.2) ⁻¹' Wᶜ with hE
  have hEc : IsCompact E := by
    refine hDc.of_isClosed_subset ?_ fun p hp => hp.1.1
    exact (hang.preimage_isClosed_of_isClosed hDc.isClosed isClosed_Icc).inter
      (isOpen_interior.isClosed_compl.preimage Φ.continuous)
  have hEbd (p) (hp : p ∈ E) : p.1 ∉ bd := fun hb => by
    have h1 : ∀ s ∈ uIcc 0 p.2, Φ.map p.1 s ∈ Φ.S := fun s _ =>
      Φ.boundary_subset ((Φ.mem_boundary _ _).2 hb)
    have h2 := abs_le.2 hp.1.2
    have h3 := abs_le.1 h2
    have h4 := angle_flow Φ z h1 ⟨by linarith [h3.1], by linarith [h3.2]⟩
    exact hp.2 (hFW ⟨(Φ.mem_boundary _ _).2 hb, show α _ ≤ R + δ by
      change |angle g z (Φ.map p.1 p.2)| ≤ R + δ
      rw [h4]
      exact h2⟩)
  set Q : Set M := {x | α x ≤ R + δ} ∩ Wᶜ ∪ Prod.fst '' E ∪ K with hQ
  have hQc : IsCompact Q :=
    (((isClosed_le hαc continuous_const).inter isOpen_interior.isClosed_compl).isCompact.union
      (hEc.image continuous_fst)).union hK
  have hQbd (x) (hx : x ∈ Q) : x ∉ bd := fun hb => by
    rcases hx with (hx | ⟨p, hp, rfl⟩) | hx
    · exact hx.2 (hFW ⟨hb, hx.1⟩)
    · exact hEbd p hp hb
    · exact hKb.le_bot ⟨hx, hb⟩
  obtain ⟨ε, hε, hεQ⟩ : ∃ ε > 0, ∀ x ∈ Q, ε ≤ h x := by
    rcases Q.eq_empty_or_nonempty with he | he
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨x, hx, hmin⟩ := hQc.exists_isMinOn he hs.continuous.continuousOn
      exact ⟨h x, hpos x (hQbd x hx), fun w hw => hmin hw⟩
  have hρs : ContMDiff (manifoldModel (k + 2)) 𝓘(ℝ) ∞ fun x => Real.smoothTransition (h x / ε) :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)).comp_contMDiff hs
  refine ⟨⟨_, hρs.continuous⟩, hρs,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x hx => ?_, fun x hx => ?_, fun x hxR hρ t ht => ?_⟩
  · change Real.smoothTransition (h x / ε) = 0
    rw [hzero x hx, zero_div, Real.smoothTransition.zero]
  · exact Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (hεQ x (Or.inr hx)))
  · have hxε : h x < ε := by
      by_contra hcon
      exact hρ.ne (Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (not_lt.1 hcon)))
    have hxQ : x ∉ Q := fun hx => (hεQ x hx).not_gt hxε
    have hW' (s : ℝ) (hs : s ∈ uIcc 0 t) : Φ.map x s ∈ W := by
      by_contra hcon
      have h1 := abs_le.1 hxR
      have h2 := abs_le.1 ht
      have h3 : angle g z x + s ∈ Icc (-(R + δ)) (R + δ) := by
        rcases mem_uIcc.1 hs with h4 | h4
        · exact ⟨by linarith [h1.1, h4.1], by linarith [h2.2, h4.2]⟩
        · exact ⟨by linarith [h2.1, h4.1], by linarith [h1.2, h4.2]⟩
      have h5 : s ∈ Icc (-(2 * Real.pi)) (2 * Real.pi) :=
        ⟨by linarith [h1.2, h3.1], by linarith [h1.1, h3.2]⟩
      exact hxQ (Or.inl (Or.inr ⟨(x, s), ⟨⟨⟨hxR, h5⟩, h3⟩, hcon⟩, rfl⟩))
    have hS (s : ℝ) (hs : s ∈ uIcc 0 t) : Φ.map x s ∈ Φ.S :=
      (hsupp _ (hWlam _ (hW' s hs))).1
    have h0W : x ∈ W := by
      have h1 := hW' 0 left_mem_uIcc
      rwa [Φ.zero] at h1
    have hx1 : lam x = 1 := hWlam _ h0W
    have ht1 : lam (Φ.map x t) = 1 := hWlam _ (hW' t right_mem_uIcc)
    have h2 := abs_le.1 ht
    have hat : angle g z (Φ.map x t) = angle g z x + t :=
      angle_flow Φ z hS ⟨by linarith [h2.1], by linarith [h2.2]⟩
    refine ⟨hS, congrArg (fun v => Real.smoothTransition (v / ε)) ?_⟩
    change lam (Φ.map x t) * h₁ (y (Φ.map x t)) + (1 - lam (Φ.map x t)) * h₁ (Φ.map x t) =
      lam x * h₁ (y x) + (1 - lam x) * h₁ x
    have hy : y (Φ.map x t) = y x := by
      change Φ.map (Φ.map x t) (-angle g z (Φ.map x t) - R) = Φ.map x (-angle g z x - R)
      rw [hat, Φ.group]
      congr 1
      ring
    rw [hx1, ht1, hy, sub_self, zero_mul, zero_mul]

end Novikov.Fibering.ChapterVI
