module

public import Novikov.HomotopySphere.Framed.Additive.Formula

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere

universe u

open Framed Framed.SumLemma
open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)

variable {n : ℕ}

def partner (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 - ‖z‖) • ‖z‖⁻¹ • z

theorem norm_partner {z : EuclideanSpace ℝ (Fin n)} (h0 : 0 < ‖z‖) (h1 : ‖z‖ < 1) :
    ‖partner z‖ = 1 - ‖z‖ := by
  rw [partner, norm_smul, norm_smul (‖z‖⁻¹), norm_inv, norm_norm, inv_mul_cancel₀ h0.ne', mul_one,
    Real.norm_of_nonneg (by linarith)]

theorem partner_partner {z : EuclideanSpace ℝ (Fin n)} (h0 : 0 < ‖z‖) (h1 : ‖z‖ < 1) :
    partner (partner z) = z := by
  have h : ‖partner z‖⁻¹ • partner z = ‖z‖⁻¹ • z := by
    rw [norm_partner h0 h1, partner, inv_smul_smul₀ (show 1 - ‖z‖ ≠ 0 by linarith)]
  change (1 - ‖partner z‖) • ‖partner z‖⁻¹ • partner z = z
  rw [h, norm_partner h0 h1, sub_sub_cancel, smul_inv_smul₀ h0.ne']

namespace DiscData

variable {N : OrientedHomotopySphere.{u} n} {disc : openUnitBall n → N.space}
  (D : DiscData N disc)

theorem zero_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ D.map.source :=
  D.mem_source (by rw [norm_zero]; exact one_pos)

theorem disc_center : disc (ballCenter n) = D.map 0 := by
  have h : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    mem_ball_self one_pos
  exact (D.apply_eq 0 h).symm

theorem halfDisc_center : halfDisc disc (halfCenter n) = (D.map 0, 1) := by
  refine Prod.ext ?_ halfTime_center
  change disc (halfTail (halfCenter n)) = D.map 0
  rw [halfTail_center, ← D.disc_center]
  rfl

theorem mem_side (p : N.space × I) (h : p ≠ (D.map 0, 1)) : p ∈ sidePuncture N disc := by
  change p ≠ halfDisc disc (halfCenter n)
  rwa [D.halfDisc_center]

theorem ne_of_mem (a : puncture N (disc (ballCenter n))) : a.1 ≠ D.map 0 := by
  rw [← D.disc_center]
  exact a.2

theorem map_mem {z : EuclideanSpace ℝ (Fin n)} (h0 : 0 < ‖z‖) (h1 : ‖z‖ < 1) :
    D.map z ∈ puncture N (disc (ballCenter n)) := by
  change D.map z ≠ disc (ballCenter n)
  rw [D.disc_center]
  intro e
  have h := D.map.injOn (D.mem_source h1) D.zero_mem e
  rw [h, norm_zero] at h0
  exact lt_irrefl _ h0

theorem map_notMem_image {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1) {r : ℝ} (hr : r < 1)
    (h : r < ‖z‖) : D.map z ∉ D.map '' closedBall 0 r := by
  rintro ⟨w, hw, e⟩
  rw [mem_closedBall_zero_iff] at hw
  have e' := D.map.injOn (D.mem_source (hw.trans_lt hr)) (D.mem_source hz) e
  rw [e'] at hw
  exact (h.trans_le hw).false

theorem isClosed_image {r : ℝ} (hr : r < 1) : IsClosed (D.map '' closedBall 0 r) := by
  have h : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ D.map.source := by
    rw [D.source_eq]
    exact closedBall_subset_ball hr
  exact ((isCompact_closedBall _ _).image_of_continuousOn (D.map.continuousOn.mono h)).isClosed

theorem chart_dist {z w : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    euclideanNorm (D.chart (D.map z) - D.chart (D.map w)) = ‖z - w‖ := by
  rw [D.chart_apply (D.mem_source hz), D.chart_apply (D.mem_source hw), ← D.norm_turn_symm,
    map_sub]
  rfl

theorem exists_of_mem_chart_source {x : N.space} (hx : x ∈ D.chart.source) :
    ∃ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 1 ∧ x = D.map z := by
  have h := D.map.map_target hx
  rw [D.source_eq, mem_ball_zero_iff] at h
  exact ⟨_, h, (D.map.right_inv hx).symm⟩

variable {Y : Type*} [TopologicalSpace Y] (side : C(sidePuncture N disc, Y))

def neckSphere : C(I × puncture N (disc (ballCenter n)), Y) :=
  ⟨fun q => side ⟨neckMap D.map q.1 q.2.1,
      D.mem_side _ (neckMap_ne_center D.map D.source_eq q.1.2 (D.ne_of_mem q.2))⟩,
    side.continuous.comp (((continuous_neckMap D.map D.source_eq).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)⟩

def coreSphere : C(N.space, Y) :=
  ⟨fun x => side ⟨coreMap D.map x, D.mem_side _ (coreMap_ne_center D.map D.source_eq x)⟩,
    side.continuous.comp ((continuous_coreMap D.map D.source_eq).subtype_mk _)⟩

def bottomSphere : C(N.space, Y) :=
  ⟨fun x => side ⟨(x, 0), D.mem_side _ fun e => zero_ne_one (congrArg Prod.snd e)⟩,
    side.continuous.comp ((continuous_id.prodMk continuous_const :
      Continuous fun x : N.space => (x, (0 : I))).subtype_mk _)⟩

def corePoint : Y :=
  side ⟨(D.map 0, projIcc 0 1 zero_le_one (3 / 4)), D.mem_side _ fun e => by
    have h := congrArg (fun p : N.space × I => (p.2 : ℝ)) e
    change ((projIcc (0 : ℝ) 1 zero_le_one (3 / 4) : I) : ℝ) = 1 at h
    rw [projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩] at h
    norm_num at h⟩

theorem coreSphere_of_le {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ ≤ 13 / 20) :
    D.coreSphere side (D.map z) = D.corePoint side :=
  congrArg side (Subtype.ext (coreMap_of_le D.map D.source_eq hz))

theorem neckSphere_zero (a : puncture N (disc (ballCenter n))) :
    D.neckSphere side (0, a) = side ⟨(a.1, 1), D.mem_side _ fun e =>
      D.ne_of_mem a (congrArg Prod.fst e)⟩ :=
  congrArg side (Subtype.ext (neckMap_zero D.map a.1))

theorem neckSphere_one (a : puncture N (disc (ballCenter n)))
    (h : a.1 ∉ D.map '' closedBall 0 (7 / 20)) :
    D.neckSphere side (1, a) = D.coreSphere side a.1 :=
  congrArg side (Subtype.ext (neckMap_one_eq_coreMap D.map fun z _ hz e =>
    h ⟨z, mem_closedBall_zero_iff.2 hz.le, e⟩))

theorem coreSphere_homotopic_bottom :
    (D.coreSphere side).Homotopic (D.bottomSphere side) := by
  set K : I × N.space → N.space × I := fun q => ((coreMap D.map q.2).1,
    projIcc 0 1 zero_le_one ((1 - q.1) * (coreMap D.map q.2).2)) with hK
  have hKne : ∀ q, K q ≠ (D.map 0, 1) := by
    rintro ⟨l, x⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have h2 := congrArg Subtype.val e2
    rw [coe_projIcc] at h2
    change max 0 (min 1 ((1 - (l : ℝ)) * ((coreMap D.map x).2 : ℝ))) = 1 at h2
    have hl := l.2
    have ht := (coreMap D.map x).2.2
    have h3 : 1 ≤ (1 - (l : ℝ)) * ((coreMap D.map x).2 : ℝ) := by
      by_contra c
      exact (max_lt one_pos (min_lt_of_right_lt (not_le.1 c))).ne h2
    have h4 : ((coreMap D.map x).2 : ℝ) = 1 := by
      have := mul_le_of_le_one_left ht.1 (show 1 - (l : ℝ) ≤ 1 by linarith [hl.1])
      exact le_antisymm ht.2 (h3.trans this)
    exact coreMap_ne_center D.map D.source_eq x (Prod.ext e1 (Subtype.ext h4))
  have hKc : Continuous K := by
    have hm : Continuous fun q : I × N.space => coreMap D.map q.2 :=
      (continuous_coreMap D.map D.source_eq).comp continuous_snd
    exact (continuous_fst.comp hm).prodMk (continuous_projIcc.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_snd.comp hm))))
  set y : I × N.space → N.space := fun q =>
    (warp D.map (straightScale q.1) (fun _ => 0) q.2).1 with hy
  have hyc : Continuous y := continuous_straight D.map D.source_eq
  have h1 : (D.coreSphere side).Homotopic ((D.bottomSphere side).comp
      ⟨fun x => (coreMap D.map x).1,
        continuous_fst.comp (continuous_coreMap D.map D.source_eq)⟩) := by
    refine ⟨⟨⟨fun q => side ⟨K q, D.mem_side _ (hKne q)⟩,
      side.continuous.comp (hKc.subtype_mk _)⟩, fun x => ?_, fun x => ?_⟩⟩
    · refine congrArg side (Subtype.ext (Prod.ext rfl ?_))
      change projIcc 0 1 zero_le_one ((1 - (0 : ℝ)) * ((coreMap D.map x).2 : ℝ)) = _
      rw [sub_zero, one_mul, projIcc_val]
    · refine congrArg side (Subtype.ext (Prod.ext rfl ?_))
      change projIcc 0 1 zero_le_one ((1 - (1 : ℝ)) * ((coreMap D.map x).2 : ℝ)) = 0
      rw [sub_self, zero_mul, projIcc_left]
      rfl
  have h2 : ((D.bottomSphere side).comp ⟨fun x => (coreMap D.map x).1,
      continuous_fst.comp (continuous_coreMap D.map D.source_eq)⟩).Homotopic
      (D.bottomSphere side) := by
    refine ⟨⟨⟨fun q => D.bottomSphere side (y q),
      (D.bottomSphere side).continuous.comp hyc⟩, fun x => ?_, fun x => ?_⟩⟩
    · exact congrArg (D.bottomSphere side) (straight_zero D.map x)
    · exact congrArg (D.bottomSphere side) (straight_one D.map x)
  exact h1.trans h2

theorem exists_sideHomotopy [T1Space Y] [SimplyConnectedSpace Y] (hn : 5 ≤ n)
    {a : C(Target n, N.space)} (ha : Good N a) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (hB : ‖(85 / 100 : ℝ) • v‖ + 8 / 100 < 1) :
    ∃ om : C(Target n, Y), om OnePoint.infty = D.corePoint side ∧
      om.Homotopic ((D.bottomSphere side).comp a) ∧
      ∃ J : (D.coreSphere side).Homotopy
          (om.comp (D.positiveDisc ((85 / 100 : ℝ) • v) (8 / 100) (by norm_num) hB).collapse),
        ∀ t z, ‖z‖ ≤ 58 / 100 → J (t, D.map z) = D.corePoint side := by
  set B := D.positiveDisc ((85 / 100 : ℝ) • v) (8 / 100) (by norm_num) hB with hBd
  have hc : ‖(85 / 100 : ℝ) • v‖ = 85 / 100 := by
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hc1 : ‖(85 / 100 : ℝ) • v‖ < 1 := by
    rw [hc]
    norm_num
  have far : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ 62 / 100 → D.map z ∉ B.interior := by
    intro z hz h
    have h2 := (weight_lt_one_iff B.radius_pos _).1 h.2
    change euclideanNorm (D.chart (D.map z) - D.chart (D.map ((85 / 100 : ℝ) • v))) <
      8 / 100 at h2
    rw [D.chart_dist (hz.trans_lt (by norm_num)) hc1] at h2
    have h3 := norm_sub_norm_le ((85 / 100 : ℝ) • v) z
    rw [norm_sub_rev, hc] at h3
    linarith
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin n))‖ ≤ 62 / 100 := by
    rw [norm_zero]
    norm_num
  obtain ⟨a', h1, ha', m, m0, m1, -⟩ := B.exists_inverse hn (D.map 0) (far 0 h0)
  set om := (D.coreSphere side).comp a' with hom
  have hom0 : om OnePoint.infty = D.corePoint side := by
    change D.coreSphere side (a' OnePoint.infty) = _
    rw [ha']
    exact D.coreSphere_of_le side (by rw [norm_zero]; norm_num)
  have hh : om.Homotopic ((D.bottomSphere side).comp a) := by
    have e1 := (D.coreSphere_homotopic_bottom side).comp (ContinuousMap.Homotopic.refl a')
    have e2 := (ContinuousMap.Homotopic.refl (D.bottomSphere side)).comp
      (Good.homotopic hn ⟨B, h1⟩ ha)
    exact e1.trans e2
  have hm : (ContinuousMap.id N.space).Homotopic (a'.comp B.collapse) := ⟨⟨m, m0, m1⟩⟩
  have hf : (D.coreSphere side).Homotopic (om.comp B.collapse) :=
    (ContinuousMap.Homotopic.refl (D.coreSphere side)).comp hm
  have hR : ‖(0 : EuclideanSpace ℝ (Fin n))‖ + 62 / 100 < 1 := by
    rw [norm_zero]
    norm_num
  set Q := D.positiveDisc 0 (62 / 100) (by norm_num) hR with hQ
  have inQ : ∀ x ∈ Q.chart.source, euclideanNorm (Q.chart x - Q.chart Q.center) ≤ Q.radius →
      ∃ z, ‖z‖ ≤ 62 / 100 ∧ x = D.map z := by
    intro x hx h
    obtain ⟨z, hz, rfl⟩ := D.exists_of_mem_chart_source hx
    change euclideanNorm (D.chart (D.map z) - D.chart (D.map 0)) ≤ 62 / 100 at h
    rw [D.chart_dist hz (by rw [norm_zero]; exact one_pos), sub_zero] at h
    exact ⟨z, h, rfl⟩
  obtain ⟨J, hJ⟩ := Q.toDisc.exists_homotopy_rel (y := D.corePoint side)
    (f₀ := D.coreSphere side) (f₁ := om.comp B.collapse)
    (fun x hx h => by
      obtain ⟨z, hz, rfl⟩ := inQ x hx h
      exact D.coreSphere_of_le side (hz.trans (by norm_num)))
    (fun x hx h => by
      obtain ⟨z, hz, rfl⟩ := inQ x hx h
      change om (B.collapse (D.map z)) = _
      rw [B.toDisc.collapse_of_notMem (far z hz), hom0]) hf (r := 58 / 100) (by norm_num)
    (show (58 / 100 : ℝ) < 62 / 100 by norm_num)
  refine ⟨om, hom0, hh, J, fun t z hz => ?_⟩
  have hz1 : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  refine hJ t (D.map z) (D.map.map_source (D.mem_source hz1)) ?_
  change euclideanNorm (D.chart (D.map z) - D.chart (D.map 0)) ≤ 58 / 100
  rw [D.chart_dist hz1 (by rw [norm_zero]; exact one_pos), sub_zero]
  exact hz

end DiscData

namespace ConnectedSum

variable {M₁ M₂ M : OrientedHomotopySphere.{u} n} (S : ConnectedSum M₁ M₂ M)
  (D₁ : DiscData M₁ S.disc₁) (D₂ : DiscData M₂ S.disc₂)

theorem old_partner {z : EuclideanSpace ℝ (Fin n)} (h0 : 0 < ‖z‖) (h1 : ‖z‖ < 1)
    (a : puncture M₁ (S.disc₁ (ballCenter n))) (ha : a.1 = D₁.map z)
    (b : puncture M₂ (S.disc₂ (ballCenter n))) (hb : b.1 = D₂.map (partner z)) :
    S.old₁ a = S.old₂ b := by
  have hw : ‖partner z‖ < 1 := by
    rw [norm_partner h0 h1]
    linarith
  have hz' : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := mem_ball_zero_iff.2 h1
  have hw' : partner z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := mem_ball_zero_iff.2 hw
  refine (S.old_eq_old a b).2 ⟨⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2
    (norm_smul_inv_norm (norm_pos_iff.1 h0))⟩, ‖z‖, ⟨z, hz'⟩, ⟨partner z, hw'⟩, ⟨h0, h1⟩,
    (smul_inv_smul₀ h0.ne' z).symm, rfl, ?_, ?_⟩
  · rw [ha, D₁.apply_eq z hz']
  · rw [hb, D₂.apply_eq _ hw']

theorem exists_of_old_eq (a : puncture M₁ (S.disc₁ (ballCenter n)))
    (b : puncture M₂ (S.disc₂ (ballCenter n))) (h : S.old₁ a = S.old₂ b) :
    ∃ z : EuclideanSpace ℝ (Fin n), 0 < ‖z‖ ∧ ‖z‖ < 1 ∧ a.1 = D₁.map z ∧
      b.1 = D₂.map (partner z) := by
  obtain ⟨s, t, z, w, ht, hz, hw, ha, hb⟩ := (S.old_eq_old a b).1 h
  have hs : ‖(s : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
  have hzn : ‖(z : EuclideanSpace ℝ (Fin n))‖ = t := by
    rw [hz, norm_smul, hs, mul_one, Real.norm_of_nonneg ht.1.le]
  have hp : partner (z : EuclideanSpace ℝ (Fin n)) = w := by
    rw [partner, hzn, hw, hz, inv_smul_smul₀ ht.1.ne']
  refine ⟨z, hzn ▸ ht.1, hzn ▸ ht.2, ?_, ?_⟩
  · rw [← ha, D₁.apply_eq _ z.2]
  · rw [hp, ← hb, D₂.apply_eq _ w.2]

end ConnectedSum

namespace SumCobordism

variable {M₁ M₂ M : OrientedHomotopySphere.{u} n} {S : ConnectedSum M₁ M₂ M}
  (C : SumCobordism S) (D₁ : DiscData M₁ S.disc₁) (D₂ : DiscData M₂ S.disc₂)

theorem side_eq_of_neckMap (s : I) (a : puncture M₁ (S.disc₁ (ballCenter n)))
    (b : puncture M₂ (S.disc₂ (ballCenter n))) (h : S.old₁ a = S.old₂ b)
    (ha : neckMap D₁.map s a.1 ∈ sidePuncture M₁ S.disc₁)
    (hb : neckMap D₂.map s b.1 ∈ sidePuncture M₂ S.disc₂) :
    C.side₁ ⟨_, ha⟩ = C.side₂ ⟨_, hb⟩ := by
  obtain ⟨z, h0, h1, hz, hw⟩ := S.exists_of_old_eq D₁ D₂ a b h
  set t := ‖z‖ with ht
  set e : EuclideanSpace ℝ (Fin n) := t⁻¹ • z with he
  have hen : ‖e‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 h0)
  set ρ := neckRadius s t with hρ
  set θ := neckTurn s t with hθ
  have hρm := neckRadius_mem s.2 h0 h1
  rw [← hρ] at hρm
  set v : Fin (n + 1) → ℝ :=
    Fin.cons (ρ * Real.sin θ) ((ρ * Real.cos θ) • WithLp.ofLp e) with hv
  have hvt : Fin.tail v = (ρ * Real.cos θ) • WithLp.ofLp e :=
    Fin.tail_cons (α := fun _ => ℝ) _ _
  have hvn : euclideanNorm v = ρ := by
    have h := euclideanNorm_sq_eq v
    have h2 : euclideanNorm (WithLp.ofLp e) = 1 := hen
    rw [hvt, show v 0 = ρ * Real.sin θ from rfl, euclideanNorm_smul, h2, mul_one, sq_abs] at h
    have h3 : euclideanNorm v ^ 2 = ρ ^ 2 := by
      rw [h]
      linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ
    exact (sq_eq_sq₀ (euclideanNorm_nonneg _) hρm.1.le).1 h3
  set p : halfBall n := ⟨⟨v, fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact mul_nonneg hρm.1.le (neckSin_nonneg s.2)⟩,
    show euclideanNorm v < 1 by rw [hvn]; exact hρm.2⟩ with hp
  have hpr : halfRadius p = ρ := hvn
  have hpc : p ≠ halfCenter n := fun c => by
    have h := halfRadius_eq_zero.2 c
    rw [hpr] at h
    exact hρm.1.ne' h
  have key : ∀ {N : OrientedHomotopySphere.{u} n} {disc : openUnitBall n → N.space}
      (D : DiscData N disc) (r : ℝ) (q : halfBall n), 0 < r → r < 1 →
      q.1.1 = Fin.cons (neckRadius s r * Real.sin (neckTurn s r))
        ((neckRadius s r * Real.cos (neckTurn s r)) • WithLp.ofLp e) →
      halfDisc disc q = neckMap D.map s (D.map (r • e)) := by
    intro N disc D r q hr hr1 hq
    have hre : ‖r • e‖ = r := by
      rw [norm_smul, hen, mul_one, Real.norm_of_nonneg hr.le]
    have hres : r • e ∈ D.map.source := D.mem_source (hre.trans_lt hr1)
    have htail : WithLp.toLp 2 (Fin.tail q.1.1) =
        (neckRadius s r * Real.cos (neckTurn s r)) • e := by
      rw [hq, Fin.tail_cons (α := fun _ => ℝ), WithLp.toLp_smul, WithLp.toLp_ofLp]
    have hm := neckDepth_mem s.2 hr.le hr1
    rw [neckMap, warp_apply D.map _ _ hres, hre]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change disc (halfTail q) = D.map (neckScale s r • r • e)
      have hb : WithLp.toLp 2 (Fin.tail q.1.1) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        (halfTail q).2
      rw [smul_smul, neckScale_mul, ← htail, D.apply_eq _ hb]
      rfl
    · change 1 - q.1.1 0 / 2 =
        ((projIcc (0 : ℝ) 1 zero_le_one (1 - neckDepth s r / 2) : I) : ℝ)
      rw [projIcc_of_mem zero_le_one ⟨by linarith [hm.2], by linarith [hm.1]⟩, hq]
      rfl
  have e1 : halfDisc S.disc₁ p = neckMap D₁.map s a.1 := by
    rw [hz, show z = t • e from (smul_inv_smul₀ h0.ne' z).symm]
    exact key D₁ t p h0 h1 rfl
  have e2 : halfDisc S.disc₂ (halfFlip p) = neckMap D₂.map s b.1 := by
    rw [hw, show partner z = (1 - t) • e from rfl]
    refine key D₂ (1 - t) (halfFlip p) (by linarith) (by linarith) ?_
    rw [coe_halfFlip hpc, hpr, neckRadius_symm, neckTurn_symm, ← hρ, ← hθ]
    refine funext fun i => Fin.cases ?_ (fun j => ?_) i
    · change (1 - ρ) / ρ * (ρ * Real.sin θ) = (1 - ρ) * Real.sin θ
      have := hρm.1.ne'
      field_simp
    · change (1 - ρ) / ρ * ((ρ * Real.cos θ) * e j) = ((1 - ρ) * Real.cos θ) * e j
      have := hρm.1.ne'
      field_simp
  exact (C.side_eq_side _ _).2 ⟨p, hpc, e1, e2⟩

theorem exists_freeClass_eq_mul (hn : 5 ≤ n) [NeZero n] {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [SimplyConnectedSpace Y] (g : C(C.total, Y)) (x : Y)
    {a₁ : C(Target n, M₁.space)} {a₂ : C(Target n, M₂.space)} (h₁ : Good M₁ a₁)
    (h₂ : Good M₂ a₂) :
    ∃ a, Good M a ∧ freeClass x (g.comp (C.topMap.comp a)) =
      freeClass x (g.comp (C.bottomMap₁.comp a₁)) *
        freeClass x (g.comp (C.bottomMap₂.comp a₂)) := by
  classical
  obtain ⟨D₁⟩ := nonempty_discData S.disc₁ S.disc₁_isSmoothOpenEmbedding
  obtain ⟨D₂⟩ := nonempty_discData S.disc₂ S.disc₂_isSmoothOpenEmbedding
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1 with he
  set v : EuclideanSpace ℝ (Fin n) := D₁.turn e with hv
  have hen : ‖e‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
  have hvn : ‖v‖ = 1 := by rw [hv, D₁.norm_turn, hen]
  have hsm : ∀ c : ℝ, 0 ≤ c → ‖c • v‖ = c := fun c hc => by
    rw [norm_smul, hvn, mul_one, Real.norm_of_nonneg hc]
  have hB : ‖(85 / 100 : ℝ) • v‖ + 8 / 100 < 1 := by
    rw [hsm _ (by norm_num)]
    norm_num
  have h850 : 0 < ‖(85 / 100 : ℝ) • v‖ := by
    rw [hsm _ (by norm_num)]
    norm_num
  have h851 : ‖(85 / 100 : ℝ) • v‖ < 1 := by
    rw [hsm _ (by norm_num)]
    norm_num
  have h50 : 0 < ‖(1 / 2 : ℝ) • v‖ := by
    rw [hsm _ (by norm_num)]
    norm_num
  have h51 : ‖(1 / 2 : ℝ) • v‖ < 1 := by
    rw [hsm _ (by norm_num)]
    norm_num
  have : Nonempty (puncture M₁ (S.disc₁ (ballCenter n))) := ⟨⟨_, D₁.map_mem h850 h851⟩⟩
  have : Nonempty (puncture M₂ (S.disc₂ (ballCenter n))) := ⟨⟨_, D₂.map_mem h850 h851⟩⟩
  obtain ⟨O₁⟩ := nonempty_pushData S.old₁ S.old₁_isSmoothOpenEmbedding S.old₁_preservesOrientation
  obtain ⟨O₂⟩ := nonempty_pushData S.old₂ S.old₂_isSmoothOpenEmbedding S.old₂_preservesOrientation
  set s₁ : C(sidePuncture M₁ S.disc₁, Y) :=
    g.comp ⟨C.side₁, C.side₁_isSmoothOpenEmbedding.isOpenEmbedding.continuous⟩ with hs₁
  set s₂ : C(sidePuncture M₂ S.disc₂, Y) :=
    g.comp ⟨C.side₂, C.side₂_isSmoothOpenEmbedding.isOpenEmbedding.continuous⟩ with hs₂
  have cov : range S.old₁ ∪ range S.old₂ = univ := S.covers
  have ho₁ := S.old₁_isSmoothOpenEmbedding.isOpenEmbedding
  have ho₂ := S.old₂_isSmoothOpenEmbedding.isOpenEmbedding
  have compat : ∀ (t : I) a b, S.old₁ a = S.old₂ b →
      D₁.neckSphere s₁ (t, a) = D₂.neckSphere s₂ (t, b) := fun t a b h =>
    congrArg g (C.side_eq_of_neckMap D₁ D₂ t a b h _ _)
  obtain ⟨H, H₁, H₂⟩ := exists_continuousMap_of_openCover
    (i := Prod.map (id : I → I) S.old₁) (j := Prod.map (id : I → I) S.old₂)
    (IsOpenEmbedding.id.prodMap ho₁) (IsOpenEmbedding.id.prodMap ho₂) (by
      refine eq_univ_of_forall fun q => ?_
      have hq : q.2 ∈ range S.old₁ ∪ range S.old₂ := by
        rw [cov]
        exact mem_univ _
      rcases hq with ⟨a, ha⟩ | ⟨b, hb⟩
      · exact Or.inl ⟨(q.1, a), Prod.ext rfl ha⟩
      · exact Or.inr ⟨(q.1, b), Prod.ext rfl hb⟩)
    (D₁.neckSphere s₁) (D₂.neckSphere s₂) fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      change p.1 = q.1 at h1
      have e1 : p = (q.1, p.2) := Prod.ext h1 rfl
      rw [e1]
      exact compat q.1 p.2 q.2 h2
  let T : C(M.space, Y) := ⟨fun y => H (1, y), H.continuous.comp (continuous_const.prodMk
    continuous_id)⟩
  have htop : (g.comp C.topMap).Homotopic T := by
    refine ⟨⟨H, fun y => ?_, fun y => rfl⟩⟩
    have hy : y ∈ range S.old₁ ∪ range S.old₂ := by
      rw [cov]
      exact mem_univ _
    rcases hy with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · refine (H₁ (0, a)).trans ((D₁.neckSphere_zero s₁ a).trans ?_)
      exact congrArg g (C.top_old₁ a).symm
    · refine (H₂ (0, b)).trans ((D₂.neckSphere_zero s₂ b).trans ?_)
      exact congrArg g (C.top_old₂ b).symm
  obtain ⟨om₁, hom₁, hom₁h, G₁, hG₁⟩ := D₁.exists_sideHomotopy s₁ hn h₁ hvn hB
  obtain ⟨om₂, hom₂, hom₂h, G₂, hG₂⟩ := D₂.exists_sideHomotopy s₂ hn h₂ hvn hB
  let y₁ := D₁.corePoint s₁
  have hyy : D₂.corePoint s₂ = y₁ := by
    have hab : S.old₁ ⟨_, D₁.map_mem h50 h51⟩ =
        S.old₂ ⟨_, D₂.map_mem (by rw [norm_partner h50 h51]; linarith)
          (by rw [norm_partner h50 h51]; linarith)⟩ :=
      S.old_partner D₁ D₂ h50 h51 _ rfl _ rfl
    have h := compat 1 _ _ hab
    have hp : ‖partner ((1 / 2 : ℝ) • v)‖ = 1 / 2 := by
      rw [norm_partner h50 h51, hsm _ (by norm_num)]
      norm_num
    have h12 : ‖(1 / 2 : ℝ) • v‖ = 1 / 2 := hsm _ (by norm_num)
    rw [D₁.neckSphere_one s₁ _ (D₁.map_notMem_image h51 (by norm_num) (by rw [h12]; norm_num)),
      D₂.neckSphere_one s₂ _ (D₂.map_notMem_image (hp.trans_lt (by norm_num)) (by norm_num)
        (by rw [hp]; norm_num))] at h
    change D₁.coreSphere s₁ (D₁.map _) = D₂.coreSphere s₂ (D₂.map _) at h
    rw [D₁.coreSphere_of_le s₁ (by rw [h12]; norm_num),
      D₂.coreSphere_of_le s₂ (by rw [hp]; norm_num)] at h
    exact h.symm
  let U₁ : Set (puncture M₁ (S.disc₁ (ballCenter n))) :=
    {a | a.1 ∉ D₁.map '' closedBall 0 (44 / 100)}
  let U₂ : Set (puncture M₂ (S.disc₂ (ballCenter n))) :=
    {b | b.1 ∉ D₂.map '' closedBall 0 (44 / 100)}
  have hU₁o : IsOpen U₁ :=
    (D₁.isClosed_image (by norm_num)).isOpen_compl.preimage continuous_subtype_val
  have hU₂o : IsOpen U₂ :=
    (D₂.isClosed_image (by norm_num)).isOpen_compl.preimage continuous_subtype_val
  have far : ∀ {N : OrientedHomotopySphere.{u} n} {disc : openUnitBall n → N.space}
      (D : DiscData N disc) (a : puncture N (disc (ballCenter n))),
      a.1 ∉ D.map '' closedBall 0 (44 / 100) → ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 1 →
      a.1 = D.map z → 44 / 100 < ‖z‖ := fun D a ha z _ e =>
    lt_of_not_ge fun c => ha ⟨z, mem_closedBall_zero_iff.2 c, e.symm⟩
  have other₁ : ∀ y : M.space, (∃ a ∈ U₁, S.old₁ a = y) ∨ ∃ b ∈ U₂, S.old₂ b = y := by
    intro y
    have hy : y ∈ range S.old₁ ∪ range S.old₂ := by
      rw [cov]
      exact mem_univ _
    rcases hy with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases c : a ∈ U₁
      · exact Or.inl ⟨a, c, rfl⟩
      obtain ⟨z, hz, hza⟩ := not_not.1 c
      rw [mem_closedBall_zero_iff] at hz
      have hz1 : ‖z‖ < 1 := hz.trans_lt (by norm_num)
      have hz0 : 0 < ‖z‖ := by
        refine norm_pos_iff.2 fun c0 => D₁.ne_of_mem a ?_
        rw [← hza, c0]
      have hp : ‖partner z‖ = 1 - ‖z‖ := norm_partner hz0 hz1
      have hp0 : 0 < ‖partner z‖ := by
        rw [hp]
        linarith
      have hp1 : ‖partner z‖ < 1 := by
        rw [hp]
        linarith
      refine Or.inr ⟨⟨_, D₂.map_mem hp0 hp1⟩, D₂.map_notMem_image hp1 (by norm_num) (by
        rw [hp]
        linarith), (S.old_partner D₁ D₂ hz0 hz1 a hza.symm _ rfl).symm⟩
    · by_cases c : b ∈ U₂
      · exact Or.inr ⟨b, c, rfl⟩
      obtain ⟨w, hw, hwb⟩ := not_not.1 c
      rw [mem_closedBall_zero_iff] at hw
      have hw1 : ‖w‖ < 1 := hw.trans_lt (by norm_num)
      have hw0 : 0 < ‖w‖ := by
        refine norm_pos_iff.2 fun c0 => D₂.ne_of_mem b ?_
        rw [← hwb, c0]
      have hp : ‖partner w‖ = 1 - ‖w‖ := norm_partner hw0 hw1
      have hp0 : 0 < ‖partner w‖ := by
        rw [hp]
        linarith
      have hp1 : ‖partner w‖ < 1 := by
        rw [hp]
        linarith
      refine Or.inl ⟨⟨_, D₁.map_mem hp0 hp1⟩, D₁.map_notMem_image hp1 (by norm_num) (by
        rw [hp]
        linarith), S.old_partner D₁ D₂ hp0 hp1 _ rfl b (by rw [partner_partner hw0 hw1, hwb])⟩
  have neck : ∀ a ∈ U₁, ∀ b ∈ U₂, S.old₁ a = S.old₂ b →
      ∀ t, G₁ (t, a.1) = y₁ ∧ G₂ (t, b.1) = y₁ := by
    intro a ha b hb h t
    obtain ⟨z, hz0, hz1, hza, hzb⟩ := S.exists_of_old_eq D₁ D₂ a b h
    have hp : ‖partner z‖ = 1 - ‖z‖ := norm_partner hz0 hz1
    have h1 := far D₁ a ha z hz1 hza
    have h2 := far D₂ b hb (partner z) (by rw [hp]; linarith) hzb
    rw [hp] at h2
    refine ⟨?_, ?_⟩
    · rw [hza]
      exact hG₁ t z (by linarith)
    · rw [hzb, ← hyy]
      exact hG₂ t (partner z) (by rw [hp]; linarith)
  obtain ⟨J, K₁, K₂⟩ := exists_continuousMap_of_openCover
    (i := Prod.map (id : I → I) fun a : U₁ => S.old₁ a.1)
    (j := Prod.map (id : I → I) fun b : U₂ => S.old₂ b.1)
    (IsOpenEmbedding.id.prodMap (ho₁.comp hU₁o.isOpenEmbedding_subtypeVal))
    (IsOpenEmbedding.id.prodMap (ho₂.comp hU₂o.isOpenEmbedding_subtypeVal)) (by
      refine eq_univ_of_forall fun q => ?_
      rcases other₁ q.2 with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
      · exact Or.inl ⟨(q.1, ⟨a, ha⟩), Prod.ext rfl e⟩
      · exact Or.inr ⟨(q.1, ⟨b, hb⟩), Prod.ext rfl e⟩)
    (G₁.toContinuousMap.comp ⟨fun q : I × U₁ => (q.1, q.2.1.1), continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))⟩)
    (G₂.toContinuousMap.comp ⟨fun q : I × U₂ => (q.1, q.2.1.1), continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))⟩)
    fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      change p.1 = q.1 at h1
      have h3 := neck p.2.1 p.2.2 q.2.1 q.2.2 h2
      change G₁ (p.1, p.2.1.1) = G₂ (q.1, q.2.1.1)
      rw [(h3 p.1).1, ← h1, (h3 p.1).2]
  let Θ : C(M.space, Y) := ⟨fun y => J (1, y), J.continuous.comp (continuous_const.prodMk
    continuous_id)⟩
  have away : ∀ {N : OrientedHomotopySphere.{u} n} {disc : openUnitBall n → N.space}
      (D : DiscData N disc) (a : puncture N (disc (ballCenter n))),
      a.1 ∉ D.map '' closedBall 0 (44 / 100) → a.1 ∉ D.map '' closedBall 0 (7 / 20) :=
    fun D a ha ⟨z, hz, e⟩ => ha ⟨z, mem_closedBall_zero_iff.2
      ((mem_closedBall_zero_iff.1 hz).trans (by norm_num)), e⟩
  have hTΘ : T.Homotopic Θ := by
    refine ⟨⟨J, fun y => ?_, fun y => rfl⟩⟩
    rcases other₁ y with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · refine (K₁ (0, ⟨a, ha⟩)).trans ?_
      change G₁ (0, a.1) = H (1, S.old₁ a)
      rw [G₁.apply_zero]
      exact ((H₁ (1, a)).trans (D₁.neckSphere_one s₁ a (away D₁ a ha))).symm
    · refine (K₂ (0, ⟨b, hb⟩)).trans ?_
      change G₂ (0, b.1) = H (1, S.old₂ b)
      rw [G₂.apply_zero]
      exact ((H₂ (1, b)).trans (D₂.neckSphere_one s₂ b (away D₂ b hb))).symm
  let B₁ := D₁.positiveDisc ((85 / 100 : ℝ) • v) (8 / 100) (by norm_num) hB
  let B₂ := D₂.positiveDisc ((85 / 100 : ℝ) • v) (8 / 100) (by norm_num) hB
  have closedPt : ∀ {N : OrientedHomotopySphere.{u} n} {disc : openUnitBall n → N.space}
      (D : DiscData N disc) (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
      (h : ‖z‖ + r < 1) (w : Fin n → ℝ),
      radialWeight (r⁻¹ • (w - D.chart (D.map z))) ≤ 1 →
      ∃ y : EuclideanSpace ℝ (Fin n), ‖y‖ < 1 ∧ D.chart.symm w = D.map y ∧ ‖y - z‖ ≤ r := by
    intro N disc D z r hr h w hw
    have hz : ‖z‖ < 1 := by linarith
    have hwt : w ∈ D.chart.target := (D.positiveDisc z r hr h).subset hw
    obtain ⟨y, hy, e⟩ := D.exists_of_mem_chart_source (D.chart.map_target hwt)
    refine ⟨y, hy, e, ?_⟩
    have h1 := (weight_le_one_iff hr _).1 hw
    rwa [← D.chart.right_inv hwt, e, D.chart_dist hy hz] at h1
  have ne₁ : ∀ {N : OrientedHomotopySphere.{u} n} {disc : openUnitBall n → N.space}
      (D : DiscData N disc) (w : Fin n → ℝ),
      radialWeight ((8 / 100 : ℝ)⁻¹ • (w - D.chart (D.map ((85 / 100 : ℝ) • v)))) ≤ 1 →
      D.chart.symm w ≠ disc (ballCenter n) := by
    intro N disc D w hw c
    obtain ⟨y, hy, e, hd⟩ := closedPt D _ _ (by norm_num) hB w hw
    rw [e, D.disc_center] at c
    have h0 := D.map.injOn (D.mem_source hy) D.zero_mem c
    rw [h0, zero_sub, norm_neg, hsm _ (by norm_num)] at hd
    norm_num at hd
  have hE : ‖(1 / 2 : ℝ) • v‖ + 47 / 100 < 1 := by
    rw [hsm _ (by norm_num)]
    norm_num
  let E₀ := D₁.positiveDisc ((1 / 2 : ℝ) • v) (47 / 100) (by norm_num) hE
  have neE : ∀ w, radialWeight (E₀.radius⁻¹ • (w - E₀.chart E₀.center)) ≤ 1 →
      E₀.chart.symm w ≠ S.disc₁ (ballCenter n) := by
    intro w hw c
    obtain ⟨y, hy, e, hd⟩ := closedPt D₁ _ _ (by norm_num) hE w hw
    change D₁.chart.symm w = _ at c
    rw [e, D₁.disc_center] at c
    have h0 := D₁.map.injOn (D₁.mem_source hy) D₁.zero_mem c
    rw [h0, zero_sub, norm_neg, hsm _ (by norm_num)] at hd
    norm_num at hd
  let P₁ := PositiveDisc.push O₁ B₁ (ne₁ D₁)
  let P₂ := PositiveDisc.push O₂ B₂ (ne₁ D₂)
  let E := PositiveDisc.push O₁ E₀ neE
  have inP : ∀ {N : OrientedHomotopySphere.{u} n} {disc : openUnitBall n → N.space}
      (D : DiscData N disc) (old : puncture N (disc (ballCenter n)) → M.space)
      (O : PushData old) (y : M.space)
      (w : Fin n → ℝ), radialWeight ((8 / 100 : ℝ)⁻¹ •
        (w - D.chart (D.map ((85 / 100 : ℝ) • v)))) ≤ 1 →
      y = (PositiveDisc.push O (D.positiveDisc ((85 / 100 : ℝ) • v) (8 / 100) (by norm_num) hB)
        (ne₁ D)).chart.symm w →
      ∃ z : EuclideanSpace ℝ (Fin n), ‖z - (85 / 100 : ℝ) • v‖ ≤ 8 / 100 ∧
        ∃ a : puncture N (disc (ballCenter n)), a.1 = D.map z ∧ old a = y := by
    intro N disc D old O y w hw ey
    set B := D.positiveDisc ((85 / 100 : ℝ) • v) (8 / 100) (by norm_num) hB with hBd
    set P := PositiveDisc.push O B (ne₁ D) with hP
    have hwt : w ∈ P.chart.target := P.subset (by
      change radialWeight ((8 / 100 : ℝ)⁻¹ • (w - PositiveDisc.pushChart O B (old _))) ≤ 1
      rw [PositiveDisc.pushChart_apply]
      exact hw)
    have hys : y ∈ P.chart.source := ey ▸ P.chart.map_target hwt
    obtain ⟨a, ea, has, hav⟩ := PositiveDisc.exists_of_mem_pushChart_source O B hys
    obtain ⟨z, hz, hza⟩ := D.exists_of_mem_chart_source has
    refine ⟨z, ?_, a, hza, ea⟩
    have h1 : D.chart a.1 = w := by
      refine hav.symm.trans ?_
      change P.chart y = w
      rw [ey, P.chart.right_inv hwt]
    have h2 := (weight_le_one_iff (show (0 : ℝ) < 8 / 100 by norm_num) _).1 hw
    have h3 : D.chart (D.map z) = w := (congrArg D.chart hza).symm.trans h1
    rwa [← h3, D.chart_dist hz h851] at h2
  have inE : ∀ (y : M.space) (a : puncture M₁ (S.disc₁ (ballCenter n)))
      (z : EuclideanSpace ℝ (Fin n)), ‖z‖ < 1 → a.1 = D₁.map z → S.old₁ a = y →
      ‖z - (1 / 2 : ℝ) • v‖ < 47 / 100 → y ∈ E.interior ∧
        (E.chart y - E.chart E.center) 0 = (D₁.turn.symm z) 0 - 1 / 2 := by
    intro y a z hz ha hy hd
    have has : a.1 ∈ E₀.chart.source := ha ▸ D₁.map.map_source (D₁.mem_source hz)
    have h1 : E.chart y = D₁.chart a.1 := by
      rw [← hy]
      exact PositiveDisc.pushChart_apply O₁ E₀ a
    have h2 : E.chart E.center = D₁.chart (D₁.map ((1 / 2 : ℝ) • v)) :=
      PositiveDisc.pushChart_apply O₁ E₀ _
    have h3 : euclideanNorm (E.chart y - E.chart E.center) < 47 / 100 := by
      rw [h1, h2, ha, D₁.chart_dist hz h51]
      exact hd
    refine ⟨⟨?_, (weight_lt_one_iff E.radius_pos _).2 h3⟩, ?_⟩
    · rw [← hy]
      exact (PositiveDisc.mem_pushChart_source O₁ E₀ a).2 has
    · have e1 : D₁.turn.symm ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • e := by
        rw [map_smul, hv, D₁.turn.symm_apply_apply]
      have e2 : ((1 / 2 : ℝ) • e) 0 = 1 / 2 := by
        change 1 / 2 * e 0 = 1 / 2
        rw [he, PiLp.single_apply, ite_eq_left rfl, mul_one]
      rw [h1, h2, ha, D₁.chart_apply (D₁.mem_source hz), D₁.chart_apply (D₁.mem_source h51), e1]
      change (D₁.turn.symm z) 0 - ((1 / 2 : ℝ) • e) 0 = _
      rw [e2]
  have coord : ∀ z : EuclideanSpace ℝ (Fin n), |(D₁.turn.symm z) 0| ≤ ‖z‖ := fun z => by
    rw [← D₁.norm_turn_symm z]
    exact PiLp.norm_apply_le (D₁.turn.symm z) 0
  have geo₁ : ∀ y w, radialWeight ((8 / 100 : ℝ)⁻¹ •
        (w - D₁.chart (D₁.map ((85 / 100 : ℝ) • v)))) ≤ 1 → y = P₁.chart.symm w →
      y ∈ E.interior ∧ 0 < (E.chart y - E.chart E.center) 0 := by
    intro y w hw ey
    obtain ⟨z, hz, a, ha, hay⟩ := inP D₁ S.old₁ O₁ y w hw ey
    have hzn : ‖z‖ < 1 := by
      have h := norm_le_norm_add_norm_sub' z ((85 / 100 : ℝ) • v)
      rw [hsm _ (by norm_num)] at h
      linarith
    have hd : ‖z - (1 / 2 : ℝ) • v‖ < 47 / 100 := by
      have h := norm_sub_le_norm_sub_add_norm_sub z ((85 / 100 : ℝ) • v) ((1 / 2 : ℝ) • v)
      rw [← sub_smul, hsm _ (by norm_num)] at h
      linarith
    obtain ⟨h1, h2⟩ := inE y a z hzn ha hay hd
    refine ⟨h1, ?_⟩
    have h3 := coord (z - (85 / 100 : ℝ) • v)
    have e1 : (D₁.turn.symm (z - (85 / 100 : ℝ) • v)) 0 = (D₁.turn.symm z) 0 - 85 / 100 := by
      rw [map_sub, map_smul, hv, D₁.turn.symm_apply_apply]
      change (D₁.turn.symm z) 0 - 85 / 100 * e 0 = _
      rw [he, PiLp.single_apply, ite_eq_left rfl, mul_one]
    rw [e1] at h3
    have h4 := neg_le_of_abs_le (h3.trans hz)
    rw [h2]
    linarith
  have geo₂ : ∀ y w, radialWeight ((8 / 100 : ℝ)⁻¹ •
        (w - D₂.chart (D₂.map ((85 / 100 : ℝ) • v)))) ≤ 1 → y = P₂.chart.symm w →
      y ∈ E.interior ∧ (E.chart y - E.chart E.center) 0 < 0 := by
    intro y w hw ey
    obtain ⟨z, hz, b, hb, hby⟩ := inP D₂ S.old₂ O₂ y w hw ey
    have hup : ‖z‖ ≤ 93 / 100 := by
      have h := norm_le_norm_add_norm_sub' z ((85 / 100 : ℝ) • v)
      rw [hsm _ (by norm_num)] at h
      linarith
    have hlo : 77 / 100 ≤ ‖z‖ := by
      have h := norm_le_norm_add_norm_sub' ((85 / 100 : ℝ) • v) z
      rw [norm_sub_rev, hsm _ (by norm_num)] at h
      linarith
    have hz0 : 0 < ‖z‖ := by linarith
    have hz1 : ‖z‖ < 1 := by linarith
    set t := 1 - ‖z‖ with ht
    have hp : ‖partner z‖ = t := norm_partner hz0 hz1
    have hp0 : 0 < ‖partner z‖ := by
      rw [hp]
      linarith
    have hp1 : ‖partner z‖ < 1 := by
      rw [hp]
      linarith
    have hay : S.old₁ ⟨_, D₁.map_mem hp0 hp1⟩ = y :=
      (S.old_partner D₁ D₂ hp0 hp1 _ rfl b (by rw [partner_partner hz0 hz1, hb])).trans hby
    set u := ‖z‖⁻¹ • z with hu
    have hpu : partner z = t • u := rfl
    have huv : ‖u - v‖ ≤ 16 / 77 := by
      have h1 : ‖z‖ • (u - v) = (z - (85 / 100 : ℝ) • v) + (85 / 100 - ‖z‖) • v := by
        rw [smul_sub, hu, smul_inv_smul₀ hz0.ne']
        module
      have h2 := norm_add_le (z - (85 / 100 : ℝ) • v) ((85 / 100 - ‖z‖) • v)
      rw [← h1, norm_smul, norm_norm, norm_smul, hvn, mul_one, Real.norm_eq_abs] at h2
      have h3 : |85 / 100 - ‖z‖| ≤ 8 / 100 := abs_le.2 ⟨by linarith, by linarith⟩
      have h4 := mul_le_mul_of_nonneg_right hlo (norm_nonneg (u - v))
      linarith
    have hd : ‖partner z - (1 / 2 : ℝ) • v‖ < 47 / 100 := by
      have e1 : partner z - (1 / 2 : ℝ) • v = t • (u - v) + (t - 1 / 2) • v := by
        rw [hpu]
        module
      have h1 := norm_add_le (t • (u - v)) ((t - 1 / 2) • v)
      rw [← e1, norm_smul, norm_smul (t - 1 / 2), hvn, mul_one, Real.norm_of_nonneg
        (show 0 ≤ t by linarith), Real.norm_eq_abs, abs_of_nonpos
        (show t - 1 / 2 ≤ 0 by linarith)] at h1
      have h2 := mul_le_mul_of_nonneg_left huv (show 0 ≤ t by linarith)
      have h3 : 7 / 100 ≤ t := by linarith
      linarith
    obtain ⟨h1, h2⟩ := inE y _ (partner z) hp1 rfl hay hd
    refine ⟨h1, ?_⟩
    have h3 := le_of_abs_le ((coord (partner z)).trans_eq hp)
    rw [h2]
    linarith
  have closedOf : ∀ (P : PositiveDisc M) (y : M.space), y ∈ P.interior →
      ∃ w, radialWeight (P.radius⁻¹ • (w - P.chart P.center)) ≤ 1 ∧ y = P.chart.symm w :=
    fun P y hy => ⟨P.chart y, hy.2.le, (P.chart.left_inv hy.1).symm⟩
  have centre : ∀ {N : OrientedHomotopySphere.{u} n} {disc : openUnitBall n → N.space}
      (D : DiscData N disc) (old : puncture N (disc (ballCenter n)) → M.space) (O : PushData old),
      (PositiveDisc.push O (D.positiveDisc ((85 / 100 : ℝ) • v) (8 / 100) (by norm_num) hB)
        (ne₁ D)).chart (PositiveDisc.push O
          (D.positiveDisc ((85 / 100 : ℝ) • v) (8 / 100) (by norm_num) hB) (ne₁ D)).center =
        D.chart (D.map ((85 / 100 : ℝ) • v)) := fun D old O =>
    PositiveDisc.pushChart_apply O _ _
  have P₁E : ∀ y ∈ P₁.interior, y ∈ E.interior ∧ 0 < (E.chart y - E.chart E.center) 0 := by
    intro y hy
    obtain ⟨w, hw, ey⟩ := closedOf P₁ y hy
    rw [centre D₁ S.old₁ O₁] at hw
    exact geo₁ y w hw ey
  have P₂E : ∀ y ∈ P₂.interior, y ∈ E.interior ∧ (E.chart y - E.chart E.center) 0 < 0 := by
    intro y hy
    obtain ⟨w, hw, ey⟩ := closedOf P₂ y hy
    rw [centre D₂ S.old₂ O₂] at hw
    exact geo₂ y w hw ey
  let Θ₁ : C(M.space, Y) := om₁.comp P₁.collapse
  let Θ₂ : C(M.space, Y) := om₂.comp P₂.collapse
  have out₁ : ∀ y ∉ P₁.interior, Θ₁ y = y₁ := fun y hy => by
    change om₁ (P₁.collapse y) = y₁
    rw [P₁.toDisc.collapse_of_notMem hy, hom₁]
  have out₂ : ∀ y ∉ P₂.interior, Θ₂ y = y₁ := fun y hy => by
    change om₂ (P₂.collapse y) = y₁
    rw [P₂.toDisc.collapse_of_notMem hy, hom₂, hyy]
  have on₁ : ∀ a ∈ U₁, Θ (S.old₁ a) = Θ₁ (S.old₁ a) := by
    intro a ha
    refine (K₁ (1, ⟨a, ha⟩)).trans ?_
    refine (G₁.apply_one a.1).trans ?_
    exact congrArg om₁ (PositiveDisc.push_collapse O₁ B₁ (ne₁ D₁) a).symm
  have on₂ : ∀ b ∈ U₂, Θ (S.old₂ b) = Θ₂ (S.old₂ b) := by
    intro b hb
    refine (K₂ (1, ⟨b, hb⟩)).trans ?_
    refine (G₂.apply_one b.1).trans ?_
    exact congrArg om₂ (PositiveDisc.push_collapse O₂ B₂ (ne₁ D₂) b).symm
  have apart : ∀ {N N' : OrientedHomotopySphere.{u} n} {disc : openUnitBall n → N.space}
      {disc' : openUnitBall n → N'.space} (D : DiscData N disc) (D' : DiscData N' disc')
      (a : puncture N (disc (ballCenter n))) (b : puncture N' (disc' (ballCenter n)))
      (z : EuclideanSpace ℝ (Fin n)), ‖z - (85 / 100 : ℝ) • v‖ ≤ 8 / 100 → a.1 = D.map z →
      (∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 - ‖z‖ → ‖w‖ < 1 → b.1 = D'.map w →
        44 / 100 < ‖w‖) → ‖z‖ < 1 ∧ 0 < ‖z‖ ∧ (b.1 = D'.map (partner z) → False) := by
    intro N N' disc disc' D D' a b z hz _ hb
    have hup : ‖z‖ ≤ 93 / 100 := by
      have h := norm_le_norm_add_norm_sub' z ((85 / 100 : ℝ) • v)
      rw [hsm _ (by norm_num)] at h
      linarith
    have hlo : 77 / 100 ≤ ‖z‖ := by
      have h := norm_le_norm_add_norm_sub' ((85 / 100 : ℝ) • v) z
      rw [norm_sub_rev, hsm _ (by norm_num)] at h
      linarith
    have hz0 : 0 < ‖z‖ := by linarith
    have hz1 : ‖z‖ < 1 := by linarith
    refine ⟨hz1, hz0, fun e => ?_⟩
    have hp : ‖partner z‖ = 1 - ‖z‖ := norm_partner hz0 hz1
    have h := hb (partner z) hp (by rw [hp]; linarith) e
    rw [hp] at h
    linarith
  have A : ∀ y ∉ P₂.interior, Θ y = Θ₁ y := by
    intro y hy
    rcases other₁ y with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact on₁ a ha
    rw [on₂ b hb, out₂ _ hy, out₁]
    intro c
    obtain ⟨w, hw, ey⟩ := closedOf P₁ _ c
    rw [centre D₁ S.old₁ O₁] at hw
    obtain ⟨z, hz, a, ha, hay⟩ := inP D₁ S.old₁ O₁ _ w hw ey
    obtain ⟨z', hz0', hz1', ha', hb'⟩ := S.exists_of_old_eq D₁ D₂ a b hay
    have h := apart D₁ D₂ a b z hz ha fun u _ hu1 e => far D₂ b hb u hu1 e
    have ez : z' = z := D₁.map.injOn (D₁.mem_source hz1') (D₁.mem_source h.1) (ha'.symm.trans ha)
    exact h.2.2 (ez ▸ hb')
  have B : ∀ y ∉ P₁.interior, Θ y = Θ₂ y := by
    intro y hy
    rcases other₁ y with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    swap
    · exact on₂ b hb
    rw [on₁ a ha, out₁ _ hy, out₂]
    intro c
    obtain ⟨w, hw, ey⟩ := closedOf P₂ _ c
    rw [centre D₂ S.old₂ O₂] at hw
    obtain ⟨z, hz, b, hb, hby⟩ := inP D₂ S.old₂ O₂ _ w hw ey
    obtain ⟨z', hz0', hz1', ha', hb'⟩ := S.exists_of_old_eq D₁ D₂ a b hby.symm
    have h := apart D₂ D₁ b a z hz hb fun u _ hu1 e => far D₁ a ha u hu1 e
    have ep : partner z' = z := D₂.map.injOn (D₂.mem_source (by
      rw [norm_partner hz0' hz1']
      linarith)) (D₂.mem_source h.1) (hb'.symm.trans hb)
    refine h.2.2 ?_
    rw [← ep, partner_partner hz0' hz1']
    exact ha'
  obtain ⟨x₀, hx₀⟩ := E.exists_notMem_interior
  have outE : ∀ y ∉ E.interior, Θ y = y₁ ∧ Θ₁ y = y₁ ∧ Θ₂ y = y₁ := by
    intro y hy
    have h1 := out₁ y fun c => hy (P₁E y c).1
    have h2 := out₂ y fun c => hy (P₂E y c).1
    exact ⟨(A y fun c => hy (P₂E y c).1).trans h1, h1, h2⟩
  obtain ⟨θ, hθ, hθi⟩ := E.toDisc.exists_lift Θ y₁ (fun y hy => (outE y hy).1) hx₀
  obtain ⟨θ₁, hθ₁, hθ₁i⟩ := E.toDisc.exists_lift Θ₁ y₁ (fun y hy => (outE y hy).2.1) hx₀
  obtain ⟨θ₂, hθ₂, hθ₂i⟩ := E.toDisc.exists_lift Θ₂ y₁ (fun y hy => (outE y hy).2.2) hx₀
  obtain ⟨a, ha, -⟩ := E.exists_inverse hn x₀ hx₀
  have hgood : Good M a := ⟨E, ha⟩
  refine ⟨a, hgood, ?_⟩
  have surj : Surjective E.collapse := E.toDisc.surjective_collapse hx₀
  have val : ∀ y ∈ E.interior, ∀ w : Fin n → ℝ, E.collapse y = (w : Target n) →
      ∃ c > (0 : ℝ), w 0 = c * (E.chart y - E.chart E.center) 0 := by
    intro y hy w hw
    have h1 := hy.2
    set u := E.toDisc.coordinate (E.chart y) with hu
    have h2 : E.collapse y = Framed.radial u := E.toDisc.collapse_of_mem hy.1
    rw [h2, radial_of_lt h1] at hw
    have e := OnePoint.coe_injective hw
    refine ⟨(1 - radialWeight u)⁻¹ * E.radius⁻¹,
      mul_pos (inv_pos.2 (sub_pos.2 h1)) (inv_pos.2 E.radius_pos), ?_⟩
    rw [← e, mul_assoc]
    rfl
  set Fn : Set (Target n) := {z | ∀ w : Fin n → ℝ, z = (w : Target n) → w 0 ≤ 0} with hFn
  set Fp : Set (Target n) := {z | ∀ w : Fin n → ℝ, z = (w : Target n) → 0 ≤ w 0} with hFp
  have closedF : ∀ (s : Set (Fin n → ℝ)), IsClosed s →
      IsClosed {z : Target n | ∀ w : Fin n → ℝ, z = (w : Target n) → w ∈ s} := by
    intro s hs
    have e : {z : Target n | ∀ w : Fin n → ℝ, z = (w : Target n) → w ∈ s}ᶜ =
        ((↑) : (Fin n → ℝ) → Target n) '' sᶜ := by
      ext z
      constructor
      · intro hz
        obtain ⟨w, hw⟩ := not_forall.1 hz
        obtain ⟨h1, h2⟩ := Classical.not_imp.1 hw
        exact ⟨w, h2, h1.symm⟩
      · rintro ⟨w, hw, rfl⟩ h
        exact hw (h w rfl)
    refine isOpen_compl_iff.1 ?_
    rw [e]
    exact OnePoint.isOpenMap_coe _ hs.isOpen_compl
  have hFnc : IsClosed Fn := closedF {w | w 0 ≤ 0}
    (isClosed_le (continuous_apply 0) continuous_const)
  have hFpc : IsClosed Fp := closedF {w | 0 ≤ w 0}
    (isClosed_le continuous_const (continuous_apply 0))
  have inftyF : (OnePoint.infty : Target n) ∈ Fn ∧ (OnePoint.infty : Target n) ∈ Fp :=
    ⟨fun w hw => absurd hw.symm (OnePoint.coe_ne_infty _),
      fun w hw => absurd hw.symm (OnePoint.coe_ne_infty _)⟩
  have cover : ∀ z : Target n, z ∉ Fp → z ∈ Fn := by
    intro z hz w hw
    by_contra c
    refine hz fun w' hw' => ?_
    obtain rfl := OnePoint.coe_injective (hw.symm.trans hw')
    exact (not_le.1 c).le
  have compactP : ∀ P : PositiveDisc M, IsCompact (E.collapse ''
      (P.chart.symm '' {w | radialWeight (P.radius⁻¹ • (w - P.chart P.center)) ≤ 1})) :=
    fun P => ((isCompact_weightBall _ P.radius_pos).image_of_continuousOn
      (P.chart.continuousOn_symm.mono P.subset)).image E.collapse.continuous
  let K₁s := E.collapse '' (P₁.chart.symm ''
    {w | radialWeight (P₁.radius⁻¹ • (w - P₁.chart P₁.center)) ≤ 1})
  let K₂s := E.collapse '' (P₂.chart.symm ''
    {w | radialWeight (P₂.radius⁻¹ • (w - P₂.chart P₂.center)) ≤ 1})
  have dis₁ : Disjoint K₁s Fn := by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, ⟨w, hw, rfl⟩, rfl⟩ h
    change radialWeight ((8 / 100 : ℝ)⁻¹ • (w - P₁.chart P₁.center)) ≤ 1 at hw
    rw [centre D₁ S.old₁ O₁] at hw
    obtain ⟨h1, h2⟩ := geo₁ _ w hw rfl
    set y := P₁.chart.symm w with hy
    have h3 : E.collapse y = Framed.radial (E.toDisc.coordinate (E.chart y)) :=
      E.toDisc.collapse_of_mem h1.1
    obtain ⟨c, hc, e⟩ := val y h1 _ (h3.trans (radial_of_lt h1.2))
    have h4 := h _ (h3.trans (radial_of_lt h1.2))
    rw [e] at h4
    exact (mul_pos hc h2).not_ge h4
  have dis₂ : Disjoint K₂s Fp := by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, ⟨w, hw, rfl⟩, rfl⟩ h
    change radialWeight ((8 / 100 : ℝ)⁻¹ • (w - P₂.chart P₂.center)) ≤ 1 at hw
    rw [centre D₂ S.old₂ O₂] at hw
    obtain ⟨h1, h2⟩ := geo₂ _ w hw rfl
    set y := P₂.chart.symm w with hy
    have h3 : E.collapse y = Framed.radial (E.toDisc.coordinate (E.chart y)) :=
      E.toDisc.collapse_of_mem h1.1
    obtain ⟨c, hc, e⟩ := val y h1 _ (h3.trans (radial_of_lt h1.2))
    have h4 := h _ (h3.trans (radial_of_lt h1.2))
    rw [e] at h4
    exact (mul_neg_of_pos_of_neg hc h2).not_ge h4
  obtain ⟨β₁, β₁0, β₁1, -⟩ := exists_continuous_zero_one_of_isClosed
    (compactP P₁).isClosed hFnc dis₁
  obtain ⟨β₂, β₂0, β₂1, -⟩ := exists_continuous_zero_one_of_isClosed
    (compactP P₂).isClosed hFpc dis₂
  have hfr : ∀ z ∈ frontier Fp, β₁ z = β₂ z := by
    intro z hz
    have h1 : z ∈ Fp := hFpc.frontier_subset hz
    have h2 : z ∈ Fn := by
      rw [frontier_eq_closure_inter_closure] at hz
      exact closure_minimal (fun q hq => cover q hq) hFnc hz.2
    rw [β₁1 h2, β₂1 h1]
  set β : C(Target n, ℝ) := ⟨Fp.piecewise β₁ β₂,
    continuous_piecewise hfr β₁.continuous.continuousOn β₂.continuous.continuousOn⟩ with hβ
  have βp : ∀ z ∈ Fp, β z = β₁ z := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have βn : ∀ z ∈ Fn, β z = β₂ z := by
    intro z hz
    by_cases c : z ∈ Fp
    · rw [βp z c, β₁1 hz, β₂1 c]
    · exact piecewise_eq_of_notMem _ _ _ c
  have eqp : ∀ z ∈ Fp, θ z = θ₁ z := by
    intro z hz
    obtain ⟨y, rfl⟩ := surj z
    rw [hθ, hθ₁]
    refine A y fun c => ?_
    obtain ⟨h1, h2⟩ := P₂E y c
    have h3 : E.collapse y = Framed.radial (E.toDisc.coordinate (E.chart y)) :=
      E.toDisc.collapse_of_mem h1.1
    obtain ⟨k, hk, e⟩ := val y h1 _ (h3.trans (radial_of_lt h1.2))
    have h4 := hz _ (h3.trans (radial_of_lt h1.2))
    rw [e] at h4
    exact (mul_neg_of_pos_of_neg hk h2).not_ge h4
  have eqn : ∀ z ∈ Fn, θ z = θ₂ z := by
    intro z hz
    obtain ⟨y, rfl⟩ := surj z
    rw [hθ, hθ₂]
    refine B y fun c => ?_
    obtain ⟨h1, h2⟩ := P₁E y c
    have h3 : E.collapse y = Framed.radial (E.toDisc.coordinate (E.chart y)) :=
      E.toDisc.collapse_of_mem h1.1
    obtain ⟨k, hk, e⟩ := val y h1 _ (h3.trans (radial_of_lt h1.2))
    have h4 := hz _ (h3.trans (radial_of_lt h1.2))
    rw [e] at h4
    exact (mul_pos hk h2).not_ge h4
  have sup : ∀ (P : PositiveDisc M) (om : C(Target n, Y)) (θ' : C(Target n, Y))
      (β' : C(Target n, ℝ)), om OnePoint.infty = y₁ →
      (∀ y, θ' (E.collapse y) = om (P.collapse y)) →
      EqOn β' 0 (E.collapse ''
        (P.chart.symm '' {w | radialWeight (P.radius⁻¹ • (w - P.chart P.center)) ≤ 1})) →
      ∀ z, β' z ≠ 0 → θ' z = y₁ := by
    intro P om θ' β' hom hθ' h0 z hz
    obtain ⟨y, rfl⟩ := surj z
    have hy : y ∉ P.interior := fun c => by
      obtain ⟨w, hw, ey⟩ := closedOf P y c
      exact hz (h0 ⟨y, ⟨w, hw, ey.symm⟩, rfl⟩)
    rw [hθ', P.toDisc.collapse_of_notMem hy, hom]
  have s1 : ∀ z, β₁ z ≠ 0 → θ₁ z = y₁ := sup P₁ om₁ θ₁ β₁ hom₁ hθ₁ β₁0
  have s2 : ∀ z, β₂ z ≠ 0 → θ₂ z = y₁ := sup P₂ om₂ θ₂ β₂ (hom₂.trans hyy) hθ₂ β₂0
  have s0 : ∀ z, β z ≠ 0 → θ z = y₁ := by
    intro z hz
    by_cases c : z ∈ Fp
    · rw [βp z c] at hz
      rw [eqp z c]
      exact s1 z hz
    · have d := cover z c
      rw [βn z d] at hz
      rw [eqn z d]
      exact s2 z hz
  obtain ⟨p⟩ := PathConnectedSpace.joined y₁ x
  obtain ⟨μ, hμ, μ0, μ1⟩ := exists_basedMap_bump θ β p s0
  obtain ⟨μ₁, hμ₁, μ₁0, μ₁1⟩ := exists_basedMap_bump θ₁ β₁ p s1
  obtain ⟨μ₂, hμ₂, μ₂0, μ₂1⟩ := exists_basedMap_bump θ₂ β₂ p s2
  have same : ∀ (f f' g g' : C(Target n, Y)) (b b' : C(Target n, ℝ)),
      (∀ z, b z = 0 → g z = f z) → (∀ z, b z ≠ 0 → g z = p.extend (b z)) →
      (∀ z, b' z = 0 → g' z = f' z) → (∀ z, b' z ≠ 0 → g' z = p.extend (b' z)) →
      ∀ z, b z = b' z → f z = f' z → g z = g' z := by
    intro f f' g g' b b' h0 h1 h0' h1' z hb hf
    by_cases c : b z = 0
    · rw [h0 z c, h0' z (hb ▸ c), hf]
    · rw [h1 z c, h1' z (hb ▸ c), hb]
  have one : ∀ (g : C(Target n, Y)) (b : C(Target n, ℝ)),
      (∀ z, b z ≠ 0 → g z = p.extend (b z)) → ∀ z, b z = 1 → g z = x := by
    intro g b h z hz
    rw [h z (by rw [hz]; exact one_ne_zero), hz, p.extend_one]
  have m1x : ∀ z ∈ Fn, μ₁ z = x := fun z hz => one μ₁ β₁ μ₁1 z (β₁1 hz)
  have m2x : ∀ z ∈ Fp, μ₂ z = x := fun z hz => one μ₂ β₂ μ₂1 z (β₂1 hz)
  have m1 : ∀ z ∈ Fp, μ z = μ₁ z := fun z hz =>
    same θ θ₁ μ μ₁ β β₁ μ0 μ1 μ₁0 μ₁1 z (βp z hz) (eqp z hz)
  have m2 : ∀ z ∈ Fn, μ z = μ₂ z := fun z hz =>
    same θ θ₂ μ μ₂ β β₂ μ0 μ1 μ₂0 μ₂1 z (βn z hz) (eqn z hz)
  have i1 : μ₁ OnePoint.infty = x := m1x _ inftyF.1
  have i2 : μ₂ OnePoint.infty = x := m2x _ inftyF.2
  have i0 : μ OnePoint.infty = x := (m1 _ inftyF.2).trans i1
  have lo : ∀ t : Fin n → I, (t 0 : ℝ) ≤ 1 / 2 → cubeCollapse n t ∈ Fn := fun t ht w hw =>
    (cubeCollapse_half t 0 w hw).1 ht
  have hi : ∀ t : Fin n → I, 1 / 2 ≤ (t 0 : ℝ) → cubeCollapse n t ∈ Fp := fun t ht w hw =>
    (cubeCollapse_half t 0 w hw).2 ht
  have key : freeClass x θ = freeClass x θ₁ * freeClass x θ₂ := by
    rw [freeClass_eq i0 hμ, freeClass_eq i1 hμ₁, freeClass_eq i2 hμ₂]
    exact loopClass_eq_mul_of_halves (basedLoop μ i0) (basedLoop μ₁ i1) (basedLoop μ₂ i2)
      (fun t ht => ⟨m2 _ (lo t ht), m1x _ (lo t ht)⟩)
      fun t ht => ⟨m1 _ (hi t ht), m2x _ (hi t ht)⟩
  have hca : (E.collapse.comp a).Homotopic (ContinuousMap.id _) := ha
  have l0 : (g.comp (C.topMap.comp a)).Homotopic θ := by
    have h1 := (htop.trans hTΘ).comp (ContinuousMap.Homotopic.refl a)
    have e : Θ.comp a = θ.comp (E.collapse.comp a) :=
      ContinuousMap.ext fun z => (hθ (a z)).symm
    rw [e] at h1
    exact h1.trans ((ContinuousMap.Homotopic.refl θ).comp hca)
  have side : ∀ {N : OrientedHomotopySphere.{u} n} (P : PositiveDisc M) (om θ' : C(Target n, Y))
      (f : C(N.space, Y)) (b : C(Target n, N.space)),
      (∀ y, θ' (E.collapse y) = om (P.collapse y)) → om.Homotopic (f.comp b) →
      θ'.Homotopic (f.comp b) := by
    intro N P om θ' f b hθ' hom
    have h1 := (ContinuousMap.Homotopic.refl θ').comp hca.symm
    have e : θ'.comp (E.collapse.comp a) = om.comp (P.collapse.comp a) :=
      ContinuousMap.ext fun z => hθ' (a z)
    rw [e] at h1
    exact h1.trans (((ContinuousMap.Homotopic.refl om).comp (hgood.collapse_comp hn P)).trans hom)
  have l1 := side P₁ om₁ θ₁ (D₁.bottomSphere s₁) a₁ hθ₁ hom₁h
  have l2 := side P₂ om₂ θ₂ (D₂.bottomSphere s₂) a₂ hθ₂ hom₂h
  have b1 : (D₁.bottomSphere s₁).comp a₁ = g.comp (C.bottomMap₁.comp a₁) := rfl
  have b2 : (D₂.bottomSphere s₂).comp a₂ = g.comp (C.bottomMap₂.comp a₂) := rfl
  rw [freeClass_eq_of_homotopic l0, key, freeClass_eq_of_homotopic l1,
    freeClass_eq_of_homotopic l2, b1, b2]

end SumCobordism

end Novikov.HomotopySphere
