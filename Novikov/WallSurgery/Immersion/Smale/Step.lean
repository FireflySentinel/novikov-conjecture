module

public import Novikov.WallSurgery.Immersion.Smale.Sheet

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n m : ℕ}

def radialValue (H : C(Cube m × I, BoundaryData k n)) (z : Cube m × I) : 𝔼 k → 𝔼 n :=
  radial (H z).g

def radialNormal (H : C(Cube m × I, BoundaryData k n)) (z : Cube m × I) : 𝔼 k → 𝔼 n :=
  radial (H z).g'

theorem isOpen_stepSet (κ η η' : ℝ) :
    IsOpen {q : (𝔼 n × 𝔼 n) × ((𝔼 k →L[ℝ] 𝔼 n) × (𝔼 k →L[ℝ] 𝔼 n)) × (𝔼 n × 𝔼 n) |
      Turnable q.1 ∧ ‖turn q.1 - ContinuousLinearMap.id ℝ (𝔼 n)‖ < κ ∧ ‖q.1.2 - q.1.1‖ < η ∧
        ‖q.2.1.2 - q.2.1.1‖ < η ∧ ‖q.2.2.2 - q.2.2.1‖ < η'} := by
  refine isOpen_iff_mem_nhds.2 fun q ⟨h1, h2, h3, h4, h5⟩ => ?_
  have ht : ∀ᶠ r : (𝔼 n × 𝔼 n) × ((𝔼 k →L[ℝ] 𝔼 n) × (𝔼 k →L[ℝ] 𝔼 n)) × (𝔼 n × 𝔼 n) in 𝓝 q,
      Turnable r.1 := continuousAt_fst.eventually (eventually_turnable h1)
  have hc : ContinuousAt (fun r : (𝔼 n × 𝔼 n) × ((𝔼 k →L[ℝ] 𝔼 n) × (𝔼 k →L[ℝ] 𝔼 n)) ×
      (𝔼 n × 𝔼 n) => ‖turn r.1 - ContinuousLinearMap.id ℝ (𝔼 n)‖) q :=
    (((contDiffAt_turn h1).continuousAt.comp continuousAt_fst).sub continuousAt_const).norm
  have h3' : ∀ᶠ r : (𝔼 n × 𝔼 n) × ((𝔼 k →L[ℝ] 𝔼 n) × (𝔼 k →L[ℝ] 𝔼 n)) × (𝔼 n × 𝔼 n) in 𝓝 q,
      ‖r.1.2 - r.1.1‖ < η :=
    (Continuous.tendsto (by fun_prop) q).eventually_lt_const h3
  have h4' : ∀ᶠ r : (𝔼 n × 𝔼 n) × ((𝔼 k →L[ℝ] 𝔼 n) × (𝔼 k →L[ℝ] 𝔼 n)) × (𝔼 n × 𝔼 n) in 𝓝 q,
      ‖r.2.1.2 - r.2.1.1‖ < η :=
    (Continuous.tendsto (by fun_prop) q).eventually_lt_const h4
  have h5' : ∀ᶠ r : (𝔼 n × 𝔼 n) × ((𝔼 k →L[ℝ] 𝔼 n) × (𝔼 k →L[ℝ] 𝔼 n)) × (𝔼 n × 𝔼 n) in 𝓝 q,
      ‖r.2.2.2 - r.2.2.1‖ < η' :=
    (Continuous.tendsto (by fun_prop) q).eventually_lt_const h5
  filter_upwards [ht, hc.eventually_lt_const h2, h3', h4', h5'] with r a b c d e
  exact ⟨a, b, c, d, e⟩

theorem exists_stepWidth (H : C(Cube m × I, BoundaryData k n))
    (hne : ∀ z, ∀ x ∈ sphere (0 : 𝔼 k) 1, radialNormal H z x ≠ 0) {κ η η' : ℝ} (hκ : 0 < κ)
    (hη : 0 < η) (hη' : 0 < η') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v₀ v : I, (v₀ : ℝ) ≤ v → (v : ℝ) ≤ v₀ + δ → ∀ p : Cube m,
      ∀ x ∈ sphere (0 : 𝔼 k) 1,
        Turnable (radialNormal H (p, v₀) x, radialNormal H (p, v) x) ∧
        ‖turn (radialNormal H (p, v₀) x, radialNormal H (p, v) x) -
          ContinuousLinearMap.id ℝ (𝔼 n)‖ < κ ∧
        ‖radialNormal H (p, v) x - radialNormal H (p, v₀) x‖ < η ∧
        ‖fderiv ℝ (radialValue H (p, v)) x - fderiv ℝ (radialValue H (p, v₀)) x‖ < η ∧
        ‖radialValue H (p, v) x - radialValue H (p, v₀) x‖ < η' := by
  have hsph : sphere (0 : 𝔼 k) 1 ⊆ {0}ᶜ := fun x hx => sphere_ne_zero hx
  obtain ⟨hHg, hHg'⟩ := smoothFamily_boundary H.continuous
  set O := {q : (𝔼 n × 𝔼 n) × ((𝔼 k →L[ℝ] 𝔼 n) × (𝔼 k →L[ℝ] 𝔼 n)) × (𝔼 n × 𝔼 n) |
      Turnable q.1 ∧ ‖turn q.1 - ContinuousLinearMap.id ℝ (𝔼 n)‖ < κ ∧ ‖q.1.2 - q.1.1‖ < η ∧
        ‖q.2.1.2 - q.2.1.1‖ < η ∧ ‖q.2.2.2 - q.2.2.1‖ < η'} with hOdef
  have hO : IsOpen O := isOpen_stepSet κ η η'
  let Φ : I × I × Cube m × sphere (0 : 𝔼 k) 1 →
      (𝔼 n × 𝔼 n) × ((𝔼 k →L[ℝ] 𝔼 n) × (𝔼 k →L[ℝ] 𝔼 n)) × (𝔼 n × 𝔼 n) := fun q =>
    ((radialNormal H (q.2.2.1, q.1) q.2.2.2, radialNormal H (q.2.2.1, q.2.1) q.2.2.2),
      (fderiv ℝ (radialValue H (q.2.2.1, q.1)) q.2.2.2,
        fderiv ℝ (radialValue H (q.2.2.1, q.2.1)) q.2.2.2),
      (radialValue H (q.2.2.1, q.1) q.2.2.2, radialValue H (q.2.2.1, q.2.1) q.2.2.2))
  have hΦ : Continuous Φ := by
    have key : ∀ {V : Type} [TopologicalSpace V] {f : (Cube m × I) × 𝔼 k → V},
        ContinuousOn f (univ ×ˢ {0}ᶜ) →
        ∀ {a : I × I × Cube m × sphere (0 : 𝔼 k) 1 → Cube m × I}, Continuous a →
        Continuous fun q => f (a q, (q.2.2.2 : 𝔼 k)) := by
      intro V _ f hf a ha
      exact hf.comp_continuous (ha.prodMk (by fun_prop))
        fun q => ⟨mem_univ _, hsph q.2.2.2.2⟩
    have a0 : Continuous fun q : I × I × Cube m × sphere (0 : 𝔼 k) 1 => (q.2.2.1, q.1) := by
      fun_prop
    have a1 : Continuous fun q : I × I × Cube m × sphere (0 : 𝔼 k) 1 => (q.2.2.1, q.2.1) := by
      fun_prop
    exact ((key hHg'.continuousOn_eval a0).prodMk (key hHg'.continuousOn_eval a1)).prodMk
      (((key hHg.fderiv.continuousOn_eval a0).prodMk
        (key hHg.fderiv.continuousOn_eval a1)).prodMk
        ((key hHg.continuousOn_eval a0).prodMk (key hHg.continuousOn_eval a1)))
  have hdiag : ∀ (v : I) (p : Cube m) (x : sphere (0 : 𝔼 k) 1), Φ (v, v, p, x) ∈ O := by
    intro v p x
    have h0 := hne (p, v) x x.2
    refine ⟨turnable_self h0, ?_, ?_, ?_, ?_⟩
    · change ‖turn (radialNormal H (p, v) x, radialNormal H (p, v) x) -
        ContinuousLinearMap.id ℝ (𝔼 n)‖ < κ
      rwa [turn_self h0, sub_self, norm_zero]
    · change ‖radialNormal H (p, v) x - radialNormal H (p, v) x‖ < η
      rwa [sub_self, norm_zero]
    · change ‖fderiv ℝ (radialValue H (p, v)) x - fderiv ℝ (radialValue H (p, v)) x‖ < η
      rwa [sub_self, norm_zero]
    · change ‖radialValue H (p, v) x - radialValue H (p, v) x‖ < η'
      rwa [sub_self, norm_zero]
  have htube : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q ∈ (univ : Set (I × Cube m × sphere (0 : 𝔼 k) 1)),
      Φ (q.1, projIcc 0 1 zero_le_one ((q.1 : ℝ) + t), q.2.1, q.2.2) ∈ O := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
    have hc : Continuous fun z : ℝ × I × Cube m × sphere (0 : 𝔼 k) 1 =>
        Φ (z.2.1, projIcc 0 1 zero_le_one ((z.2.1 : ℝ) + z.1), z.2.2.1, z.2.2.2) :=
      hΦ.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_projIcc.comp (by fun_prop)).prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
    refine hc.continuousAt.preimage_mem_nhds (hO.mem_nhds ?_)
    change Φ (q.1, projIcc 0 1 zero_le_one ((q.1 : ℝ) + 0), q.2.1, q.2.2) ∈ O
    rw [add_zero, projIcc_val]
    exact hdiag q.1 q.2.1 q.2.2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 htube
  refine ⟨ε / 2, half_pos hε, fun v₀ v h1 h2 p x hx => ?_⟩
  set t : ℝ := (v : ℝ) - v₀ with ht
  have htb : t ∈ ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (by linarith)]
    linarith
  have h := hball t htb (v₀, p, ⟨x, hx⟩) (mem_univ _)
  have he : projIcc 0 1 zero_le_one ((v₀ : ℝ) + t) = v := by
    rw [ht, add_sub_cancel, projIcc_val]
  rw [he] at h
  exact h

theorem exists_radius {F : Cube m → 𝔼 k → 𝔼 n} (hF : SmoothFamily F (closedBall (0 : 𝔼 k) 1))
    {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') :
    ∃ t₀ : ℝ, 1 / 2 ≤ t₀ ∧ t₀ < 1 ∧ ∀ r ∈ Icc t₀ 1, ∀ p : Cube m, ∀ x ∈ sphere (0 : 𝔼 k) 1,
      ‖fderiv ℝ (F p) (r • x) x - fderiv ℝ (F p) x x‖ ≤ η ∧
      ‖r • fderiv ℝ (F p) (r • x) - fderiv ℝ (F p) x‖ ≤ η ∧
      ‖F p (r • x) - F p x‖ ≤ η' := by
  let τ : ℝ → ℝ := fun r => (projIcc 0 1 zero_le_one r : ℝ)
  have hτc : Continuous τ := continuous_subtype_val.comp continuous_projIcc
  have hτ01 : ∀ r, τ r ∈ Icc (0 : ℝ) 1 := fun r => (projIcc 0 1 zero_le_one r).2
  have hτe : ∀ r ∈ Icc (0 : ℝ) 1, τ r = r := fun r hr => by
    simp only [τ, projIcc_of_mem zero_le_one hr]
  have hdisk : ∀ x ∈ sphere (0 : 𝔼 k) 1, x ∈ closedBall (0 : 𝔼 k) 1 := fun x hx =>
    sphere_subset_closedBall hx
  have hnear : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ q ∈ (univ : Set (Cube m × sphere (0 : 𝔼 k) 1)),
      ‖fderiv ℝ (F q.1) (τ r • (q.2 : 𝔼 k)) q.2 - fderiv ℝ (F q.1) q.2 q.2‖ < η ∧
      ‖τ r • fderiv ℝ (F q.1) (τ r • (q.2 : 𝔼 k)) - fderiv ℝ (F q.1) q.2‖ < η ∧
      ‖F q.1 (τ r • (q.2 : 𝔼 k)) - F q.1 q.2‖ < η' := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
    have hmemd : ∀ z : ℝ × Cube m × sphere (0 : 𝔼 k) 1,
        τ z.1 • (z.2.2 : 𝔼 k) ∈ closedBall (0 : 𝔼 k) 1 := fun z => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hτ01 _).1,
        mem_sphere_zero_iff_norm.1 z.2.2.2, mul_one]
      exact (hτ01 _).2
    have hp : Continuous fun z : ℝ × Cube m × sphere (0 : 𝔼 k) 1 =>
        (z.2.1, τ z.1 • (z.2.2 : 𝔼 k)) := by fun_prop
    have hp1 : Continuous fun z : ℝ × Cube m × sphere (0 : 𝔼 k) 1 =>
        (z.2.1, (z.2.2 : 𝔼 k)) := by fun_prop
    have hD := hF.fderiv.continuousOn_eval.comp_continuous hp fun z => ⟨mem_univ _, hmemd z⟩
    have hD1 := hF.fderiv.continuousOn_eval.comp_continuous hp1
      fun z => ⟨mem_univ _, hdisk _ z.2.2.2⟩
    have hV := hF.continuousOn_eval.comp_continuous hp fun z => ⟨mem_univ _, hmemd z⟩
    have hV1 := hF.continuousOn_eval.comp_continuous hp1 fun z => ⟨mem_univ _, hdisk _ z.2.2.2⟩
    have hx : Continuous fun z : ℝ × Cube m × sphere (0 : 𝔼 k) 1 => (z.2.2 : 𝔼 k) := by
      fun_prop
    have h1 := ((hD.clm_apply hx).sub (hD1.clm_apply hx)).norm
    have h2 := (((hτc.comp continuous_fst).smul hD).sub hD1).norm
    have h3 := (hV.sub hV1).norm
    have hτ1 : τ 1 = 1 := hτe 1 (right_mem_Icc.2 zero_le_one)
    refine (h1.continuousAt.eventually_lt_const ?_).and
      ((h2.continuousAt.eventually_lt_const ?_).and (h3.continuousAt.eventually_lt_const ?_))
    · simpa only [Pi.sub_apply, comp_apply, hτ1, one_smul, sub_self, norm_zero] using hη
    · simpa only [Pi.sub_apply, comp_apply, Pi.smul_apply', hτ1, one_smul, sub_self,
        norm_zero] using hη
    · simpa only [Pi.sub_apply, comp_apply, hτ1, one_smul, sub_self, norm_zero] using hη'
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  have h0 : (1 : ℝ) / 2 ≤ max (1 / 2) (1 - ρ / 2) := le_max_left _ _
  refine ⟨max (1 / 2) (1 - ρ / 2), h0, max_lt (by norm_num) (by linarith),
    fun r hr p x hx => ?_⟩
  have hr0 : 0 ≤ r := le_trans (by linarith) hr.1
  have hrb : r ∈ ball (1 : ℝ) ρ := by
    rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
    linarith [le_max_right (1 / 2 : ℝ) (1 - ρ / 2), hr.1]
  have h := hρball r hrb (p, ⟨x, hx⟩) (mem_univ _)
  rw [hτe r ⟨hr0, hr.2⟩] at h
  exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem smoothFamily_sheet {Z : Type*} [TopologicalSpace Z] {F : Z → 𝔼 k → 𝔼 n}
    {T : Z → 𝔼 k → 𝔼 n →L[ℝ] 𝔼 n} {Δ U : Z → 𝔼 k → 𝔼 n} {t₀ : ℝ} {M : Z → ℝ}
    {s : Set (𝔼 k)} (hs : s ⊆ {0}ᶜ) (hF : SmoothFamily F s)
    (hFr : SmoothFamily (fun z => F z ∘ retraction) s) (hT : SmoothFamily T s)
    (hΔ : SmoothFamily Δ s) (hU : SmoothFamily U s) (hM : Continuous M) :
    SmoothFamily (fun z => sheet (F z) (T z) (Δ z) (U z) t₀ (M z)) s := by
  have hnorm : SmoothFamily (fun (_ : Z) (y : 𝔼 k) => ‖y‖) s :=
    SmoothFamily.of_contDiffAt fun y hy => contDiffAt_norm ℝ (hs hy)
  have hα : SmoothFamily (fun (_ : Z) (y : 𝔼 k) => cutoffAlpha t₀ ‖y‖) s :=
    hnorm.map (t := univ) (fun _ _ => contDiff_cutoffAlpha.contDiffAt) fun _ => mapsTo_univ _ _
  have hβ : SmoothFamily (fun (_ : Z) (y : 𝔼 k) => cutoffBeta t₀ ‖y‖) s :=
    hnorm.map (t := univ) (fun _ _ => contDiff_cutoffBeta.contDiffAt) fun _ => mapsTo_univ _ _
  have hW := hF.sub hFr
  have hV := ((hT.clm_apply hW).sub hW).add hΔ
  exact (hF.add (hα.smul hV)).add ((hβ.mul (SmoothFamily.param hM)).smul hU)

theorem exists_covering_step (H : C(Cube m × I, BoundaryData k n))
    {u : Cube m × I → 𝔼 k → 𝔼 n} (hu : SmoothFamily u (sphere (0 : 𝔼 k) 1))
    (hu1 : ∀ z, ∀ x ∈ sphere (0 : 𝔼 k) 1, ‖u z x‖ = 1)
    (hu0 : ∀ z, ∀ x ∈ sphere (0 : 𝔼 k) 1, ∀ w,
      inner ℝ (u z x) (framing (H z) x w) = (0 : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v₀ : I) (g : C(Cube m, DiskImm k n)),
      (∀ p, boundaryMap k n (g p) = H (p, v₀)) → ∃ G : C(Cube m × I, DiskImm k n),
        (∀ p v, v ≤ v₀ → G (p, v) = g p) ∧
        ∀ p (v : I), v₀ ≤ v → (v : ℝ) ≤ v₀ + δ → boundaryMap k n (G (p, v)) = H (p, v) := by
  have hsph : sphere (0 : 𝔼 k) 1 ⊆ {0}ᶜ := fun x hx => sphere_ne_zero hx
  obtain ⟨hHg, hHg'⟩ := smoothFamily_boundary H.continuous
  obtain ⟨c, hc0, hcle⟩ := exists_le_framing H.continuous
  let U : Cube m × I → 𝔼 k → 𝔼 n := fun z => u z ∘ retraction
  have hretm : MapsTo (retraction : 𝔼 k → 𝔼 k) {0}ᶜ (sphere (0 : 𝔼 k) 1) := fun y hy =>
    mem_sphere_zero_iff_norm.2 (norm_retraction hy)
  have hU : SmoothFamily U {0}ᶜ := hu.comp smoothFamily_retraction fun _ => hretm
  have hcompact : IsCompact ((univ : Set (Cube m × I)) ×ˢ sphere (0 : 𝔼 k) 1) :=
    isCompact_univ.prod (isCompact_sphere _ _)
  have hsub : (univ : Set (Cube m × I)) ×ˢ sphere (0 : 𝔼 k) 1 ⊆ univ ×ˢ {0}ᶜ :=
    prod_mono_right hsph
  obtain ⟨K, hK⟩ := hcompact.exists_bound_of_continuousOn (hHg'.continuousOn_eval.mono hsub)
  obtain ⟨Cu, hCu⟩ := hcompact.exists_bound_of_continuousOn
    (hU.fderiv.continuousOn_eval.mono hsub)
  set K' := max K 0 with hK'
  set Cu' := max Cu 0 with hCu'
  have hK0 : 0 ≤ K' := le_max_right _ _
  have hCu0 : 0 ≤ Cu' := le_max_right _ _
  set η : ℝ := c / 100 with hη
  set κ : ℝ := min (c / (100 * (K' + c + 1))) (1 / 100) with hκ
  set η' : ℝ := c / (2000 * (Cu' + 1)) with hη'
  have hη0 : 0 < η := by positivity
  have hκ0 : 0 < κ := lt_min (by positivity) (by norm_num)
  have hη'0 : 0 < η' := by positivity
  have hturnable : ∀ (z : Cube m × I), ∀ x ∈ sphere (0 : 𝔼 k) 1, radialNormal H z x ≠ 0 := by
    intro z x hx h
    have h1 := hcle z x hx x
    rw [framing_apply_self _ hx, mem_sphere_zero_iff_norm.1 hx, mul_one] at h1
    change radial (H z).g' x = 0 at h
    rw [h, norm_zero] at h1
    linarith
  obtain ⟨δ, hδ, hwidth⟩ := exists_stepWidth H hturnable hκ0 hη0 hη'0
  refine ⟨δ, hδ, fun v₀ g hg => ?_⟩
  let F : Cube m → 𝔼 k → 𝔼 n := fun p => (g p).ext
  have hFs : ∀ p, ContDiff ℝ ∞ (F p) := fun p => (g p).contDiff_ext
  have hF : SmoothFamily F (closedBall (0 : 𝔼 k) 1) := smoothFamily_ext g.continuous
  let cl : I → I := fun v =>
    projIcc 0 1 zero_le_one (max (v₀ : ℝ) (min (v : ℝ) ((v₀ : ℝ) + δ)))
  have hcl : Continuous cl := continuous_projIcc.comp (by fun_prop)
  have hclv : ∀ v : I, (cl v : ℝ) = max (v₀ : ℝ) (min (v : ℝ) ((v₀ : ℝ) + δ)) := by
    intro v
    have h1 : max (v₀ : ℝ) (min (v : ℝ) ((v₀ : ℝ) + δ)) ∈ Icc (0 : ℝ) 1 :=
      ⟨v₀.2.1.trans (le_max_left _ _), max_le v₀.2.2 ((min_le_left _ _).trans v.2.2)⟩
    simp only [cl, projIcc_of_mem zero_le_one h1]
  have hclle : ∀ v : I, v ≤ v₀ → cl v = v₀ := by
    intro v hv
    have hv' : (v : ℝ) ≤ v₀ := hv
    refine Subtype.ext ?_
    rw [hclv, max_eq_left ((min_le_left _ _).trans hv')]
  have hclmid : ∀ v : I, v₀ ≤ v → (v : ℝ) ≤ v₀ + δ → cl v = v := by
    intro v h1 h2
    have h1' : (v₀ : ℝ) ≤ v := h1
    refine Subtype.ext ?_
    rw [hclv, min_eq_left h2, max_eq_right h1']
  have hO' : ∀ (v : I) (p : Cube m), ∀ x ∈ sphere (0 : 𝔼 k) 1,
      Turnable (radialNormal H (p, v₀) x, radialNormal H (p, cl v) x) ∧
      ‖turn (radialNormal H (p, v₀) x, radialNormal H (p, cl v) x) -
        ContinuousLinearMap.id ℝ (𝔼 n)‖ < κ ∧
      ‖radialNormal H (p, cl v) x - radialNormal H (p, v₀) x‖ < η ∧
      ‖fderiv ℝ (radialValue H (p, cl v)) x - fderiv ℝ (radialValue H (p, v₀)) x‖ < η ∧
      ‖radialValue H (p, cl v) x - radialValue H (p, v₀) x‖ < η' := by
    intro v p x hx
    refine hwidth v₀ (cl v) ?_ ?_ p x hx
    · rw [hclv]
      exact le_max_left _ _
    · rw [hclv]
      exact max_le (by linarith) (min_le_right _ _)
  let idx : Cube m × I → Cube m × I := fun z => (z.1, cl z.2)
  let base : Cube m × I → Cube m × I := fun z => (z.1, v₀)
  have hidx : Continuous idx := continuous_fst.prodMk (hcl.comp continuous_snd)
  have hbase : Continuous base := continuous_fst.prodMk continuous_const
  let T : Cube m × I → 𝔼 k → 𝔼 n →L[ℝ] 𝔼 n := fun z y =>
    turn (radialNormal H (base z) y, radialNormal H (idx z) y)
  let Δ : Cube m × I → 𝔼 k → 𝔼 n := fun z y =>
    radialValue H (idx z) y - radialValue H (base z) y
  have hmem : ∀ (z : Cube m × I), ∀ y ≠ (0 : 𝔼 k),
      Turnable (radialNormal H (base z) y, radialNormal H (idx z) y) := by
    intro z y hy
    have h := (hO' z.2 z.1 (retraction y) (hretm hy)).1
    change Turnable (radial (H (base z)).g' (retraction y),
      radial (H (idx z)).g' (retraction y)) at h
    rwa [radial_retraction _ hy, radial_retraction _ hy] at h
  have hT : SmoothFamily T {0}ᶜ :=
    ((hHg'.reindex hbase).prodMk (hHg'.reindex hidx)).map (t := {q | Turnable q})
      (fun _ h => contDiffAt_turn h) fun z y hy => hmem z y hy
  have hΔ : SmoothFamily Δ {0}ᶜ := (hHg.reindex hidx).sub (hHg.reindex hbase)
  have hUi : SmoothFamily (fun z => U (idx z)) {0}ᶜ := hU.reindex hidx
  let Dif : I → C(Cube m × sphere (0 : 𝔼 k) 1, 𝔼 n) := fun v =>
    ⟨fun q => Δ (q.1, v) q.2, by
      exact (hΔ.continuousOn_eval.comp_continuous (f := fun q : Cube m × sphere (0 : 𝔼 k) 1 =>
        ((q.1, v), (q.2 : 𝔼 k))) (by fun_prop) fun q => ⟨mem_univ _, hsph q.2.2⟩)⟩
  have hDif : Continuous Dif := by
    refine ContinuousMap.continuous_of_continuous_uncurry Dif ?_
    exact hΔ.continuousOn_eval.comp_continuous
      (f := fun q : I × Cube m × sphere (0 : 𝔼 k) 1 => ((q.2.1, q.1), (q.2.2 : 𝔼 k)))
      (by fun_prop) fun q => ⟨mem_univ _, hsph q.2.2.2⟩
  let M : Cube m × I → ℝ := fun z => ‖Dif z.2‖
  have hM : Continuous M := (hDif.comp continuous_snd).norm
  have hΔM : ∀ (z : Cube m × I), ∀ x ∈ sphere (0 : 𝔼 k) 1, ‖Δ z x‖ ≤ M z := fun z x hx =>
    (Dif z.2).norm_coe_le_norm (z.1, ⟨x, hx⟩)
  have hMle : ∀ z, M z ≤ η' := by
    intro z
    refine (ContinuousMap.norm_le _ hη'0.le).2 fun q => ?_
    exact (hO' z.2 q.1 q.2 q.2.2).2.2.2.2.le
  obtain ⟨CE, hCE⟩ := hcompact.exists_bound_of_continuousOn
    (hT.fderiv.continuousOn_eval.mono hsub)
  set CE' := max CE 0 with hCE'
  have hCE0 : 0 ≤ CE' := le_max_right _ _
  have hdisk : ∀ x ∈ sphere (0 : 𝔼 k) 1, x ∈ closedBall (0 : 𝔼 k) 1 := fun x hx =>
    sphere_subset_closedBall hx
  have hη1 : 0 < η / (CE' + 1) := by positivity
  obtain ⟨t₀, ht₀h, ht₀, htube⟩ := exists_radius (F := F) hF hη0 hη1
  let G : Cube m × I → 𝔼 k → 𝔼 n := fun z =>
    sheet (F z.1) (T z) (Δ z) (U (idx z)) t₀ (M z)
  have hFfst : SmoothFamily (fun z : Cube m × I => F z.1) (closedBall (0 : 𝔼 k) 1) :=
    hF.reindex (φ := fun z : Cube m × I => z.1) continuous_fst
  have hGF : ∀ z, ∀ y : 𝔼 k, ‖y‖ < t₀ → G z =ᶠ[𝓝 y] F z.1 := by
    intro z y hy
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with x hx
    exact sheet_of_le ht₀ (le_of_lt hx)
  have hGs : ∀ z, ContDiff ℝ ∞ (G z) := by
    intro z
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : ‖y‖ < 1 / 2
    · exact (hFs z.1).contDiffAt.congr_of_eventuallyEq (hGF z y (lt_of_lt_of_le hy ht₀h))
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have h : SmoothFamily (fun _ : Unit => G z) {0}ᶜ :=
      smoothFamily_sheet (F := fun _ : Unit => F z.1) (T := fun _ => T z) (Δ := fun _ => Δ z)
        (U := fun _ => U (idx z)) (M := fun _ => M z) Subset.rfl
        (SmoothFamily.of_contDiff (hFs z.1))
        (SmoothFamily.of_contDiffAt fun x hx =>
          (hFs z.1).contDiffAt.comp x (contDiffAt_retraction hx))
        (hT.reindex (φ := fun _ : Unit => z) continuous_const)
        (hΔ.reindex (φ := fun _ : Unit => z) continuous_const)
        (hUi.reindex (φ := fun _ : Unit => z) continuous_const) continuous_const
    exact h.contDiffAt () y hy0
  have hGfam : SmoothFamily G (closedBall (0 : 𝔼 k) 1) := by
    set A : Set (𝔼 k) := closedBall 0 1 \ ball 0 (1 / 4) with hA
    have hAc : IsClosed A := isClosed_closedBall.sdiff isOpen_ball
    have hA0 : A ⊆ {0}ᶜ := by
      rintro y ⟨-, hy⟩ rfl
      exact hy (mem_ball_self (by norm_num))
    have hA1 : A ⊆ closedBall (0 : 𝔼 k) 1 := sdiff_subset
    have h1 : SmoothFamily G (closedBall (0 : 𝔼 k) (1 / 4)) :=
      (hFfst.mono (closedBall_subset_closedBall (by norm_num))).congr fun z y hy =>
        hGF z y (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hy)
          (lt_of_lt_of_le (by norm_num) ht₀h))
    have h2 : SmoothFamily G A :=
      smoothFamily_sheet hA0 (hFfst.mono hA1)
        (hFfst.comp (smoothFamily_retraction.mono hA0) fun _ y hy => hdisk _ (hretm (hA0 hy)))
        (hT.mono hA0) (hΔ.mono hA0) (hUi.mono hA0) hM
    refine (h1.union h2 isClosed_closedBall hAc).mono fun y hy => ?_
    by_cases h : y ∈ ball (0 : 𝔼 k) (1 / 4)
    · exact Or.inl (ball_subset_closedBall h)
    · exact Or.inr ⟨hy, h⟩
  have hTh : ∀ z, ∀ y ≠ (0 : 𝔼 k), T z y = T z (retraction y) := fun z y hy => by
    simp only [T, radialNormal, radial_retraction _ hy]
  have hΔh : ∀ z, ∀ y ≠ (0 : 𝔼 k), Δ z y = Δ z (retraction y) := fun z y hy => by
    simp only [Δ, radialValue, radial_retraction _ hy]
  have hUh : ∀ z, ∀ y ≠ (0 : 𝔼 k), U z y = U z (retraction y) := fun z y hy => by
    simp only [U, comp_apply, retraction_of_mem (hretm hy)]
  have hsphere : ∀ (z : Cube m × I), ∀ x ∈ sphere (0 : 𝔼 k) 1,
      Turnable (radialNormal H (base z) x, radialNormal H (idx z) x) ∧
      ‖T z x - ContinuousLinearMap.id ℝ (𝔼 n)‖ < κ ∧
      ‖radialNormal H (idx z) x - radialNormal H (base z) x‖ < η ∧
      ‖fderiv ℝ (radialValue H (idx z)) x - fderiv ℝ (radialValue H (base z)) x‖ < η := by
    intro z x hx
    obtain ⟨h1, h2, h3, h4, -⟩ := hO' z.2 z.1 x hx
    exact ⟨h1, h2, h3, h4⟩
  have ha0 : ∀ (z : Cube m × I), ∀ x ∈ sphere (0 : 𝔼 k) 1,
      radialNormal H (base z) x = fderiv ℝ (F z.1) x x := fun z x hx =>
    lift_normal (hg z.1) hx
  have hinj : ∀ z, ∀ y ∈ closedBall (0 : 𝔼 k) 1, Injective (fderiv ℝ (G z) y) := by
    intro z y hy
    by_cases hyt : ‖y‖ < t₀
    · rw [(hGF z y hyt).fderiv_eq]
      exact (g z.1).injective_fderiv_ext hy
    set r : ℝ := ‖y‖ with hr
    have hrI : r ∈ Icc t₀ 1 := ⟨not_lt.1 hyt, mem_closedBall_zero_iff.1 hy⟩
    have hr0 : 0 < r := lt_of_lt_of_le (by linarith) hrI.1
    have hy0 : y ≠ 0 := norm_pos_iff.1 hr0
    set x : 𝔼 k := retraction y with hxd
    have hx : x ∈ sphere (0 : 𝔼 k) 1 := hretm hy0
    have hyx : y = r • x := by
      rw [hxd, retraction, ← hr, smul_inv_smul₀ hr0.ne']
    obtain ⟨hturn, hTκ, hva, hvD⟩ := hsphere z x hx
    have ha₀ := ha0 z x hx
    have hxx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have hUx : U (idx z) x = u (idx z) x := by
      simp only [U, comp_apply, retraction_of_mem hx]
    have hκK : κ * (K' + η) ≤ η := by
      have h1 : K' + η ≤ K' + c + 1 := by
        rw [hη]
        linarith
      refine (mul_le_mul (min_le_left _ _) h1 (by positivity) (by positivity)).trans_eq ?_
      rw [hη]
      field_simp
    have h₁ : DifferentiableAt ℝ (radialValue H (idx z)) x :=
      differentiableAt_radial_g _ (sphere_ne_zero hx)
    have h₀ : DifferentiableAt ℝ (radialValue H (base z)) x :=
      differentiableAt_radial_g _ (sphere_ne_zero hx)
    have hDΔ : ∀ w, fderiv ℝ (Δ z) x w =
        fderiv ℝ (radialValue H (idx z)) x w - fderiv ℝ (radialValue H (base z)) x w := by
      intro w
      have h : HasFDerivAt (Δ z) (fderiv ℝ (radialValue H (idx z)) x -
          fderiv ℝ (radialValue H (base z)) x) x := h₁.hasFDerivAt.sub h₀.hasFDerivAt
      rw [h.fderiv, sub_apply]
    rw [hyx]
    refine injective_fderiv_sheet (c := c) (η := η) (κ := κ) (K := K') (CE := CE') (Cu := Cu')
      (a₁ := radialNormal H (idx z) x) (D₀ := fderiv ℝ (radialValue H (base z)) x)
      (D₁ := fderiv ℝ (radialValue H (idx z)) x)
      ((hFs z.1).differentiable (by simp)) (hTh z) (hΔh z) (hUh (idx z))
      (fun v hv => (hT.contDiffAt z v hv).differentiableAt (by simp))
      (fun v hv => (hΔ.contDiffAt z v hv).differentiableAt (by simp))
      (fun v hv => (hUi.contDiffAt z v hv).differentiableAt (by simp))
      ((hGs z).differentiable (by simp)) hx ht₀ ht₀h hrI hc0 hη hκ0.le (min_le_right _ _) hκK
      hK0 hCE0 hCu0 ?_ ?_ ?_ hvD.le ?_ ?_ hDΔ ?_ ?_ ?_ ?_ ?_ (norm_nonneg _ : 0 ≤ M z)
      (hMle z) (hΔM z x hx) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [← ha₀]
      exact turn_apply_left hturn
    · intro v
      have h := (T z x - ContinuousLinearMap.id ℝ (𝔼 n)).le_of_opNorm_le hTκ.le v
      rwa [sub_apply, ContinuousLinearMap.id_apply] at h
    · rw [← ha₀]
      exact hva.le
    · rw [← ha₀]
      exact (hK ((z.1, v₀), x) ⟨mem_univ _, hx⟩).trans (le_max_left _ _)
    · exact fun w hw => lift_tangent (hg z.1) hx hw
    · exact fun s hs => (htube s ⟨hrI.1.trans hs.1, hs.2⟩ z.1 x hx).1
    · exact (htube r hrI z.1 x hx).2.1
    · exact (htube r hrI z.1 x hx).2.2
    · exact (hCE (z, x) ⟨mem_univ _, hx⟩).trans (le_max_left _ _)
    · exact (hCu (idx z, x) ⟨mem_univ _, hx⟩).trans (le_max_left _ _)
    · rw [hUx]
      exact hu1 _ x hx
    · have h := hu0 (idx z) x hx x
      rw [framing_apply_self _ hx, ← hUx] at h
      exact h
    · intro w hw
      have h := hu0 (idx z) x hx w
      rw [framing_apply_orthogonal _ hw, ← hUx] at h
      exact h
    · have h := hcle (idx z) x hx x
      rwa [framing_apply_self _ hx, hxx, mul_one] at h
    · intro w _ hxw s
      have h := hcle (idx z) x hx (x - s • w)
      rw [map_sub, map_smul, framing_apply_self _ hx, framing_apply_orthogonal _ hxw] at h
      refine le_trans (le_mul_of_one_le_right hc0.le ?_) h
      have h1 := real_inner_le_norm x (x - s • w)
      rwa [inner_sub_right, real_inner_smul_right, hxw, mul_zero, sub_zero,
        inner_self_sphere hx, hxx, one_mul] at h1
    · intro w hw hxw s
      have h := hcle (idx z) x hx (w - s • x)
      rw [map_sub, map_smul, framing_apply_self _ hx, framing_apply_orthogonal _ hxw] at h
      refine le_trans (le_mul_of_one_le_right hc0.le ?_) h
      have h1 := real_inner_le_norm w (w - s • x)
      rwa [inner_sub_right, real_inner_smul_right, real_inner_comm x w, hxw, mul_zero, sub_zero,
        real_inner_self_eq_norm_sq, hw, one_pow, one_mul] at h1
  let G' : Cube m × I → DiskImm k n := fun z =>
    ⟨fun x => G z x, G z, hGs z, fun _ => rfl, hinj z⟩
  have hG' : Continuous G' := continuous_diskImm hGfam hGs fun _ _ => rfl
  have hbdry : ∀ z, boundaryMap k n (G' z) = H (idx z) := by
    intro z
    refine BoundaryData.eq_of_eq (funext fun x => ?_) (funext fun x => ?_)
    · change G z x = (H (idx z)).g x
      have h := sheet_smul (F := F z.1) (t₀ := t₀) (M := M z) (hTh z) (hΔh z) (hUh (idx z)) x.2
        one_pos
      rw [one_smul] at h
      change G z x = _ at h
      rw [h, cutoffAlpha_one ht₀, cutoffBeta_one ht₀, sub_self, map_zero, sub_zero, zero_add,
        one_smul, zero_mul, zero_smul, add_zero, ← radial_apply (H (idx z)).g x]
      have h0 : radialValue H (base z) x = F z.1 x := lift_value (hg z.1) x.2
      change F z.1 x + (radialValue H (idx z) x - radialValue H (base z) x) =
        radialValue H (idx z) x
      rw [h0, add_sub_cancel]
    · change (G' z).deriv ⟨x, sphere_subset_closedBall x.2⟩ x = (H (idx z)).g' x
      rw [(G' z).deriv_eq_fderiv (hGs z) (fun _ => rfl), ← radial_apply (H (idx z)).g' x]
      have h := fderiv_sheet_radial (t₀ := t₀) (M := M z) ((hFs z.1).differentiable (by simp))
        (hTh z) (hΔh z) (hUh (idx z)) ((hGs z).differentiable (by simp)) x.2 one_pos
      rw [one_smul] at h
      change fderiv ℝ (G z) x x = _ at h
      rw [h, cutoffAlpha_one ht₀, deriv_cutoffAlpha_one ht₀, deriv_cutoffBeta_one ht₀, sub_self,
        one_smul, zero_smul, add_zero, zero_mul, zero_smul, add_zero, ← ha0 z x x.2,
        add_sub_cancel]
      exact turn_apply_left (hsphere z x x.2).1
  refine ⟨⟨G', hG'⟩, fun p v hv => ?_, fun p v h1 h2 => ?_⟩
  · refine DiskImm.eq_of_apply fun x => ?_
    change G (p, v) x = g p x
    rw [← (g p).ext_apply x]
    change sheet (F p) (T (p, v)) (Δ (p, v)) (U (idx (p, v))) t₀ (M (p, v)) x = F p x
    have hib : idx (p, v) = base (p, v) := by simp only [idx, base, hclle v hv]
    have hΔ0 : ∀ (p' : Cube m) (y : 𝔼 k), Δ (p', v) y = 0 := fun p' y => by
      have : idx (p', v) = base (p', v) := by simp only [idx, base, hclle v hv]
      simp only [Δ, this, sub_self]
    have hM0 : M (p, v) = 0 := by
      have : Dif v = 0 := by
        ext1 q
        exact hΔ0 q.1 q.2
      simp only [M, this, norm_zero]
    by_cases hx : (x : 𝔼 k) = 0
    · exact sheet_of_le ht₀ (by rw [hx, norm_zero]; linarith)
    have hT1 : T (p, v) x = ContinuousLinearMap.id ℝ (𝔼 n) := by
      simp only [T, hib]
      exact turn_self (hmem (base (p, v)) x hx).1
    rw [sheet, hT1, hΔ0, hM0, ContinuousLinearMap.id_apply, sub_self, zero_add, smul_zero,
      add_zero, mul_zero, zero_smul, add_zero]
  · change boundaryMap k n (G' (p, v)) = H (p, v)
    rw [hbdry]
    simp only [idx, hclmid v h1 h2]

end Novikov.WallSurgery.Smale
