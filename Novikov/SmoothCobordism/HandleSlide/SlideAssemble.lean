module

public import Novikov.SmoothCobordism.HandleSlide.SlideModel
public import Novikov.SmoothCobordism.HandleSlide.SlideAssemblePaths
public import Novikov.SmoothCobordism.HandleSlide.SlideDegree
public import Novikov.SmoothCobordism.HandleSlide.Finger
public import Novikov.SmoothCobordism.SphereSum.Model

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Slide.Inverse Whitney
  HandleHomology Novikov.Fibering SphereSum

universe u

theorem exists_radial_extension {q : ℕ} (φ : C(HandleSphere (q + 3), HandleSphere (q + 3))) :
    ∃ Φ : C(Disc (q + 3), EuclideanSpace ℝ (Fin (q + 3))),
      (∀ θ, Φ (sphereIncl _ θ) = (φ θ : EuclideanSpace ℝ (Fin (q + 3)))) ∧
      ∀ x, ‖Φ x‖ = ‖x.1‖ := by
  have θ₀ : HandleSphere (q + 3) := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by
    rw [PiLp.norm_single, norm_one])⟩
  set F : Disc (q + 3) → EuclideanSpace ℝ (Fin (q + 3)) := fun x =>
    ‖x.1‖ • (φ (collarDirection θ₀ x) : EuclideanSpace ℝ (Fin (q + 3))) with hF
  have hn : ∀ x, ‖F x‖ = ‖x.1‖ := fun x => by
    change ‖‖x.1‖ • (φ (collarDirection θ₀ x)).1‖ = _
    rw [norm_smul, norm_norm, norm_sphere_point, mul_one]
  have hc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x.1 = 0
    · have h0 : F x = 0 := by rw [← norm_eq_zero, hn, hx, norm_zero]
      refine (tendsto_zero_iff_norm_tendsto_zero.2 ?_).trans_eq (by rw [h0])
      have h : Tendsto (fun y : Disc (q + 3) => ‖y.1‖) (𝓝 x) (𝓝 0) := by
        have := (continuous_subtype_val.norm.tendsto x : Tendsto
          (fun y : Disc (q + 3) => ‖y.1‖) (𝓝 x) (𝓝 ‖x.1‖))
        rwa [hx, norm_zero] at this
      exact h.congr fun y => (hn y).symm
    · have ho : IsOpen {z : Disc (q + 3) | z.1 ≠ 0} :=
        isOpen_ne_fun continuous_subtype_val continuous_const
      have h : ContinuousOn F {z : Disc (q + 3) | z.1 ≠ 0} :=
        continuous_subtype_val.norm.continuousOn.smul
          (continuous_subtype_val.comp_continuousOn
            (φ.continuous.comp_continuousOn (continuousOn_collarDirection θ₀)))
      exact h.continuousAt (ho.mem_nhds hx)
  refine ⟨⟨F, hc⟩, fun θ => ?_, hn⟩
  change ‖(sphereIncl (q + 3) θ).1‖ • (φ (collarDirection θ₀ (sphereIncl _ θ))).1 = (φ θ).1
  have h1 : ‖(sphereIncl (q + 3) θ).1‖ = 1 := norm_sphere_point θ
  have e : collarDirection θ₀ (sphereIncl _ θ) = θ :=
    collarDirection_smul θ₀ θ _ one_pos (one_smul ℝ _).symm
  rw [h1, e, one_smul]

theorem bdryDir_eq_zero {p : ℕ} {z : EuclideanSpace ℝ (Fin p)} (h : bdryDir z = bdryDir 0) :
    z = 0 := by
  have h' := congrArg tail h
  unfold bdryDir at h'
  rw [tail_cons, tail_cons, smul_zero] at h'
  have h0 : (2 : ℝ) / (1 + ‖z‖ ^ 2) ≠ 0 := by positivity
  exact (smul_eq_zero.1 h').resolve_left h0

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem sphereDet_congr_of_eventuallyEq {p : ℕ} {H G : HandleSphere (p + 3) → HandleSphere (p + 3)}
    {θ : HandleSphere (p + 3)} (h : H =ᶠ[𝓝 θ] G) : sphereDet H θ = sphereDet G θ := by
  unfold sphereDet
  rw [h.mfderiv_eq]
  rfl

theorem exists_slide_coreMap_of_model [ConnectedSpace c.total] (m : Marking ξ q s α β x)
    (η : f.GradientLikeField) {i j : Fin α} (D : ModelDisc ξ (m.high j) (q + 3))
    (hDv : m.value < f (m.high j) - D.radius ^ 2) (hD1 : f (m.high j) + D.radius ^ 2 < 1)
    {w w' : ℝ} (hw : w = f (m.high j) + D.radius ^ 2) (hww' : w < w') (hw'1 : w' < 1)
    (hreg : ∀ p ∈ f.criticalPoints, f p ∉ Icc w w')
    (hvreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value) (hfi : w' < f (m.high i))
    (hbelow : ∀ z ∈ f.criticalPoints, Rearrange.Link ξ z (m.high j) → f z < m.value)
    {e : EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))} (he : ‖e‖ = 1) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρr : ρ < D.radius / 5)
    (φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3))
    (R : EuclideanSpace ℝ (Fin (q + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 3)))
    (σt : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)))
    (G : ℝ → HandleSphere (q + 3) → m.level.manifold)
    (y : ℝ → EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))) (μ : ℝ) (hGc : Continuous (uncurry G))
    (hG0 : G 0 = m.sphere j) (hyc : Continuous y) (hy0 : y 0 = 0) (hyμ : y μ = ρ • e)
    {δ : ℝ} (hδr : δ ≤ D.radius) (h5ρ : 5 * ρ ≤ δ) (hyb : ∀ t ∈ Icc (0 : ℝ) 1, ‖y (t * μ)‖ ≤ δ)
    (hGpt : ∀ t θ, pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (y t) ∈
        Level.hitSet ξ m.value ∧ m.level.incl (G t θ) =
          Level.hitPoint ξ m.value (pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (y t)))
    (htube : ∀ z : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))), ‖z‖ ≤ δ →
      ∀ u : EuclideanSpace ℝ (Fin (q + 3)), ‖u‖ = 1 → pushOffPoint D u z ∈ Level.hitSet ξ m.value)
    (L : f.Level w) (iso : Isotopy L.manifold L.manifold)
    (hiso0 : iso.slice 0 = Homeomorph.refl L.manifold)
    (τ : ℝ → unitInterval) (hτ : Continuous τ) (hτ0 : τ 0 = 0) (hτ1 : τ (w' - w) = 1)
    (htr : ∀ y : L.manifold, ∀ t ∈ Icc 0 (w' - w), L.incl y ∈ Level.hitSet η (w + t) ∧
      L.incl ((iso.slice (τ t)).symm y) ∈ Level.hitSet ξ (w + t) ∧
      Level.hitPoint η (w + t) (L.incl y) =
        Level.hitPoint ξ (w + t) (L.incl ((iso.slice (τ t)).symm y)))
    (heqlo : ∀ z, f z ≤ w → ξ.toFun z = η.toFun z)
    (heqhi : ∀ z, w' ≤ f z → ξ.toFun z = η.toFun z)
    (hLη : L.incl ⁻¹' η.leftHandSet (m.high i) =
      iso.slice 1 '' (L.incl ⁻¹' ξ.leftHandSet (m.high i)))
    (S0 : C(HandleSphere (q + 3), L.manifold))
    (hS0 : ∀ θ, L.incl (S0 θ) = levelPush ξ w (m.level.incl (m.sphere i θ)))
    (S' : C(HandleSphere (q + 3), m.level.manifold))
    (hS'1 : ∀ θ, L.incl (iso.slice 1 (S0 θ)) ∈ levelDomain ξ m.value)
    (hS' : ∀ θ, m.level.incl (S' θ) = levelPush ξ m.value (L.incl (iso.slice 1 (S0 θ))))
    (θ₀ : HandleSphere (q + 3)) {r K : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hK : 4 ≤ K)
    (γ : ℝ → ℝ) (hγ : Continuous γ) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = 1)
    (P : SphereSum.Model (q + 2) (s + 2) → SphereSum.Model (q + 2) (s + 2)) (hP : Continuous P)
    (hPt : ∀ z, (P z).2.1 = z.2.1) (hPid : ∀ z, 2 ≤ z.2.1 → P z = z)
    (hPz : ∀ a, P (a, 0, 0) = (a, 0, 0)) (hP1 : ∀ z, ‖(P z).1 - z.1‖ ≤ 1)
    (Ψ : SphereSum.Model (q + 2) (s + 2) → c.total)
    (hΨc : ContinuousOn Ψ {z | ρ * ‖cons (z.2.1 - 3) (σt z.1)‖ < D.radius})
    (hKΨ : ∀ a, ‖a‖ ≤ 2 * r → ∀ l : unitInterval,
      L.incl (iso.slice l (S0 (chartShift θ₀ a))) = Ψ (P (SphereSum.profile (s + 2) K r (γ l, a))))
    (hfix : ∀ a, a ∉ chartShift θ₀ '' ball 0 r → ∀ l, iso.slice l (S0 a) = S0 a)
    (hΨb : ∀ z : SphereSum.Model (q + 2) (s + 2), 1 / 2 ≤ ‖cons (z.2.1 - 3) (σt z.1)‖ →
      ‖cons (z.2.1 - 3) (σt z.1)‖ ≤ 5 → Ψ z ∈ levelDomain ξ m.value)
    (hΨdisc : ∀ z ∈ disc (q + 2) (s + 2),
      Ψ z = coreDiskPoint D e (ρ • R (cons (z.2.1 - 3) (σt z.1))))
    (hsp : m.spherePoint ∉ chartShift θ₀ '' ball 0 r)
    (hsgn : ((m.orient i).sign θ₀ : ℤ) *
      (SignType.sign (sphereDet (capMap φ R σt θ₀ 1) θ₀) : ℤ) *
      ((m.orient j).sign (dirSphere φ R 0) : ℤ) = 1)
    (hS'in : ∀ a, ‖a‖ ≤ r / 2 → S' (chartShift θ₀ a) =
      G μ (capMap φ R σt θ₀ (K / r) (chartShift θ₀ a)))
    (hS'sp : S' m.spherePoint = m.sphere i m.spherePoint)
    (hloopQ : ∀ (a : Path m.spherePoint θ₀) (b : Path m.spherePoint (dirSphere φ R 0))
      (Hp : Path (m.level.incl (m.sphere j m.spherePoint)) (m.level.incl (G μ m.spherePoint))),
      (∀ t : unitInterval, Hp t = m.level.incl (G ((t : ℝ) * μ) m.spherePoint)) →
      ∀ bs : Path (m.level.incl (G μ m.spherePoint)) (m.level.incl (S' θ₀)),
        (∀ t, bs t = m.level.incl (G μ (b t))) →
        Path.Homotopic.Quotient.mk (((m.arc i).cast rfl (congrArg m.level.incl hS'sp)).trans
            (a.map (m.continuous_incl.comp S'.continuous))) =
          Path.Homotopic.Quotient.mk (((m.arc j).trans Hp).trans bs))
    (zi zj : Relative.Homology ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value}) (q + 3))
    (hzi : m.IsCoreClass i zi) (hzj : m.IsCoreClass j zj) :
    ∃ (F : C(Disc (q + 3), PathCover x)) (a : Chains ℤ (HandleSphere (q + 3)) (q + 2))
      (d : Chains ℤ (Disc (q + 3)) (q + 3)),
      ((∀ (y : HandleSphere (q + 3)) (ρ : Path m.spherePoint y),
          F (sphereIncl _ y) = ⟨m.level.incl (S' y),
            .mk (((m.arc i).cast rfl (congrArg m.level.incl hS'sp)).trans
              (ρ.map (m.continuous_incl.comp S'.continuous)))⟩) ∧
        ∀ z, (F z).1 ∈ η.leftHandSet (m.high i) ∧ m.value ≤ f (F z).1) ∧
      m.IsSphereCycle i a ∧
      boundary ℤ (q + 2) d = push ℤ (sphereIncl (q + 3)) (q + 2) a ∧
      ∃ h : (Submodule.Quotient.mk (push ℤ F (q + 3) d) :
          (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).M (q + 3)) ∈
            (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycles (q + 3),
        zi + zj = (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _ h := by
  classical
  have hr0 : 0 < D.radius := D.radius_pos
  have hr2 : 0 < D.radius ^ 2 := pow_pos hr0 2
  have hρ5 : ρ < D.radius := by linarith
  have hv0 : 0 < m.value := m.value_pos
  have hvw : m.value < w := by linarith
  have hw0 : 0 < w := hv0.trans hvw
  have hw1 : w < 1 := hww'.trans hw'1
  have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨hw0, hw1⟩
  have hlow : 0 < f (m.high j) - D.radius ^ 2 := hv0.trans hDv
  have hwreg : ∀ p ∈ f.criticalPoints, f p ≠ w := fun p hp h =>
    hreg p hp (h.symm ▸ ⟨le_rfl, hww'.le⟩)
  have hpi : m.high i ∈ f.criticalPoints :=
    (m.range_high ▸ mem_range_self i : m.high i ∈ ξ.criticalOfIndex (q + 3)).1
  have hpj : m.high j ∈ f.criticalPoints :=
    (m.range_high ▸ mem_range_self j : m.high j ∈ ξ.criticalOfIndex (q + 3)).1
  have hIV : ∀ z, f (m.level.incl z) = m.value := fun z => by
    have h : m.level.incl z ∈ f.toFun ⁻¹' {m.value} := m.level.range_eq ▸ mem_range_self z
    exact h
  have hLv : ∀ z, f (L.incl z) = w := fun z => by
    have h : L.incl z ∈ f.toFun ⁻¹' {w} := L.range_eq ▸ mem_range_self z
    exact h
  have hsphL : ∀ θ, m.level.incl (m.sphere i θ) ∈ ξ.leftHandSet (m.high i) := fun θ => by
    have h : m.sphere i θ ∈ range (m.sphere i) := mem_range_self θ
    rwa [m.range_sphere] at h
  have hLc : Continuous L.incl := L.isSmoothEmbedding.isEmbedding.continuous
  set K0 : C(unitInterval × HandleSphere (q + 3), c.total) :=
    ⟨fun a => L.incl (iso.slice a.1 (S0 a.2)),
      hLc.comp (continuous_snd.comp (iso.toHomeomorph.continuous.comp
        (continuous_fst.prodMk (S0.continuous.comp continuous_snd))))⟩ with hK0def
  have hslice0 : ∀ z, iso.slice 0 z = z := fun z => by
    rw [hiso0]
    rfl
  have hK0 : ∀ θ, K0 (0, θ) = levelPush ξ w (m.level.incl (m.sphere i θ)) := fun θ => by
    change L.incl (iso.slice 0 (S0 θ)) = _
    rw [hslice0, hS0]
  have hKsp : ∀ l, K0 (l, m.spherePoint) = K0 (0, m.spherePoint) := fun l => by
    change L.incl (iso.slice l (S0 m.spherePoint)) = L.incl (iso.slice 0 (S0 m.spherePoint))
    rw [hfix m.spherePoint hsp, hfix m.spherePoint hsp]
  have hKw : ∀ θ, f (K0 (1, θ)) = w := fun θ => hLv _
  have hΛ : ∀ Gd : C(Disc (q + 3), c.total),
      (∀ z, Gd z ∈ ξ.leftHandSet (m.high i) ∧ w ≤ f (Gd z)) →
      (∀ θ, Gd (sphereIncl _ θ) = K0 (0, θ)) →
      ∃ Λ : C(unitInterval × Disc (q + 3), c.total), (∀ z, Λ (0, z) = Gd z) ∧
        (∀ l θ, Λ (l, sphereIncl _ θ) = K0 (l, θ)) ∧
        ∀ z, Λ (1, z) ∈ η.leftHandSet (m.high i) ∧ w ≤ f (Λ (1, z)) := by
    intro Gd hGd hGdS
    refine exists_slide_homotopy L hww' hw0 hw'1 hreg iso hiso0 τ hτ hτ0 hτ1 η htr heqhi hpi hfi
      hLη S0 Gd hGd fun θ => ?_
    rw [hGdS]
    change L.incl (iso.slice 0 (S0 θ)) = _
    rw [hslice0]
  have hηflow : ∀ θ, ∀ t : unitInterval,
      flow ξ ((t : ℝ) * levelTime ξ m.value (K0 (1, θ))) (K0 (1, θ)) ∈ η.leftHandSet (m.high i) := by
    intro θ t
    set z := K0 (1, θ) with hz
    have hzw : f z = w := hLv _
    have hzη : z ∈ η.leftHandSet (m.high i) := by
      have h0 : S0 θ ∈ L.incl ⁻¹' ξ.leftHandSet (m.high i) := by
        refine mem_preimage.2 ?_
        rw [hS0]
        have h01 : f (m.level.incl (m.sphere i θ)) ∈ Ioo (0 : ℝ) 1 :=
          (hIV _).symm ▸ ⟨hv0, hvw.trans hw1⟩
        exact (LevelGroup.flow_mem_leftHandSet_iff ξ h01 hpi _).2 (hsphL θ)
      have h := mem_image_of_mem (iso.slice 1) h0
      rw [← hLη] at h
      exact h
    have hzd : z ∈ levelDomain ξ m.value := hS'1 θ
    set sT := (t : ℝ) * levelTime ξ m.value z with hsT
    have hval := value_flow_levelTime_mem hvreg hzd t.2
    rw [hzw, uIcc_of_ge hvw.le, ← hsT] at hval
    have hT : levelTime ξ m.value z ≤ 0 := by
      have hmono := strictMono_value_flow ξ hzd.1
        (notMem_criticalPoints_of_mem_levelDomain hvreg hzd)
      refine le_of_not_gt fun h => ?_
      have h' : f (flow ξ 0 z) < f (flow ξ (levelTime ξ m.value z) z) := hmono h
      rw [flow_zero, hzw, show f (flow ξ (levelTime ξ m.value z) z) = m.value from apply_levelPush hzd] at h'
      exact lt_asymm h' hvw
    have hsT0 : sT ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2.1 hT
    set y0 := flow ξ sT z with hy0def
    have hy01 : f y0 ∈ Ioo (0 : ℝ) 1 := ⟨hv0.trans_le hval.1, hval.2.trans_lt hw1⟩
    have hback : flow ξ (-sT) y0 = z := by
      rw [hy0def, flow_flow, neg_add_cancel, flow_zero]
    have hcongr : flow ξ (-sT) y0 = flow η (-sT) y0 := by
      refine flow_congr η ξ (neg_nonneg.2 hsT0) fun s' hs' => (heqlo _ ?_).symm
      have h := monotone_value_flow ξ y0 hs'.2
      change f (flow ξ s' y0) ≤ f (flow ξ (-sT) y0) at h
      rw [hback, hzw] at h
      exact h
    rw [hcongr] at hback
    exact (LevelGroup.flow_mem_leftHandSet_iff η hy01 hpi (-sT)).1 (hback.symm ▸ hzη)
  set cn : SphereSum.Model (q + 2) (s + 2) → EuclideanSpace ℝ (Fin (q + 3)) := fun z =>
    cons (z.2.1 - 3) (σt z.1) with hcn
  have hcnc : Continuous cn :=
    contDiff_cons.continuous.comp ((continuous_snd.fst.sub continuous_const).prodMk
      (σt.continuous.comp continuous_fst))
  have hcnn : ∀ z, ‖cn z‖ ^ 2 = ‖z.1‖ ^ 2 + (z.2.1 - 3) ^ 2 := norm_sq_fingerArg σt
  have hcn0 : ∀ z : SphereSum.Model (q + 2) (s + 2), z.2.1 = 0 → 1 / 2 ≤ ‖cn z‖ := by
    intro z hz
    have h := abs_head_le (cn z)
    change |z.2.1 - 3| ≤ _ at h
    rw [hz, zero_sub, abs_neg, Nat.abs_ofNat] at h
    linarith
  have hcn5 : ∀ z : SphereSum.Model (q + 2) (s + 2), ‖z.1‖ ≤ 2 → z.2.1 ∈ Icc (0 : ℝ) 4 →
      ‖cn z‖ ≤ 5 := by
    intro z h1 h2
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [hcnn]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : (z.2.1 - 3) ^ 2 ≤ 3 ^ 2 := sq_le_sq' (by linarith [h2.1]) (by linarith [h2.2])
    linarith
  set χ := chartShift θ₀ with hσ
  have h2r : 2 * r ≤ 1 / 2 := by linarith
  have hχ0 : χ 0 = θ₀ := chartShift_zero θ₀
  have hσcont : ContinuousOn χ.invFun χ.target := fun z hz =>
    (contMDiffAt_chartShift_invFun θ₀ hz).continuousAt.continuousWithinAt
  have hleft : ∀ a, χ.invFun (χ a) = a := fun a => χ.left_inv' (mem_univ a)
  have hσcl : IsClosed (χ '' closedBall 0 (2 * r)) :=
    ((isCompact_closedBall _ _).image (contMDiff_chartShift θ₀).continuous).isClosed
  have hχop : ∀ t, IsOpen (χ '' ball 0 t) := fun t =>
    χ.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball (subset_univ _)
  have hσsub : χ '' closedBall 0 (2 * r) ⊆ χ.target := by
    rintro _ ⟨a, -, rfl⟩
    exact χ.map_source' (mem_univ a)
  obtain ⟨g, hg, hgn⟩ : ∃ g : C(HandleSphere (q + 3), EuclideanSpace ℝ (Fin (q + 2))),
      (∀ a, ‖a‖ ≤ 2 * r → g (χ a) = a) ∧ ∀ θ, ‖g θ‖ ≤ 2 * r := by
    set C := χ '' closedBall 0 (2 * r) with hC
    have hc : Continuous fun z : C => (χ.invFun z.1).ofLp :=
      (PiLp.continuous_ofLp 2 _).comp (hσcont.comp_continuous continuous_subtype_val
        fun z => hσsub z.2)
    obtain ⟨g0, hg0⟩ := ContinuousMap.exists_restrict_eq (s := C) hσcl ⟨_, hc⟩
    set g1 : HandleSphere (q + 3) → EuclideanSpace ℝ (Fin (q + 2)) := fun θ =>
      WithLp.toLp 2 (g0 θ) with hg1
    have hg1c : Continuous g1 := (PiLp.continuous_toLp 2 _).comp g0.continuous
    have h2 : 0 < 2 * r := by positivity
    have hm : ∀ θ, 0 < max 1 (‖g1 θ‖ / (2 * r)) := fun θ => zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨⟨fun θ => (max 1 (‖g1 θ‖ / (2 * r)))⁻¹ • g1 θ,
      ((continuous_const.max (hg1c.norm.div_const _)).inv₀ fun θ => (hm θ).ne').smul hg1c⟩,
      fun a ha => ?_, fun θ => ?_⟩
    · have hmem : χ a ∈ C := ⟨a, mem_closedBall_zero_iff.2 ha, rfl⟩
      have e : g1 (χ a) = a := by
        have h := DFunLike.congr_fun hg0 ⟨χ a, hmem⟩
        change g0 (χ a) = (χ.invFun (χ a)).ofLp at h
        change WithLp.toLp 2 (g0 (χ a)) = a
        rw [h, hleft]
      change (max 1 (‖g1 (χ a)‖ / (2 * r)))⁻¹ • g1 (χ a) = a
      rw [e, max_eq_left ((div_le_one h2).2 ha), inv_one, one_smul]
    · change ‖(max 1 (‖g1 θ‖ / (2 * r)))⁻¹ • g1 θ‖ ≤ 2 * r
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hm θ).le, inv_mul_le_iff₀ (hm θ)]
      have h := le_max_right (1 : ℝ) (‖g1 θ‖ / (2 * r))
      rwa [div_le_iff₀ h2] at h
  set H1 : unitInterval × HandleSphere (q + 3) → SphereSum.Model (q + 2) (s + 2) := fun a =>
    P (SphereSum.profile (s + 2) K r (γ a.1, g a.2)) with hH1
  set H2 : unitInterval × HandleSphere (q + 3) → SphereSum.Model (q + 2) (s + 2) := fun a =>
    (g a.2, 0, 0) with hH2
  have hH1c : Continuous H1 := hP.comp ((SphereSum.contDiff_profile (s + 2) K r).continuous.comp
    ((hγ.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (g.continuous.comp continuous_snd)))
  have hH2c : Continuous H2 := (g.continuous.comp continuous_snd).prodMk continuous_const
  have hrg : ∀ a, r ≤ ‖a‖ → ∀ t, P (SphereSum.profile (s + 2) K r (t, a)) = (a, 0, 0) := fun a ha t => by
    rw [SphereSum.profile_of_le hr t ha, hPz]
  have hfr : ∀ a : unitInterval × HandleSphere (q + 3), a.2 ∈ χ '' closedBall 0 (2 * r) →
      a.2 ∉ χ '' ball 0 (2 * r) → H1 a = H2 a := by
    rintro a ⟨b, hb, hba⟩ hn
    rw [mem_closedBall_zero_iff] at hb
    have hb' : 2 * r ≤ ‖b‖ := le_of_not_gt fun h => hn ⟨b, mem_ball_zero_iff.2 h, hba⟩
    change P (SphereSum.profile (s + 2) K r (γ a.1, g a.2)) = (g a.2, 0, 0)
    rw [← hba, hg b hb, hrg b (by linarith)]
  set H0 : unitInterval × HandleSphere (q + 3) → SphereSum.Model (q + 2) (s + 2) := fun a =>
    if a.2 ∈ χ '' ball 0 (2 * r) then H1 a else H2 a with hH0
  have hH0in : ∀ a : unitInterval × HandleSphere (q + 3), a.2 ∈ χ '' ball 0 (2 * r) →
      H0 a = H1 a := fun a h => ite_eq_left h
  have hH0out : ∀ a : unitInterval × HandleSphere (q + 3), a.2 ∉ χ '' ball 0 (2 * r) →
      H0 a = H2 a := fun a h => ite_eq_right h
  have hH0c : Continuous H0 := by
    have h1 : ContinuousOn H0 (Prod.snd ⁻¹' (χ '' closedBall 0 (2 * r))) := by
      refine hH1c.continuousOn.congr fun a ha => ?_
      by_cases h : a.2 ∈ χ '' ball 0 (2 * r)
      · exact hH0in a h
      · rw [hH0out a h, hfr a ha h]
    have h2 : ContinuousOn H0 (Prod.snd ⁻¹' (χ '' ball 0 (2 * r))ᶜ) :=
      hH2c.continuousOn.congr fun a ha => hH0out a ha
    have h := h1.union_of_isClosed h2 (hσcl.preimage continuous_snd)
      ((hχop _).isClosed_compl.preimage continuous_snd)
    rw [show (Prod.snd ⁻¹' (χ '' closedBall 0 (2 * r)) ∪
        Prod.snd ⁻¹' (χ '' ball 0 (2 * r))ᶜ : Set (unitInterval × HandleSphere (q + 3))) = univ from
      eq_univ_of_forall fun a => by
        by_cases h : a.2 ∈ χ '' ball 0 (2 * r)
        · exact Or.inl (image_mono ball_subset_closedBall h)
        · exact Or.inr h] at h
    exact continuousOn_univ.1 h
  obtain ⟨Rb, hRb⟩ := (isCompact_range (hH0c.snd.snd.norm)).bddAbove
  set Rm := max Rb 0 with hRm
  have hRm0 : 0 ≤ Rm := le_max_right _ _
  have hH0b : ∀ a, ‖(H0 a).2.2‖ ≤ Rm := fun a => (hRb (mem_range_self a)).trans (le_max_left _ _)
  have hH05 : ∀ a, ‖cn (H0 a)‖ ≤ 5 := by
    intro a
    have hflat : ∀ b : EuclideanSpace ℝ (Fin (q + 2)), ‖b‖ ≤ 2 * r →
        ‖cn (b, 0, 0)‖ ≤ 5 := fun b hb =>
      hcn5 _ (hb.trans (h2r.trans (by norm_num))) ⟨le_rfl, by norm_num⟩
    by_cases h : a.2 ∈ χ '' ball 0 (2 * r)
    swap
    · rw [hH0out a h]
      exact hflat _ (hgn _)
    rw [hH0in a h]
    obtain ⟨b, hb, hba⟩ := h
    rw [mem_ball_zero_iff] at hb
    have e : H1 a = P (SphereSum.profile (s + 2) K r (γ a.1, b)) := by
      change P (SphereSum.profile (s + 2) K r (γ a.1, g a.2)) = _
      rw [← hba, hg b hb.le]
    rw [e]
    rcases SphereSum.profile_cases (n := s + 2) (by linarith : (0 : ℝ) < K) hr (γ a.1) b with
      h | ⟨h1, h2⟩ | h
    · rw [h, hPz]
      exact hflat _ hb.le
    · refine hcn5 _ ?_ (by rw [hPt]; exact h2)
      have h3 : max r (4 / K) ≤ 1 :=
        max_le (by linarith) ((div_le_one (by linarith)).2 hK)
      have h4 := norm_le_norm_add_norm_sub'
        (P (SphereSum.profile (s + 2) K r (γ a.1, b))).1 (SphereSum.profile (s + 2) K r (γ a.1, b)).1
      linarith [hP1 (SphereSum.profile (s + 2) K r (γ a.1, b)), h1.trans h3]
    · have h1 : ‖(SphereSum.profile (s + 2) K r (γ a.1, b)).1‖ ^ 2 +
          ((SphereSum.profile (s + 2) K r (γ a.1, b)).2.1 - 3) ^ 2 ≤ 1 := h.2
      have h2 : ‖(SphereSum.profile (s + 2) K r (γ a.1, b)).1‖ ≤ 1 :=
        (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by
          rw [one_pow]
          linarith [sq_nonneg ((SphereSum.profile (s + 2) K r (γ a.1, b)).2.1 - 3)])
      have h3 : |(SphereSum.profile (s + 2) K r (γ a.1, b)).2.1 - 3| ≤ 1 :=
        (sq_le_one_iff_abs_le_one _).1 (by
          linarith [sq_nonneg ‖(SphereSum.profile (s + 2) K r (γ a.1, b)).1‖])
      rw [abs_le] at h3
      refine hcn5 _ ?_ (by rw [hPt]; exact ⟨by linarith [h3.1], by linarith [h3.2]⟩)
      have h4 := norm_le_norm_add_norm_sub'
        (P (SphereSum.profile (s + 2) K r (γ a.1, b))).1 (SphereSum.profile (s + 2) K r (γ a.1, b)).1
      linarith [hP1 (SphereSum.profile (s + 2) K r (γ a.1, b))]
  set Zm : Set (SphereSum.Model (q + 2) (s + 2)) := {z | ‖cn z‖ ≤ 5 ∧ ‖z.2.2‖ ≤ Rm} with hZm
  have hZconv : Convex ℝ Zm := by
    intro z hz z' hz' a b ha hb hab
    have e : cn (a • z + b • z') = a • cn z + b • cn z' := by
      ext l
      refine Fin.cases ?_ (fun l => ?_) l
      · change a * z.2.1 + b * z'.2.1 - 3 = a * (z.2.1 - 3) + b * (z'.2.1 - 3)
        linear_combination (3 : ℝ) * hab
      · change (σt (a • z.1 + b • z'.1)) l = (a • σt z.1 + b • σt z'.1) l
        rw [map_add, map_smul, map_smul]
    constructor
    · rw [e]
      have h := convex_closedBall (0 : EuclideanSpace ℝ (Fin (q + 3))) 5
        (mem_closedBall_zero_iff.2 hz.1) (mem_closedBall_zero_iff.2 hz'.1) ha hb hab
      exact mem_closedBall_zero_iff.1 h
    · have h := convex_closedBall (0 : EuclideanSpace ℝ (Fin (s + 2))) Rm
        (mem_closedBall_zero_iff.2 hz.2) (mem_closedBall_zero_iff.2 hz'.2) ha hb hab
      exact mem_closedBall_zero_iff.1 h
  have hZne : Zm.Nonempty := ⟨(0, 3, 0), by
    have h : ‖cn (0, 3, 0)‖ ^ 2 = 0 := by
      rw [hcnn]
      simp
    refine ⟨?_, by rwa [norm_zero]⟩
    rw [pow_eq_zero_iff two_ne_zero] at h
    rw [h]
    norm_num⟩
  have hZcl : IsClosed Zm :=
    (isClosed_le hcnc.norm continuous_const).inter
      (isClosed_le continuous_snd.snd.norm continuous_const)
  have hZc : IsCompact Zm := by
    refine isCompact_of_isClosed_isBounded hZcl
      (isBounded_iff_forall_norm_le.2 ⟨5 + 8 + Rm, fun z hz => ?_⟩)
    have h := hcnn z
    have h5 := pow_le_pow_left₀ (norm_nonneg _) hz.1 2
    have h1 : ‖z.1‖ ≤ 5 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by
      linarith [sq_nonneg (z.2.1 - 3)])
    have h2 : |z.2.1 - 3| ≤ 5 := abs_le_of_sq_le_sq (by linarith [sq_nonneg ‖z.1‖]) (by norm_num)
    rw [abs_le] at h2
    have h3 : ‖z.2.1‖ ≤ 8 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (by linarith) (max_le (by linarith) (by linarith [hz.2]))
  have : ContractibleSpace Zm := hZconv.contractibleSpace hZne
  have : LocallyPathConnectedSpace Zm := hZconv.locallyPathConnectedSpace
  have : CompactSpace Zm := isCompact_iff_compactSpace.1 hZc
  have : ContractibleSpace (ULift.{u} Zm) := (Homeomorph.ulift (X := Zm)).contractibleSpace
  have : LocallyPathConnectedSpace (ULift.{u} Zm) :=
    (Homeomorph.ulift (X := Zm)).isOpenEmbedding.locallyPathConnectedSpace
  have : CompactSpace (ULift.{u} Zm) := (Homeomorph.ulift (X := Zm)).symm.compactSpace
  let val : ULift.{u} Zm → SphereSum.Model (q + 2) (s + 2) := fun z => z.down.1
  have hvalc : Continuous val := continuous_subtype_val.comp continuous_uliftDown
  have hZsrc : ∀ z ∈ Zm, ρ * ‖cn z‖ < D.radius := fun z hz =>
    (mul_le_mul_of_nonneg_left hz.1 hρ0.le).trans_lt (by linarith)
  set Φ : C(ULift.{u} Zm, c.total) :=
    ⟨fun z => Ψ (val z), hΨc.comp_continuous hvalc fun z => hZsrc _ z.down.2⟩ with hΦdef
  set Zo : Set (ULift.{u} Zm) := {z | 1 / 2 ≤ ‖cn (val z)‖} with hZo
  have hZoc : IsCompact Zo :=
    (isClosed_le continuous_const (hcnc.comp hvalc).norm).isCompact
  have hΦZ : ∀ z ∈ Zo, Φ z ∈ levelDomain ξ m.value := fun z hz => hΨb _ hz z.down.2.1
  have hH0Z : ∀ a, H0 a ∈ Zm := fun a => ⟨hH05 a, hH0b a⟩
  set Hm : C(unitInterval × HandleSphere (q + 3), ULift.{u} Zm) :=
    ⟨fun a => ULift.up ⟨H0 a, hH0Z a⟩, continuous_uliftUp.comp (hH0c.subtype_mk _)⟩ with hHm
  set W := χ '' ball 0 (2 * r) with hW
  set W₀ := χ '' closedBall 0 (3 * r / 2) with hW₀
  have hWW : W₀ ⊆ W := image_mono (closedBall_subset_ball (by linarith))
  have hW₀c : IsClosed W₀ :=
    ((isCompact_closedBall _ _).image (contMDiff_chartShift θ₀).continuous).isClosed
  have hWc : IsPreconnected W :=
    (convex_ball _ _).isPreconnected.image _ (contMDiff_chartShift θ₀).continuous.continuousOn
  have h0b : ‖(0 : EuclideanSpace ℝ (Fin (q + 2)))‖ ≤ 2 * r := by
    rw [norm_zero]
    positivity
  have hθ₀W : θ₀ ∈ W := ⟨0, mem_ball_self (by positivity), hχ0⟩
  have hHin : ∀ (l : unitInterval) a, ‖a‖ < 2 * r →
      H0 (l, χ a) = P (SphereSum.profile (s + 2) K r (γ l, a)) := fun l a ha => by
    rw [hH0in (l, χ a) ⟨a, mem_ball_zero_iff.2 ha, rfl⟩]
    change P (SphereSum.profile (s + 2) K r (γ l, g (χ a))) = _
    rw [hg a ha.le]
  have hKH : ∀ l, ∀ θ ∈ W, K0 (l, θ) = Φ (Hm (l, θ)) := by
    rintro l _ ⟨a, ha, rfl⟩
    rw [mem_ball_zero_iff] at ha
    change L.incl (iso.slice l (S0 (χ a))) = Ψ (H0 (l, χ a))
    rw [hHin l a ha]
    exact hKΨ a ha.le l
  have hW₀r : ∀ θ ∉ W₀, θ ∉ χ '' ball 0 r := fun θ hθ h =>
    hθ (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) h)
  have hKfix : ∀ l, ∀ θ ∉ W₀, K0 (l, θ) = K0 (0, θ) := fun l θ hθ => by
    change L.incl (iso.slice l (S0 θ)) = L.incl (iso.slice 0 (S0 θ))
    rw [hfix θ (hW₀r θ hθ), hfix θ (hW₀r θ hθ)]
  have hHo : ∀ l, ∀ θ ∉ W₀, Hm (l, θ) ∈ Zo := by
    intro l θ hθ
    change 1 / 2 ≤ ‖cn (H0 (l, θ))‖
    by_cases h : θ ∈ χ '' ball 0 (2 * r)
    swap
    · rw [hH0out (l, θ) h]
      exact hcn0 _ rfl
    obtain ⟨a, ha, rfl⟩ := h
    rw [mem_ball_zero_iff] at ha
    have ha' : r ≤ ‖a‖ := by
      refine le_of_not_gt fun h => hθ ⟨a, mem_closedBall_zero_iff.2 (by linarith), rfl⟩
    rw [hHin l a ha, hrg a ha']
    exact hcn0 _ rfl
  have hHd : ∀ a : EuclideanSpace ℝ (Fin (q + 2)), ‖a‖ ≤ r / 2 →
      H0 (1, χ a) = discPoint (s + 2) ((K / r) • a) := by
    intro a ha
    rw [hHin 1 a (by linarith), Set.Icc.coe_one, hγ1, SphereSum.profile_one hr ha, hPid]
    change 2 ≤ 2 + 2 / (1 + ‖(K / r) • a‖ ^ 2)
    have : 0 ≤ 2 / (1 + ‖(K / r) • a‖ ^ 2) := by positivity
    linarith
  have hHneg : ∀ θ, θ ∉ χ '' closedBall 0 (r / 2) → (H0 (1, θ)).2.1 ≤ 12 / 5 := by
    intro θ hθ
    by_cases h : θ ∈ χ '' ball 0 (2 * r)
    swap
    · rw [hH0out (1, θ) h]
      change (0 : ℝ) ≤ 12 / 5
      norm_num
    obtain ⟨a, ha, rfl⟩ := h
    rw [mem_ball_zero_iff] at ha
    have ha' : r / 2 < ‖a‖ :=
      lt_of_not_ge fun h => hθ ⟨a, mem_closedBall_zero_iff.2 h, rfl⟩
    rw [hHin 1 a ha, Set.Icc.coe_one, hγ1, hPt]
    change rise 1 * height K (‖a‖ ^ 2 / r ^ 2) ≤ 12 / 5
    set t := ‖a‖ ^ 2 / r ^ 2 with ht
    have ht4 : 1 / 4 ≤ t := by
      rw [ht, le_div_iff₀ (pow_pos hr 2)]
      have := pow_le_pow_left₀ (by positivity) ha'.le 2
      linarith
    have h1 : rise 1 ≤ 1 := Real.smoothTransition.le_one _
    have h2 : head K t ≤ 12 / 5 := by
      unfold head
      have h3 : 5 ≤ 1 + K ^ 2 * t := by
        have h4 := pow_le_pow_left₀ (by norm_num) hK 2
        nlinarith
      have h5 : 2 / (1 + K ^ 2 * t) ≤ 2 / 5 := div_le_div_of_nonneg_left zero_le_two
        (by norm_num) h3
      linarith
    have h0 : 0 ≤ head K t := (head_pos K (by positivity)).le
    have h6 : height K t ≤ 12 / 5 := (mul_le_of_le_one_left h0 (SphereSum.cut_le_one t)).trans h2
    have h7 : 0 ≤ height K t := mul_nonneg (SphereSum.cut_nonneg t) h0
    exact (mul_le_of_le_one_left h7 h1).trans h6
  have hQmem : ∀ θ, Hm (1, θ) ∈ Zo := by
    intro θ
    change 1 / 2 ≤ ‖cn (H0 (1, θ))‖
    by_cases h : θ ∈ χ '' closedBall 0 (r / 2)
    · obtain ⟨a, ha, rfl⟩ := h
      rw [mem_closedBall_zero_iff] at ha
      rw [hHd a ha]
      have h1 : ‖cn (discPoint (s + 2) ((K / r) • a))‖ = 1 := by
        rw [discPoint_eq_capPoint φ R σt]
        change ‖cons _ _‖ = 1
        rw [cons_capPoint, R.symm.norm_map, norm_coe_handleSphere]
      rw [h1]
      norm_num
    · have h1 := hHneg θ h
      have h2 := abs_head_le (cn (H0 (1, θ)))
      change |(H0 (1, θ)).2.1 - 3| ≤ _ at h2
      rw [abs_le] at h2
      linarith [h2.1]
  have hQ₀m.value : ∀ θ, H0 (0, θ) = (g θ, 0, 0) := by
    intro θ
    by_cases h : θ ∈ χ '' ball 0 (2 * r)
    swap
    · exact hH0out (0, θ) h
    obtain ⟨a, ha, rfl⟩ := h
    rw [mem_ball_zero_iff] at ha
    rw [hHin 0 a ha, Set.Icc.coe_zero, hγ0, SphereSum.profile_zero, hPz, hg a ha.le]
  have hQ₀mem : ∀ θ, Hm (0, θ) ∈ Zo := fun θ => by
    change 1 / 2 ≤ ‖cn (H0 (0, θ))‖
    rw [hQ₀m.value]
    exact hcn0 _ rfl
  have hHmc : ∀ l : unitInterval, Continuous fun θ => Hm (l, θ) := fun l =>
    Hm.continuous.comp (continuous_const.prodMk continuous_id)
  set Q : C(HandleSphere (q + 3), Zo) := ⟨fun θ => ⟨Hm (1, θ), hQmem θ⟩,
    continuous_induced_rng.2 (hHmc 1)⟩ with hQdef
  set Q₀ : C(HandleSphere (q + 3), Zo) := ⟨fun θ => ⟨Hm (0, θ), hQ₀mem θ⟩,
    continuous_induced_rng.2 (hHmc 0)⟩ with hQ₀def
  have hcap : ∀ θ, cn (capPoint φ R σt θ) =
      R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3))) := cons_capPoint φ R σt
  have hcap1 : ∀ θ, ‖cn (capPoint (s := s) φ R σt θ)‖ = 1 := fun θ => by
    rw [hcap, R.symm.norm_map, norm_coe_handleSphere]
  have hcapZ : ∀ θ, capPoint (s := s) φ R σt θ ∈ Zm := fun θ =>
    ⟨(hcap1 θ).trans_le (by norm_num), by
      change ‖(0 : EuclideanSpace ℝ (Fin (s + 2)))‖ ≤ Rm
      rwa [norm_zero]⟩
  set Δs : C(HandleSphere (q + 3), Zo) :=
    ⟨fun θ => ⟨ULift.up ⟨capPoint φ R σt θ, hcapZ θ⟩, by
        change 1 / 2 ≤ ‖cn (capPoint φ R σt θ)‖
        rw [hcap1]
        norm_num⟩,
      continuous_induced_rng.2
        (continuous_uliftUp.comp ((continuous_capPoint φ R σt).subtype_mk hcapZ))⟩ with hΔs
  set θh := dirSphere φ R (0 : EuclideanSpace ℝ (Fin (q + 2))) with hθh
  have hcap0 : capMap φ R σt θ₀ (K / r) θ₀ = θh := by
    have h := capMap_chartShift φ R σt θ₀ (K / r) 0
    rw [chartShift_zero, smul_zero, map_zero] at h
    exact h
  have hθ₀cap : H0 (1, θ₀) = capPoint φ R σt θh := by
    rw [← hχ0, hHd 0 (by rw [norm_zero]; positivity), smul_zero,
      discPoint_eq_capPoint φ R σt, map_zero]
  have hQΔ : Q θ₀ = Δs θh :=
    Subtype.ext (congrArg ULift.up (Subtype.ext hθ₀cap))
  obtain ⟨ξr, hξr, hξn⟩ := exists_radial_extension (q := q)
    ⟨φ, φ.continuous⟩
  set u : Disc (q + 3) → EuclideanSpace ℝ (Fin (q + 3)) := fun z => R.symm (ξr z) with hu
  have huc : Continuous u := R.symm.continuous.comp ξr.continuous
  have hun : ∀ z, ‖u z‖ = ‖z.1‖ := fun z => by
    change ‖R.symm (ξr z)‖ = _
    rw [R.symm.norm_map, hξn]
  set Δf : Disc (q + 3) → SphereSum.Model (q + 2) (s + 2) := fun z =>
    (σt.symm (tail (u z)), u z 0 + 3, 0) with hΔf
  have hΔfc : Continuous Δf :=
    (σt.symm.continuous.comp (contDiff_tail.continuous.comp huc)).prodMk
      ((((PiLp.continuous_apply 2 _ 0).comp huc).add continuous_const).prodMk continuous_const)
  have hcnΔ : ∀ z, cn (Δf z) = u z := fun z => by
    change cons (u z 0 + 3 - 3) (σt (σt.symm (tail (u z)))) = u z
    rw [add_sub_cancel_right, σt.apply_symm_apply, cons_tail]
  have hz1 : ∀ z : Disc (q + 3), ‖z.1‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  have hΔZ : ∀ z, Δf z ∈ Zm := fun z =>
    ⟨by rw [hcnΔ, hun]; exact (hz1 z).trans (by norm_num), by
      change ‖(0 : EuclideanSpace ℝ (Fin (s + 2)))‖ ≤ Rm
      rwa [norm_zero]⟩
  have hΔd : ∀ z, Δf z ∈ disc (q + 2) (s + 2) := fun z => by
    refine ⟨rfl, ?_⟩
    rw [← hcnn, hcnΔ, hun]
    exact pow_le_one₀ (norm_nonneg _) (hz1 z)
  set Δ : C(Disc (q + 3), ULift.{u} Zm) :=
    ⟨fun z => ULift.up ⟨Δf z, hΔZ z⟩, continuous_uliftUp.comp (hΔfc.subtype_mk _)⟩ with hΔdef
  have hΔS : ∀ θ, Δf (sphereIncl _ θ) = capPoint φ R σt θ := fun θ => by
    have e : u (sphereIncl _ θ) = R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3))) := by
      change R.symm (ξr (sphereIncl _ θ)) = _
      rw [hξr]
      rfl
    change (σt.symm (tail (u (sphereIncl _ θ))), u (sphereIncl _ θ) 0 + 3, (0 : _)) = _
    rw [e]
    rfl
  have hΔb : ∀ θ, Δ (sphereIncl _ θ) = (Δs θ : ULift.{u} Zm) := fun θ =>
    congrArg ULift.up (Subtype.ext (hΔS θ))
  have h₀ : ∀ z, (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Q₀
      (mapsTo_empty _ _)).homologyMap (q + 2) z = 0 := by
    intro z
    set Bb : Set (EuclideanSpace ℝ (Fin (q + 2))) := closedBall 0 (2 * r) with hBb
    have : ContractibleSpace Bb := (convex_closedBall _ _).contractibleSpace
      ⟨0, mem_closedBall_self (by positivity)⟩
    have hbZ : ∀ a : Bb, ((a.1, 0, 0) : SphereSum.Model (q + 2) (s + 2)) ∈ Zm := fun a =>
      ⟨hcn5 _ ((mem_closedBall_zero_iff.1 a.2).trans (h2r.trans (by norm_num)))
        ⟨le_rfl, by norm_num⟩, by
        change ‖(0 : EuclideanSpace ℝ (Fin (s + 2)))‖ ≤ Rm
        rwa [norm_zero]⟩
    set g' : C(HandleSphere (q + 3), Bb) :=
      ⟨fun θ => ⟨g θ, mem_closedBall_zero_iff.2 (hgn θ)⟩, g.continuous.subtype_mk _⟩ with hg'
    set inc : C(Bb, Zo) := ⟨fun a => ⟨ULift.up ⟨(a.1, 0, 0), hbZ a⟩, hcn0 _ rfl⟩,
      continuous_induced_rng.2 (continuous_uliftUp.comp
        ((continuous_subtype_val.prodMk continuous_const).subtype_mk hbZ))⟩ with hinc
    have e : Q₀ = inc.comp g' := by
      refine ContinuousMap.ext fun θ => Subtype.ext ?_
      exact congrArg ULift.up (Subtype.ext (hQ₀m.value θ))
    have h := WallSurgery.Odd.relativeMap_comp (∅ : Set (HandleSphere (q + 3))) (∅ : Set Bb)
      (∅ : Set Zo) g' inc (mapsTo_empty _ _) (mapsTo_empty _ _) (q + 2) z
    rw [homology_empty_eq_zero (q + 1) ((Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3)))
      (∅ : Set Bb) g' (mapsTo_empty _ _)).homologyMap (q + 2) z), map_zero] at h
    rw [e]
    exact h.symm
  have hcnZ : ∀ z : Zo, ‖cn (val z.1)‖ ≠ 0 := fun z h => by
    have h' : 1 / 2 ≤ ‖cn (val z.1)‖ := z.2
    linarith
  have hcnZc : Continuous fun z : Zo => cn (val z.1) :=
    hcnc.comp (hvalc.comp continuous_subtype_val)
  set nz : Zo → EuclideanSpace ℝ (Fin (q + 3)) := fun z => ‖cn (val z.1)‖⁻¹ • cn (val z.1) with hnz
  have hnzc : Continuous nz := (hcnZc.norm.inv₀ hcnZ).smul hcnZc
  have hnz1 : ∀ z, ‖nz z‖ = 1 := fun z => by
    change ‖‖cn (val z.1)‖⁻¹ • cn (val z.1)‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hcnZ z)]
  set pr : C(Zo, HandleSphere (q + 3)) :=
    ⟨fun z => ⟨nz z, mem_sphere_zero_iff_norm.2 (hnz1 z)⟩, hnzc.subtype_mk _⟩ with hpr
  set vp : HandleSphere (q + 3) → SphereSum.Model (q + 2) (s + 2) := fun w =>
    (σt.symm (tail (w.1)), w.1 0 + 3, 0) with hvp
  have hvpcn : ∀ w, cn (vp w) = w.1 := fun w => by
    change cons (w.1 0 + 3 - 3) (σt (σt.symm (tail w.1))) = w.1
    rw [add_sub_cancel_right, σt.apply_symm_apply, cons_tail]
  have hvpZ : ∀ w, vp w ∈ Zm := fun w =>
    ⟨by rw [hvpcn, norm_coe_handleSphere]; norm_num, by
      change ‖(0 : EuclideanSpace ℝ (Fin (s + 2)))‖ ≤ Rm
      rwa [norm_zero]⟩
  have hvpc : Continuous vp :=
    (σt.symm.continuous.comp (contDiff_tail.continuous.comp continuous_subtype_val)).prodMk
      ((((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).add
        continuous_const).prodMk continuous_const)
  set ιs : C(HandleSphere (q + 3), Zo) :=
    ⟨fun w => ⟨ULift.up ⟨vp w, hvpZ w⟩, by
        change 1 / 2 ≤ ‖cn (vp w)‖
        rw [hvpcn, norm_coe_handleSphere]
        norm_num⟩,
      continuous_induced_rng.2 (continuous_uliftUp.comp (hvpc.subtype_mk hvpZ))⟩ with hιs
  set ψ : C(HandleSphere (q + 3), HandleSphere (q + 3)) :=
    ⟨fun θ => ⟨R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3))), by
        rw [mem_sphere_zero_iff_norm, R.symm.norm_map, norm_coe_handleSphere]⟩,
      continuous_induced_rng.2
        (R.symm.continuous.comp (continuous_subtype_val.comp φ.continuous))⟩ with hψ
  have hΔsψ : Δs = ιs.comp ψ := by
    refine ContinuousMap.ext fun θ => Subtype.ext ?_
    exact congrArg ULift.up (Subtype.ext rfl)
  set lam : unitInterval × Zo → ℝ := fun a =>
    (1 - (a.1 : ℝ)) * ‖cn (val a.2.1)‖⁻¹ + (a.1 : ℝ) with hlam
  have hlamc : Continuous lam :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((hcnZc.norm.inv₀ hcnZ).comp continuous_snd)).add
        (continuous_subtype_val.comp continuous_fst)
  set hm : unitInterval × Zo → SphereSum.Model (q + 2) (s + 2) := fun a =>
    (σt.symm (tail (lam a • cn (val a.2.1))), (lam a • cn (val a.2.1)) 0 + 3,
      (a.1 : ℝ) • (val a.2.1).2.2) with hhm
  have hmc : Continuous hm := by
    have h1 : Continuous fun a : unitInterval × Zo => lam a • cn (val a.2.1) :=
      hlamc.smul (hcnZc.comp continuous_snd)
    exact (σt.symm.continuous.comp (contDiff_tail.continuous.comp h1)).prodMk
      ((((PiLp.continuous_apply 2 _ 0).comp h1).add continuous_const).prodMk
        ((continuous_subtype_val.comp continuous_fst).smul
          (hvalc.comp (continuous_subtype_val.comp continuous_snd)).snd.snd))
  have hmcn : ∀ a, cn (hm a) = lam a • cn (val a.2.1) := fun a => by
    change cons ((lam a • cn (val a.2.1)) 0 + 3 - 3)
      (σt (σt.symm (tail (lam a • cn (val a.2.1))))) = _
    rw [add_sub_cancel_right, σt.apply_symm_apply, cons_tail]
  have hmn : ∀ a, ‖cn (hm a)‖ = (1 - (a.1 : ℝ)) + (a.1 : ℝ) * ‖cn (val a.2.1)‖ := fun a => by
    have h0 : 0 ≤ lam a := add_nonneg (mul_nonneg (sub_nonneg.2 a.1.2.2)
      (inv_nonneg.2 (norm_nonneg _))) a.1.2.1
    rw [hmcn, norm_smul, Real.norm_of_nonneg h0]
    change ((1 - (a.1 : ℝ)) * ‖cn (val a.2.1)‖⁻¹ + (a.1 : ℝ)) * ‖cn (val a.2.1)‖ = _
    rw [add_mul, mul_assoc, inv_mul_cancel₀ (hcnZ _), mul_one]
  have hmo : ∀ a, 1 / 2 ≤ ‖cn (hm a)‖ ∧ ‖cn (hm a)‖ ≤ 5 := fun a => by
    have h1 : 1 / 2 ≤ ‖cn (val a.2.1)‖ := a.2.2
    have h2 : ‖cn (val a.2.1)‖ ≤ 5 := a.2.1.down.2.1
    have h3 := a.1.2.1
    have h4 := a.1.2.2
    rw [hmn]
    constructor <;> nlinarith
  have hmZ : ∀ a, hm a ∈ Zm := fun a => ⟨(hmo a).2, by
    change ‖(a.1 : ℝ) • (val a.2.1).2.2‖ ≤ Rm
    rw [norm_smul, Real.norm_of_nonneg a.1.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) a.1.2.2).trans a.2.1.down.2.2⟩
  set hh : C(unitInterval × Zo, Zo) := ⟨fun a => ⟨ULift.up ⟨hm a, hmZ a⟩, (hmo a).1⟩,
    continuous_induced_rng.2 (continuous_uliftUp.comp (hmc.subtype_mk hmZ))⟩ with hhh
  have hhom : ∀ z, (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Q
        (mapsTo_empty _ _)).homologyMap (q + 2) z =
      (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) (ιs.comp (pr.comp Q))
        (mapsTo_empty _ _)).homologyMap (q + 2) z := by
    intro z
    have H : ContinuousMap.Homotopy (ιs.comp (pr.comp Q)) Q :=
      { toContinuousMap := hh.comp ⟨fun a => (a.1, Q a.2),
          continuous_fst.prodMk (Q.continuous.comp continuous_snd)⟩
        map_zero_left := fun θ => by
          refine Subtype.ext (congrArg ULift.up (Subtype.ext ?_))
          have e : lam (0, Q θ) • cn (val (Q θ).1) = nz (Q θ) := by
            change ((1 - ((0 : unitInterval) : ℝ)) * _ + ((0 : unitInterval) : ℝ)) • _ = _
            rw [Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
          change (σt.symm (tail (lam (0, Q θ) • cn (val (Q θ).1))),
            (lam (0, Q θ) • cn (val (Q θ).1)) 0 + 3,
            ((0 : unitInterval) : ℝ) • (val (Q θ).1).2.2) = vp (pr (Q θ))
          rw [e, Set.Icc.coe_zero, zero_smul]
          rfl
        map_one_left := fun θ => by
          refine Subtype.ext (congrArg ULift.up (Subtype.ext ?_))
          have e : lam (1, Q θ) • cn (val (Q θ).1) = cn (val (Q θ).1) := by
            change ((1 - ((1 : unitInterval) : ℝ)) * _ + ((1 : unitInterval) : ℝ)) • _ = _
            rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_smul]
          change (σt.symm (tail (lam (1, Q θ) • cn (val (Q θ).1))),
            (lam (1, Q θ) • cn (val (Q θ).1)) 0 + 3,
            ((1 : unitInterval) : ℝ) • (val (Q θ).1).2.2) = val (Q θ).1
          rw [e, Set.Icc.coe_one, one_smul]
          refine Prod.ext ?_ (Prod.ext ?_ rfl)
          · change σt.symm (tail (cons _ (σt (val (Q θ).1).1))) = _
            rw [tail_cons, σt.symm_apply_apply]
          · change cons ((val (Q θ).1).2.1 - 3) _ 0 + 3 = (val (Q θ).1).2.1
            rw [cons_zero, sub_add_cancel] }
    exact (relative_eq_of_homotopy (A := (∅ : Set (HandleSphere (q + 3))))
      (B := (∅ : Set Zo)) H (fun _ _ h => h.elim) (mapsTo_empty _ _) (mapsTo_empty _ _)
      (q + 2) ▸ rfl)
  set Qs := pr.comp Q with hQs
  set H' : C(HandleSphere (q + 3), HandleSphere (q + 3)) :=
    ⟨fun θ => dirSphere φ R (σt ((K / r) • g θ)),
      (contMDiff_dirSphere φ R).continuous.comp (σt.continuous.comp ((continuous_const (y := K / r)).smul g.continuous))⟩
    with hH'
  set ξ₀ : HandleSphere (q + 3) := ⟨bdryDir (0 : EuclideanSpace ℝ (Fin (q + 2))),
    mem_sphere_zero_iff_norm.2 (norm_bdryDir _)⟩ with hξ₀
  have hKr : 0 < K / r := div_pos (by linarith) hr
  have hH'e : ∀ a, ‖a‖ ≤ 2 * r → H' (χ a) = capMap φ R σt θ₀ (K / r) (χ a) := fun a ha => by
    rw [capMap_chartShift]
    change dirSphere φ R (σt ((K / r) • g (χ a))) = _
    rw [hg a ha]
  have hH'ev : H' =ᶠ[𝓝 θ₀] capMap φ R σt θ₀ (K / r) := by
    filter_upwards [(hχop r).mem_nhds ⟨0, mem_ball_self hr, hχ0⟩]
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_ball_zero_iff] at ha
    exact hH'e a (by linarith)
  have hQsd : ∀ a, ‖a‖ ≤ r / 2 → (Qs (χ a)).1 = bdryDir (σt ((K / r) • a)) := by
    intro a ha
    have e : cn (val (Q (χ a)).1) = bdryDir (σt ((K / r) • a)) := by
      change cn (H0 (1, χ a)) = _
      rw [hHd a ha, discPoint_eq_capPoint φ R σt, hcap, symm_coe_dirSphere]
    change ‖cn (val (Q (χ a)).1)‖⁻¹ • cn (val (Q (χ a)).1) = _
    rw [e, norm_bdryDir, inv_one, one_smul]
  have hQξ : ∀ θ, Qs θ = ξ₀ ↔ θ = θ₀ := by
    intro θ
    constructor
    · intro h
      by_cases hθ : θ ∈ χ '' closedBall 0 (r / 2)
      · obtain ⟨a, ha, rfl⟩ := hθ
        rw [mem_closedBall_zero_iff] at ha
        have h' : (Qs (χ a)).1 = bdryDir (0 : EuclideanSpace ℝ (Fin (q + 2))) :=
          congrArg Subtype.val h
        rw [hQsd a ha] at h'
        have h0 := bdryDir_eq_zero h'
        rw [map_eq_zero_iff σt σt.injective, smul_eq_zero] at h0
        rw [h0.resolve_left hKr.ne', hχ0]
      · have h1 := hHneg θ hθ
        have h' : nz (Q θ) 0 = bdryDir (0 : EuclideanSpace ℝ (Fin (q + 2))) 0 :=
          congrArg (fun z : HandleSphere (q + 3) => z.1 0) h
        have h2 : bdryDir (0 : EuclideanSpace ℝ (Fin (q + 2))) 0 = 1 := by
          unfold bdryDir
          rw [cons_zero, norm_zero]
          norm_num
        have h3 : nz (Q θ) 0 = ‖cn (val (Q θ).1)‖⁻¹ * ((H0 (1, θ)).2.1 - 3) := rfl
        have h4 : ‖cn (val (Q θ).1)‖⁻¹ * ((H0 (1, θ)).2.1 - 3) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) (by linarith)
        rw [h2, h3] at h'
        linarith
    · rintro rfl
      refine Subtype.ext ?_
      have h := hQsd 0 (by rw [norm_zero]; positivity)
      rw [hχ0, smul_zero, map_zero] at h
      exact h
  have hψξ : ∀ θ, ψ θ = ξ₀ ↔ θ = θh := by
    intro θ
    have e : ψ θh = ξ₀ := Subtype.ext (symm_coe_dirSphere φ R 0)
    constructor
    · intro h
      have h' : R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3))) =
          R.symm (φ θh : EuclideanSpace ℝ (Fin (q + 3))) :=
        congrArg Subtype.val (h.trans e.symm)
      exact φ.injective (Subtype.ext (R.symm.injective h'))
    · rintro rfl
      exact e
  have hsgnK : ((m.orient i).sign θ₀ : ℤ) *
      (SignType.sign (sphereDet (capMap φ R σt θ₀ (K / r)) θ₀) : ℤ) *
      ((m.orient j).sign θh : ℤ) = 1 := by
    have e : SignType.sign (sphereDet (capMap φ R σt θ₀ (K / r)) θ₀) =
        SignType.sign (sphereDet (capMap φ R σt θ₀ 1) θ₀) := by
      rw [sphereDet_capMap, sign_mul, sign_pos (pow_pos hKr _), one_mul]
    rw [e]
    exact hsgn
  have hdet : sphereDet H' θ₀ = sphereDet (capMap φ R σt θ₀ (K / r)) θ₀ :=
    sphereDet_congr_of_eventuallyEq hH'ev
  have h₁ : ∀ z z' : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2),
      (∀ y, pointRestriction q y z = ((m.orient i).sign y : ℤ) • chartClass q y) →
      (∀ y, pointRestriction q y z' = ((m.orient j).sign y : ℤ) • chartClass q y) →
      (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Q
          (mapsTo_empty _ _)).homologyMap (q + 2) z =
        (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Δs
          (mapsTo_empty _ _)).homologyMap (q + 2) z' := by
    intro z z' hz hz'
    have hdeg := sphere_cycleClass_map_eq (m.orient i) (m.orient j) z z' hz hz' Qs ψ H' θ₀ θh ξ₀
      hQξ hψξ (by
        filter_upwards [hH'ev.eventuallyEq_nhds, (chartShift θ₀).open_target.mem_nhds
          (mem_chartShift_target θ₀)] with θ hθ hθt
        exact (contMDiffAt_capMap φ R σt θ₀ (K / r) hθt).congr_of_eventuallyEq hθ)
      (by
        change sphereDet H' θ₀ ≠ 0
        rw [hdet]
        exact sphereDet_capMap_ne_zero φ R σt θ₀ hKr.ne' (mem_chartShift_target θ₀))
      (by
        rw [hH'ev.self_of_nhds, hcap0])
      (by
        filter_upwards [(hχop (r / 2)).mem_nhds
          ⟨0, mem_ball_self (by positivity), hχ0⟩]
        rintro _ ⟨a, ha, rfl⟩
        rw [mem_ball_zero_iff] at ha
        refine Subtype.ext ?_
        rw [hQsd a ha.le]
        change _ = R.symm (φ (H' (χ a)) : EuclideanSpace ℝ (Fin (q + 3)))
        rw [hH'e a (by linarith), capMap_chartShift, symm_coe_dirSphere])
      (by
        change _ * (SignType.sign (sphereDet H' θ₀) : ℤ) * _ = 1
        rw [hdet]
        exact hsgnK)
    rw [hhom, hΔsψ, ← WallSurgery.Odd.relativeMap_comp (∅ : Set (HandleSphere (q + 3)))
        (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Qs ιs (mapsTo_empty _ _) (mapsTo_empty _ _),
      hdeg, WallSurgery.Odd.relativeMap_comp (∅ : Set (HandleSphere (q + 3)))
        (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) ψ ιs (mapsTo_empty _ _) (mapsTo_empty _ _)]
  have hρr5 : ρ ≤ D.radius := hρ5.le
  have hφn : ∀ θ, ‖(φ θ : EuclideanSpace ℝ (Fin (q + 3)))‖ = 1 := fun θ =>
    norm_coe_handleSphere _
  have hξr2 : ∀ z, ‖ρ • ξr z‖ ≤ ρ := fun z => by
    rw [norm_smul, Real.norm_of_nonneg hρ0.le, hξn]
    exact mul_le_of_le_one_right hρ0.le (hz1 z)
  set ev : unitInterval × Disc (q + 3) → EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) := fun a =>
    ((a.1 : ℝ) * √(D.radius ^ 2 + (a.1 : ℝ) ^ 2 * ρ ^ 2 * ‖a.2.1‖ ^ 2)) • e with hev
  have hevn : ∀ a, ‖ev a‖ ≤ 2 * D.radius := fun a => by
    change ‖((a.1 : ℝ) * √(D.radius ^ 2 + (a.1 : ℝ) ^ 2 * ρ ^ 2 * ‖a.2.1‖ ^ 2)) • e‖ ≤ _
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (mul_nonneg a.1.2.1 (Real.sqrt_nonneg _))]
    refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) a.1.2.2).trans ?_
    have h1 : (a.1 : ℝ) ^ 2 * ρ ^ 2 * ‖a.2.1‖ ^ 2 ≤ ρ ^ 2 := by
      have h2 : (a.1 : ℝ) ^ 2 ≤ 1 := pow_le_one₀ a.1.2.1 a.1.2.2
      have h3 : ‖a.2.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hz1 _)
      exact (mul_le_of_le_one_right (by positivity) h3).trans
        (mul_le_of_le_one_left (sq_nonneg _) h2)
    refine (Real.sqrt_le_sqrt (add_le_add_right h1 _)).trans ?_
    exact sqrt_radius_le D hρ0.le hρr5
  have hEdom : ∀ a : unitInterval × Disc (q + 3), (ρ • ξr a.2, ev a) ∈ D.domain := fun a =>
    D.mem_domain _ ((hξr2 _).trans (by linarith)) (hevn a)
  have hevc : Continuous ev := by
    have h1 : Continuous fun a : unitInterval × Disc (q + 3) => (a.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun a : unitInterval × Disc (q + 3) => ‖a.2.1‖ :=
      (continuous_subtype_val.comp continuous_snd).norm
    exact (h1.mul (Real.continuous_sqrt.comp (continuous_const.add
      (((h1.pow 2).mul continuous_const).mul (h2.pow 2))))).smul continuous_const
  set E : C(unitInterval × Disc (q + 3), c.total) :=
    ⟨fun a => D.toFun (ρ • ξr a.2, ev a), D.contMDiffOn.continuousOn.comp_continuous
      (((ξr.continuous.comp continuous_snd).const_smul ρ).prodMk hevc) hEdom⟩ with hE
  set Dj : C(Disc (q + 3), c.total) :=
    E.comp ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩ with hDj
  have hDjv : ∀ z, Dj z = D.toFun (ρ • ξr z, 0) := fun z => by
    have h0 : ev (0, z) = 0 := by
      change (((0 : unitInterval) : ℝ) * √(D.radius ^ 2 +
        ((0 : unitInterval) : ℝ) ^ 2 * ρ ^ 2 * ‖z.1‖ ^ 2)) • e = 0
      rw [Set.Icc.coe_zero, zero_mul, zero_smul]
    change D.toFun (ρ • ξr z, ev (0, z)) = _
    rw [h0]
  have hE1 : ∀ z, E (1, z) = Φ (Δ z) := fun z => by
    change D.toFun (ρ • ξr z, ev (1, z)) = Ψ (Δf z)
    rw [hΨdisc _ (hΔd z)]
    change _ = coreDiskPoint D e (ρ • R (cn (Δf z)))
    rw [hcnΔ]
    have e1 : R (u z) = ξr z := R.apply_symm_apply _
    have e2 : ev (1, z) = √(D.radius ^ 2 + ‖ρ • ξr z‖ ^ 2) • e := by
      change (((1 : unitInterval) : ℝ) * √(D.radius ^ 2 +
        ((1 : unitInterval) : ℝ) ^ 2 * ρ ^ 2 * ‖z.1‖ ^ 2)) • e = _
      rw [Set.Icc.coe_one, one_mul, one_pow, one_mul, norm_smul, Real.norm_of_nonneg hρ0.le, hξn,
        mul_pow]
    rw [e1, e2]
    rfl
  have hEb : ∀ (l : unitInterval) θ, ∃ s', E (l, sphereIncl _ θ) =
      flow ξ s' (pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (((l : ℝ) * ρ) • e)) := by
    intro l θ
    obtain ⟨s', hs'⟩ := modelDisc_flow_curve D (hφn θ) he hρ0 hρr5 l.2 hlow hD1
    refine ⟨s', ?_⟩
    rw [← hs']
    have e1 : ξr (sphereIncl _ θ) = (φ θ : EuclideanSpace ℝ (Fin (q + 3))) := hξr θ
    have e2 : ev (l, sphereIncl _ θ) = ((l : ℝ) * √(D.radius ^ 2 + ((l : ℝ) * ρ) ^ 2)) • e := by
      change ((l : ℝ) * √(D.radius ^ 2 +
        (l : ℝ) ^ 2 * ρ ^ 2 * ‖(sphereIncl (q + 3) θ).1‖ ^ 2)) • e = _
      rw [show ‖(sphereIncl (q + 3) θ).1‖ = 1 from norm_coe_handleSphere θ, one_pow, mul_one,
        mul_pow]
    change D.toFun (ρ • ξr (sphereIncl _ θ), ev (l, sphereIncl _ θ)) = _
    rw [e1, e2]
  have hlρ : ∀ l : unitInterval, ‖((l : ℝ) * ρ) • e‖ ≤ 5 * ρ := fun l => by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (mul_nonneg l.2.1 hρ0.le)]
    exact (mul_le_of_le_one_left hρ0.le l.2.2).trans (by linarith)
  have hPd : ∀ (l : unitInterval) θ,
      pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (((l : ℝ) * ρ) • e) ∈
        levelDomain ξ m.value := fun l θ => by
    have h := htube _ ((hlρ l).trans h5ρ) _ (hφn θ)
    exact ⟨h.1, h.2.2⟩
  have hEd : ∀ l θ, E (l, sphereIncl _ θ) ∈ levelDomain ξ m.value := fun l θ => by
    obtain ⟨s', hs'⟩ := hEb l θ
    rw [hs']
    exact (LevelGroup.flow_mem_levelDomain_iff ξ _ _ _).2 (hPd l θ)
  have hDjl : ∀ z, Dj z ∈ ξ.leftHandSet (m.high j) ∧ m.value ≤ f (Dj z) := by
    intro z
    have hn : ‖ρ • ξr z‖ ≤ 2 * D.radius := (hξr2 z).trans (by linarith)
    rw [hDjv]
    refine ⟨D.mem_leftHandSet hn, ?_⟩
    have hd : ((ρ • ξr z, 0) : EuclideanSpace ℝ (Fin (q + 3)) ×
        EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))) ∈ D.domain :=
      D.mem_domain _ hn (by rw [norm_zero]; positivity)
    rw [D.value _ hd]
    change m.value ≤ f (m.high j) - ‖ρ • ξr z‖ ^ 2 +
      ‖(0 : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))))‖ ^ 2
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ((hξr2 z).trans hρr5) 2
    rw [norm_zero]
    linarith
  have hDjS : ∀ θ, Dj (sphereIncl _ θ) ∈ levelDomain ξ m.value := fun θ => hEd 0 θ
  have hTc : Continuous fun a : unitInterval × HandleSphere (q + 3) =>
      levelTime ξ m.value (E (a.1, sphereIncl _ a.2)) :=
    continuous_levelTime_comp ξ hvreg (E.continuous.comp (continuous_fst.prodMk
      ((sphereIncl (q + 3)).continuous.comp continuous_snd))) fun a => hEd _ _
  set Mj : C(unitInterval × HandleSphere (q + 3), c.total) :=
    ⟨fun a => flow ξ ((a.1 : ℝ) * levelTime ξ m.value (E (0, sphereIncl _ a.2)))
        (E (0, sphereIncl _ a.2)),
      (continuous_flow ξ).comp (((continuous_subtype_val.comp continuous_fst).mul
        (hTc.comp (continuous_const.prodMk continuous_snd))).prodMk
          (E.continuous.comp (continuous_const.prodMk
            ((sphereIncl (q + 3)).continuous.comp continuous_snd))))⟩ with hMj
  have hMj0 : ∀ θ, Mj (0, θ) = Dj (sphereIncl _ θ) := fun θ => by
    change flow ξ (((0 : unitInterval) : ℝ) * _) _ = _
    rw [Set.Icc.coe_zero, zero_mul, flow_zero]
    rfl
  have hhit : ∀ (l : unitInterval) θ, levelPush ξ m.value (E (l, sphereIncl _ θ)) =
      Level.hitPoint ξ m.value (pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3)))
        (((l : ℝ) * ρ) • e)) := fun l θ => by
    obtain ⟨s', hs'⟩ := hEb l θ
    rw [hs', levelPush_flow hvreg (hPd l θ).1 (hPd l θ)]
    rfl
  have hMj1 : ∀ θ, Mj (1, θ) = m.level.incl (m.sphere j θ) := fun θ => by
    change flow ξ (((1 : unitInterval) : ℝ) * levelTime ξ m.value (E (0, sphereIncl _ θ)))
      (E (0, sphereIncl _ θ)) = _
    rw [Set.Icc.coe_one, one_mul]
    change levelPush ξ m.value (E (0, sphereIncl _ θ)) = _
    rw [hhit, Set.Icc.coe_zero, zero_mul, zero_smul, ← hy0, ← (hGpt 0 θ).2, hG0]
  have hMjp : ∀ t θ, Mj (t, θ) ∈ ξ.leftHandSet (m.high j) ∧ m.value ≤ f (Mj (t, θ)) ∧
      Mj (t, θ) ∈ levelDomain ξ m.value := by
    intro t θ
    have hd := hDjS θ
    have hl := hDjl (sphereIncl _ θ)
    have e : Mj (t, θ) = flow ξ ((t : ℝ) * levelTime ξ m.value (Dj (sphereIncl _ θ)))
        (Dj (sphereIncl _ θ)) := rfl
    rw [e]
    refine ⟨(LevelGroup.flow_mem_leftHandSet_iff ξ hd.1 hpj _).2 hl.1, ?_,
      (LevelGroup.flow_mem_levelDomain_iff ξ _ _ _).2 hd⟩
    have h := value_flow_levelTime_mem hvreg hd t.2
    rw [uIcc_of_ge hl.2] at h
    exact h.1
  have hGμ : S' θ₀ = G μ θh := by
    have h := hS'in 0 (by rw [norm_zero]; positivity)
    rw [hχ0] at h
    rw [h, hcap0]
  have hGsc : ∀ θ : HandleSphere (q + 3), Continuous fun t : ℝ => m.level.incl (G t θ) :=
    fun θ => m.continuous_incl.comp (hGc.comp (continuous_id.prodMk continuous_const))
  set Gp : Path (m.level.incl (m.sphere j θh)) (m.level.incl (S' θ₀)) :=
    { toFun := fun t => m.level.incl (G ((t : ℝ) * μ) θh)
      continuous_toFun := (hGsc θh).comp (continuous_subtype_val.mul continuous_const)
      source' := by rw [Set.Icc.coe_zero, zero_mul, hG0]
      target' := by rw [Set.Icc.coe_one, one_mul, hGμ] } with hGp
  have hpath : ∀ (pM : Path (m.level.incl (m.sphere j θh)) (Dj (sphereIncl _ θh)))
      (pE : Path (Dj (sphereIncl _ θh)) (K0 (1, θ₀)))
      (up : Path (m.level.incl (S' θ₀)) (K0 (1, θ₀))),
      (∀ t, pM t = Mj (unitInterval.symm t, θh)) → (∀ t, pE t = E (t, sphereIncl _ θh)) →
      (∀ t : unitInterval, up t = flow ξ ((1 - (t : ℝ)) * levelTime ξ m.value (K0 (1, θ₀)))
        (K0 (1, θ₀))) → (pM.trans pE).Homotopic (Gp.trans up) := by
    intro pM pE up hpM hpE hup
    have hKE : K0 (1, θ₀) = E (1, sphereIncl _ θh) := by
      rw [hKH 1 θ₀ hθ₀W, hE1, hΔb, ← hQΔ]
      rfl
    set E₀ : C(unitInterval, c.total) := E.comp ⟨fun l => (l, sphereIncl _ θh),
      continuous_id.prodMk continuous_const⟩ with hE₀
    have hb0' : levelPush ξ m.value (E₀ 0) = m.level.incl (m.sphere j θh) := by
      have h := hMj1 θh
      change flow ξ (((1 : unitInterval) : ℝ) * levelTime ξ m.value (E (0, sphereIncl _ θh)))
        (E (0, sphereIncl _ θh)) = _ at h
      rw [Set.Icc.coe_one, one_mul] at h
      exact h
    have ha1' : levelPush ξ m.value (E₀ 1) = m.level.incl (S' θ₀) := by
      rw [hS']
      change levelPush ξ m.value (E (1, sphereIncl _ θh)) = levelPush ξ m.value (K0 (1, θ₀))
      rw [hKE]
    refine slide_square_path hvreg E₀ (fun l => hEd l θh) D he hρ0 h5ρ hδr y hyc hy0 hyμ hyb
      (φ θh).1 (hφn θh) (fun z hz => htube z hz _ (hφn θh)) (fun l => hhit l θh) hb0' ha1'
      (d₀ := Dj (sphereIncl _ θh)) (d₁ := K0 (1, θ₀)) rfl hKE.symm pM pE up Gp hpM hpE
      (fun t => ?_) (fun t => (hGpt _ θh).2)
    rw [hup t, hKE]
    rfl
  have hloop : ∀ (ρi : Path m.spherePoint θ₀) (ρj : Path m.spherePoint θh),
      Path.Homotopic.Quotient.mk (((m.arc i).cast rfl (congrArg m.level.incl hS'sp)).trans
          (ρi.map (m.continuous_incl.comp S'.continuous))) =
        Path.Homotopic.Quotient.mk (((m.arc j).trans
          (ρj.map (m.continuous_incl_sphere j))).trans Gp) := fun ρi ρj =>
    slide_square_loop m G μ hGc hG0 S' hS'sp θ₀ θh hGμ hloopQ Gp (fun _ => rfl) ρi ρj
  exact exists_slide_coreMap m η i j hvw hw1 hwreg hvreg (hww'.trans hfi) hbelow S' K0 hK0 hKsp
    hS'1 hKw hS' hS'sp hΛ hηflow (ULift.{u} Zm) Zo hZoc Φ hΦZ Hm W W₀ (hχop _) hW₀c hWW hWc θ₀
    θh hθ₀W hKH hKfix hHo Q Q₀ Δs (fun _ => rfl) (fun _ => rfl) hQΔ Δ hΔb h₀ h₁ Mj Dj hMj0 hMj1
    hMjp hDjl E (fun _ => rfl) hE1 hEd Gp hpath hloop zi zj hzi hzj

end Novikov.SmoothCobordism.HandleSlide
