module

public import Novikov.SmoothCobordism.HandleSlide.SlideParts

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Whitney LevelGroup SphereSum

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem loopClass_slid (m : Marking ξ q s α β x) {i j : Fin α} {w : ℝ} (L : f.Level w)
    (hvreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value)
    (S : HandleSphere (q + 3) → ManifoldInterior (manifoldModel (k + 1)) L.manifold)
    (hSv : ∀ θ, L.incl (S θ).val ∈ levelDomain ξ m.value ∧
      levelPush ξ m.value (L.incl (S θ).val) = m.level.incl (m.sphere i θ))
    (Θ₀ : PartialDiffeomorph 𝓘(ℝ, SphereSum.Model (q + 2) (s + 2)) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (SphereSum.Model (q + 2) (s + 2))
      (ManifoldInterior (manifoldModel (k + 1)) L.manifold) ∞)
    (hdiscs : disc (q + 2) (s + 2) ⊆ Θ₀.source)
    (G : ℝ → HandleSphere (q + 3) → m.level.manifold) (μ : ℝ)
    (hG₁c : Continuous (G μ))
    (φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3))
    (R : EuclideanSpace ℝ (Fin (q + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 3)))
    (τ : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)))
    (hqdv : ∀ θ, L.incl (Θ₀ (capPoint φ R τ θ)).val ∈ levelDomain ξ m.value ∧
      levelPush ξ m.value (L.incl (Θ₀ (capPoint φ R τ θ)).val) = m.level.incl (G μ θ))
    (θ₀ : HandleSphere (q + 3)) {r K : ℝ} (hr : 0 < r)
    (D₁ : ManifoldInterior (manifoldModel (k + 1)) L.manifold ≃ₘ⟮𝓘(ℝ, Fin (k + 1) → ℝ),
      𝓘(ℝ, Fin (k + 1) → ℝ)⟯ ManifoldInterior (manifoldModel (k + 1)) L.manifold)
    (hD₁nn : D₁ (Θ₀ (0, 2, 0)) = Θ₀ (0, 2, 0)) (hD₁z₀ : D₁ (Θ₀ (0, 0, 0)) = S θ₀)
    (hΘΔ : ∀ z ∈ disc (q + 2) (s + 2), D₁ (Θ₀ z) = Θ₀ z)
    {U : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold)}
    (htriv : ∀ τ' : Path (S θ₀) (S θ₀), range τ' ⊆ U → τ'.Homotopic (Path.refl (S θ₀)))
    (τU : Path (S (chartShift θ₀ 0)) (compPD Θ₀ (ofDiffeo D₁) 0)) (hτU : range τU ⊆ U)
    (F F' : Isotopy (ManifoldInterior (manifoldModel (k + 1)) L.manifold)
      (ManifoldInterior (manifoldModel (k + 1)) L.manifold))
    (hF0 : F.slice 0 = Homeomorph.refl (ManifoldInterior (manifoldModel (k + 1)) L.manifold))
    (hD₁v : ∀ z, D₁ z = F.slice 1 z)
    (hFfix : ∀ t, F.slice t (Θ₀ (0, 2, 0)) = Θ₀ (0, 2, 0))
    (τp : Path (Θ₀ (0, 0, 0)) (S θ₀)) (hτp : ∀ t, τp t = F.slice t (Θ₀ (0, 0, 0)))
    (hdomF : ∀ θ, L.incl (F'.slice 1 (S θ)).val ∈ levelDomain ξ m.value)
    (S' : HandleSphere (q + 3) → m.level.manifold) (hS'c : Continuous S')
    (hS'Φ : ∀ θ, m.level.incl (S' θ) = levelPush ξ m.value (L.incl (F'.slice 1 (S θ)).val))
    (hS'out : ∀ θ ∉ chartShift θ₀ '' ball 0 r, S' θ = m.sphere i θ)
    (hhalf : ∀ z : EuclideanSpace ℝ (Fin (q + 2)), ‖z‖ ≤ r / 2 →
      F'.slice 1 (S (chartShift θ₀ z)) =
        Θ₀ (capPoint φ R τ (capMap φ R τ θ₀ (K / r) (chartShift θ₀ z))))
    (havoid : ∀ θ ∈ (chartShift θ₀).target, θ ∉ chartShift θ₀ '' ball 0 r →
      ∃ pa : Path m.spherePoint θ, ∀ t, pa t ∉ chartShift θ₀ '' ball 0 r)
    (hloop : ∀ x : EuclideanSpace ℝ (Fin (q + 2)), ‖x‖ = r →
      ∃ (a : Path (S (chartShift θ₀ 0)) (S (chartShift θ₀ x)))
        (ν : Path (compPD Θ₀ (ofDiffeo D₁) (0, 4, 0)) (S (chartShift θ₀ x)))
        (ζ : Path (compPD Θ₀ (ofDiffeo D₁) 0) (compPD Θ₀ (ofDiffeo D₁) (0, 4, 0))),
        (∀ s : unitInterval, a s = S (chartShift θ₀ ((s : ℝ) • x))) ∧
        (∀ s : unitInterval, ν s = F'.slice 1 (S (chartShift θ₀ ((s : ℝ) • x)))) ∧
        (∀ s : unitInterval, ζ s = compPD Θ₀ (ofDiffeo D₁) (0, 4 * (s : ℝ), 0)) ∧
        Path.Homotopic a ((τU.trans ζ).trans ν))
    (hsp : S' m.spherePoint = m.sphere i m.spherePoint)
    (seg : Path (Θ₀ (0, 0, 0)) (Θ₀ (0, 2, 0))) (hseg : ∀ t : unitInterval, seg t = Θ₀ (0, 2 * (t : ℝ), 0))
    (hgc : Continuous fun z : disc (q + 2) (s + 2) => L.incl (Θ₀ z.1).val)
    (hq₂ : ((0, 2, 0) : SphereSum.Model (q + 2) (s + 2)) ∈ disc (q + 2) (s + 2))
    (δ₀ : Path (⟨(0, 2, 0), hq₂⟩ : disc (q + 2) (s + 2))
      ⟨capPoint φ R τ m.spherePoint, capPoint_mem_disc φ R τ m.spherePoint⟩)
    (κp : Path (m.level.incl (G μ m.spherePoint))
      (L.incl (Θ₀ (capPoint φ R τ m.spherePoint)).val))
    (hκ : ∀ t : unitInterval, κp t = flow ξ ((1 - (t : ℝ)) *
      levelTime ξ m.value (L.incl (Θ₀ (capPoint φ R τ m.spherePoint)).val))
        (L.incl (Θ₀ (capPoint φ R τ m.spherePoint)).val))
    (Hp : Path (m.level.incl (m.sphere j m.spherePoint)) (m.level.incl (G μ m.spherePoint)))
    (μ₀ : Path m.spherePoint θ₀)
    (lamp : Path (m.level.incl (m.sphere i m.spherePoint)) (m.level.incl (m.sphere i θ₀)))
    (hlam0 : ∀ t, lamp t = m.level.incl (m.sphere i (μ₀ t)))
    (κp₁ : Path (m.level.incl (m.sphere i θ₀)) (L.incl (S θ₀).val))
    (hκ₁ : ∀ t : unitInterval, κp₁ t = flow ξ ((1 - (t : ℝ)) *
      levelTime ξ m.value (L.incl (S θ₀).val)) (L.incl (S θ₀).val))
    (hIMc : Continuous fun z : ManifoldInterior (manifoldModel (k + 1)) L.manifold => L.incl z.val)
    (hτR : Path.Homotopic.Quotient.mk (τp.map hIMc) = Path.Homotopic.Quotient.mk
      ((seg.map hIMc).trans ((δ₀.map hgc).trans (κp.symm.trans (Hp.symm.trans
        ((m.arc j).symm.trans ((m.arc i).trans (lamp.trans κp₁)))))))) :
    ∀ z : EuclideanSpace ℝ (Fin (q + 2)), ‖z‖ < r / 2 →
      ∀ e₀ : m.level.incl (S' (chartShift θ₀ z)) =
        m.level.incl (G μ (capMap φ R τ θ₀ (K / r) (chartShift θ₀ z))),
      Path.Homotopic.Quotient.mk (((m.arc i).cast rfl (congrArg m.level.incl hsp)).trans
          ((PathConnectedSpace.somePath (X := HandleSphere (q + 3)) m.spherePoint
            (chartShift θ₀ z)).map (m.continuous_incl.comp hS'c))) =
        Path.Homotopic.Quotient.mk ((((m.arc j).trans Hp).trans
          ((PathConnectedSpace.somePath (X := HandleSphere (q + 3)) m.spherePoint
            (capMap φ R τ θ₀ (K / r) (chartShift θ₀ z))).map
            (m.continuous_incl.comp hG₁c))).cast rfl e₀) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 3))) = q + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hsimp : SimplyConnectedSpace (HandleSphere (q + 3)) := by
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1) :=
      pathConnectedSpace_handleSphere (q + 1)
    exact simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have hpcs : PathConnectedSpace (HandleSphere (q + 3)) := pathConnectedSpace_handleSphere (q + 1)
  have hcontr : ContractibleSpace (disc (q + 2) (s + 2)) :=
    (convex_disc (q + 2) (s + 2)).contractibleSpace
      ⟨(0, 3, 0), rfl, by
        change ‖(0 : EuclideanSpace ℝ (Fin (q + 2)))‖ ^ 2 + ((3 : ℝ) - 3) ^ 2 ≤ 1
        norm_num⟩
  let σ := chartShift θ₀
  have hσ0 : σ 0 = θ₀ := chartShift_zero θ₀
  have hσinj : Injective σ := injective_chartShift θ₀
  have hσc : Continuous σ := (contMDiff_chartShift θ₀).continuous
  let sp := m.spherePoint
  let G₁ := G μ
  let IM : ManifoldInterior (manifoldModel (k + 1)) L.manifold → c.total := fun z => L.incl z.val
  let Θ := compPD Θ₀ (ofDiffeo D₁)
  have hΘv : ∀ z, Θ z = D₁ (Θ₀ z) := fun _ => rfl
  let z₀ := Θ₀ (0, 0, 0)
  let z₁ := S θ₀
  let nn := Θ₀ (0, 2, 0)
  let qd : HandleSphere (q + 3) → SphereSum.Model (q + 2) (s + 2) := capPoint φ R τ
  have hqdD : ∀ θ, qd θ ∈ disc (q + 2) (s + 2) := capPoint_mem_disc φ R τ
  let κd : ∀ z : ManifoldInterior (manifoldModel (k + 1)) L.manifold,
      Path (IM z) (levelPush ξ m.value (IM z)) :=
    fun z => flowPath ξ (levelTime ξ m.value (IM z)) (IM z)
  let Hm : HandleSphere (q + 3) → HandleSphere (q + 3) := capMap φ R τ θ₀ (K / r)
  have hHσ : ∀ z, Hm (σ z) = dirSphere φ R (τ ((K / r) • z)) := capMap_chartShift φ R τ θ₀ (K / r)
  have hdp : ∀ z : EuclideanSpace ℝ (Fin (q + 2)),
      discPoint (s + 2) z = qd (dirSphere φ R (τ z)) := discPoint_eq_capPoint φ R τ
  have hFi : Continuous (m.level.incl ∘ m.sphere i) :=
    m.continuous_incl.comp (m.isSmoothEmbedding_sphere i).isEmbedding.continuous
  have hF' : Continuous (m.level.incl ∘ S') := m.continuous_incl.comp hS'c
  have hFG : Continuous (m.level.incl ∘ G₁) := m.continuous_incl.comp hG₁c
  have hsc : ∀ {a b : HandleSphere (q + 3)} (pa pb : Path a b), pa.Homotopic pb :=
    fun pa pb => SimplyConnectedSpace.paths_homotopic pa pb
  let gD : C(disc (q + 2) (s + 2), c.total) := ⟨_, hgc⟩
  let d₂ : disc (q + 2) (s + 2) := ⟨_, hq₂⟩
  let dθ : HandleSphere (q + 3) → disc (q + 2) (s + 2) := fun θ => ⟨qd θ, hqdD θ⟩
  let κ : ∀ θ, Path (m.level.incl (G₁ θ)) (gD (dθ θ)) := fun θ =>
    ((κd (Θ₀ (qd θ))).cast rfl (hqdv θ).2.symm).symm
  let lam0 : Path (m.level.incl (m.sphere i sp)) (m.level.incl (m.sphere i θ₀)) := μ₀.map hFi
  let κ₁ : Path (m.level.incl (m.sphere i θ₀)) (IM z₁) := ((κd z₁).cast rfl (hSv θ₀).2.symm).symm
  have hκe : κp = κ sp := Path.ext (funext fun t => hκ t)
  have hκ₁e : κp₁ = κ₁ := Path.ext (funext fun t => hκ₁ t)
  have hlam : lamp = lam0 := Path.ext (funext fun t => hlam0 t)
  subst hκe hκ₁e hlam
  let Pt : Path (IM z₀) (IM z₁) := (seg.map hIMc).trans ((δ₀.map hgc).trans ((κ sp).symm.trans
    (Hp.symm.trans ((m.arc j).symm.trans ((m.arc i).trans (lam0.trans κ₁))))))
  have hdown : ∀ {p₁ p₂ : ManifoldInterior (manifoldModel (k + 1)) L.manifold} (Q : Path p₁ p₂)
      (_ : ∀ t, IM (Q t) ∈ levelDomain ξ m.value) {y₁ y₂ : c.total} (Q' : Path y₁ y₂)
      (_ : ∀ t, Q' t = levelPush ξ m.value (IM (Q t)))
      (h₁ : y₁ = levelPush ξ m.value (IM p₁)) (h₂ : y₂ = levelPush ξ m.value (IM p₂)),
      Path.Homotopic.Quotient.mk Q' =
        (Path.Homotopic.Quotient.mk ((κd p₁).cast rfl h₁)).symm.trans
          ((Path.Homotopic.Quotient.mk (Q.map hIMc)).trans
            (Path.Homotopic.Quotient.mk ((κd p₂).cast rfl h₂))) := by
    intro p₁ p₂ Q hQ y₁ y₂ Q' hQ' h₁ h₂
    subst h₁ h₂
    have h := flowPath_trans_homotopic ξ (Q.map hIMc) (fun t => levelTime ξ m.value (IM (Q t)))
      (continuous_levelTime_comp ξ hvreg (hIMc.comp Q.continuous) hQ) Q' (fun t => hQ' t)
      (κd p₁) (fun t => by
        change flow ξ ((t : ℝ) * levelTime ξ m.value (IM p₁)) (IM p₁) =
          flow ξ ((t : ℝ) * levelTime ξ m.value (IM (Q 0))) (IM p₁)
        rw [Q.source]) (κd p₂) (fun t => by
        change flow ξ ((t : ℝ) * levelTime ξ m.value (IM p₂)) (IM p₂) =
          flow ξ ((t : ℝ) * levelTime ξ m.value (IM (Q 1))) (IM p₂)
        rw [Q.target])
    have h' := Path.Homotopic.Quotient.eq.mpr h
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h'
    change Path.Homotopic.Quotient.mk Q' =
      (Path.Homotopic.Quotient.mk (κd p₁)).symm.trans
        ((Path.Homotopic.Quotient.mk (Q.map hIMc)).trans
          (Path.Homotopic.Quotient.mk (κd p₂)))
    rw [← h', quotient_cancel_right]
  intro z hz e₀
  obtain ⟨v, hv1, hzv⟩ : ∃ v : EuclideanSpace ℝ (Fin (q + 2)), ‖v‖ = 1 ∧ z = ‖z‖ • v := by
    rcases eq_or_ne z 0 with h | h
    · refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
      · rw [PiLp.norm_single, norm_one]
      · rw [h, norm_zero, zero_smul]
    · refine ⟨‖z‖⁻¹ • z, ?_, (smul_inv_smul₀ (norm_ne_zero_iff.2 h) z).symm⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  set xb : EuclideanSpace ℝ (Fin (q + 2)) := r • v with hxb
  have hxbn : ‖xb‖ = r := by
    rw [hxb, norm_smul, Real.norm_of_nonneg hr.le, hv1, mul_one]
  have hs₀ : ‖z‖ / r ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (norm_nonneg _) hr.le, (div_le_one hr).2 (by linarith [norm_nonneg z])⟩
  set s₀ : unitInterval := ⟨‖z‖ / r, hs₀⟩ with hs₀def
  have hs₀x : (s₀ : ℝ) • xb = z := by
    change (‖z‖ / r) • (r • v) = z
    rw [smul_smul, div_mul_cancel₀ _ hr.ne']
    exact hzv.symm
  have hsmall : ∀ s : unitInterval, (s : ℝ) ≤ (s₀ : ℝ) → ‖(s : ℝ) • xb‖ ≤ r / 2 := by
    intro s hs
    rw [norm_smul, Real.norm_of_nonneg s.2.1, hxbn]
    have h₁ : (s : ℝ) * r ≤ ‖z‖ := by
      have h₂ : (s : ℝ) ≤ ‖z‖ / r := hs
      exact (le_div_iff₀ hr).1 h₂
    linarith
  obtain ⟨a, ν, ζ, ha, hν, hζ, hhom⟩ := hloop xb hxbn
  have h0 : z₁ = S (σ 0) := by rw [hσ0]
  have hcc : ∀ a b : unitInterval,
      Continuous fun t : unitInterval => (Set.Icc.convexComb a b t : ℝ) := fun a b => by
    change Continuous fun t : unitInterval => (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ)
    fun_prop
  have h1 : z₁ = Θ 0 := hD₁z₀.symm
  have h04 : ((0, 4, 0) : SphereSum.Model (q + 2) (s + 2)) ∈ disc (q + 2) (s + 2) := by
    refine ⟨rfl, ?_⟩
    change ‖(0 : EuclideanSpace ℝ (Fin (q + 2)))‖ ^ 2 + ((4 : ℝ) - 3) ^ 2 ≤ 1
    norm_num
  set a' : Path z₁ (S (σ xb)) := a.cast h0 rfl with ha'
  set τ' : Path z₁ z₁ := τU.cast h0 h1 with hτ'
  set ζ' : Path z₁ (Θ (0, 4, 0)) := ζ.cast h1 rfl with hζ'
  have hhom' : a'.Homotopic ((τ'.trans ζ').trans ν) := hhom.pathCast h0 rfl
  have hτtriv : τ'.Homotopic (Path.refl z₁) :=
    htriv τ' fun _ ⟨t, ht⟩ => hτU ⟨t, ht⟩
  let ζ₁ : Path z₁ nn :=
    { toFun := fun t => D₁ (seg t)
      continuous_toFun := D₁.continuous.comp seg.continuous
      source' := by
        rw [seg.source]
        exact hD₁z₀
      target' := by
        rw [seg.target]
        exact hD₁nn }
  let δ₂ : Path d₂ (⟨(0, 4, 0), h04⟩ : disc (q + 2) (s + 2)) :=
    { toFun := fun t => ⟨(0, 2 + 2 * (t : ℝ), 0), by
        refine ⟨rfl, ?_⟩
        change ‖(0 : EuclideanSpace ℝ (Fin (q + 2)))‖ ^ 2 +
          (2 + 2 * (t : ℝ) - 3) ^ 2 ≤ 1
        rw [norm_zero]
        nlinarith [t.2.1, t.2.2]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      source' := Subtype.ext (by
        change ((0, 2 + 2 * ((0 : unitInterval) : ℝ), 0) : SphereSum.Model (q + 2) (s + 2)) = (0, 2, 0)
        rw [Set.Icc.coe_zero, mul_zero, add_zero])
      target' := Subtype.ext (by
        change ((0, 2 + 2 * ((1 : unitInterval) : ℝ), 0) : SphereSum.Model (q + 2) (s + 2)) = (0, 4, 0)
        rw [Set.Icc.coe_one]
        norm_num) }
  have h4v : Θ (0, 4, 0) = Θ₀ (0, 4, 0) := hΘΔ _ h04
  let ζ₂ : Path nn (Θ (0, 4, 0)) :=
    { toFun := fun t => Θ₀ (δ₂ t).1
      continuous_toFun := Θ₀.contMDiffOn_toFun.continuousOn.comp_continuous
        (continuous_subtype_val.comp δ₂.continuous) fun t => hdiscs (δ₂ t).2
      source' := congrArg (fun p : disc (q + 2) (s + 2) => Θ₀ p.1) δ₂.source
      target' := (congrArg (fun p : disc (q + 2) (s + 2) => Θ₀ p.1) δ₂.target).trans h4v.symm }
  have hζsplit : ζ' = ζ₁.trans ζ₂ := by
    refine Path.ext (funext fun t => ?_)
    change ζ t = (ζ₁.trans ζ₂) t
    rw [hζ, Path.trans_apply]
    split_ifs with ht
    · change Θ (0, 4 * (t : ℝ), 0) = D₁ (seg ⟨2 * (t : ℝ),
        ⟨by linarith [t.2.1], by linarith⟩⟩)
      rw [hΘv, hseg]
      congr 4
      ring
    · have e' : ((0, 4 * (t : ℝ), 0) : SphereSum.Model (q + 2) (s + 2)) =
          (0, 2 + 2 * (2 * (t : ℝ) - 1), 0) := by
        congr 2
        ring
      have hm : ((0, 2 + 2 * (2 * (t : ℝ) - 1), 0) : SphereSum.Model (q + 2) (s + 2)) ∈
          disc (q + 2) (s + 2) := by
        refine ⟨rfl, ?_⟩
        change ‖(0 : EuclideanSpace ℝ (Fin (q + 2)))‖ ^ 2 +
          (2 + 2 * (2 * (t : ℝ) - 1) - 3) ^ 2 ≤ 1
        rw [norm_zero]
        nlinarith [t.2.1, t.2.2]
      change Θ (0, 4 * (t : ℝ), 0) = Θ₀ (0, 2 + 2 * (2 * (t : ℝ) - 1), 0)
      rw [e']
      exact hΘΔ _ hm
  have hζ₁ : (τp.trans ζ₁).Homotopic (seg.trans (Path.refl nn)) := by
    have hFc' : Continuous fun p : unitInterval × unitInterval => F.slice p.1 (seg p.2) :=
      continuous_snd.comp (F.toHomeomorph.continuous.comp
        (continuous_fst.prodMk (seg.continuous.comp continuous_snd)))
    refine homotopic_of_square hFc' τp ζ₁ seg (Path.refl nn) (fun t => ?_) (fun t => ?_)
      (fun t => ?_) fun t => ?_
    · rw [hτp, seg.source]
    · exact hD₁v _
    · rw [hF0]
      rfl
    · change nn = F.slice t (seg 1)
      rw [seg.target]
      exact (hFfix t).symm
  have hζ₁q : Path.Homotopic.Quotient.mk (ζ₁.map hIMc) =
      (Path.Homotopic.Quotient.mk Pt).symm.trans
        (Path.Homotopic.Quotient.mk (seg.map hIMc)) := by
    have h₁ := Path.Homotopic.Quotient.eq.mpr (hζ₁.map ⟨IM, hIMc⟩)
    change Path.Homotopic.Quotient.mk ((τp.trans ζ₁).map hIMc) =
      Path.Homotopic.Quotient.mk ((seg.trans (Path.refl nn)).map hIMc) at h₁
    rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, hτR] at h₁
    have h₂ : Path.Homotopic.Quotient.mk ((Path.refl nn).map hIMc) =
        Path.Homotopic.Quotient.refl (IM nn) := rfl
    rw [h₂, Path.Homotopic.Quotient.trans_refl] at h₁
    rw [← h₁, quotient_cancel_right]
  have haq : Path.Homotopic.Quotient.mk (a'.map hIMc) =
      (Path.Homotopic.Quotient.mk (ζ₁.map hIMc)).trans
        ((Path.Homotopic.Quotient.mk (ζ₂.map hIMc)).trans
          (Path.Homotopic.Quotient.mk (ν.map hIMc))) := by
    have h₁ := Path.Homotopic.Quotient.eq.mpr (hhom'.map ⟨IM, hIMc⟩)
    change Path.Homotopic.Quotient.mk (a'.map hIMc) =
      Path.Homotopic.Quotient.mk (((τ'.trans ζ').trans ν).map hIMc) at h₁
    have h₂ := Path.Homotopic.Quotient.eq.mpr (hτtriv.map ⟨IM, hIMc⟩)
    change Path.Homotopic.Quotient.mk (τ'.map hIMc) =
      Path.Homotopic.Quotient.refl (IM z₁) at h₂
    rw [h₁, Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, h₂, Path.Homotopic.Quotient.refl_trans, hζsplit,
      Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  have hσxb : σ xb ∈ σ.target := σ.map_source' (mem_univ _)
  have hσxbr : σ xb ∉ σ '' ball 0 r := by
    rintro ⟨y', hy', h⟩
    rw [hσinj h, mem_ball_zero_iff, hxbn] at hy'
    exact lt_irrefl _ hy'
  obtain ⟨lam1, hlam1⟩ := havoid _ hσxb hσxbr
  let αp : Path θ₀ (σ xb) :=
    { toFun := fun t => σ ((t : ℝ) • xb)
      continuous_toFun := hσc.comp (continuous_subtype_val.smul continuous_const)
      source' := by rw [Set.Icc.coe_zero, zero_smul, hσ0]
      target' := by rw [Set.Icc.coe_one, one_smul] }
  let βp : Path (σ xb) (σ z) :=
    { toFun := fun t => σ ((Set.Icc.convexComb 1 s₀ t : ℝ) • xb)
      continuous_toFun := hσc.comp ((hcc 1 s₀).smul continuous_const)
      source' := by
        rw [Set.Icc.convexComb_zero, Set.Icc.coe_one, one_smul]
      target' := by rw [Set.Icc.convexComb_one, hs₀x] }
  have hFsp : m.level.incl (S' sp) = m.level.incl (m.sphere i sp) := congrArg m.level.incl hsp
  have hFxb : m.level.incl (S' (σ xb)) = m.level.incl (m.sphere i (σ xb)) :=
    congrArg m.level.incl (hS'out _ hσxbr)
  have hsplit : Path.Homotopic.Quotient.mk
        (((PathConnectedSpace.somePath sp (σ z)).map hF').cast hFsp.symm rfl) =
      (Path.Homotopic.Quotient.mk lam0).trans
        ((Path.Homotopic.Quotient.mk (αp.map hFi)).trans
          (Path.Homotopic.Quotient.mk ((βp.map hF').cast hFxb.symm rfl))) := by
    have e₁ : (PathConnectedSpace.somePath sp (σ z)).Homotopic (lam1.trans βp) := hsc _ _
    have e₂ : lam1.Homotopic (μ₀.trans αp) := hsc _ _
    have h₁ : Path.Homotopic.Quotient.mk ((lam1.map hF').cast hFsp.symm hFxb.symm) =
        Path.Homotopic.Quotient.mk ((μ₀.trans αp).map hFi) := by
      have e' : (lam1.map hF').cast hFsp.symm hFxb.symm = lam1.map hFi :=
        Path.ext (funext fun t => congrArg m.level.incl (hS'out _ (hlam1 t)))
      rw [e']
      exact Path.Homotopic.Quotient.eq.mpr (e₂.map ⟨_, hFi⟩)
    have h₂ : ((PathConnectedSpace.somePath sp (σ z)).map hF').cast hFsp.symm rfl |>.Homotopic
        (((lam1.map hF').cast hFsp.symm hFxb.symm).trans ((βp.map hF').cast hFxb.symm rfl)) := by
      have h := (e₁.map ⟨_, hF'⟩).pathCast hFsp.symm (rfl : m.level.incl (S' (σ z)) = _)
      have e' : ((lam1.trans βp).map hF').cast hFsp.symm rfl =
          ((lam1.map hF').cast hFsp.symm hFxb.symm).trans ((βp.map hF').cast hFxb.symm rfl) := by
        rw [Path.map_trans]
        rfl
      exact e' ▸ h
    rw [Path.Homotopic.Quotient.eq.mpr h₂, Path.Homotopic.Quotient.mk_trans, h₁, Path.map_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  have hpushα : ∀ t, (αp.map hFi) t = levelPush ξ m.value (IM (a' t)) := by
    intro t
    change m.level.incl (m.sphere i (σ ((t : ℝ) • xb))) = levelPush ξ m.value (IM (a t))
    rw [ha]
    exact (hSv _).2.symm
  have hda : ∀ t, IM (a' t) ∈ levelDomain ξ m.value := by
    intro t
    change IM (a t) ∈ levelDomain ξ m.value
    rw [ha]
    exact (hSv _).1
  have hpushβ : ∀ t, (βp.map hF') t =
      levelPush ξ m.value (IM (ν.subpath 1 s₀ t)) := by
    intro t
    change m.level.incl (S' (σ ((Set.Icc.convexComb 1 s₀ t : ℝ) • xb))) =
      levelPush ξ m.value (IM (ν (Set.Icc.convexComb 1 s₀ t)))
    rw [hν]
    exact hS'Φ _
  have hdν : ∀ t, IM (ν.subpath 1 s₀ t) ∈ levelDomain ξ m.value := by
    intro t
    change IM (ν (Set.Icc.convexComb 1 s₀ t)) ∈ levelDomain ξ m.value
    rw [hν]
    exact hdomF _
  set θH := Hm (σ z) with hθH
  let lamG : Path sp θH := PathConnectedSpace.somePath _ _
  have hqdc' : Continuous qd := continuous_capPoint φ R τ
  let βG : Path (dθ sp) (dθ θH) :=
    { toFun := fun t => dθ (lamG t)
      continuous_toFun := (hqdc'.comp lamG.continuous).subtype_mk _
      source' := by rw [lamG.source]
      target' := by rw [lamG.target] }
  have hν₀disc : ∀ t : unitInterval,
      discPoint (s + 2) ((K / r) • ((Set.Icc.convexComb 0 s₀ t : ℝ) • xb)) ∈
        disc (q + 2) (s + 2) := fun t => discPoint_mem_disc _ _
  have hdp0 : discPoint (s + 2) (0 : EuclideanSpace ℝ (Fin (q + 2))) = (0, 4, 0) :=
    discPoint_zero _ _
  have hend : discPoint (s + 2) ((K / r) • z) = qd θH := by
    rw [hdp, hθH, hHσ]
  let νD : Path (⟨(0, 4, 0), h04⟩ : disc (q + 2) (s + 2)) (dθ θH) :=
    { toFun := fun t => ⟨_, hν₀disc t⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_discPoint _ _).comp
          (((hcc 0 s₀).smul continuous_const).const_smul (K / r))
      source' := Subtype.ext (by
        change discPoint (s + 2) ((K / r) • ((Set.Icc.convexComb 0 s₀ 0 : ℝ) • xb)) = (0, 4, 0)
        rw [Set.Icc.convexComb_zero, Set.Icc.coe_zero, zero_smul, smul_zero, hdp0])
      target' := Subtype.ext (by
        change discPoint (s + 2) ((K / r) • ((Set.Icc.convexComb 0 s₀ 1 : ℝ) • xb)) = qd θH
        rw [Set.Icc.convexComb_one, hs₀x, hend]) }
  have hνs₀ : ν s₀ = Θ₀ (qd θH) := by
    rw [hν, hs₀x, hθH]
    exact hhalf z hz.le
  have hν₀ : ∀ t : unitInterval, ν (Set.Icc.convexComb 0 s₀ t) = Θ₀ (νD t).1 := by
    intro t
    have hle : (Set.Icc.convexComb 0 s₀ t : ℝ) ≤ (s₀ : ℝ) := Set.Icc.convexComb_le s₀.2.1 t
    rw [hν, hhalf _ (hsmall _ hle)]
    change Θ₀ (qd (Hm (σ ((Set.Icc.convexComb 0 s₀ t : ℝ) • xb)))) =
      Θ₀ (discPoint (s + 2) ((K / r) • ((Set.Icc.convexComb 0 s₀ t : ℝ) • xb)))
    rw [hHσ, hdp]
  set p₁ := Θ₀ (qd sp) with hp₁def
  set p₂ := Θ₀ (qd θH) with hp₂def
  have h4s : Θ (0, 4, 0) = ν 0 := ν.source.symm
  have h1s : S (σ xb) = ν 1 := ν.target.symm
  let Qβ : Path (S (σ xb)) p₂ := (ν.subpath 1 s₀).cast h1s hνs₀.symm
  let Qν : Path (Θ (0, 4, 0)) p₂ := (ν.subpath 0 s₀).cast h4s hνs₀.symm
  have hνβ : (ν.trans Qβ).Homotopic Qν := by
    have h : ((ν.subpath 0 1).trans (ν.subpath 1 s₀)).Homotopic (ν.subpath 0 s₀) :=
      ⟨Path.Homotopy.subpathTransSubpath ν 0 1 s₀⟩
    have h' := h.pathCast h4s hνs₀.symm
    have e' : (((ν.subpath 0 1).trans (ν.subpath 1 s₀)).cast h4s hνs₀.symm) = ν.trans Qβ := by
      rw [Path.subpath_zero_one]
      rfl
    rw [e'] at h'
    exact h'
  have hQM : Continuous fun t => Θ₀ (qd (lamG t)) :=
    Θ₀.contMDiffOn_toFun.continuousOn.comp_continuous (hqdc'.comp lamG.continuous)
      fun t => hdiscs (hqdD _)
  let QM : Path p₁ p₂ :=
    { toFun := fun t => Θ₀ (qd (lamG t))
      continuous_toFun := hQM
      source' := by rw [lamG.source]
      target' := by rw [lamG.target] }
  have hdν₂ : ∀ t, IM (Qβ t) ∈ levelDomain ξ m.value := hdν
  have hpb : m.level.incl (m.sphere i θ₀) = levelPush ξ m.value (IM z₁) := (hSv θ₀).2.symm
  have hpc : m.level.incl (m.sphere i (σ xb)) = levelPush ξ m.value (IM (S (σ xb))) :=
    (hSv _).2.symm
  have hp2 : m.level.incl (G₁ θH) = levelPush ξ m.value (IM p₂) := (hqdv θH).2.symm
  have hp1 : m.level.incl (G₁ sp) = levelPush ξ m.value (IM p₁) := (hqdv sp).2.symm
  have hd2 : m.level.incl (S' (σ z)) = levelPush ξ m.value (IM p₂) := e₀.trans hp2
  have hA := hdown a' hda (αp.map hFi) hpushα hpb hpc
  have hB := hdown Qβ hdν₂ ((βp.map hF').cast hFxb.symm rfl) hpushβ hpc hd2
  have hG := hdown QM (fun t => (hqdv (lamG t)).1) (lamG.map hFG)
    (fun t => (hqdv (lamG t)).2.symm) hp1 hp2
  have hG' : Path.Homotopic.Quotient.mk ((lamG.map hFG).cast rfl e₀) =
      (Path.Homotopic.Quotient.mk ((κd p₁).cast rfl hp1)).symm.trans
        ((Path.Homotopic.Quotient.mk (QM.map hIMc)).trans
          (Path.Homotopic.Quotient.mk ((κd p₂).cast rfl hd2))) := by
    have key : ∀ {y : c.total} (e' : y = m.level.incl (G₁ θH))
        (h₂ : y = levelPush ξ m.value (IM p₂)),
        Path.Homotopic.Quotient.mk ((lamG.map hFG).cast rfl e') =
          (Path.Homotopic.Quotient.mk ((κd p₁).cast rfl hp1)).symm.trans
            ((Path.Homotopic.Quotient.mk (QM.map hIMc)).trans
              (Path.Homotopic.Quotient.mk ((κd p₂).cast rfl h₂))) := by
      intro y e' h₂
      subst e'
      exact hG
    exact key e₀ hd2
  have hdiscq : (Path.Homotopic.Quotient.mk (δ₀.map gD.continuous)).symm.trans
      ((Path.Homotopic.Quotient.mk (δ₂.map gD.continuous)).trans
        (Path.Homotopic.Quotient.mk (νD.map gD.continuous))) =
      Path.Homotopic.Quotient.mk (βG.map gD.continuous) := by
    have h₁ : (δ₀.symm.trans (δ₂.trans νD)).Homotopic βG :=
      SimplyConnectedSpace.paths_homotopic _ _
    have h₂ := Path.Homotopic.Quotient.eq.mpr (h₁.map gD)
    change Path.Homotopic.Quotient.mk ((δ₀.symm.trans (δ₂.trans νD)).map gD.continuous) =
      Path.Homotopic.Quotient.mk (βG.map gD.continuous) at h₂
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at h₂
    simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] using h₂
  have hdisc : (Path.Homotopic.Quotient.mk (δ₀.map gD.continuous)).symm.trans
      ((Path.Homotopic.Quotient.mk (ζ₂.map hIMc)).trans
        (Path.Homotopic.Quotient.mk (Qν.map hIMc))) =
      Path.Homotopic.Quotient.mk (βG.map gD.continuous) := by
    have h : (ζ₂.map hIMc).trans (Qν.map hIMc) =
        (δ₂.map gD.continuous).trans (νD.map gD.continuous) := by
      refine Path.ext (funext fun t => ?_)
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · rfl
      · exact congrArg IM (hν₀ _)
    rw [← Path.Homotopic.Quotient.mk_trans (ζ₂.map hIMc), h,
      Path.Homotopic.Quotient.mk_trans]
    exact hdiscq
  have hv : (Path.Homotopic.Quotient.mk (ν.map hIMc)).trans
      (Path.Homotopic.Quotient.mk (Qβ.map hIMc)) =
      Path.Homotopic.Quotient.mk (Qν.map hIMc) := by
    have h := Path.Homotopic.Quotient.eq.mpr (hνβ.map ⟨IM, hIMc⟩)
    change Path.Homotopic.Quotient.mk ((ν.trans Qβ).map hIMc) =
      Path.Homotopic.Quotient.mk (Qν.map hIMc) at h
    rwa [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at h
  have hP : Path.Homotopic.Quotient.mk Pt =
      (Path.Homotopic.Quotient.mk (seg.map hIMc)).trans
        ((Path.Homotopic.Quotient.mk (δ₀.map gD.continuous)).trans
          ((Path.Homotopic.Quotient.mk ((κd p₁).cast rfl hp1)).symm.symm.trans
            ((Path.Homotopic.Quotient.mk Hp).symm.trans
              ((Path.Homotopic.Quotient.mk (m.arc j)).symm.trans
                ((Path.Homotopic.Quotient.mk (m.arc i)).trans
                  ((Path.Homotopic.Quotient.mk lam0).trans
                    (Path.Homotopic.Quotient.mk ((κd z₁).cast rfl hpb)).symm)))))) := by
    change Path.Homotopic.Quotient.mk ((seg.map hIMc).trans ((δ₀.map gD.continuous).trans
      ((κ sp).symm.trans (Hp.symm.trans ((m.arc j).symm.trans ((m.arc i).trans
        (lam0.trans κ₁))))))) = _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    have e₁ : (Path.Homotopic.Quotient.mk (κ sp)).symm =
        (Path.Homotopic.Quotient.mk ((κd p₁).cast rfl hp1)).symm.symm := by
      change (Path.Homotopic.Quotient.mk ((κd p₁).cast rfl hp1).symm).symm = _
      rw [Path.Homotopic.Quotient.mk_symm]
    have e₂ : Path.Homotopic.Quotient.mk κ₁ =
        (Path.Homotopic.Quotient.mk ((κd z₁).cast rfl hpb)).symm := by
      change Path.Homotopic.Quotient.mk ((κd z₁).cast rfl hpb).symm = _
      rw [Path.Homotopic.Quotient.mk_symm]
    rw [e₁, e₂]
  have hcastL : ∀ {y y' y'' : c.total} (h : y' = y) (a₀ : Path x y) (p₀ : Path y' y''),
      Path.Homotopic.Quotient.mk ((a₀.cast rfl h).trans p₀) =
        (Path.Homotopic.Quotient.mk a₀).trans
          (Path.Homotopic.Quotient.mk (p₀.cast h.symm rfl)) := by
    intro y y' y'' h a₀ p₀
    subst h
    rfl
  have hcastR : ∀ {y y' y'' : c.total} (h : y' = y'') (a₀ : Path x y) (p₀ : Path y y''),
      Path.Homotopic.Quotient.mk ((a₀.trans p₀).cast rfl h) =
        (Path.Homotopic.Quotient.mk a₀).trans
          (Path.Homotopic.Quotient.mk (p₀.cast rfl h)) := by
    intro y y' y'' h a₀ p₀
    subst h
    rfl
  rw [hcastL (congrArg m.level.incl hsp) (m.arc i), hsplit,
    hcastR e₀ ((m.arc j).trans Hp), Path.Homotopic.Quotient.mk_trans (m.arc j) Hp]
  exact fingerLoop_algebra _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hB haq hv hζ₁q hP hdisc hG'

end Novikov.SmoothCobordism.HandleSlide
