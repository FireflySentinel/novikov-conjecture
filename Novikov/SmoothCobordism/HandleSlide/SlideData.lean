module

public import Novikov.SmoothCobordism.HandleSlide.SlideAssemble

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Slide.Inverse Whitney
  HandleHomology Novikov.Fibering SphereSum

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem exists_slide_coreMap_of_pushOff [ConnectedSpace c.total] (m : Marking ξ q s α β x)
    (η : f.GradientLikeField) {i j : Fin α} (D : ModelDisc ξ (m.high j) (q + 3))
    (hDv : m.value < f (m.high j) - D.radius ^ 2) (hD1 : f (m.high j) + D.radius ^ 2 < 1)
    {w w' : ℝ} (hw : w = f (m.high j) + D.radius ^ 2) (hww' : w < w') (hw'1 : w' < 1)
    (hreg : ∀ p ∈ f.criticalPoints, f p ∉ Icc w w')
    (hwreg : ∀ p ∈ f.criticalPoints, f p ≠ w)
    (hvreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value) (hfi : w' < f (m.high i))
    (hbelow : ∀ z ∈ f.criticalPoints, Rearrange.Link ξ z (m.high j) → f z < m.value)
    {e : EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))} (he : ‖e‖ = 1) {ρ ε : ℝ} (hρ0 : 0 < ρ)
    (hρr : ρ < D.radius / 5) (hρε : ρ < ε / 10)
    (htube : ∀ z : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))), ‖z‖ < ε →
      ∀ u : EuclideanSpace ℝ (Fin (q + 3)), ‖u‖ = 1 → pushOffPoint D u z ∈ Level.hitSet ξ m.value)
    (φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3))
    (R : EuclideanSpace ℝ (Fin (q + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 3)))
    (τ : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)))
    (G : ℝ → HandleSphere (q + 3) → m.level.manifold)
    (y : ℝ → EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))) (μ : ℝ) (hGc : Continuous (uncurry G))
    (hG0 : G 0 = m.sphere j) (hyc : Continuous y) (hy0 : y 0 = 0) (hρe : ρ • e = y μ)
    (hyμs : ∀ t ∈ Icc (0 : ℝ) 1, ‖y (t * μ)‖ < min (D.radius / 5) (ε / 10))
    (hGpt : ∀ t θ, pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (y t) ∈
        Level.hitSet ξ m.value ∧ m.level.incl (G t θ) =
          Level.hitPoint ξ m.value (pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (y t)))
    (L : f.Level w) (G2 : Isotopy L.manifold L.manifold)
    (hG20 : G2.slice 0 = Homeomorph.refl L.manifold)
    (τr : ℝ → unitInterval) (hτr : Continuous τr) (hτr0 : τr 0 = 0) (hτr1 : τr (w' - w) = 1)
    (htr : ∀ y : L.manifold, ∀ t ∈ Icc 0 (w' - w), L.incl y ∈ Level.hitSet η (w + t) ∧
      L.incl ((G2.slice (τr t)).symm y) ∈ Level.hitSet ξ (w + t) ∧
      Level.hitPoint η (w + t) (L.incl y) =
        Level.hitPoint ξ (w + t) (L.incl ((G2.slice (τr t)).symm y)))
    (heqlo : ∀ z, f z ≤ w → ξ.toFun z = η.toFun z)
    (heqhi : ∀ z, w' ≤ f z → ξ.toFun z = η.toFun z)
    (hLη : L.incl ⁻¹' η.leftHandSet (m.high i) =
      G2.slice 1 '' (L.incl ⁻¹' ξ.leftHandSet (m.high i)))
    (S : HandleSphere (q + 3) → ManifoldInterior (manifoldModel (k + 1)) L.manifold)
    (hSc : Continuous S)
    (hSval : ∀ θ, L.incl (S θ).val = levelPush ξ w (m.level.incl (m.sphere i θ)))
    (F' : Isotopy (ManifoldInterior (manifoldModel (k + 1)) L.manifold)
      (ManifoldInterior (manifoldModel (k + 1)) L.manifold))
    (hG2F : ∀ (t : unitInterval) (z : ManifoldInterior (manifoldModel (k + 1)) L.manifold),
      G2.slice t z.val = (F'.slice t z).val)
    (hdomF : ∀ θ, L.incl (F'.slice 1 (S θ)).val ∈ levelDomain ξ m.value)
    (S' : HandleSphere (q + 3) → m.level.manifold) (hS'c : Continuous S')
    (hS' : ∀ θ, m.level.incl (S' θ) = levelPush ξ m.value (L.incl (F'.slice 1 (S θ)).val))
    (hS'sp : S' m.spherePoint = m.sphere i m.spherePoint)
    (θ₀ : HandleSphere (q + 3)) {r K : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hK : 4 ≤ K)
    (γ : ℝ → ℝ) (hγ : Continuous γ) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = 1)
    (P : SphereSum.Model (q + 2) (s + 2) → SphereSum.Model (q + 2) (s + 2)) (hP : Continuous P)
    (hPt : ∀ z, (P z).2.1 = z.2.1) (hPid : ∀ z, 2 ≤ z.2.1 → P z = z)
    (hPz : ∀ a, P (a, 0, 0) = (a, 0, 0)) (hP1 : ∀ z, ‖(P z).1 - z.1‖ ≤ 1)
    (Θ₀ : PartialDiffeomorph 𝓘(ℝ, SphereSum.Model (q + 2) (s + 2)) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (SphereSum.Model (q + 2) (s + 2))
      (ManifoldInterior (manifoldModel (k + 1)) L.manifold) ∞)
    (hΘ₀src : ∀ z : SphereSum.Model (q + 2) (s + 2),
      ρ * ‖cons (z.2.1 - 3) (τ z.1)‖ < D.radius → z ∈ Θ₀.source)
    (fb : EuclideanSpace ℝ (Fin (s + 2)) → EuclideanSpace ℝ (Fin (k + 2 - (q + 3))))
    (hfb1 : ∀ b, ‖fb b‖ = 1) (hfb0 : fb 0 = e)
    (hΘ₀v : ∀ z ∈ Θ₀.source, L.incl (Θ₀ z).val =
      coreDiskPoint D (fb z.2.2) (ρ • R (cons (z.2.1 - 3) (τ z.1))))
    (D₁ : ManifoldInterior (manifoldModel (k + 1)) L.manifold →
      ManifoldInterior (manifoldModel (k + 1)) L.manifold) (hD₁c : Continuous D₁)
    (Φ₀ : ManifoldInterior (manifoldModel (k + 1)) L.manifold ≃ₜ
      ManifoldInterior (manifoldModel (k + 1)) L.manifold)
    {Y U : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold)}
    (hY : ∀ z ∈ Y, L.incl z.val ∈ levelDomain ξ m.value) (hUY : U ⊆ Y)
    (hD₁Y : ∀ z ∈ Y, D₁ z ∈ Y) (hD₁fix : ∀ z ∉ Y, D₁ z = z) (hΦ₀U : ∀ z ∉ U, Φ₀ z = z)
    (hΦ₀d : ∀ z ∈ disc (q + 2) (s + 2), Φ₀ (D₁ (Θ₀ z)) = D₁ (Θ₀ z))
    (hΘΔ : ∀ z ∈ disc (q + 2) (s + 2), D₁ (Θ₀ z) = Θ₀ z)
    (hdiscs : disc (q + 2) (s + 2) ⊆ Θ₀.source)
    (hsrcS : ∀ a, ‖a‖ ≤ 2 * r → ∀ l : unitInterval, F'.slice l (S (chartShift θ₀ a)) =
      Φ₀ (D₁ (Θ₀ (P (SphereSum.profile (s + 2) K r (γ l, a))))))
    (hfixS : ∀ a, a ∉ chartShift θ₀ '' ball 0 r → ∀ l, F'.slice l (S a) = S a)
    (hsp : m.spherePoint ∉ chartShift θ₀ '' ball 0 r)
    (hsgn : ((m.orient i).sign θ₀ : ℤ) *
      (SignType.sign (sphereDet (capMap φ R τ θ₀ 1) θ₀) : ℤ) *
      ((m.orient j).sign (dirSphere φ R 0) : ℤ) = 1)
    (hS'in : ∀ a : EuclideanSpace ℝ (Fin (q + 2)), ‖a‖ ≤ r / 2 → S' (chartShift θ₀ a) =
      G μ (capMap φ R τ θ₀ (K / r) (chartShift θ₀ a)))
    (hG₁c : Continuous (G μ))
    (Hp : Path (m.level.incl (m.sphere j m.spherePoint)) (m.level.incl (G μ m.spherePoint)))
    (hHp : ∀ t : unitInterval, Hp t = m.level.incl (G ((t : ℝ) * μ) m.spherePoint))
    (hloopQ : ∀ z : EuclideanSpace ℝ (Fin (q + 2)), ‖z‖ < r / 2 →
      ∀ e₀ : m.level.incl (S' (chartShift θ₀ z)) =
        m.level.incl (G μ (capMap φ R τ θ₀ (K / r) (chartShift θ₀ z))),
      Path.Homotopic.Quotient.mk (((m.arc i).cast rfl (congrArg m.level.incl hS'sp)).trans
          ((PathConnectedSpace.somePath (X := HandleSphere (q + 3)) m.spherePoint
            (chartShift θ₀ z)).map (m.continuous_incl.comp hS'c))) =
        Path.Homotopic.Quotient.mk ((((m.arc j).trans Hp).trans
          ((PathConnectedSpace.somePath (X := HandleSphere (q + 3)) m.spherePoint
            (capMap φ R τ θ₀ (K / r) (chartShift θ₀ z))).map
            (m.continuous_incl.comp hG₁c))).cast rfl e₀))
    (ei ej : OAI.Topology.SingularHomology.Relative.Homology ℤ
      (coverProj c x ⁻¹' {y | f y ≤ m.value}) (q + 3))
    (hei : m.IsCoreClass i ei) (hej : m.IsCoreClass j ej) :
    ∃ (F : C(Disc (q + 3), PathCover x))
      (a : OAI.Topology.SingularHomology.Chains ℤ (HandleSphere (q + 3)) (q + 2))
      (d : OAI.Topology.SingularHomology.Chains ℤ (Disc (q + 3)) (q + 3)),
      ((∀ (y : HandleSphere (q + 3)) (ρ : Path m.spherePoint y),
          F (sphereIncl _ y) = ⟨m.level.incl (S' y),
            .mk (((m.arc i).cast rfl (congrArg m.level.incl hS'sp)).trans
              (ρ.map (m.continuous_incl.comp hS'c)))⟩) ∧
        ∀ z, (F z).1 ∈ η.leftHandSet (m.high i) ∧ m.value ≤ f (F z).1) ∧
      m.IsSphereCycle i a ∧
      OAI.Topology.SingularHomology.Chains.boundary ℤ (q + 2) d =
        OAI.Topology.SingularHomology.Chains.push ℤ (sphereIncl (q + 3)) (q + 2) a ∧
      ∃ h : (Submodule.Quotient.mk (OAI.Topology.SingularHomology.Chains.push ℤ F (q + 3) d) :
          (OAI.Topology.SingularHomology.Relative.complex ℤ
            (coverProj c x ⁻¹' {y | f y ≤ m.value})).M (q + 3)) ∈
            (OAI.Topology.SingularHomology.Relative.complex ℤ
              (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycles (q + 3),
        ei + ej = (OAI.Topology.SingularHomology.Relative.complex ℤ
          (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _ h := by
  have hr0 : 0 < D.radius := D.radius_pos
  have hlow0 : 0 < f (m.high j) - D.radius ^ 2 := m.value_pos.trans hDv
  have hpi : m.high i ∈ f.criticalPoints :=
    (m.range_high ▸ mem_range_self i : m.high i ∈ ξ.criticalOfIndex (q + 3)).1
  have hLc : Continuous L.incl := L.isSmoothEmbedding.isEmbedding.continuous
  have hIMc : Continuous fun z : ManifoldInterior (manifoldModel (k + 1)) L.manifold =>
      L.incl z.val := hLc.comp ManifoldInterior.continuous_val
  have h5ρ : 5 * ρ ≤ min (ε / 2) D.radius := le_min (by linarith) (by linarith)
  have htubeA : ∀ z' : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))), ‖z'‖ ≤ min (ε / 2) D.radius →
      ∀ u' : EuclideanSpace ℝ (Fin (q + 3)), ‖u'‖ = 1 →
        pushOffPoint D u' z' ∈ Level.hitSet ξ m.value := fun z' hz' u' hu' =>
    htube z' ((hz'.trans (min_le_left _ _)).trans_lt (by linarith)) u' hu'
  have hpresΦ : ∀ w₀ ∈ Y, Φ₀ w₀ ∈ Y := by
    intro w₀ hw₀
    by_cases hU' : w₀ ∈ U
    · by_cases hU'' : Φ₀ w₀ ∈ U
      · exact hUY hU''
      · have h := Φ₀.injective (hΦ₀U _ hU'')
        exact h.symm ▸ hw₀
    · rwa [hΦ₀U _ hU']
  have hpres : ∀ w₀ : ManifoldInterior (manifoldModel (k + 1)) L.manifold,
      L.incl w₀.val ∈ levelDomain ξ m.value → L.incl (Φ₀ (D₁ w₀)).val ∈ levelDomain ξ m.value := by
    intro w₀ hw₀
    by_cases hY' : w₀ ∈ Y
    · exact hY _ (hpresΦ _ (hD₁Y _ hY'))
    · have h1 : D₁ w₀ = w₀ := hD₁fix w₀ hY'
      have h2 : Φ₀ w₀ = w₀ := hΦ₀U w₀ fun h => hY' (hUY h)
      rw [h1, h2]
      exact hw₀
  exact exists_slide_coreMap_of_model m η (i := i) (j := j) D hDv hD1 (w := w) (w' := w') hw hww'
    hw'1 hreg hvreg hfi hbelow he hρ0 hρr φ R τ G y μ hGc hG0 hyc hy0 hρe.symm
    (δ := min (ε / 2) D.radius) (min_le_right _ _) h5ρ
    (fun t ht => le_min ((hyμs t ht).le.trans ((min_le_right _ _).trans (by linarith)))
      ((hyμs t ht).le.trans ((min_le_left _ _).trans (by linarith))))
    hGpt htubeA L G2 hG20 τr hτr hτr0 hτr1 htr heqlo heqhi hLη
    ⟨fun θ => (S θ).val, ManifoldInterior.continuous_val.comp hSc⟩ hSval ⟨S', hS'c⟩
    (fun θ => by
      change L.incl (G2.slice 1 (S θ).val) ∈ _
      rw [hG2F]
      exact hdomF θ)
    (fun θ => by
      change m.level.incl (S' θ) = levelPush ξ m.value (L.incl (G2.slice 1 (S θ).val))
      rw [hG2F]
      exact hS' θ)
    θ₀ hr hr4 hK γ hγ hγ0 hγ1 P hP hPt hPid hPz hP1
    (fun z' => L.incl (Φ₀ (D₁ (Θ₀ z'))).val)
    (hIMc.comp_continuousOn (Φ₀.continuous.comp_continuousOn (hD₁c.comp_continuousOn
      (Θ₀.contMDiffOn_toFun.continuousOn.mono fun z' hz' => hΘ₀src z' hz'))))
    (fun a ha l => by
      change L.incl (G2.slice l (S (chartShift θ₀ a)).val) = L.incl (Φ₀ (D₁ (Θ₀ (P _)))).val
      rw [hG2F, hsrcS a ha l])
    (fun a ha l => by
      change G2.slice l (S a).val = (S a).val
      rw [hG2F, hfixS a ha l])
    (fun z' h1 h2 => by
      refine hpres _ ?_
      have h3 : ρ * ‖cons (z'.2.1 - 3) (τ z'.1)‖ ≤ 5 * ρ := by
        rw [mul_comm 5]
        exact mul_le_mul_of_nonneg_left h2 hρ0.le
      have hq : z' ∈ Θ₀.source := hΘ₀src z' (h3.trans_lt (by linarith))
      rw [hΘ₀v z' hq]
      have hzn : ‖ρ • R (cons (z'.2.1 - 3) (τ z'.1))‖ = ρ * ‖cons (z'.2.1 - 3) (τ z'.1)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le, R.norm_map]
      have hz0 : ρ • R (cons (z'.2.1 - 3) (τ z'.1)) ≠ 0 := by
        rw [← norm_pos_iff, hzn]
        exact mul_pos hρ0 (by linarith)
      refine coreDiskPoint_mem_levelDomain D (hfb1 _) hz0 (by rw [hzn]; linarith) hlow0 hD1
        (fun r' hr' => hw ▸ hwreg r' hr') ?_
      have hn1 : ‖‖ρ • R (cons (z'.2.1 - 3) (τ z'.1))‖ • fb z'.2.2‖ ≤ min (ε / 2) D.radius := by
        rw [norm_smul, norm_norm, hfb1, mul_one, hzn]
        exact h3.trans h5ρ
      have hn2 : ‖‖ρ • R (cons (z'.2.1 - 3) (τ z'.1))‖⁻¹ •
          ρ • R (cons (z'.2.1 - 3) (τ z'.1))‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
      have h := htubeA _ hn1 _ hn2
      exact ⟨h.1, h.2.2⟩)
    (fun z' hz' => by
      rw [hΦ₀d z' hz', hΘΔ z' hz', hΘ₀v z' (hdiscs hz'), hz'.1, hfb0])
    hsp hsgn hS'in hS'sp
    (fun a b Hp' hHp' bs hbs => by
      have hsc : PathConnectedSpace (HandleSphere (q + 3)) := pathConnectedSpace_handleSphere (q + 1)
      have : SimplyConnectedSpace (HandleSphere (q + 3)) :=
        simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
      have h0 : ‖(0 : EuclideanSpace ℝ (Fin (q + 2)))‖ < r / 2 := by
        rw [norm_zero]
        positivity
      have key := hloopQ 0 h0
      have hσ0 : chartShift θ₀ 0 = θ₀ := chartShift_zero θ₀
      have e1 : capMap φ R τ θ₀ (K / r) (chartShift θ₀ 0) = dirSphere φ R 0 := by
        rw [capMap_chartShift, smul_zero, map_zero]
      have hmapsc : ∀ (F₀ : HandleSphere (q + 3) → c.total) (hF₀ : Continuous F₀)
          {a b : HandleSphere (q + 3)} (pa pb : Path a b),
          Path.Homotopic.Quotient.mk (pa.map hF₀) = Path.Homotopic.Quotient.mk (pb.map hF₀) :=
        fun F₀ hF₀ a b pa pb => Path.Homotopic.Quotient.eq.mpr
          ((SimplyConnectedSpace.paths_homotopic pa pb).map ⟨F₀, hF₀⟩)
      have gen : ∀ t0 t1, t0 = chartShift θ₀ 0 →
          t1 = capMap φ R τ θ₀ (K / r) (chartShift θ₀ 0) →
          ∀ (a₁ : Path m.spherePoint t0) (b₁ : Path m.spherePoint t1)
            (bs₁ : Path (m.level.incl (G μ m.spherePoint)) (m.level.incl (S' t0))),
            (∀ t, bs₁ t = m.level.incl (G μ (b₁ t))) →
            Path.Homotopic.Quotient.mk (((m.arc i).cast rfl (congrArg m.level.incl hS'sp)).trans
                (a₁.map (m.continuous_incl.comp hS'c))) =
              Path.Homotopic.Quotient.mk (((m.arc j).trans Hp).trans bs₁) := by
        intro t0 t1 e0 e2 a₁ b₁ bs₁ hbs₁
        subst e0 e2
        have e₀ : m.level.incl (S' (chartShift θ₀ 0)) =
            m.level.incl (G μ (capMap φ R τ θ₀ (K / r) (chartShift θ₀ 0))) :=
          (bs₁.target.symm.trans (hbs₁ 1)).trans
            (congrArg (fun z => m.level.incl (G μ z)) b₁.target)
        have hbb : bs₁ = (b₁.map (m.continuous_incl.comp hG₁c)).cast rfl e₀ :=
          Path.ext (funext fun t => hbs₁ t)
        have hc : ∀ {y₁ y₂ : c.total} (e' : y₂ = y₁)
            (P₁ : Path x (m.level.incl (G μ m.spherePoint)))
            (P₂ P₃ : Path (m.level.incl (G μ m.spherePoint)) y₁),
            Path.Homotopic.Quotient.mk P₂ = Path.Homotopic.Quotient.mk P₃ →
            Path.Homotopic.Quotient.mk (P₁.trans (P₂.cast rfl e')) =
              Path.Homotopic.Quotient.mk ((P₁.trans P₃).cast rfl e') := by
          intro y₁ y₂ e' P₁ P₂ P₃ h
          subst e'
          change Path.Homotopic.Quotient.mk (P₁.trans P₂) =
            Path.Homotopic.Quotient.mk (P₁.trans P₃)
          rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h]
        rw [Path.Homotopic.Quotient.mk_trans,
          hmapsc _ (m.continuous_incl.comp hS'c) a₁
            (PathConnectedSpace.somePath m.spherePoint (chartShift θ₀ 0)),
          ← Path.Homotopic.Quotient.mk_trans, hbb,
          hc e₀ ((m.arc j).trans Hp) _ _ (hmapsc _ (m.continuous_incl.comp hG₁c) _
            (PathConnectedSpace.somePath m.spherePoint
              (capMap φ R τ θ₀ (K / r) (chartShift θ₀ 0))))]
        exact key e₀
      have hHpe : Hp' = Hp := Path.ext (funext fun t => (hHp' t).trans (hHp t).symm)
      rw [hHpe]
      exact gen θ₀ (dirSphere φ R 0) hσ0.symm e1.symm a b bs hbs)
    ei ej hei hej

end Novikov.SmoothCobordism.HandleSlide
