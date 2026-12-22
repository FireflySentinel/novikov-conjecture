module

public import Novikov.SmoothCobordism.HandleSlide.Parallel
public import Novikov.SmoothCobordism.HandleSlide.Persist
public import Novikov.SmoothCobordism.Slide.MarkingInterior
public import Novikov.SmoothCobordism.Slide.Sphere
public import Novikov.SmoothCobordism.Slide.Transfer

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem levelPush_flow {a : ℝ} (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) {w : c.total}
    (hw : f w ∈ Ioo (0 : ℝ) 1) (hw' : w ∈ levelDomain ξ a) (t : ℝ) :
    levelPush ξ a (flow ξ t w) = levelPush ξ a w := by
  have h : f (flow ξ (levelTime ξ a w - t) (flow ξ t w)) = a := by
    rw [flow_flow, sub_add_cancel]
    exact apply_levelPush hw'
  have h' := levelTime_eq hreg (value_flow_mem_Ioo ξ hw t) h
  change flow ξ (levelTime ξ a (flow ξ t w)) (flow ξ t w) = flow ξ (levelTime ξ a w) w
  rw [h', flow_flow, sub_add_cancel]

theorem fromPath_pushOff {X M N : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [TopologicalSpace N] (F : C(I × M, X)) (T : C(N, X)) {S₀ S₁ : C(M, X)}
    (h₀ : ∀ z, F (0, z) = S₀ z) (h₁ : ∀ z, F (1, z) = S₁ z) {y₀ y₁ y₁' : M}
    (ρ : Path y₀ y₁) (γ₁ : Path y₁ y₁') (ρ' : Path y₀ y₁')
    (hρ : Path.Homotopic ρ' (ρ.trans γ₁)) {z z' n₀ : N} (γ₂ : Path z z') (τ : Path z n₀)
    (τ' : Path z' n₀) (hτ : Path.Homotopic τ' (γ₂.symm.trans τ))
    (hF : ∀ t : I, F (t, γ₁ t) = T (γ₂ t)) {x y : X} (a : Path x (S₀ y₀)) (b : Path (T n₀) y)
    (H : Path (S₀ y₀) (S₁ y₀)) (hH : ∀ t : I, H t = F (t, y₀)) (h : S₀ y₁ = T z)
    (h' : S₁ y₁' = T z') :
    Path.Homotopic.Quotient.mk ((a.trans H).trans ((ρ'.map S₁.continuous).trans
        (((τ'.map T.continuous).cast h' rfl).trans b))) =
      Path.Homotopic.Quotient.mk (a.trans ((ρ.map S₀.continuous).trans
        (((τ.map T.continuous).cast h rfl).trans b))) := by
  let i₀ : C(M, X) := S₀
  let i₁ : C(M, X) := S₁
  let K : ContinuousMap.Homotopy i₀ i₁ :=
    { toContinuousMap := F
      map_zero_left := h₀
      map_one_left := h₁ }
  have hKH : H = K.evalAt y₀ := Path.ext (funext hH)
  have e₁ := homotopic_path_transfer K ρ
  let e : Path (0 : I) 1 :=
    { toFun := fun t => t
      continuous_toFun := continuous_id
      source' := rfl
      target' := rfl }
  have hsq : Path.Homotopic ((e.prod (Path.refl y₁)).trans ((Path.refl (1 : I)).prod γ₁))
      (e.prod γ₁) := by
    rw [Path.trans_prod_eq_prod_trans]
    refine Path.Homotopic.Quotient.exact ?_
    have l₁ : Path.Homotopic.Quotient.mk (e.trans (Path.refl 1)) =
        Path.Homotopic.Quotient.mk e := Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.transRefl _⟩
    have l₂ : Path.Homotopic.Quotient.mk ((Path.refl y₁).trans γ₁) =
        Path.Homotopic.Quotient.mk γ₁ := Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.reflTrans _⟩
    obtain ⟨p₁⟩ := Path.Homotopic.Quotient.eq.mp l₁
    obtain ⟨p₂⟩ := Path.Homotopic.Quotient.eq.mp l₂
    exact Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopic.prodHomotopy p₁ p₂⟩
  have e₂ : Path.Homotopic.Quotient.mk ((K.evalAt y₁).trans (γ₁.map i₁.continuous)) =
      Path.Homotopic.Quotient.mk (((γ₂.map T.continuous).cast h h')) := by
    have hm := hsq.map F
    have l : ((e.prod (Path.refl y₁)).trans ((Path.refl (1 : I)).prod γ₁)).map F.continuous =
        ((K.evalAt y₁).trans (γ₁.map i₁.continuous)).cast (h₀ y₁) (h₁ y₁') := by
      rw [Path.map_trans]
      refine Path.ext (funext fun t => ?_)
      simp only [Path.cast_coe, Path.trans_apply]
      split_ifs
      · rfl
      · exact h₁ _
    have r : (e.prod γ₁).map F.continuous =
        ((γ₂.map T.continuous).cast h h').cast (h₀ y₁) (h₁ y₁') :=
      Path.ext (funext hF)
    rw [l, r] at hm
    refine Path.Homotopic.Quotient.eq.mpr ?_
    exact hm
  have eρ : Path.Homotopic.Quotient.mk (ρ'.map S₁.continuous) =
      (Path.Homotopic.Quotient.mk (ρ.map i₁.continuous)).trans
        (Path.Homotopic.Quotient.mk (γ₁.map i₁.continuous)) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
    exact Path.Homotopic.Quotient.eq.mpr (hρ.map i₁)
  have eτ : Path.Homotopic.Quotient.mk ((τ'.map T.continuous).cast h' rfl) =
      (Path.Homotopic.Quotient.mk ((γ₂.map T.continuous).cast h h')).symm.trans
        (Path.Homotopic.Quotient.mk ((τ.map T.continuous).cast h rfl)) := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.mpr ?_
    have hm := hτ.map T
    rw [Path.map_trans] at hm
    have := Path.Homotopic.pathCast hm h' rfl
    refine this.trans (Path.Homotopic.Quotient.exact (congrArg _ (Path.ext (funext fun t => ?_))))
    simp only [Path.cast_coe, Path.trans_apply, Path.symm_apply, Path.map_coe, Function.comp]
  simp only [hKH, Path.Homotopic.Quotient.mk_trans, eρ, eτ, ← e₂] at e₁ ⊢
  set A := Path.Homotopic.Quotient.mk a
  set Hy₀ := Path.Homotopic.Quotient.mk (K.evalAt y₀)
  set Hy₁ := Path.Homotopic.Quotient.mk (K.evalAt y₁)
  set G := Path.Homotopic.Quotient.mk (γ₁.map i₁.continuous)
  set S1 := Path.Homotopic.Quotient.mk (ρ.map i₁.continuous)
  set Tτ := Path.Homotopic.Quotient.mk ((τ.map T.continuous).cast h rfl)
  set Bq := Path.Homotopic.Quotient.mk b
  have key : (S1.trans G).trans (((Hy₁.trans G).symm.trans Tτ).trans Bq) =
      S1.trans (Hy₁.symm.trans (Tτ.trans Bq)) := by
    have hsymm : (Hy₁.trans G).symm = G.symm.trans Hy₁.symm := by
      induction Hy₁ using Path.Homotopic.Quotient.ind
      induction G using Path.Homotopic.Quotient.ind
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm]
    rw [hsymm]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc G, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  rw [Path.Homotopic.Quotient.trans_assoc A]
  refine congrArg (A.trans ·) ?_
  rw [key, ← Path.Homotopic.Quotient.trans_assoc Hy₀, e₁, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc Hy₁, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

theorem contMDiffAt_invFun_of_isSmoothOpenEmbedding {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I₁ : ModelWithCorners ℝ E H} {J₁ : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace H' N] [Nonempty M] {h : M → N} (hh : IsSmoothOpenEmbedding I₁ J₁ h) (z : M) :
    ContMDiffAt J₁ I₁ ∞ (invFun h) (h z) := by
  have hl := hh.isLocalDiffeomorph z
  have hinj := hh.isOpenEmbedding.injective
  refine (hl.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
  filter_upwards [hl.localInverse_eventuallyEq_right] with y hy
  have e : h (hl.localInverse y) = y := hy
  conv_lhs => rw [← e]
  exact leftInverse_invFun hinj _

theorem exists_pushOff (m : Marking ξ q s α β x) (j : Fin α)
    (D : ModelDisc ξ (m.high j) (q + 3)) (hD : m.value < f (m.high j) - D.radius ^ 2)
    (hreg : ∀ r ∈ f.criticalPoints, r ≠ m.high j → m.value ≤ f r →
      ¬(ξ.rightHandSet r ∩ ξ.leftHandSet (m.high j)).Nonempty)
    (K : Set m.level.manifold) (hK : IsClosed K) (hKS : Disjoint K (range (m.sphere j))) :
    ∃ (φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3))
      (G : ℝ → HandleSphere (q + 3) → m.level.manifold)
      (y : ℝ → EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))),
      ContMDiff (𝓘(ℝ).prod (𝓡 (q + 2))) (manifoldModel (k + 1)) ∞ (uncurry G) ∧
      G 0 = m.sphere j ∧ Continuous y ∧ y 0 = 0 ∧
      (∀ μ, Manifold.IsSmoothEmbedding (𝓡 (q + 2)) (manifoldModel (k + 1)) ∞ (G μ)) ∧
      (∀ μ θ, G μ θ ∈ (manifoldModel (k + 1)).interior m.level.manifold ∧ G μ θ ∉ K) ∧
      (∀ μ ≠ 0, Disjoint (range (G μ)) (range (m.sphere j))) ∧ (∀ μ ≠ 0, y μ ≠ 0) ∧
      (∀ μ, ‖y μ‖ ≤ D.radius) ∧
      (∀ μ θ, pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (y μ) ∈ hitSet ξ m.value ∧
        m.level.incl (G μ θ) =
          hitPoint ξ m.value (pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (y μ))) ∧
      ∀ᶠ μ in 𝓝 (0 : ℝ), (∀ b, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
          (EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) (G μ) (m.belt b)) ∧
        ∀ H : Path (m.level.incl (m.sphere j m.spherePoint)) (m.level.incl (G μ m.spherePoint)),
          (∀ t : I, H t = m.level.incl (G ((t : ℝ) * μ) m.spherePoint)) →
          ∀ (hc : Continuous (G μ)) (b : Fin β),
            m.entryWith (G μ) hc (m.orient j) ((m.arc j).trans H) b = m.entry j b := by
  classical
  have hdim := m.dim_eq
  have hp : m.high j ∈ f.criticalPoints :=
    (show m.high j ∈ ξ.criticalOfIndex (q + 3) from m.range_high ▸ mem_range_self j).1
  obtain ⟨H, hH, hrange, sc, hsc, hsc0, hscinj, hscr, hform⟩ :=
    exists_sphereChart (d := q + 2) ξ D hp m.level m.value_pos hD hreg
  set r := D.radius with hr
  set S := m.sphere j with hS
  have hSe := m.isSmoothEmbedding_sphere j
  have hSinj : Injective S := hSe.isEmbedding.injective
  have : Nonempty (HandleSphere (q + 3)) := ⟨m.spherePoint⟩
  have : Nonempty (HandleSphere (q + 3) × EuclideanSpace ℝ (Fin (k + 2 - (q + 2 + 1)))) :=
    ⟨(m.spherePoint, 0)⟩
  have : Nonempty m.level.manifold := ⟨S m.spherePoint⟩
  have hrange' : range (fun θ => H (θ, 0)) = range S := by
    rw [hrange, hS, m.range_sphere]
  have hHinj : Injective H := hH.isOpenEmbedding.injective
  have hex : ∀ θ, ∃ θ', H (θ', 0) = S θ := fun θ => by
    have h : S θ ∈ range (fun θ => H (θ, 0)) := hrange' ▸ mem_range_self θ
    exact h
  have hex' : ∀ θ, ∃ θ', S θ' = H (θ, 0) := fun θ => by
    have h : H (θ, 0) ∈ range S := hrange' ▸ mem_range_self θ
    exact h
  choose φ hφ using hex
  choose ψ hψ using hex'
  have hφψ : ∀ θ, φ (ψ θ) = θ := fun θ =>
    (Prod.ext_iff.mp (hHinj ((hφ (ψ θ)).trans (hψ θ)))).1
  have hψφ : ∀ θ, ψ (φ θ) = θ := fun θ => hSinj ((hψ (φ θ)).trans (hφ θ))
  have hφs : ContMDiff (𝓡 (q + 2)) (𝓡 (q + 2)) ∞ φ := by
    have e : φ = fun θ => (invFun H (S θ)).1 := funext fun θ => by
      rw [← hφ θ, leftInverse_invFun hHinj]
    rw [e]
    intro θ
    have h := contMDiffAt_invFun_of_isSmoothOpenEmbedding hH (φ θ, 0)
    rw [hφ θ] at h
    exact (h.comp θ (hSe.isImmersion.contMDiff θ)).fst
  have hHs : ContMDiff ((𝓡 (q + 2)).prod (𝓡 (k + 2 - (q + 2 + 1)))) (manifoldModel (k + 1)) ∞ H :=
    hH.isLocalDiffeomorph.contMDiff
  have hψs : ContMDiff (𝓡 (q + 2)) (𝓡 (q + 2)) ∞ ψ := by
    refine UnitField.contMDiff_of_comp_isSmoothEmbedding hSe ?_
    have e : S ∘ ψ = fun θ => H (θ, 0) := funext hψ
    rw [e]
    exact hHs.comp (contMDiff_id.prodMk contMDiff_const)
  let Φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3) :=
    { toFun := φ
      invFun := ψ
      left_inv := hψφ
      right_inv := hφψ
      contMDiff_toFun := hφs
      contMDiff_invFun := hψs }
  have : CompactSpace (HandleSphere (q + 3)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hint : IsOpen ((manifoldModel (k + 1)).interior m.level.manifold) :=
    ModelWithCorners.isOpen_interior (n := ∞) (by simp)
  obtain ⟨ε, hε, htube⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ (θ : HandleSphere (q + 3))
      (y : EuclideanSpace ℝ (Fin (k + 2 - (q + 2 + 1)))), ‖y‖ ≤ ε →
      H (θ, y) ∈ (manifoldModel (k + 1)).interior m.level.manifold \ K := by
    have h : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin (k + 2 - (q + 2 + 1)))),
        ∀ θ ∈ (univ : Set (HandleSphere (q + 3))),
          H (θ, y) ∈ (manifoldModel (k + 1)).interior m.level.manifold \ K := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun θ _ => ?_
      have hmem : H (θ, 0) ∈ (manifoldModel (k + 1)).interior m.level.manifold \ K := by
        rw [← hψ θ]
        exact ⟨m.sphere_interior j (mem_range_self _),
          fun h => Set.disjoint_left.mp hKS h (mem_range_self _)⟩
      have hc : Continuous fun z : EuclideanSpace ℝ (Fin (k + 2 - (q + 2 + 1))) ×
          HandleSphere (q + 3) => H (z.2, z.1) :=
        hH.isOpenEmbedding.continuous.comp continuous_swap
      exact hc.continuousAt.preimage_mem_nhds ((hint.sdiff hK).mem_nhds hmem)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp h
    refine ⟨δ / 2, half_pos hδ, fun θ y hy => hb ?_ θ (mem_univ _)⟩
    rw [dist_zero_right]
    linarith
  have hm : 0 < k + 2 - (q + 2 + 1) := by omega
  set e₀ : EuclideanSpace ℝ (Fin (k + 2 - (q + 2 + 1))) := EuclideanSpace.single ⟨0, hm⟩ 1 with he₀
  have he₀n : ‖e₀‖ = 1 := by
    rw [he₀, PiLp.norm_single, norm_one]
  have he₀0 : e₀ ≠ 0 := fun h => by
    rw [h, norm_zero] at he₀n
    exact zero_ne_one he₀n
  set τ : ℝ → ℝ := fun μ => ε * (μ / √(1 + μ ^ 2)) with hτ
  have hτs : ContDiff ℝ ∞ τ := by
    have h : ContDiff ℝ ∞ fun μ : ℝ => √(1 + μ ^ 2) :=
      (contDiff_const.add (contDiff_id.pow 2)).sqrt fun μ => by positivity
    exact contDiff_const.mul (contDiff_id.div h fun μ => (Real.sqrt_pos.mpr (by positivity)).ne')
  have hτ0 : τ 0 = 0 := by simp [hτ]
  have hτne : ∀ μ, μ ≠ 0 → τ μ ≠ 0 := fun μ hμ =>
    mul_ne_zero hε.ne' (div_ne_zero hμ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hτle : ∀ μ, ‖τ μ • e₀‖ ≤ ε := by
    intro μ
    rw [norm_smul, he₀n, mul_one, Real.norm_eq_abs, hτ]
    change |ε * (μ / √(1 + μ ^ 2))| ≤ ε
    rw [abs_mul, abs_of_pos hε, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_of_le_one_right hε.le ((div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr ?_)
    exact Real.abs_le_sqrt (by linarith)
  set G : ℝ → HandleSphere (q + 3) → m.level.manifold := fun μ θ => H (φ θ, τ μ • e₀) with hG
  have hGs : ContMDiff (𝓘(ℝ).prod (𝓡 (q + 2))) (manifoldModel (k + 1)) ∞ (uncurry G) := by
    have h₁ : ContMDiff (𝓘(ℝ).prod (𝓡 (q + 2))) (𝓡 (k + 2 - (q + 2 + 1))) ∞
        (fun z : ℝ × HandleSphere (q + 3) => τ z.1 • e₀) :=
      (hτs.smul contDiff_const).contMDiff.comp contMDiff_fst
    exact hHs.comp ((hφs.comp contMDiff_snd).prodMk h₁)
  have hG0 : G 0 = S := funext fun θ => by
    change H (φ θ, τ 0 • e₀) = S θ
    rw [hτ0, zero_smul, hφ]
  have hGemb : ∀ μ, Manifold.IsSmoothEmbedding (𝓡 (q + 2)) (manifoldModel (k + 1)) ∞ (G μ) := by
    intro μ
    set y₀ := τ μ • e₀ with hy₀
    let T : (HandleSphere (q + 3) × EuclideanSpace ℝ (Fin (k + 2 - (q + 2 + 1))))
        ≃ₘ⟮(𝓡 (q + 2)).prod (𝓡 (k + 2 - (q + 2 + 1))),
          (𝓡 (q + 2)).prod (𝓡 (k + 2 - (q + 2 + 1)))⟯
        (HandleSphere (q + 3) × EuclideanSpace ℝ (Fin (k + 2 - (q + 2 + 1)))) :=
      Φ.prodCongr
        { toEquiv := Equiv.addLeft y₀
          contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
          contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
    have hHT : IsSmoothOpenEmbedding ((𝓡 (q + 2)).prod (𝓡 (k + 2 - (q + 2 + 1))))
        (manifoldModel (k + 1)) (H ∘ T) :=
      ⟨hH.isOpenEmbedding.comp T.toHomeomorph.isOpenEmbedding, fun z =>
        IsLocalDiffeomorphAt.comp (K := manifoldModel (k + 1)) (P := m.level.manifold)
          (T.isLocalDiffeomorph z) (hH.isLocalDiffeomorph (T z))⟩
    have h := isSmoothEmbedding_slice (d := q + 2) (by omega) (by omega) hHT
    have e : (fun θ => (H ∘ T) (θ, 0)) = G μ := funext fun θ => by
      change H (φ θ, y₀ + 0) = H (φ θ, τ μ • e₀)
      rw [add_zero]
    rwa [e] at h
  have hGint : ∀ μ θ, G μ θ ∈ (manifoldModel (k + 1)).interior m.level.manifold ∧ G μ θ ∉ K :=
    fun μ θ => htube _ _ (hτle μ)
  set y : ℝ → EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) := fun μ => sc (τ μ • e₀) with hy
  have hyc : Continuous y := hsc.continuous.comp (hτs.continuous.smul continuous_const)
  have hy0 : y 0 = 0 := by
    change sc (τ 0 • e₀) = 0
    rw [hτ0, zero_smul]
    exact hsc0
  have hyne : ∀ μ ≠ 0, y μ ≠ 0 := fun μ hμ h => by
    refine (smul_ne_zero (hτne μ hμ) he₀0) (hscinj ?_)
    rw [hsc0]
    exact h
  refine ⟨Φ, G, y, hGs, hG0, hyc, hy0, hGemb, hGint, fun μ hμ => ?_, hyne,
    fun μ => hscr _, fun μ θ => hform (φ θ) (τ μ • e₀), ?_⟩
  · refine Set.disjoint_left.mpr fun z ⟨θ, hθ⟩ ⟨θ', hθ'⟩ => ?_
    have h : H (φ θ, τ μ • e₀) = H (φ θ', 0) := hθ.trans (hθ'.symm.trans (hφ θ').symm)
    exact (smul_ne_zero (hτne μ hμ) he₀0) (Prod.ext_iff.mp (hHinj h)).2
  · have hmkS : ∀ μ θ, G μ θ ∈ (manifoldModel (k + 1)).interior m.level.manifold :=
      fun μ θ => (hGint μ θ).1
    let G' : ℝ → HandleSphere (q + 3) → m.LevelInterior := fun μ θ =>
      ManifoldInterior.mk (G μ θ) (hmkS μ θ)
    have hG's : ContMDiff (𝓘(ℝ).prod (𝓡 (q + 2))) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (uncurry G') :=
      fun z => ManifoldInterior.contMDiffAt_iff_val.mpr (hGs z)
    have hG'0 : G' 0 = m.sphereInterior j := funext fun θ =>
      ManifoldInterior.val_injective (congrFun hG0 θ)
    have : CompactSpace (HandleSphere (s + 4)) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have : T2Space m.LevelInterior := inferInstance
    have hTs : ∀ b, ContMDiff (𝓡 (s + 3)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (m.beltInterior b) := fun b =>
      (ManifoldInterior.isSmoothEmbedding_mk (m.isSmoothEmbedding_belt b) fun y =>
        m.belt_interior b (mem_range_self y)).isImmersion.contMDiff
    have htr : ∀ b, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
        (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, Fin (k + 1) → ℝ) (G' 0) (m.beltInterior b) := by
      intro b
      rw [hG'0]
      exact (m.isTransverse_interior_iff (m.sphereInterior j) b).mpr (m.isTransverse j b)
    have key := fun b => exists_transverse_persistence (V := m.LevelInterior) m.model (m.orient j)
      (m.normalInterior b) hG's (hTs b) (htr b)
    choose P ε' hε' hP hbij using key
    have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ b, μ ∈ Ioo (-ε' b) (ε' b) :=
      eventually_all.mpr fun b => Ioo_mem_nhds (neg_neg_of_pos (hε' b)) (hε' b)
    filter_upwards [hev] with μ hμ
    have hsign : ∀ (ν : ℝ) (b : Fin β) (z : HandleSphere (q + 3)) (w : HandleSphere (s + 4)),
        intersectionSign m.model (m.orient j) (m.normalInterior b) (G' ν) z w =
          intersectionSign m.model (m.orient j) (m.normal b) (G ν) z w := by
      intro ν b z w
      unfold intersectionSign
      rw [m.crossingDerivative_interior]
      rfl
    have htrμ : ∀ b, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
        (EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) (G μ) (m.belt b) := fun b =>
      (m.isTransverse_interior_iff (G' μ) b).mp (hbij b μ (hμ b)).2.2
    refine ⟨htrμ, ?_⟩
    have hFc : Continuous fun z : I × HandleSphere (q + 3) =>
        m.level.incl (G ((z.1 : ℝ) * μ) z.2) :=
      m.continuous_incl.comp (hGs.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
          continuous_snd))
    set F : C(I × HandleSphere (q + 3), c.total) := ⟨_, hFc⟩ with hF
    have hF0 : ∀ z, F (0, z) = m.level.incl (S z) := fun z => by
      change m.level.incl (G (0 * μ) z) = _
      rw [zero_mul, hG0]
    have hF1 : ∀ z, F (1, z) = m.level.incl (G μ z) := fun z => by
      change m.level.incl (G (1 * μ) z) = _
      rw [one_mul]
    let Hp : Path (m.level.incl (S m.spherePoint)) (m.level.incl (G μ m.spherePoint)) :=
      { toFun := fun t => F (t, m.spherePoint)
        continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
        source' := hF0 _
        target' := hF1 _ }
    intro Hp' hHp' hc b
    obtain rfl : Hp' = Hp := Path.ext (funext fun t => hHp' t)
    have hsc : SimplyConnectedSpace (HandleSphere (q + 3)) :=
      simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
    have hsc' : SimplyConnectedSpace (HandleSphere (s + 4)) :=
      simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
    obtain ⟨hbij₁, hsgn, -⟩ := hbij b μ (hμ b)
    have hmeet : ∀ (ν : ℝ) (p : HandleSphere (q + 3) × HandleSphere (s + 4)),
        G' ν p.1 = m.beltInterior b p.2 ↔ G ν p.1 = m.belt b p.2 := fun ν p =>
      ⟨fun h => congrArg ManifoldInterior.val h, fun h => ManifoldInterior.val_injective h⟩
    unfold Marking.entryWith Marking.entry
    have hfin : ∀ {T : HandleSphere (q + 3) → m.level.manifold}
        (g : (p : HandleSphere (q + 3) × HandleSphere (s + 4)) → T p.1 = m.belt b p.2 →
          MonoidAlgebra ℤ (FundamentalGroup c.total x)),
        ∑ᶠ p, ∑ᶠ h : T p.1 = m.belt b p.2, g p h =
          ∑ᶠ p ∈ {p : HandleSphere (q + 3) × HandleSphere (s + 4) | T p.1 = m.belt b p.2},
            if h : T p.1 = m.belt b p.2 then g p h else 0 := by
      intro T g
      refine finsum_congr fun p => ?_
      rw [finsum_eq_dif, finsum_eq_dif]
      by_cases h : T p.1 = m.belt b p.2
      · have h' : p ∈ {p : HandleSphere (q + 3) × HandleSphere (s + 4) |
            T p.1 = m.belt b p.2} := h
        rw [dite_eq_left h, dite_eq_left h']
      · have h' : p ∉ {p : HandleSphere (q + 3) × HandleSphere (s + 4) |
            T p.1 = m.belt b p.2} := h
        rw [dite_eq_right h, dite_eq_right h']
    rw [hfin, hfin]
    symm
    have hset : ∀ ν : ℝ, {p : HandleSphere (q + 3) × HandleSphere (s + 4) |
        G' ν p.1 = m.beltInterior b p.2} = {p | G ν p.1 = m.belt b p.2} :=
      fun ν => Set.ext fun p => hmeet ν p
    have hbij₂ : BijOn (fun p => P b p μ)
        {p : HandleSphere (q + 3) × HandleSphere (s + 4) | S p.1 = m.belt b p.2}
        {p | G μ p.1 = m.belt b p.2} := by
      have h := hbij₁
      rw [hset μ] at h
      have h0 : {p : HandleSphere (q + 3) × HandleSphere (s + 4) |
          G' 0 p.1 = m.beltInterior b p.2} = {p | S p.1 = m.belt b p.2} := by
        rw [hset 0, hG0]
      rwa [h0] at h
    refine finsum_mem_eq_of_bijOn _ hbij₂ fun p hp => ?_
    have hp' : S p.1 = m.belt b p.2 := hp
    have hpμ : G μ (P b p μ).1 = m.belt b (P b p μ).2 := hbij₂.mapsTo hp
    rw [dite_eq_left hp', dite_eq_left hpμ]
    have hp0 : G' 0 p.1 = m.beltInterior b p.2 := (hmeet 0 p).mpr (by rw [hG0]; exact hp')
    have hs : intersectionSign m.model (m.orient j) (m.normal b) (G μ) (P b p μ).1
        (P b p μ).2 = intersectionSign m.model (m.orient j) (m.normal b) S p.1 p.2 := by
      rw [← hsign, ← hG0, ← hsign]
      exact hsgn p hp0
    obtain ⟨hPp, hPc⟩ := hP b p hp0
    have hseg : ∀ t : I, (t : ℝ) * μ ∈ Ioo (-ε' b) (ε' b) := by
      intro t
      obtain ⟨h₁, h₂⟩ := hμ b
      have h : |(t : ℝ) * μ| < ε' b := by
        rw [abs_mul, abs_of_nonneg t.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans_lt (abs_lt.mpr ⟨h₁, h₂⟩)
      exact abs_lt.mp h
    have hγc : Continuous fun t : I => P b p ((t : ℝ) * μ) :=
      hPc.comp_continuous (continuous_subtype_val.mul continuous_const) hseg
    have hγ0 : P b p (((0 : I) : ℝ) * μ) = p := by rw [Icc.coe_zero, zero_mul, hPp]
    have hγ1 : P b p (((1 : I) : ℝ) * μ) = P b p μ := by rw [Icc.coe_one, one_mul]
    let γ₁ : Path p.1 (P b p μ).1 :=
      { toFun := fun t => (P b p ((t : ℝ) * μ)).1
        continuous_toFun := continuous_fst.comp hγc
        source' := congrArg Prod.fst hγ0
        target' := congrArg Prod.fst hγ1 }
    let γ₂ : Path p.2 (P b p μ).2 :=
      { toFun := fun t => (P b p ((t : ℝ) * μ)).2
        continuous_toFun := continuous_snd.comp hγc
        source' := congrArg Prod.snd hγ0
        target' := congrArg Prod.snd hγ1 }
    have hγ : ∀ t : I, F (t, γ₁ t) = (⟨m.level.incl ∘ m.belt b, m.continuous_incl_belt b⟩ :
        C(HandleSphere (s + 4), c.total)) (γ₂ t) := by
      intro t
      have h := (hbij b _ (hseg t)).1.mapsTo (show p ∈
        {p | G' 0 p.1 = m.beltInterior b p.2} from hp0)
      exact congrArg (m.level.incl ∘ ManifoldInterior.val) h
    have hcross := fromPath_pushOff F
      (⟨m.level.incl ∘ m.belt b, m.continuous_incl_belt b⟩ : C(HandleSphere (s + 4), c.total))
      (S₀ := ⟨m.level.incl ∘ S, m.continuous_incl_sphere j⟩)
      (S₁ := ⟨m.level.incl ∘ G μ, m.continuous_incl.comp hc⟩) hF0 hF1
      (PathConnectedSpace.somePath m.spherePoint p.1) γ₁
      (PathConnectedSpace.somePath m.spherePoint (P b p μ).1)
      (SimplyConnectedSpace.paths_homotopic _ _) γ₂
      (PathConnectedSpace.somePath p.2 m.beltPoint)
      (PathConnectedSpace.somePath (P b p μ).2 m.beltPoint)
      (SimplyConnectedSpace.paths_homotopic _ _) hγ (m.arc j) (m.arc' b) Hp (fun _ => rfl)
      (congrArg m.level.incl hp') (congrArg m.level.incl hpμ)
    refine congrArg₂ MonoidAlgebra.single (congrArg (·⁻¹) ?_) hs.symm
    exact congrArg FundamentalGroup.fromPath hcross.symm

end Novikov.SmoothCobordism.HandleSlide
