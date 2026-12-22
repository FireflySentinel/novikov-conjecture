module

public import Novikov.SmoothCobordism.Basic
public import Novikov.SmoothCobordism.SphereSum.Move
public import Novikov.SmoothCobordism.SphereSum.Traced
public import Novikov.SmoothCobordism.HandleSlide.Point
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.SphereSum

open Whitney

theorem homotopic_of_square {X : Type*} [TopologicalSpace X] {H : unitInterval × unitInterval → X}
    (hH : Continuous H) {x₀₀ x₁₀ x₀₁ x₁₁ : X} (a : Path x₀₀ x₁₀) (b : Path x₁₀ x₁₁)
    (c : Path x₀₀ x₀₁) (d : Path x₀₁ x₁₁) (ha : ∀ s, a s = H (s, 0)) (hb : ∀ s, b s = H (1, s))
    (hc : ∀ s, c s = H (0, s)) (hd : ∀ s, d s = H (s, 1)) :
    Path.Homotopic (a.trans b) (c.trans d) := by
  obtain rfl : x₀₀ = H (0, 0) := a.source.symm.trans (ha 0)
  obtain rfl : x₁₀ = H (1, 0) := a.target.symm.trans (ha 1)
  obtain rfl : x₀₁ = H (0, 1) := c.target.symm.trans (hc 1)
  obtain rfl : x₁₁ = H (1, 1) := b.target.symm.trans (hb 1)
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.mpr zero_le_one)
  set e : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩ with he
  have h : Path.Homotopic ((e.prod (Path.refl 0)).trans ((Path.refl 1).prod e))
      (((Path.refl 0).prod e).trans (e.prod (Path.refl 1))) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have h' := h.map ⟨H, hH⟩
  rw [Path.map_trans, Path.map_trans] at h'
  have ea : a = (e.prod (Path.refl 0)).map hH := Path.ext (funext ha)
  have eb : b = ((Path.refl 1).prod e).map hH := Path.ext (funext hb)
  have ec : c = ((Path.refl 0).prod e).map hH := Path.ext (funext hc)
  have ed : d = (e.prod (Path.refl 1)).map hH := Path.ext (funext hd)
  rw [ea, eb, ec, ed]
  exact h'

theorem exists_isotopy_of_track {EM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace M] [T2Space M] [ChartedSpace EM M]
    [IsManifold 𝓘(ℝ, EM) ∞ M] (A : Ambient EM M) {U : Set M} :
    letI := A.copyRetract
    ∀ p : ℝ × A.Copy → A.Copy, IsDiffeomorphism (track p) → (∀ x, p (0, x) = x) →
      ∀ K : Set A.Copy, IsCompact K → K ⊆ A.ofCopy ⁻¹' U → (∀ t : ℝ, ∀ x ∉ K, p (t, x) = x) →
      ∃ F : Isotopy M M,
        F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M)
          (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M) ∧
        F.slice 0 = Homeomorph.refl M ∧ IsCompact F.support ∧ F.support ⊆ U ∧
        ∀ (t : unitInterval) x, F.slice t x = A.ofCopy (p (t, A.toCopy x)) := by
  let _ := A.copyRetract
  intro p h h₀ K hK hKU hfix
  set q : ℝ × A.Copy → A.Copy := fun z => (h.toHomeomorph.symm z).2 with hq
  have hfst : ∀ z, (h.toHomeomorph.symm z).1 = z.1 := fun z => by
    have := congrArg Prod.fst (h.toHomeomorph.apply_symm_apply z)
    exact this
  have hl : ∀ t y, q (t, p (t, y)) = y := fun t y =>
    congrArg Prod.snd (h.toHomeomorph.symm_apply_apply (t, y))
  have hr : ∀ t y, p (t, q (t, y)) = y := fun t y => by
    have e : h.toHomeomorph.symm (t, y) = (t, q (t, y)) := Prod.ext (hfst (t, y)) rfl
    have := congrArg Prod.snd (h.toHomeomorph.apply_symm_apply (t, y))
    rwa [e] at this
  have smooth : ∀ π : ℝ × A.Copy → A.Copy, (∀ z, DifferentialTopology.SmoothAt π z) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM)) 𝓘(ℝ, EM) ∞
        (uncurry fun t x => A.ofCopy (π (t, A.toCopy x))) := by
    intro π hπ z
    have : Nonempty (ℝ × A.Copy) := ⟨(z.1, A.toCopy z.2)⟩
    have hamb : ∀ w : ℝ × M, ambientMap π (w.1, A.e w.2) = A.e (A.ofCopy (π (w.1, A.toCopy w.2))) :=
      fun w => (ambientMap_embed π (w.1, A.toCopy w.2)).trans (A.e_ofCopy _).symm
    have hc : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin A.N))
        𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (ambientMap π) (z.1, A.e z.2) :=
      (show ContDiffAt ℝ ∞ (ambientMap π) (z.1, A.e z.2) from
        (hπ (z.1, A.toCopy z.2)).self_of_nhds).contMDiffAt
    have hi : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin A.N)) ∞
        (fun w : ℝ × M => (w.1, A.e w.2)) z :=
      contMDiffAt_fst.prodMk_space (A.contMDiff.contMDiffAt.comp z contMDiffAt_snd)
    have hrt : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EM) ∞ A.retract
        (ambientMap π (z.1, A.e z.2)) := by
      rw [hamb]
      exact (A.contMDiffAt_retract _).self_of_nhds
    refine (hrt.comp z (hc.comp z hi)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    change A.ofCopy (π (w.1, A.toCopy w.2)) = A.retract (ambientMap π (w.1, A.e w.2))
    rw [hamb, A.retract_e]
  have hp : ∀ z, DifferentialTopology.SmoothAt p z := fun z =>
    (h.localDiffeoAt z).smoothAt.thenComp (DifferentialTopology.SmoothAt.snd _)
  have hq' : ∀ z, DifferentialTopology.SmoothAt q z := fun z =>
    ((IsDiffeomorphism.symm (g := h.toHomeomorph) h).localDiffeoAt z).smoothAt.thenComp
      (DifferentialTopology.SmoothAt.snd _)
  have hΦ := smooth p hp
  have hΨ := smooth q hq'
  have hli : ∀ (t : ℝ) (x : M), A.ofCopy (q (t, A.toCopy (A.ofCopy (p (t, A.toCopy x))))) = x :=
    fun t x => by
      rw [show A.toCopy (A.ofCopy (p (t, A.toCopy x))) = p (t, A.toCopy x) from
        (copyHomeomorph A).apply_symm_apply _, hl, A.ofCopy_toCopy]
  have hri : ∀ (t : ℝ) (x : M), A.ofCopy (p (t, A.toCopy (A.ofCopy (q (t, A.toCopy x))))) = x :=
    fun t x => by
      rw [show A.toCopy (A.ofCopy (q (t, A.toCopy x))) = q (t, A.toCopy x) from
        (copyHomeomorph A).apply_symm_apply _, hr, A.ofCopy_toCopy]
  set F := Novikov.Isotopy.ofInverse hΦ.continuous hΨ.continuous hli hri with hF
  have hs : ∀ (t : unitInterval) x, F.slice t x = A.ofCopy (p (t, A.toCopy x)) := fun _ _ => rfl
  set K' : Set M := A.ofCopy '' K with hK'
  have hK'c : IsCompact K' := hK.image (copyHomeomorph A).symm.continuous
  have hfix' : ∀ (t : ℝ) x, x ∉ K' → A.ofCopy (p (t, A.toCopy x)) = x := fun t x hx => by
    rw [hfix t _ fun hm => hx ⟨_, hm, A.ofCopy_toCopy x⟩, A.ofCopy_toCopy]
  have hsupp : F.support ⊆ K' := by
    refine closure_minimal (fun x hx => ?_) hK'c.isClosed
    obtain ⟨t, ht⟩ := hx
    by_contra hxK
    refine ht ?_
    rw [hs, hs, hfix' _ x hxK]
    exact (hfix' _ x hxK).symm
  refine ⟨F, Novikov.Isotopy.isSmooth_ofInverse hΦ hΨ hli hri, Homeomorph.ext fun x => ?_,
    hK'c.of_isClosed_subset isClosed_closure hsupp, hsupp.trans ?_, hs⟩
  · rw [hs]
    change A.ofCopy (p (0, A.toCopy x)) = x
    rw [h₀, A.ofCopy_toCopy]
  · rintro _ ⟨y, hy, rfl⟩
    exact hKU hy

theorem exists_sphereSum_supported {EM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] {p n : ℕ} (hn : 1 ≤ n)
    (hdim : finrank ℝ EM = p + 1 + n)
    (Θ : PartialDiffeomorph 𝓘(ℝ, Model p n) 𝓘(ℝ, EM) (Model p n) M ∞)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 2, ((0, t, 0) : Model p n) ∈ Θ.source) (hdisc : disc p n ⊆ Θ.source)
    {S : HandleSphere (p + 1) → M}
    (hS : Manifold.IsSmoothEmbedding (𝓡 p) 𝓘(ℝ, EM) ∞ S)
    (hSdisc : Disjoint (range S) (Θ '' disc p n))
    (σ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) (𝓡 p) (EuclideanSpace ℝ (Fin p))
      (HandleSphere (p + 1)) ∞)
    (h0σ : (0 : EuclideanSpace ℝ (Fin p)) ∈ σ.source) {U : Set M} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hSU : S (σ 0) ∈ U) (hΘU : Θ 0 ∈ U)
    (hUdisc : Disjoint U (Θ '' disc p n)) {O : Set M} (hO : IsOpen O) (hUO : U ⊆ O)
    (hsegO : ∀ t ∈ Icc (0 : ℝ) 2, Θ (0, t, 0) ∈ O) {ρ : ℝ} (hρ : 0 < ρ) (k₀ : ℝ) :
    ∃ (F : Isotopy M M) (r k : ℝ),
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M) ∧
      F.slice 0 = Homeomorph.refl M ∧ IsCompact F.support ∧ (Θ '' disc p n ⊆ O → F.support ⊆ O) ∧
      (∃ (Φ : M ≃ₜ M) (γ : ℝ → ℝ) (P : Model p n → Model p n),
        (∀ m ∉ U, Φ m = m) ∧ (∀ q ∈ disc p n, Φ (Θ q) = Θ q) ∧ Continuous γ ∧ γ 0 = 0 ∧
        γ 1 = 1 ∧ (∀ l, γ l ∈ Icc (0 : ℝ) 1) ∧ Continuous P ∧ (∀ q, (P q).2.1 = q.2.1) ∧
        (∀ q, 2 ≤ q.2.1 → P q = q) ∧ (∀ y : EuclideanSpace ℝ (Fin p), P (y, 0, 0) = (y, 0, 0)) ∧
      (∀ q, ‖(P q).1 - q.1‖ ≤ 1) ∧
        (∀ y, ‖y‖ ≤ 2 * r → y ∈ σ.source ∧ S (σ y) = Φ (Θ (y, 0, 0)) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, P (profile n k r (s, y)) ∈ Θ.source) ∧
          ∀ l : unitInterval, F.slice l (S (σ y)) = Φ (Θ (P (profile n k r (γ l, y))))) ∧
        ∀ y, y ∉ σ '' ball 0 r → ∀ l : unitInterval, F.slice l (S y) = S y) ∧
      0 < r ∧ r ≤ ρ ∧ k₀ ≤ k ∧
      closedBall 0 r ⊆ σ.source ∧
      (∀ y, y ∉ σ '' ball 0 r → F.slice 1 (S y) = S y) ∧
      (∀ x, ‖x‖ ≤ r / 2 → F.slice 1 (S (σ x)) = Θ (discPoint n ((k / r) • x))) ∧
      (∀ x, r / 2 ≤ ‖x‖ → ‖x‖ ≤ r → F.slice 1 (S (σ x)) ∈ O) ∧
      ∃ τ : Path (S (σ 0)) (Θ 0), range τ ⊆ U ∧ ∀ x, ‖x‖ = r →
        ∃ (a : Path (S (σ 0)) (S (σ x))) (ν : Path (Θ (0, 4, 0)) (S (σ x)))
          (ζ : Path (Θ 0) (Θ (0, 4, 0))),
          (∀ s : unitInterval, a s = S (σ ((s : ℝ) • x))) ∧
          (∀ s : unitInterval, ν s = F.slice 1 (S (σ ((s : ℝ) • x)))) ∧
          (∀ s : unitInterval, ζ s = Θ (0, 4 * (s : ℝ), 0)) ∧
          Path.Homotopic a ((τ.trans ζ).trans ν) := by
  have : Nonempty M := ⟨S (σ 0)⟩
  obtain ⟨A⟩ := nonempty_ambient EM M
  let _ := A.copyRetract
  have hSi : Injective S := hS.isEmbedding.injective
  have hSc : Continuous S := hS.isEmbedding.continuous
  have h0Θ : (0 : Model p n) ∈ Θ.source := hseg 0 ⟨le_rfl, zero_le_two⟩
  have hModel : finrank ℝ (Model p n) = finrank ℝ EM := by
    rw [finrank_prod, finrank_prod, finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, hdim]
    omega
  have hΘs : ∀ z ∈ Θ.source, ContMDiffAt 𝓘(ℝ, Model p n) 𝓘(ℝ, EM) ∞ Θ z := fun z hz =>
    Θ.contMDiffOn_toFun.contMDiffAt (Θ.open_source.mem_nhds hz)
  have hΘis : ∀ m ∈ Θ.target, ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, Model p n) ∞ Θ.invFun m := fun m hm =>
    Θ.contMDiffOn_invFun.contMDiffAt (Θ.open_target.mem_nhds hm)
  have hΘd : Injective (mfderiv 𝓘(ℝ, Model p n) 𝓘(ℝ, EM) Θ 0) := by
    have e : Θ.invFun ∘ Θ =ᶠ[𝓝 0] _root_.id := by
      filter_upwards [Θ.open_source.mem_nhds h0Θ] with z hz
      exact Θ.left_inv' hz
    refine injective_mfderiv_of_eventually_leftInverse ((hΘs 0 h0Θ).mdifferentiableAt (by simp))
      ((hΘis _ (Θ.map_source' h0Θ)).mdifferentiableAt (by simp)) e ?_
    rw [mfderiv_id]
    exact fun _ _ hab => hab
  obtain ⟨j, hj, hjd, hj0⟩ := exists_thickening hdim hS σ h0σ
  have hj00 : j 0 = S (σ 0) := hj0.self_of_nhds
  obtain ⟨e₁, he₁, hmove⟩ := exists_move A hModel hj hjd
    (Filter.mem_of_superset (Θ.open_source.mem_nhds h0Θ) hΘs) hΘd hU hUc (hj00 ▸ hSU) hΘU
  obtain ⟨F₁, hF₁, hF₁0, -, hF₁s, hF₁1⟩ := exists_isotopy_of_isAmbientIsotopyEnd A e₁ he₁
  set φ : M ≃ₜ M := F₁.slice 1 with hφ
  obtain ⟨hφs, hφis⟩ := Novikov.Isotopy.contMDiff_slice F₁ hF₁ 1
  rw [← hφ] at hφs hφis
  have hφoff : ∀ m ∉ U, φ m = m := by
    intro m hm
    by_contra h
    refine hm (hF₁s (subset_closure ⟨1, ?_⟩))
    rwa [hF₁0]
  have hφmem : ∀ (V : Set M), U ⊆ V → ∀ m ∈ V, φ.symm m ∈ V := by
    intro V hUV m hm
    by_contra h
    have h₁ := hφoff _ fun hu => h (hUV hu)
    rw [φ.apply_symm_apply] at h₁
    exact h (h₁ ▸ hm)
  have hφdisc : ∀ q ∈ disc p n, φ (Θ q) = Θ q := fun q hq =>
    hφoff _ fun h => disjoint_left.mp hUdisc h (mem_image_of_mem _ hq)
  set J : HandleSphere (p + 1) → M := φ ∘ S with hJ
  have hJi : Injective J := φ.injective.comp hSi
  have hJc : Continuous J := φ.continuous.comp hSc
  have hJdisc : ∀ y, ∀ q ∈ disc p n, J y ≠ Θ q := by
    intro y q hq h
    have h₁ : S y = Θ q := φ.injective (h.trans (hφdisc q hq).symm)
    exact disjoint_left.mp hSdisc (mem_range_self y) ⟨q, hq, h₁.symm⟩
  obtain ⟨r₀, hr₀, hJσ⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x : EuclideanSpace ℝ (Fin p), ‖x‖ ≤ r₀ →
      x ∈ σ.source ∧ ((x, 0, 0) : Model p n) ∈ Θ.source ∧ J (σ x) = Θ (x, 0, 0) := by
    have ht : Tendsto (fun x : EuclideanSpace ℝ (Fin p) => ((x, 0, 0) : Model p n)) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto _
    have h : ∀ᶠ x : EuclideanSpace ℝ (Fin p) in 𝓝 0,
        x ∈ σ.source ∧ ((x, 0, 0) : Model p n) ∈ Θ.source ∧ J (σ x) = Θ (x, 0, 0) := by
      filter_upwards [σ.open_source.mem_nhds h0σ, ht.eventually (Θ.open_source.mem_nhds h0Θ), hmove,
        hj0] with x h₁ h₂ h₃ h₄
      refine ⟨h₁, h₂, ?_⟩
      change φ (S (σ x)) = Θ (x, 0, 0)
      rw [← h₄, hF₁1, h₃, A.ofCopy_toCopy]
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h
    exact ⟨ε / 2, half_pos hε, fun x hx => hb (by rw [dist_zero_right]; linarith)⟩
  have hJ0 : J (σ 0) = Θ 0 := (hJσ 0 (by simpa using hr₀.le)).2.2
  have hσo : ∀ s : ℝ, s ≤ r₀ → IsOpen (σ '' ball 0 s) := by
    intro s hs
    refine σ.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball fun x hx => ?_
    exact (hJσ x ((mem_ball_zero_iff.mp hx).le.trans hs)).1
  set J₀ : Set M := J '' (σ '' ball 0 r₀)ᶜ with hJ₀
  have hJ₀c : IsCompact J₀ := (hσo r₀ le_rfl).isClosed_compl.isCompact.image hJc
  have h0J₀ : Θ 0 ∉ J₀ := by
    rintro ⟨y, hy, h⟩
    exact hy ⟨0, mem_ball_self hr₀, (hJi (h.trans hJ0.symm)).symm⟩
  have hΘo : ∀ V : Set M, IsOpen V → IsOpen (Θ.source ∩ Θ ⁻¹' V) := fun V hV =>
    Θ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Θ.open_source hV
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp (hΘo _ hJ₀c.isClosed.isOpen_compl) 0
    ⟨h0Θ, h0J₀⟩
  have hgerm : ∀ q ∈ ball (0 : Model p n) r₁, ∀ y, J y = Θ q → q.2.1 = 0 := by
    intro q hq y h
    have hy : y ∈ σ '' ball 0 r₀ := by
      by_contra hy
      exact (hball hq).2 ⟨y, hy, h⟩
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' := hJσ x (mem_ball_zero_iff.mp hx).le
    have e : q = (x, 0, 0) := Θ.injOn (hball hq).1 hx'.2.1 (h.symm.trans hx'.2.2)
    rw [e]
  have htop : ((0, 2, 0) : Model p n) ∈ disc p n := by
    refine ⟨rfl, ?_⟩
    norm_num
  obtain ⟨δ, hδ, hbox⟩ := Metric.isOpen_iff.mp
    (hΘo _ (isCompact_range hJc).isClosed.isOpen_compl) (0, 2, 0)
    ⟨hdisc htop, fun ⟨y, h⟩ => hJdisc y _ htop h⟩
  obtain ⟨δ₀, hδ₀, hseg'⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      cthickening δ₀ ((fun t : ℝ => ((0, t, 0) : Model p n)) '' Icc 0 2) ⊆
        Θ.source ∩ Θ ⁻¹' O := by
    refine (isCompact_Icc.image (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))).exists_cthickening_subset_open (hΘo _ hO) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hseg t ht, hsegO t ht⟩
  set π : Model p n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
    fun q => (q.1, q.2.2) with hπ
  set T : Set (HandleSphere (p + 1)) := J ⁻¹' Θ.target with hT
  have hTo : IsOpen T := Θ.open_target.preimage hJc
  have hJs : ContMDiff (𝓡 p) 𝓘(ℝ, EM) ∞ J := hφs.comp hS.contMDiff
  have hπc : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hmap : ContMDiffOn (𝓡 p) 𝓘(ℝ, EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) ∞
      (fun y => π (Θ.invFun (J y))) T := fun y hy =>
    (hπc.contMDiff.contMDiffAt.comp y
      ((hΘis _ hy).comp y hJs.contMDiffAt)).contMDiffWithinAt
  have hdense : Dense ((fun y => π (Θ.invFun (J y))) '' T)ᶜ := by
    refine dense_compl_of_dimH_lt_finrank
      ((HandleSlide.dimH_image_le_of_contMDiffOn hTo hmap).trans_lt ?_)
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_add_of_pos_right hn
  have hsmall : 0 < min (min (min (r₁ / 2) δ) δ₀) 1 :=
    lt_min (lt_min (lt_min (half_pos hr₁) hδ) hδ₀) one_pos
  obtain ⟨v, hv, hvb⟩ := hdense.exists_mem_open isOpen_ball
    ⟨0, mem_ball_self hsmall⟩
  rw [mem_ball_zero_iff, lt_min_iff, lt_min_iff, lt_min_iff] at hvb
  obtain ⟨⟨⟨hvr, hvδ⟩, hvδ₀⟩, hv1⟩ := hvb
  set β : ℝ → ℝ := fun t => Real.smoothTransition ((t - r₁ / 4) / (r₁ / 4)) *
    Real.smoothTransition ((2 - δ / 4 - t) / (δ / 4)) with hβ
  set w : Model p n := (v.1, 0, v.2) with hw
  have hwn : ‖w‖ = ‖v‖ := by
    rw [hw, Prod.norm_def, Prod.norm_def, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v.2)]
  set P : Model p n → Model p n := fun q => q + β q.2.1 • w with hP
  set Q : Model p n → Model p n := fun q => q - β q.2.1 • w with hQ
  have hPt : ∀ q, (P q).2.1 = q.2.1 := fun q => by
    change q.2.1 + β q.2.1 * 0 = q.2.1
    rw [mul_zero, add_zero]
  have hQt : ∀ q, (Q q).2.1 = q.2.1 := fun q => by
    change q.2.1 - β q.2.1 * 0 = q.2.1
    rw [mul_zero, sub_zero]
  have hQP : ∀ q, Q (P q) = q := fun q => by
    change P q - β (P q).2.1 • w = q
    rw [hPt]
    exact add_sub_cancel_right _ _
  have hPi : Injective P := LeftInverse.injective hQP
  have hβs : ContDiff ℝ ∞ β :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hPs : ContDiff ℝ ∞ P :=
    contDiff_id.add ((hβs.comp (contDiff_fst.comp contDiff_snd)).smul contDiff_const)
  have hQs : ContDiff ℝ ∞ Q :=
    contDiff_id.sub ((hβs.comp (contDiff_fst.comp contDiff_snd)).smul contDiff_const)
  have hβ0 : ∀ t, t ≤ r₁ / 4 ∨ 2 - δ / 4 ≤ t → β t = 0 := by
    rintro t (ht | ht)
    · have : Real.smoothTransition ((t - r₁ / 4) / (r₁ / 4)) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      simp [hβ, this]
    · have : Real.smoothTransition ((2 - δ / 4 - t) / (δ / 4)) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      simp [hβ, this]
  have hβ1 : ∀ t, r₁ / 2 ≤ t → t ≤ 2 - δ / 2 → β t = 1 := by
    intro t h₁ h₂
    have a : Real.smoothTransition ((t - r₁ / 4) / (r₁ / 4)) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
    have b : Real.smoothTransition ((2 - δ / 4 - t) / (δ / 4)) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
    simp [hβ, a, b]
  have hβn : ∀ t, ‖β t • w‖ ≤ ‖v‖ := by
    intro t
    have h₀ : 0 ≤ β t := mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _)
    have h₁ : β t ≤ 1 := (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
    rw [norm_smul, Real.norm_of_nonneg h₀, hwn]
    exact mul_le_of_le_one_left (norm_nonneg v) h₁
  have hPid : ∀ q : Model p n, q.2.1 ≤ r₁ / 4 ∨ 2 - δ / 4 ≤ q.2.1 → P q = q := by
    intro q hq
    change q + β q.2.1 • w = q
    rw [hβ0 _ hq, zero_smul, add_zero]
  set seg : ℝ → Model p n := fun t => (0, t, 0) with hsegd
  have hsegn : ∀ t s : ℝ, dist (seg t) (seg s) = dist t s := by
    intro t s
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_eq_left dist_nonneg,
      max_eq_right dist_nonneg]
  set Z₁ : Set (Model p n) := (fun t => P (seg t)) '' Icc 0 2 with hZ₁
  have hZ₁c : IsCompact Z₁ :=
    isCompact_Icc.image (hPs.continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
  have hdiscc : IsCompact (disc p n) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const).inter
        (isClosed_le ((continuous_fst.norm.pow 2).add
          (((continuous_fst.comp continuous_snd).sub continuous_const).pow 2)) continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : Model p n)) (r := 4)).subset fun q hq => ?_
      obtain ⟨h₂, h₁⟩ := hq
      have ha : ‖q.1‖ ≤ 1 := by
        nlinarith [norm_nonneg q.1, sq_nonneg (q.2.1 - 3)]
      have hb : |q.2.1 - 3| ≤ 1 := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖q.1‖])
      rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, h₂, norm_zero, Real.norm_eq_abs]
      have := abs_le.mp hb
      exact max_le (ha.trans (by norm_num))
        (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num))
  have hPseg : ∀ t ∈ Icc (0 : ℝ) 2, P (seg t) ∈ Θ.source ∩ Θ ⁻¹' O := by
    intro t ht
    refine hseg' (mem_cthickening_of_dist_le _ (seg t) _ _ (mem_image_of_mem seg ht) ?_)
    change dist (seg t + β (seg t).2.1 • w) (seg t) ≤ δ₀
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (hβn _).trans hvδ₀.le
  have hPJ : ∀ t ∈ Icc (0 : ℝ) 2, ∀ y, J y = Θ (P (seg t)) → t = 0 := by
    intro t ht y h
    rcases le_or_gt t (r₁ / 2) with h₁ | h₁
    · have hm : P (seg t) ∈ ball (0 : Model p n) r₁ := by
        rw [mem_ball_zero_iff]
        have hs : ‖seg t‖ ≤ r₁ / 2 := by
          have : ‖seg t‖ = dist t 0 := by
            rw [← dist_zero_right]
            exact hsegn t 0
          rw [this, dist_zero_right, Real.norm_of_nonneg ht.1]
          exact h₁
        calc ‖seg t + β (seg t).2.1 • w‖ ≤ ‖seg t‖ + ‖β (seg t).2.1 • w‖ := norm_add_le _ _
          _ < r₁ := by linarith [hβn (seg t).2.1]
      have := hgerm _ hm y h
      rwa [hPt] at this
    rcases le_or_gt t (2 - δ / 2) with h₂ | h₂
    · have e : P (seg t) = (v.1, t, v.2) := by
        change seg t + β t • w = (v.1, t, v.2)
        rw [hβ1 t h₁.le h₂, one_smul]
        exact Prod.ext (zero_add _) (Prod.ext (add_zero _) (zero_add _))
      have hm := (hPseg t ht).1
      rw [e] at hm h
      refine absurd ?_ hv
      have hy : y ∈ T := by
        change J y ∈ Θ.target
        rw [h]
        exact Θ.map_source' hm
      refine ⟨y, hy, ?_⟩
      change π (Θ.invFun (J y)) = v
      rw [h, show Θ.invFun (Θ (v.1, t, v.2)) = (v.1, t, v.2) from Θ.left_inv' hm]
    · have hm : P (seg t) ∈ ball ((0, 2, 0) : Model p n) δ := by
        have h₃ : dist (seg t) (seg 2) ≤ δ / 2 := by
          rw [hsegn, Real.dist_eq, abs_le]
          constructor <;> linarith [ht.2]
        have h₄ : dist (P (seg t)) (seg t) ≤ ‖v‖ := by
          change dist (seg t + β (seg t).2.1 • w) (seg t) ≤ ‖v‖
          rw [dist_eq_norm, add_sub_cancel_left]
          exact hβn _
        rw [mem_ball]
        change dist (P (seg t)) (seg 2) < δ
        have h₅ : dist (P (seg t)) (seg t) ≤ ‖v‖ := h₄
        rcases lt_or_ge (2 - δ / 4) t with h₆ | h₆
        · rw [hPid (seg t) (Or.inr h₆.le)]
          linarith
        have h₇ : P (seg t) = (β t • v.1, t, β t • v.2) := by
          change seg t + β t • w = _
          exact Prod.ext (zero_add _) (Prod.ext
            (show t + β t * 0 = t by rw [mul_zero, add_zero]) (zero_add _))
        have h₈ : ‖β t • w‖ < δ := (hβn t).trans_lt hvδ
        rw [h₇, Prod.dist_eq, Prod.dist_eq]
        refine max_lt ?_ (max_lt ?_ ?_)
        · change dist (β t • v.1) 0 < δ
          rw [dist_zero_right]
          exact (norm_fst_le (β t • w)).trans_lt h₈
        · change dist t 2 < δ
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.2]
        · change dist (β t • v.2) 0 < δ
          rw [dist_zero_right]
          exact ((norm_snd_le (β t • w).2).trans (norm_snd_le (β t • w))).trans_lt h₈
      exact absurd ⟨y, h⟩ (hbox hm).2
  set Z : Set (Model p n) := Z₁ ∪ disc p n with hZ
  have hZW : Z ⊆ Θ.source ∩ Θ ⁻¹' J₀ᶜ := by
    rintro q (⟨t, ht, rfl⟩ | hq)
    · refine ⟨(hPseg t ht).1, ?_⟩
      rintro ⟨y, hy, h⟩
      have h0 := hPJ t ht y h
      subst h0
      have e : P (seg 0) = 0 := by
        rw [hPid (seg 0) (Or.inl (by change (0 : ℝ) ≤ r₁ / 4; positivity))]
        rfl
      change J y = Θ (P (seg 0)) at h
      rw [e] at h
      exact h0J₀ ⟨y, hy, h⟩
    · refine ⟨hdisc hq, ?_⟩
      rintro ⟨y, -, h⟩
      exact hJdisc y q hq h
  obtain ⟨O', hO', hdO', hO'O, hOO'⟩ : ∃ O' : Set M, IsOpen O' ∧ Θ '' disc p n ⊆ O' ∧
      (Θ '' disc p n ⊆ O → O' = O) ∧ O ⊆ O' := by
    by_cases h : Θ '' disc p n ⊆ O
    · exact ⟨O, hO, h, fun _ => rfl, Subset.rfl⟩
    · exact ⟨univ, isOpen_univ, subset_univ _, fun h' => absurd h' h, subset_univ _⟩
  have hZO : Z ⊆ Θ ⁻¹' O' := by
    rintro q (⟨t, ht, rfl⟩ | hq)
    · exact hOO' (hPseg t ht).2
    · exact hdO' (mem_image_of_mem _ hq)
  obtain ⟨ρ₁, hρ₁, hthick'⟩ := (hZ₁c.union hdiscc).exists_cthickening_subset_open
    (hΘo _ (hJ₀c.isClosed.isOpen_compl.inter hO')) (show Z ⊆ Θ.source ∩ Θ ⁻¹' (J₀ᶜ ∩ O') from
      fun q hq => ⟨(hZW hq).1, (hZW hq).2, hZO hq⟩)
  have hthick : cthickening ρ₁ Z ⊆ Θ.source ∩ Θ ⁻¹' J₀ᶜ :=
    hthick'.trans (inter_subset_inter_right _ (preimage_mono inter_subset_left))
  obtain ⟨ρ₂, hρ₂, hthickO⟩ := hZ₁c.exists_cthickening_subset_open (hΘo _ hO) (by
    rintro _ ⟨t, ht, rfl⟩
    exact hPseg t ht)
  set τ : ℝ := min ρ₁ ρ₂ with hτ
  have hτ0 : 0 < τ := lt_min hρ₁ hρ₂
  set k : ℝ := max (max k₀ 1) (max (4 / τ) (8 / τ)) with hk
  set r : ℝ := min (min ρ (r₀ / 4)) (τ / 2) with hr
  have hk1 : 1 ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hk0 : 0 < k := one_pos.trans_le hk1
  have hr0 : 0 < r := lt_min (lt_min hρ (by positivity)) (half_pos hτ0)
  have hrτ : r ≤ τ := (min_le_right _ _).trans (half_le_self hτ0.le)
  have h2r : 2 * r ≤ τ := by linarith [min_le_right (min ρ (r₀ / 4)) (τ / 2)]
  have hr4 : r ≤ r₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have h4k : 4 / k ≤ τ := by
    rw [div_le_iff₀ hk0, mul_comm, ← div_le_iff₀ hτ0]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h8k : 8 / k ^ 2 ≤ τ := by
    have h : 8 / k ≤ τ := by
      rw [div_le_iff₀ hk0, mul_comm, ← div_le_iff₀ hτ0]
      exact (le_max_right _ _).trans (le_max_right _ _)
    refine le_trans ?_ h
    exact div_le_div_of_nonneg_left (by norm_num) hk0 (le_self_pow₀ hk1 two_ne_zero)
  have hmax : max r (4 / k) ≤ τ := max_le hrτ h4k
  have hnear : ∀ q : Model p n, q.2.2 = 0 → ‖q.1‖ ≤ τ → dist q (seg q.2.1) ≤ τ := by
    intro q h₂ h₁
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_le ?_ (max_le ?_ ?_)
    · change dist q.1 0 ≤ τ
      rwa [dist_zero_right]
    · change dist q.2.1 q.2.1 ≤ τ
      rw [dist_self]
      exact hτ0.le
    · change dist q.2.2 0 ≤ τ
      rw [h₂, dist_self]
      exact hτ0.le
  have hshift : ∀ q : Model p n, dist (P q) (P (seg q.2.1)) = dist q (seg q.2.1) := by
    intro q
    change dist (q + β q.2.1 • w) (seg q.2.1 + β q.2.1 • w) = _
    rw [dist_add_right]
  set c : ℝ → EuclideanSpace ℝ (Fin p) → Model p n := fun s x => profile n k r (s, x) with hc
  have hc2 : ∀ s x, (c s x).2.2 = 0 := fun _ _ => rfl
  have hclass : ∀ s x, c s x = (x, 0, 0) ∨
      (P (c s x) ∈ Θ.source ∧ Θ (P (c s x)) ∉ J₀) := by
    intro s x
    rcases profile_cases (n := n) hk0 hr0 s x with h | ⟨h₁, ht⟩ | h
    · exact Or.inl h
    · refine Or.inr ?_
      have hd := hnear (c s x) (hc2 s x) (h₁.trans hmax)
      suffices P (c s x) ∈ cthickening ρ₁ Z from hthick this
      rcases le_or_gt (c s x).2.1 2 with h₂ | h₂
      · refine mem_cthickening_of_dist_le _ (P (seg (c s x).2.1)) _ _
          (Or.inl ⟨_, ⟨ht.1, h₂⟩, rfl⟩) ?_
        rw [hshift]
        exact hd.trans (min_le_left _ _)
      · rw [hPid (c s x) (Or.inr (by linarith))]
        refine mem_cthickening_of_dist_le _ (seg (c s x).2.1) _ _ (Or.inr ⟨rfl, ?_⟩)
          (hd.trans (min_le_left _ _))
        have : |(c s x).2.1 - 3| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [ht.2]
        have := (sq_le_one_iff_abs_le_one _).mpr this
        simpa [hsegd] using this
    · refine Or.inr ?_
      have e : P (c s x) = c s x := by
        refine hPid _ (Or.inr ?_)
        have h₃ : ((c s x).2.1 - 3) ^ 2 ≤ 1 := by
          have := h.2
          nlinarith [sq_nonneg ‖(c s x).1‖]
        have := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h₃)
        linarith [this.1]
      rw [e]
      exact hZW (Or.inr h)
  have hkey : ∀ s x, ‖x‖ ≤ 2 * r → P (c s x) ∈ Θ.source ∧
      ∀ y, J y = Θ (P (c s x)) → y = σ x ∧ c s x = (x, 0, 0) := by
    intro s x hx
    have hx0 : ‖x‖ ≤ r₀ := by linarith
    rcases hclass s x with h | ⟨h₁, h₂⟩
    · have e : P (c s x) = (x, 0, 0) := by
        rw [h]
        exact hPid _ (Or.inl (by change (0 : ℝ) ≤ r₁ / 4; positivity))
      rw [e]
      exact ⟨(hJσ x hx0).2.1, fun y hy => ⟨hJi (hy.trans (hJσ x hx0).2.2.symm), h⟩⟩
    refine ⟨h₁, fun y hy => ?_⟩
    have hy' : y ∈ σ '' ball 0 r₀ := by
      by_contra h
      exact h₂ ⟨y, h, hy⟩
    obtain ⟨x', hx', rfl⟩ := hy'
    have hx'' := hJσ x' (mem_ball_zero_iff.mp hx').le
    have e : P (c s x) = (x', 0, 0) := Θ.injOn h₁ hx''.2.1 (hy.symm.trans hx''.2.2)
    have ht : (c s x).2.1 = 0 := by rw [← hPt, e]
    have h₃ : c s x = (x, 0, 0) := profile_eq_of_snd_fst s x ht
    have h₄ : P (c s x) = (x, 0, 0) := by
      rw [h₃]
      exact hPid _ (Or.inl (by change (0 : ℝ) ≤ r₁ / 4; positivity))
    have h₅ : x = x' := congrArg Prod.fst (h₄.symm.trans e)
    exact ⟨by rw [h₅], h₃⟩
  set g : ℝ × EuclideanSpace ℝ (Fin p) → M := fun z => φ.symm (Θ (P (c z.1 z.2))) with hg
  set H : ℝ × EuclideanSpace ℝ (Fin p) → A.Copy := A.toCopy ∘ g with hH
  set K : Set (EuclideanSpace ℝ (Fin p)) := closedBall 0 (2 * r) with hK
  set W : Set (ℝ × EuclideanSpace ℝ (Fin p)) := {z | P (c z.1 z.2) ∈ Θ.source} with hW
  have hPc : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin p) => P (c z.1 z.2) :=
    hPs.comp (contDiff_profile n k r)
  have hWo : IsOpen W := Θ.open_source.preimage hPc.continuous
  have hgs : ∀ z ∈ W, ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, EM) ∞ g z :=
    fun z hz => hφis.contMDiffAt.comp z ((hΘs _ hz).comp z hPc.contMDiff.contMDiffAt)
  have hsm : ∀ s x, ‖x‖ ≤ 2 * r → DifferentialTopology.SmoothAt H (s, x) := by
    intro s x hx
    exact smoothAt_toCopy_comp A
      (Filter.mem_of_superset (hWo.mem_nhds (show (s, x) ∈ W from (hkey s x hx).1)) hgs)
  have hHinj : ∀ s x x', ‖x‖ ≤ 2 * r → ‖x'‖ ≤ 2 * r → H (s, x) = H (s, x') → x = x' := by
    intro s x x' hx hx' h
    have h₁ : g (s, x) = g (s, x') := (copyHomeomorph A).injective h
    have h₂ : Θ (P (c s x)) = Θ (P (c s x')) := φ.symm.injective h₁
    exact injective_profile (n := n) hk0 hr0 s
      (hPi (Θ.injOn (hkey s x hx).1 (hkey s x' hx').1 h₂))
  have himm : ∀ s x, ‖x‖ ≤ 2 * r → ImmersionAt (fun x => H (s, x)) x := by
    intro s x hx
    have hsl : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin p) => (s, x) :=
      contDiff_const.prodMk contDiff_id
    set g₁ : EuclideanSpace ℝ (Fin p) → M := fun x => g (s, x) with hg₁
    have hg₁s : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, EM) ∞ g₁ z := by
      have h : ∀ᶠ z in 𝓝 x, (s, z) ∈ W :=
        hsl.continuous.continuousAt.preimage_mem_nhds
          (hWo.mem_nhds (show (s, x) ∈ W from (hkey s x hx).1))
      filter_upwards [h] with z hz
      exact (hgs _ hz).comp z hsl.contMDiff.contMDiffAt
    refine immersionAt_toCopy_comp A hg₁s ?_
    set l : M → Model p n := fun m => Q (Θ.invFun (φ m)) with hl
    have hsW : (s, x) ∈ W := (hkey s x hx).1
    have hφg : φ (g₁ x) = Θ (P (c s x)) := φ.apply_symm_apply _
    have hls : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, Model p n) ∞ l (g₁ x) := by
      have h₁ : φ (g₁ x) ∈ Θ.target := by
        rw [hφg]
        exact Θ.map_source' hsW
      exact hQs.contMDiff.contMDiffAt.comp (g₁ x) ((hΘis _ h₁).comp (g₁ x) hφs.contMDiffAt)
    have hlg : l ∘ g₁ =ᶠ[𝓝 x] fun x => c s x := by
      have h : ∀ᶠ z in 𝓝 x, (s, z) ∈ W :=
        hsl.continuous.continuousAt.preimage_mem_nhds (hWo.mem_nhds hsW)
      filter_upwards [h] with z hz
      change Q (Θ.invFun (φ (φ.symm (Θ (P (c s z)))))) = c s z
      rw [φ.apply_symm_apply, show Θ.invFun (Θ (P (c s z))) = P (c s z) from Θ.left_inv' hz, hQP]
    refine injective_mfderiv_of_eventually_leftInverse
      (hg₁s.self_of_nhds.mdifferentiableAt (by simp)) (hls.mdifferentiableAt (by simp)) hlg ?_
    rw [mfderiv_eq_fderiv]
    exact injective_fderiv_profile hk0 hr0 s x
  set Pset : Set A.Copy := A.toCopy '' (S '' (σ '' ball 0 r)ᶜ) with hPset
  have hPsetc : IsClosed Pset :=
    (((hσo r (by linarith)).isClosed_compl.isCompact.image hSc).image A.continuous_toCopy).isClosed
  have hfam : ∀ s ∈ Icc (0 : ℝ) 1, EmbeddingFamily H s K := by
    intro s _
    refine ⟨⟨fun x hx => himm s x (mem_closedBall_zero_iff.mp hx), fun x hx x' hx' h =>
      hHinj s x x' (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hx') h⟩,
      fun x hx => hsm s x (mem_closedBall_zero_iff.mp hx)⟩
  have hplane : ∀ s x, r ≤ ‖x‖ → ‖x‖ ≤ r₀ → H (s, x) = A.toCopy (S (σ x)) := by
    intro s x h₁ h₂
    have e : P (c s x) = (x, 0, 0) := by
      rw [show c s x = (x, 0, 0) from profile_of_le hr0 s h₁]
      exact hPid _ (Or.inl (by change (0 : ℝ) ≤ r₁ / 4; positivity))
    change A.toCopy (φ.symm (Θ (P (c s x)))) = _
    rw [e, ← (hJσ x h₂).2.2]
    exact congrArg A.toCopy (φ.symm_apply_apply _)
  have hfix : ∀ s ∈ Icc (0 : ℝ) 1, FixedGermCondition H s K Pset := by
    intro s _ x hx gi hgi
    have hx2 := mem_closedBall_zero_iff.mp hx
    by_cases hm : H (s, x) ∈ Pset
    swap
    · have h : ∀ᶠ z in 𝓝 (s, H (s, x)), z.2 ∉ Pset :=
        continuous_snd.continuousAt.preimage_mem_nhds
          (hPsetc.isOpen_compl.mem_nhds (show H (s, x) ∈ Psetᶜ from hm))
      exact h.mono fun z hz h => absurd h hz
    obtain ⟨_, ⟨y₀, hy₀, rfl⟩, h⟩ := hm
    have h₁ : S y₀ = g (s, x) := (copyHomeomorph A).injective h
    have h₂ : J y₀ = Θ (P (c s x)) := by
      change φ (S y₀) = _
      rw [h₁]
      exact φ.apply_symm_apply _
    obtain ⟨h₃, h₄⟩ := (hkey s x hx2).2 y₀ h₂
    have hxr : r ≤ ‖x‖ := by
      by_contra h
      exact hy₀ ⟨x, mem_ball_zero_iff.mpr (not_le.mp h), h₃.symm⟩
    have hxσ : x ∈ σ.source := (hJσ x (by linarith)).1
    obtain ⟨ε, hε, hinv⟩ := Metric.eventually_nhds_iff.mp hgi.leftInverseNear
    set ε' : ℝ := min ε r with hε'
    set N : Set (HandleSphere (p + 1)) := σ '' (ball x ε' ∩ σ.source) with hN
    have hNo : IsOpen N :=
      σ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_ball.inter σ.open_source)
        inter_subset_right
    have hemb : IsEmbedding (A.toCopy ∘ S) :=
      (copyHomeomorph A).isEmbedding.comp hS.isEmbedding
    have hNn : N ∈ 𝓝 (σ x) :=
      hNo.mem_nhds ⟨x, ⟨mem_ball_self (lt_min hε hr0), hxσ⟩, rfl⟩
    rw [hemb.isInducing.nhds_eq_comap] at hNn
    obtain ⟨V, hV, hVN⟩ := mem_comap.mp hNn
    have hHx : H (s, x) = (A.toCopy ∘ S) (σ x) := hplane s x hxr (by linarith)
    have h : ∀ᶠ z in 𝓝 (s, H (s, x)), z.2 ∈ V :=
      continuous_snd.continuousAt.preimage_mem_nhds (by rw [hHx]; exact hV)
    filter_upwards [h] with z hz hzP
    obtain ⟨_, ⟨y, hy, rfl⟩, hzy⟩ := hzP
    have hyN : y ∈ N := hVN (show (A.toCopy ∘ S) y ∈ V by rw [comp_apply, hzy]; exact hz)
    obtain ⟨x', ⟨hx', -⟩, rfl⟩ := hyN
    have hxx : dist x' x < ε' := hx'
    have hx'r : r ≤ ‖x'‖ := by
      by_contra h
      exact hy ⟨x', mem_ball_zero_iff.mpr (not_le.mp h), rfl⟩
    have hx'0 : ‖x'‖ ≤ r₀ := by
      have h₁ := norm_le_norm_add_norm_sub' x' x
      rw [← dist_eq_norm] at h₁
      linarith [min_le_right ε r]
    have hgz : gi z.2 = x' := by
      rw [← hzy, ← hplane s x' hx'r hx'0]
      exact hinv (hxx.trans_le (min_le_left _ _))
    rw [hgz, hplane z.1 x' hx'r hx'0, hplane s x' hx'r hx'0]
  have hgO : ∀ s x, ‖x‖ ≤ 2 * r → g (s, x) ∈ O' := by
    intro s x hx
    refine hφmem O' (hUO.trans hOO') _ ?_
    rcases profile_cases (n := n) hk0 hr0 s x with h | ⟨h₁, ht⟩ | h
    · have e : P (c s x) = (x, 0, 0) := by
        rw [show c s x = (x, 0, 0) from h]
        exact hPid _ (Or.inl (by change (0 : ℝ) ≤ r₁ / 4; positivity))
      rw [e]
      refine (hthick' (mem_cthickening_of_dist_le _ (P (seg 0)) _ _
        (Or.inl ⟨0, left_mem_Icc.mpr zero_le_two, rfl⟩) ?_)).2.2
      have e0 : P (seg 0) = 0 := by
        rw [hPid (seg 0) (Or.inl (by change (0 : ℝ) ≤ r₁ / 4; positivity))]
        rfl
      rw [e0, dist_zero_right, Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_self,
        max_eq_left (norm_nonneg x)]
      exact (hx.trans h2r).trans (min_le_left _ _)
    · have hd := hnear (c s x) (hc2 s x) (h₁.trans hmax)
      suffices P (c s x) ∈ cthickening ρ₁ Z from (hthick' this).2.2
      rcases le_or_gt (c s x).2.1 2 with h₂ | h₂
      · refine mem_cthickening_of_dist_le _ (P (seg (c s x).2.1)) _ _
          (Or.inl ⟨_, ⟨ht.1, h₂⟩, rfl⟩) ?_
        rw [hshift]
        exact hd.trans (min_le_left _ _)
      · rw [hPid (c s x) (Or.inr (by linarith))]
        refine mem_cthickening_of_dist_le _ (seg (c s x).2.1) _ _ (Or.inr ⟨rfl, ?_⟩)
          (hd.trans (min_le_left _ _))
        have : |(c s x).2.1 - 3| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [ht.2]
        have := (sq_le_one_iff_abs_le_one _).mpr this
        simpa [hsegd] using this
    · have e : P (c s x) = c s x := by
        refine hPid _ (Or.inr ?_)
        have h₃ : ((c s x).2.1 - 3) ^ 2 ≤ 1 := by
          have := h.2
          nlinarith [sq_nonneg ‖(c s x).1‖]
        have := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h₃)
        linarith [this.1]
      rw [e]
      exact hZO (Or.inr h)
  obtain ⟨pt, hpt, hpt0, ⟨Cc, hCc, hCU, hptfix⟩, hptP, γ, hγ, hγ0, hγ1, hγI, hgerm⟩ :=
    tracedOn_of_family (f := H) (s := (0 : ℝ)) (t := 1)
    (I := Icc (0 : ℝ) 1) (K := K) (P := Pset) (U := A.ofCopy ⁻¹' O') hfam hfix
    (isCompact_closedBall _ _) (fun s _ => by
      refine (hO'.preimage (copyHomeomorph A).symm.continuous).mem_nhdsSet.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      change A.ofCopy (A.toCopy (g (s, x))) ∈ O'
      rw [A.ofCopy_toCopy]
      exact hgO s x (mem_closedBall_zero_iff.mp hx)) (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  obtain ⟨F, hF, hF0, hFc, hFs, hFt⟩ := exists_isotopy_of_track A (U := O') pt hpt hpt0 Cc hCc
    hCU hptfix
  have hH0 : ∀ x, ‖x‖ ≤ 2 * r → H (0, x) = A.toCopy (S (σ x)) := by
    intro x hx
    have e : P (c 0 x) = (x, 0, 0) := by
      rw [show c 0 x = (x, 0, 0) from profile_zero x]
      exact hPid _ (Or.inl (by change (0 : ℝ) ≤ r₁ / 4; positivity))
    change A.toCopy (φ.symm (Θ (P (c 0 x)))) = _
    rw [e, ← (hJσ x (by linarith)).2.2]
    exact congrArg A.toCopy (φ.symm_apply_apply _)
  have hFK : ∀ x, ‖x‖ ≤ 2 * r → ∀ l : unitInterval,
      F.slice l (S (σ x)) = φ.symm (Θ (P (c (γ l) x))) := by
    intro x hx l
    have h₁ : pt (l, H (0, x)) = H (γ l, x) :=
      Filter.Eventually.self_of_nhdsSet hgerm x (mem_closedBall_zero_iff.mpr hx) l
    rw [hFt, ← hH0 x hx, h₁]
    exact A.ofCopy_toCopy _
  have hFout : ∀ y, y ∉ σ '' ball 0 r → ∀ l : unitInterval, F.slice l (S y) = S y := by
    intro y hy l
    rw [hFt, show pt (l, A.toCopy (S y)) = A.toCopy (S y) from
      hptP l ⟨S y, ⟨y, hy, rfl⟩, rfl⟩]
    exact A.ofCopy_toCopy _
  have hfinal : ∀ x, ‖x‖ ≤ r → F.slice 1 (S (σ x)) = φ.symm (Θ (P (c 1 x))) := by
    intro x hx
    have h := hFK x (by linarith) 1
    rwa [Set.Icc.coe_one, hγ1] at h
  have hexport : ∃ (Φ : M ≃ₜ M) (γ : ℝ → ℝ) (P : Model p n → Model p n),
      (∀ m ∉ U, Φ m = m) ∧ (∀ q ∈ disc p n, Φ (Θ q) = Θ q) ∧ Continuous γ ∧ γ 0 = 0 ∧
      γ 1 = 1 ∧ (∀ l, γ l ∈ Icc (0 : ℝ) 1) ∧ Continuous P ∧ (∀ q, (P q).2.1 = q.2.1) ∧
      (∀ q, 2 ≤ q.2.1 → P q = q) ∧ (∀ y : EuclideanSpace ℝ (Fin p), P (y, 0, 0) = (y, 0, 0)) ∧
      (∀ q, ‖(P q).1 - q.1‖ ≤ 1) ∧
      (∀ y, ‖y‖ ≤ 2 * r → y ∈ σ.source ∧ S (σ y) = Φ (Θ (y, 0, 0)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, P (profile n k r (s, y)) ∈ Θ.source) ∧
        ∀ l : unitInterval, F.slice l (S (σ y)) = Φ (Θ (P (profile n k r (γ l, y))))) ∧
      ∀ y, y ∉ σ '' ball 0 r → ∀ l : unitInterval, F.slice l (S y) = S y := by
    refine ⟨φ.symm, γ, P, fun m hm => ?_, fun q hq => ?_, hγ, hγ0, hγ1, hγI, hPs.continuous,
      hPt, fun q hq => hPid _ (Or.inr (by linarith)), fun y => hPid _ (Or.inl (by
        change (0 : ℝ) ≤ r₁ / 4
        positivity)), fun q => ?_, fun y hy => ?_, hFout⟩
    · exact φ.symm_apply_eq.mpr (hφoff m hm).symm
    · exact φ.symm_apply_eq.mpr (hφdisc q hq).symm
    · change ‖q.1 + β q.2.1 • v.1 - q.1‖ ≤ 1
      rw [add_sub_cancel_left, norm_smul]
      have h₁ := hβn q.2.1
      rw [norm_smul, hwn] at h₁
      exact (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)).trans (h₁.trans hv1.le)
    refine ⟨(hJσ y (by linarith)).1, ?_, fun s _ => (hkey s y hy).1,
      hFK y hy⟩
    rw [← (hJσ y (by linarith)).2.2]
    exact (φ.symm_apply_apply _).symm
  refine ⟨F, r, k, hF, hF0, hFc, fun h => hO'O h ▸ hFs, hexport, hr0,
    (min_le_left _ _).trans (min_le_left _ _),
    (le_max_left _ _).trans (le_max_left _ _), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hJσ x ((mem_closedBall_zero_iff.mp hx).trans (by linarith))).1
  · intro y hy
    exact hFout y hy 1
  · intro x hx
    rw [hfinal x (by linarith), show c 1 x = discPoint n ((k / r) • x) from profile_one hr0 hx]
    have hm := discPoint_mem_disc n ((k / r) • x)
    have e : P (discPoint n ((k / r) • x)) = discPoint n ((k / r) • x) := by
      refine hPid _ (Or.inr ?_)
      change 2 - δ / 4 ≤ 2 + 2 / (1 + ‖(k / r) • x‖ ^ 2)
      have : 0 ≤ 2 / (1 + ‖(k / r) • x‖ ^ 2) := by positivity
      linarith
    rw [e]
    exact φ.symm_apply_eq.mpr (hφdisc _ hm).symm
  · intro x hx hx'
    rw [hfinal x hx']
    refine hφmem O hUO _ ?_
    obtain ⟨h₁, ht⟩ := profile_neck (n := n) hk0 hr0 hx hx'
    change ‖(c 1 x).1‖ ≤ max r (4 / k) at h₁
    change (c 1 x).2.1 ∈ Icc (0 : ℝ) (2 + 8 / k ^ 2) at ht
    have hd := hnear (c 1 x) (hc2 1 x) (h₁.trans hmax)
    suffices P (c 1 x) ∈ cthickening ρ₂ Z₁ from (hthickO this).2
    rcases le_or_gt (c 1 x).2.1 2 with h₂ | h₂
    · refine mem_cthickening_of_dist_le _ (P (seg (c 1 x).2.1)) _ _ ⟨_, ⟨ht.1, h₂⟩, rfl⟩ ?_
      rw [hshift]
      exact hd.trans (min_le_right _ _)
    · have h₃ : P (c 1 x) = c 1 x := hPid _ (Or.inr (by linarith))
      have h₄ : P (seg 2) = seg 2 := hPid _ (Or.inr (by change 2 - δ / 4 ≤ (2 : ℝ); linarith))
      refine mem_cthickening_of_dist_le _ (P (seg 2)) _ _
        ⟨2, right_mem_Icc.mpr zero_le_two, rfl⟩ ?_
      rw [h₃, h₄]
      have h₅ : (c 1 x).2.1 - 2 ≤ τ := by linarith [ht.2]
      refine le_trans ?_ (min_le_right ρ₁ ρ₂)
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_le ?_ (max_le ?_ ?_)
      · change dist (c 1 x).1 0 ≤ τ
        rw [dist_zero_right]
        exact h₁.trans hmax
      · change dist (c 1 x).2.1 2 ≤ τ
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith
      · change dist (c 1 x).2.2 0 ≤ τ
        rw [hc2, dist_self]
        exact hτ0.le
  · have hGU : ∀ l : unitInterval, (F₁.slice l).symm (Θ 0) ∈ U := by
      intro l
      by_contra h
      have h' : F₁.slice l ((F₁.slice l).symm (Θ 0)) = (F₁.slice l).symm (Θ 0) := by
        by_contra hne
        exact h (hF₁s (subset_closure ⟨l, by rwa [hF₁0]⟩))
      rw [Homeomorph.apply_symm_apply] at h'
      exact h (h' ▸ hΘU)
    have hGdisc : ∀ l : unitInterval, ∀ q ∈ disc p n, (F₁.slice l).symm (Θ q) = Θ q := by
      intro l q hq
      rw [Homeomorph.symm_apply_eq]
      by_contra hne
      refine disjoint_left.mp hUdisc (hF₁s (subset_closure ⟨l, ?_⟩)) (mem_image_of_mem _ hq)
      rw [hF₁0]
      exact Ne.symm hne
    have hφS : φ.symm (Θ 0) = S (σ 0) := φ.symm_apply_eq.mpr hJ0.symm
    have hγc : Continuous fun l : unitInterval =>
        (F₁.slice (unitInterval.symm l)).symm (Θ 0) :=
      continuous_snd.comp (F₁.toHomeomorph.symm.continuous.comp
        (unitInterval.continuous_symm.prodMk continuous_const))
    set γ : Path (S (σ 0)) (Θ 0) :=
      { toFun := fun l => (F₁.slice (unitInterval.symm l)).symm (Θ 0)
        continuous_toFun := hγc
        source' := by
          rw [unitInterval.symm_zero]
          exact hφS
        target' := by
          rw [unitInterval.symm_one, hF₁0]
          rfl } with hγ
    refine ⟨γ, range_subset_iff.mpr fun l => hGU _, fun x hx => ?_⟩
    have hs : ∀ s : unitInterval, ‖(s : ℝ) • x‖ ≤ r := by
      intro s
      rw [norm_smul, Real.norm_of_nonneg s.2.1, hx]
      exact mul_le_of_le_one_left hr0.le s.2.2
    have hs' : ∀ s : unitInterval, ‖(1 - (s : ℝ)) • x‖ ≤ r := fun s => hs (unitInterval.symm s)
    set q : unitInterval → Model p n := fun s => c 1 ((s : ℝ) • x) with hq
    set T' : unitInterval → ℝ := fun s => (q s).2.1 with hT'
    have hqe : ∀ s, q s = ((q s).1, T' s, 0) := fun s => Prod.ext rfl (Prod.ext rfl (hc2 _ _))
    have hqc : Continuous q :=
      (contDiff_profile n k r).continuous.comp
        (continuous_const.prodMk (continuous_subtype_val.smul continuous_const))
    have hTc : Continuous T' := continuous_fst.comp (continuous_snd.comp hqc)
    have hT4 : ∀ s, T' s ∈ Icc (0 : ℝ) 4 := by
      intro s
      rcases profile_cases (n := n) hk0 hr0 1 ((s : ℝ) • x) with h | ⟨-, h⟩ | h
      · have e : T' s = 0 := congrArg (fun z : Model p n => z.2.1) h
        rw [e]
        exact ⟨le_rfl, by norm_num⟩
      · exact h
      · have h₁ : ((q s).2.1 - 3) ^ 2 ≤ 1 := by
          have := h.2
          nlinarith [sq_nonneg ‖(q s).1‖]
        have := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h₁)
        change (q s).2.1 ∈ Icc (0 : ℝ) 4
        constructor <;> linarith [this.1, this.2]
    have hax : ∀ u ∈ Icc (0 : ℝ) 4, seg u ∈ Θ.source := by
      intro u hu
      rcases le_or_gt u 2 with h | h
      · exact hseg u ⟨hu.1, h⟩
      refine hdisc ⟨rfl, ?_⟩
      have : |u - 3| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hu.2]
      have := (sq_le_one_iff_abs_le_one _).mpr this
      simpa [hsegd] using this
    have h4I : (4 : ℝ) ∈ Icc (0 : ℝ) 4 := right_mem_Icc.mpr (by norm_num)
    have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 4 := left_mem_Icc.mpr (by norm_num)
    have hq0 : q 0 = seg 4 := by
      have h₁ : q 0 = c 1 0 := by simp [hq]
      rw [h₁, show c 1 0 = discPoint n ((k / r) • (0 : EuclideanSpace ℝ (Fin p))) from
        profile_one hr0 (by rw [norm_zero]; positivity)]
      rw [smul_zero]
      refine Prod.ext (smul_zero _) (Prod.ext ?_ rfl)
      change 2 + 2 / (1 + ‖(0 : EuclideanSpace ℝ (Fin p))‖ ^ 2) = 4
      norm_num
    have hq1 : q 1 = (x, 0, 0) := by
      have h₁ : q 1 = c 1 x := by simp [hq]
      rw [h₁]
      exact profile_of_le hr0 1 hx.ge
    have hT0 : T' 0 = 4 := congrArg (fun z : Model p n => z.2.1) hq0
    have hT1 : T' 1 = 0 := congrArg (fun z : Model p n => z.2.1) hq1
    have hβ4 : β 4 = 0 := hβ0 _ (Or.inr (by linarith))
    have hβz : β 0 = 0 := hβ0 _ (Or.inl (by positivity))
    have hP4 : P (seg 4) = seg 4 :=
      hPid _ (Or.inr (by change 2 - δ / 4 ≤ (4 : ℝ); linarith))
    have hP0 : ∀ y : EuclideanSpace ℝ (Fin p), P (y, 0, 0) = (y, 0, 0) := fun y =>
      hPid _ (Or.inl (by change (0 : ℝ) ≤ r₁ / 4; positivity))
    have hx0 : ∀ y : EuclideanSpace ℝ (Fin p), ‖y‖ ≤ r → ((y, 0, 0) : Model p n) ∈ Θ.source :=
      fun y hy => (hJσ y (by linarith)).2.1
    have hH1 : ∀ l s : unitInterval, P ((1 - (l : ℝ)) • (q s).1, T' s, 0) ∈ Θ.source := by
      intro l s
      set z : Model p n := ((1 - (l : ℝ)) • (q s).1, T' s, 0) with hz
      have hl : ‖(1 - (l : ℝ)) • (q s).1‖ ≤ ‖(q s).1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr l.2.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [l.2.1])
      rcases profile_cases (n := n) hk0 hr0 1 ((s : ℝ) • x) with h | ⟨h₁, ht⟩ | h
      · have e : z = ((1 - (l : ℝ)) • (s : ℝ) • x, 0, 0) := by
          have h₁ : (q s).1 = (s : ℝ) • x := congrArg Prod.fst h
          have h₂ : T' s = 0 := congrArg (fun z : Model p n => z.2.1) h
          rw [hz, h₁, h₂]
        rw [e, hP0]
        refine hx0 _ ?_
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr l.2.2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [l.2.1])).trans (hs s)
      · have hd : dist z (seg (T' s)) ≤ τ := hnear z rfl (hl.trans (h₁.trans hmax))
        suffices P z ∈ cthickening ρ₁ Z from (hthick this).1
        rcases le_or_gt (T' s) 2 with h₂ | h₂
        · refine mem_cthickening_of_dist_le _ (P (seg (T' s))) _ _
            (Or.inl ⟨_, ⟨ht.1, h₂⟩, rfl⟩) ?_
          rw [show seg (T' s) = seg z.2.1 from rfl, hshift]
          exact hd.trans (min_le_left _ _)
        · rw [hPid z (Or.inr (show 2 - δ / 4 ≤ T' s by linarith))]
          refine mem_cthickening_of_dist_le _ (seg (T' s)) _ _ (Or.inr ⟨rfl, ?_⟩)
            (hd.trans (min_le_left _ _))
          have : |T' s - 3| ≤ 1 := by
            have h4 : T' s ≤ 4 := ht.2
            rw [abs_le]
            constructor <;> linarith
          have := (sq_le_one_iff_abs_le_one _).mpr this
          simpa [hsegd] using this
      · have h₁ : ‖(q s).1‖ ^ 2 + (T' s - 3) ^ 2 ≤ 1 := h.2
        have hzd : z ∈ disc p n := by
          refine ⟨rfl, le_trans ?_ h₁⟩
          exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hl 2) le_rfl
        have h₂ : (T' s - 3) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖(q s).1‖]
        have := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h₂)
        rw [hPid z (Or.inr (show 2 - δ / 4 ≤ T' s by linarith [this.1]))]
        exact hdisc hzd
    have hH10 : ∀ s : unitInterval, ((1 - ((0 : unitInterval) : ℝ)) • (q s).1, T' s, 0) = q s := by
      intro s
      rw [Set.Icc.coe_zero, sub_zero, one_smul]
      exact (hqe s).symm
    have hH11 : ∀ s : unitInterval,
        ((1 - ((1 : unitInterval) : ℝ)) • (q s).1, T' s, 0) = seg (T' s) := by
      intro s
      rw [Set.Icc.coe_one, sub_self, zero_smul]
    have hPqm : ∀ s, P (q s) ∈ Θ.source := fun s => hH10 s ▸ hH1 0 s
    have hPam : ∀ s, P (seg (T' s)) ∈ Θ.source := fun s => hH11 s ▸ hH1 1 s
    set m0 : Θ.source := ⟨seg 0, hax 0 h0I⟩ with hm0
    set m4 : Θ.source := ⟨seg 4, hax 4 h4I⟩ with hm4
    set mx : Θ.source := ⟨(x, 0, 0), hx0 x hx.le⟩ with hmx
    set cP : Path m4 mx :=
      { toFun := fun s => ⟨P (q s), hPqm s⟩
        continuous_toFun := (hPs.continuous.comp hqc).subtype_mk _
        source' := Subtype.ext (show P (q 0) = seg 4 by rw [hq0, hP4])
        target' := Subtype.ext (show P (q 1) = (x, 0, 0) by rw [hq1, hP0]) } with hcP
    set dP : Path mx m0 :=
      { toFun := fun l => ⟨((1 - (l : ℝ)) • x, 0, 0), hx0 _ (hs' l)⟩
        continuous_toFun := (((continuous_const.sub continuous_subtype_val).smul
          continuous_const).prodMk continuous_const).subtype_mk _
        source' := Subtype.ext (show (((1 - (0 : ℝ)) • x, 0, 0) : Model p n) = (x, 0, 0) by
          rw [sub_zero, one_smul])
        target' := Subtype.ext (show (((1 - (1 : ℝ)) • x, 0, 0) : Model p n) = seg 0 by
          rw [sub_self, zero_smul]) } with hdP
    have hsegc : Continuous seg := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    set axis : Path m4 m0 :=
      { toFun := fun s => ⟨seg (T' s), hax _ (hT4 s)⟩
        continuous_toFun := (hsegc.comp hTc).subtype_mk _
        source' := Subtype.ext (show seg (T' 0) = seg 4 by rw [hT0])
        target' := Subtype.ext (show seg (T' 1) = seg 0 by rw [hT1]) } with haxis
    set axisP : Path m4 m0 :=
      { toFun := fun s => ⟨P (seg (T' s)), hPam s⟩
        continuous_toFun := (hPs.continuous.comp (hsegc.comp hTc)).subtype_mk _
        source' := Subtype.ext (show P (seg (T' 0)) = seg 4 by rw [hT0, hP4])
        target' := Subtype.ext (show P (seg (T' 1)) = seg 0 by rw [hT1]; exact hP0 0) }
      with haxisP
    have h4s : ∀ s : unitInterval, 4 * (s : ℝ) ∈ Icc (0 : ℝ) 4 := fun s =>
      ⟨mul_nonneg (by norm_num) s.2.1, by linarith [s.2.2]⟩
    set V₀ : Path m0 m4 :=
      { toFun := fun s => ⟨seg (4 * (s : ℝ)), hax _ (h4s s)⟩
        continuous_toFun := (hsegc.comp (continuous_const.mul continuous_subtype_val)).subtype_mk _
        source' := Subtype.ext (show seg (4 * (0 : ℝ)) = seg 0 by rw [mul_zero])
        target' := Subtype.ext (show seg (4 * (1 : ℝ)) = seg 4 by rw [mul_one]) } with hV₀
    have e₁ : Path.Homotopic ((Path.refl m4).trans axisP) (cP.trans dP) := by
      refine homotopic_of_square (H := fun z =>
        ⟨P ((1 - (z.1 : ℝ)) • (q z.2).1, T' z.2, 0), hH1 z.1 z.2⟩) ?_ _ _ _ _ ?_ ?_ ?_ ?_
      · refine (hPs.continuous.comp ?_).subtype_mk _
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_fst.comp (hqc.comp continuous_snd))).prodMk
          ((hTc.comp continuous_snd).prodMk continuous_const)
      · intro l
        refine Subtype.ext ?_
        change seg 4 = P ((1 - (l : ℝ)) • (q 0).1, T' 0, 0)
        have h : (q 0).1 = 0 := by
          rw [hq0]
        rw [h, smul_zero, hT0]
        exact hP4.symm
      · intro s
        refine Subtype.ext ?_
        change P (seg (T' s)) = P ((1 - ((1 : unitInterval) : ℝ)) • (q s).1, T' s, 0)
        rw [hH11]
      · intro s
        refine Subtype.ext ?_
        change P (q s) = P ((1 - ((0 : unitInterval) : ℝ)) • (q s).1, T' s, 0)
        rw [hH10]
      · intro l
        refine Subtype.ext ?_
        change (((1 - (l : ℝ)) • x, 0, 0) : Model p n) =
          P ((1 - (l : ℝ)) • (q 1).1, T' 1, 0)
        have h : (q 1).1 = x := by
          rw [hq1]
        rw [h, hT1, hP0]
    have hmid : ∀ l s : unitInterval, seg (T' s) + ((l : ℝ) * β (T' s)) • w ∈ Θ.source := by
      intro l s
      rcases le_or_gt (T' s) 2 with h | h
      · refine (hseg' (mem_cthickening_of_dist_le _ (seg (T' s)) _ _
          (mem_image_of_mem seg ⟨(hT4 s).1, h⟩) ?_)).1
        rw [dist_eq_norm, add_sub_cancel_left, mul_smul, norm_smul,
          Real.norm_of_nonneg l.2.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) l.2.2).trans ((hβn _).trans hvδ₀.le)
      · rw [hβ0 _ (Or.inr (by linarith)), mul_zero, zero_smul, add_zero]
        exact hax _ (hT4 s)
    have e₂' : Path.Homotopic ((Path.refl m4).trans axisP) (axis.trans (Path.refl m0)) := by
      refine homotopic_of_square (H := fun z =>
        ⟨seg (T' z.2) + ((z.1 : ℝ) * β (T' z.2)) • w, hmid z.1 z.2⟩) ?_ _ _ _ _ ?_ ?_ ?_ ?_
      · refine Continuous.subtype_mk ?_ _
        exact (hsegc.comp (hTc.comp continuous_snd)).add
          (((continuous_subtype_val.comp continuous_fst).mul
            (hβs.continuous.comp (hTc.comp continuous_snd))).smul continuous_const)
      · intro l
        refine Subtype.ext ?_
        change seg 4 = seg (T' 0) + ((l : ℝ) * β (T' 0)) • w
        rw [hT0, hβ4, mul_zero, zero_smul, add_zero]
      · intro s
        refine Subtype.ext ?_
        change P (seg (T' s)) = seg (T' s) + (((1 : unitInterval) : ℝ) * β (T' s)) • w
        rw [Set.Icc.coe_one, one_mul]
      · intro s
        refine Subtype.ext ?_
        change seg (T' s) = seg (T' s) + (((0 : unitInterval) : ℝ) * β (T' s)) • w
        rw [Set.Icc.coe_zero, zero_mul, zero_smul, add_zero]
      · intro l
        refine Subtype.ext ?_
        change seg 0 = seg (T' 1) + ((l : ℝ) * β (T' 1)) • w
        rw [hT1, hβz, mul_zero, zero_smul, add_zero]
    have hconv : ∀ l s : unitInterval,
        (1 - (l : ℝ)) * T' s + (l : ℝ) * (4 * (1 - (s : ℝ))) ∈ Icc (0 : ℝ) 4 := by
      intro l s
      exact convex_Icc (0 : ℝ) 4 (hT4 s) (h4s (unitInterval.symm s))
        (sub_nonneg.mpr l.2.2) l.2.1 (sub_add_cancel 1 _)
    have e₃ : Path.Homotopic ((Path.refl m4).trans V₀.symm) (axis.trans (Path.refl m0)) := by
      refine homotopic_of_square (H := fun z =>
        ⟨seg ((1 - (z.1 : ℝ)) * T' z.2 + (z.1 : ℝ) * (4 * (1 - (z.2 : ℝ)))),
          hax _ (hconv z.1 z.2)⟩) ?_ _ _ _ _ ?_ ?_ ?_ ?_
      · refine (hsegc.comp ?_).subtype_mk _
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (hTc.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_const.mul (continuous_const.sub
            (continuous_subtype_val.comp continuous_snd))))
      · intro l
        refine Subtype.ext (congrArg seg ?_)
        rw [hT0, Set.Icc.coe_zero]
        ring
      · intro s
        refine Subtype.ext (congrArg seg ?_)
        change 4 * (1 - (s : ℝ)) =
          (1 - ((1 : unitInterval) : ℝ)) * T' s + ((1 : unitInterval) : ℝ) * (4 * (1 - (s : ℝ)))
        rw [Set.Icc.coe_one]
        ring
      · intro s
        refine Subtype.ext (congrArg seg ?_)
        change T' s =
          (1 - ((0 : unitInterval) : ℝ)) * T' s + ((0 : unitInterval) : ℝ) * (4 * (1 - (s : ℝ)))
        rw [Set.Icc.coe_zero]
        ring
      · intro l
        refine Subtype.ext (congrArg seg ?_)
        rw [hT1, Set.Icc.coe_one]
        ring
    have hmodel : Path.Homotopic dP.symm (V₀.trans cP) := by
      have h₁ := Path.Homotopic.Quotient.eq.mpr e₁
      have h₂ := Path.Homotopic.Quotient.eq.mpr e₂'
      have h₃ := Path.Homotopic.Quotient.eq.mpr e₃
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_refl] at h₁ h₂ h₃
      have h₄ : (Path.Homotopic.Quotient.mk cP).trans (Path.Homotopic.Quotient.mk dP) =
          (Path.Homotopic.Quotient.mk V₀).symm := h₁.symm.trans (h₂.trans h₃.symm)
      refine Path.Homotopic.Quotient.eq.mp ?_
      rw [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_trans]
      have h₅ := congrArg (fun z => ((Path.Homotopic.Quotient.mk V₀).trans z).trans
        (Path.Homotopic.Quotient.mk dP).symm) h₄
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl] at h₅
      rw [Path.Homotopic.Quotient.refl_trans] at h₅
      exact h₅.symm
    have hΘc : Continuous fun z : Θ.source => Θ z.1 :=
      Θ.contMDiffOn_toFun.continuousOn.domRestrict
    set Φ : C(Θ.source, M) := ⟨fun z => φ.symm (Θ z.1), φ.symm.continuous.comp hΘc⟩ with hΦ
    have hplane' : ∀ y : EuclideanSpace ℝ (Fin p), ‖y‖ ≤ r → φ.symm (Θ (y, 0, 0)) = S (σ y) := by
      intro y hy
      exact φ.symm_apply_eq.mpr (hJσ y (by linarith)).2.2.symm
    have h4disc : seg 4 ∈ disc p n := by
      refine ⟨rfl, ?_⟩
      change ‖(0 : EuclideanSpace ℝ (Fin p))‖ ^ 2 + ((4 : ℝ) - 3) ^ 2 ≤ 1
      norm_num
    have hΦ0 : Φ m0 = S (σ 0) := hφS
    have hΦx : Φ mx = S (σ x) := hplane' x hx.le
    have hΦ4 : Φ m4 = Θ (0, 4, 0) := φ.symm_apply_eq.mpr (hφdisc _ h4disc).symm
    set a : Path (S (σ 0)) (S (σ x)) := (dP.symm.map Φ.continuous).cast hΦ0.symm hΦx.symm with ha
    set ν : Path (Θ (0, 4, 0)) (S (σ x)) := (cP.map Φ.continuous).cast hΦ4.symm hΦx.symm with hν
    set V₁ : Path (S (σ 0)) (Θ (0, 4, 0)) := (V₀.map Φ.continuous).cast hΦ0.symm hΦ4.symm
      with hV₁
    have hζc : Continuous fun s : unitInterval => Θ (seg (4 * (s : ℝ))) :=
      hΘc.comp V₀.continuous
    set ζ : Path (Θ 0) (Θ (0, 4, 0)) :=
      { toFun := fun s => Θ (seg (4 * (s : ℝ)))
        continuous_toFun := hζc
        source' := by
          change Θ (seg (4 * (0 : ℝ))) = Θ 0
          rw [mul_zero]
          rfl
        target' := by
          change Θ (seg (4 * (1 : ℝ))) = Θ (seg 4)
          rw [mul_one] } with hζ
    have haV : Path.Homotopic a (V₁.trans ν) := by
      have h := hmodel.map Φ
      rw [Path.map_trans] at h
      exact h
    have hVγ : Path.Homotopic (γ.trans ζ) (V₁.trans (Path.refl _)) := by
      refine homotopic_of_square (H := fun z =>
        (F₁.slice (unitInterval.symm z.1)).symm (Θ (seg (4 * (z.2 : ℝ))))) ?_ _ _ _ _ ?_ ?_ ?_ ?_
      · exact continuous_snd.comp (F₁.toHomeomorph.symm.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk (hζc.comp continuous_snd)))
      · intro l
        change (F₁.slice (unitInterval.symm l)).symm (Θ 0) =
          (F₁.slice (unitInterval.symm l)).symm (Θ (seg (4 * (0 : ℝ))))
        rw [mul_zero]
        rfl
      · intro s
        change Θ (seg (4 * (s : ℝ))) =
          (F₁.slice (unitInterval.symm 1)).symm (Θ (seg (4 * (s : ℝ))))
        rw [unitInterval.symm_one, hF₁0]
        rfl
      · intro s
        change φ.symm (Θ (seg (4 * (s : ℝ)))) =
          (F₁.slice (unitInterval.symm 0)).symm (Θ (seg (4 * (s : ℝ))))
        rw [unitInterval.symm_zero]
      · intro l
        change Θ (seg 4) =
          (F₁.slice (unitInterval.symm l)).symm (Θ (seg (4 * (1 : ℝ))))
        rw [mul_one, hGdisc _ _ h4disc]
    refine ⟨a, ν, ζ, fun s => ?_, fun s => ?_, fun s => rfl, ?_⟩
    · change φ.symm (Θ ((1 - (unitInterval.symm s : ℝ)) • x, 0, 0)) = _
      rw [unitInterval.coe_symm_eq, sub_sub_cancel]
      exact hplane' _ (hs s)
    · change φ.symm (Θ (P (q s))) = _
      exact (hfinal _ (hs s)).symm
    · have h₁ := Path.Homotopic.Quotient.eq.mpr haV
      have h₂ := Path.Homotopic.Quotient.eq.mpr hVγ
      refine Path.Homotopic.Quotient.eq.mp ?_
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl] at h₁ h₂ ⊢
      rw [h₁, h₂]

theorem exists_sphereSum {EM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] {p n : ℕ} (hn : 1 ≤ n)
    (hdim : finrank ℝ EM = p + 1 + n)
    (Θ : PartialDiffeomorph 𝓘(ℝ, Model p n) 𝓘(ℝ, EM) (Model p n) M ∞)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 2, ((0, t, 0) : Model p n) ∈ Θ.source) (hdisc : disc p n ⊆ Θ.source)
    {S : HandleSphere (p + 1) → M}
    (hS : Manifold.IsSmoothEmbedding (𝓡 p) 𝓘(ℝ, EM) ∞ S)
    (hSdisc : Disjoint (range S) (Θ '' disc p n))
    (σ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) (𝓡 p) (EuclideanSpace ℝ (Fin p))
      (HandleSphere (p + 1)) ∞)
    (h0σ : (0 : EuclideanSpace ℝ (Fin p)) ∈ σ.source) {U : Set M} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hSU : S (σ 0) ∈ U) (hΘU : Θ 0 ∈ U)
    (hUdisc : Disjoint U (Θ '' disc p n)) {O : Set M} (hO : IsOpen O) (hUO : U ⊆ O)
    (hsegO : ∀ t ∈ Icc (0 : ℝ) 2, Θ (0, t, 0) ∈ O) {ρ : ℝ} (hρ : 0 < ρ) (k₀ : ℝ) :
    ∃ (F : Isotopy M M) (r k : ℝ),
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M) ∧
      F.slice 0 = Homeomorph.refl M ∧ IsCompact F.support ∧ 0 < r ∧ r ≤ ρ ∧ k₀ ≤ k ∧
      closedBall 0 r ⊆ σ.source ∧
      (∀ y, y ∉ σ '' ball 0 r → F.slice 1 (S y) = S y) ∧
      (∀ x, ‖x‖ ≤ r / 2 → F.slice 1 (S (σ x)) = Θ (discPoint n ((k / r) • x))) ∧
      (∀ x, r / 2 ≤ ‖x‖ → ‖x‖ ≤ r → F.slice 1 (S (σ x)) ∈ O) ∧
      ∃ τ : Path (S (σ 0)) (Θ 0), range τ ⊆ U ∧ ∀ x, ‖x‖ = r →
        ∃ (a : Path (S (σ 0)) (S (σ x))) (ν : Path (Θ (0, 4, 0)) (S (σ x)))
          (ζ : Path (Θ 0) (Θ (0, 4, 0))),
          (∀ s : unitInterval, a s = S (σ ((s : ℝ) • x))) ∧
          (∀ s : unitInterval, ν s = F.slice 1 (S (σ ((s : ℝ) • x)))) ∧
          (∀ s : unitInterval, ζ s = Θ (0, 4 * (s : ℝ), 0)) ∧
          Path.Homotopic a ((τ.trans ζ).trans ν) := by
  obtain ⟨F, r, k, h1, h2, h3, -, -, h4⟩ := exists_sphereSum_supported (EM := EM) (M := M) (p := p) (n := n) hn hdim Θ hseg hdisc hS hSdisc σ h0σ hU hUc hSU hΘU hUdisc hO hUO hsegO hρ k₀
  exact ⟨F, r, k, h1, h2, h3, h4⟩

end Novikov.SmoothCobordism.SphereSum
