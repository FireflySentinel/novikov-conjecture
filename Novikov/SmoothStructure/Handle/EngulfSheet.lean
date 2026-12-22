module

public import Novikov.SmoothStructure.Handle.Fill
public import Novikov.SmoothStructure.Handle.Gluing
public import Novikov.SmoothStructure.Handle.LayerBase
public import Novikov.SmoothStructure.HandleLemmas
public import Novikov.SmoothStructure.VectorSmooth
public import Novikov.SmoothStructure.ExtendCompact

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing

theorem exists_end_control {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (g : (M × ℝ) × unitInterval ≃ₜ (M × ℝ) × unitInterval)
    (g0 : ∀ (m : M) (r : ℝ), g ((m, r), 0) = ((m, r), 0)) (d : ℝ) :
    ∃ R : ℝ, (∀ a : (M × ℝ) × unitInterval, R < a.1.2 → d < (g a).1.2) ∧
      ∀ a : (M × ℝ) × unitInterval, a.1.2 < -R → (g a).1.2 < d := by
  have rc : Continuous fun a : (M × ℝ) × unitInterval => a.1.2 :=
    continuous_snd.comp continuous_fst
  have c : IsCompact (g.symm '' range fun p : M × unitInterval => ((p.1, d), p.2)) :=
    (isCompact_range ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)).image
      g.symm.continuous
  obtain ⟨R0, hR0⟩ := c.exists_bound_of_continuousOn rc.continuousOn
  set R := max R0 |d| + 1 with hR
  have Rd : |d| < R := by
    have := le_max_right R0 |d|
    linarith
  have off : ∀ a : (M × ℝ) × unitInterval, R ≤ |a.1.2| → (g a).1.2 ≠ d := by
    intro a ha e
    have m : a ∈ g.symm '' range fun p : M × unitInterval => ((p.1, d), p.2) :=
      ⟨g a, ⟨((g a).1.1, (g a).2), Prod.ext (Prod.ext rfl e.symm) rfl⟩, g.symm_apply_apply a⟩
    have := hR0 a m
    rw [Real.norm_eq_abs] at this
    have := le_max_left R0 |d|
    linarith
  obtain ⟨m⟩ : Nonempty M := inferInstance
  have split : ∀ U : Set ((M × ℝ) × unitInterval), IsPreconnected U →
      (∀ a ∈ U, R ≤ |a.1.2|) → g '' U ⊆ {a | a.1.2 < d} ∪ {a | d < a.1.2} := by
    rintro U - hU _ ⟨a, ha, rfl⟩
    exact lt_or_gt_of_ne (off a (hU a ha))
  have o1 : IsOpen {a : (M × ℝ) × unitInterval | a.1.2 < d} := isOpen_lt rc continuous_const
  have o2 : IsOpen {a : (M × ℝ) × unitInterval | d < a.1.2} := isOpen_lt continuous_const rc
  have dj : Disjoint {a : (M × ℝ) × unitInterval | a.1.2 < d}
      {a : (M × ℝ) × unitInterval | d < a.1.2} :=
    disjoint_left.2 fun a h1 h2 => lt_asymm (show a.1.2 < d from h1) h2
  refine ⟨R, fun a ha => ?_, fun a ha => ?_⟩
  · set U : Set ((M × ℝ) × unitInterval) := (univ ×ˢ Ici R) ×ˢ univ with hU
    have Uc : IsPreconnected U :=
      (isPreconnected_univ.prod isPreconnected_Ici).prod isPreconnected_univ
    have big : ∀ a ∈ U, R ≤ |a.1.2| := fun a ha => le_trans ha.1.2 (le_abs_self _)
    have w : ((m, R), (0 : unitInterval)) ∈ U := ⟨⟨mem_univ _, self_mem_Ici⟩, mem_univ _⟩
    have s := (Uc.image g g.continuous.continuousOn).subset_right_of_subset_union o1 o2 dj
      (split U Uc big) ⟨g ((m, R), 0), mem_image_of_mem _ w, by
        rw [g0]
        exact (le_abs_self d).trans_lt Rd⟩
    exact s (mem_image_of_mem _ ⟨⟨mem_univ _, ha.le⟩, mem_univ _⟩)
  · set U : Set ((M × ℝ) × unitInterval) := (univ ×ˢ Iic (-R)) ×ˢ univ with hU
    have Uc : IsPreconnected U :=
      (isPreconnected_univ.prod isPreconnected_Iic).prod isPreconnected_univ
    have big : ∀ a ∈ U, R ≤ |a.1.2| := fun a ha => by
      have : a.1.2 ≤ -R := ha.1.2
      exact le_trans (by linarith) (neg_le_abs _)
    have w : ((m, -R), (0 : unitInterval)) ∈ U := ⟨⟨mem_univ _, self_mem_Iic⟩, mem_univ _⟩
    have s := (Uc.image g g.continuous.continuousOn).subset_left_of_subset_union o1 o2 dj
      (split U Uc big) ⟨g ((m, -R), 0), mem_image_of_mem _ w, by
        rw [g0]
        change -R < d
        have := neg_abs_le d
        linarith⟩
    exact s (mem_image_of_mem _ ⟨⟨mem_univ _, ha.le⟩, mem_univ _⟩)

theorem exists_glue_pieces {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace P] (W S : Opens P)
    (cov : ∀ z, z ∈ W ∨ z ∈ S) (ρ : DiffStructure I W) (T : DiffStructure I P)
    (compat : ∀ Q : Opens W, (∀ z ∈ Q, (z : P) ∈ S) → ρ.restrict Q = (T.restrict W).restrict Q) :
    ∃ Θ : DiffStructure I P, Θ.restrict W = ρ ∧ Θ.restrict S = T.restrict S := by
  let V : Fin 2 → Opens P := ![W, S]
  let r : ∀ i, DiffStructure I (V i) := Fin.cons ρ (Fin.cons (T.restrict S) finZeroElim)
  have c01 : ρ.comap (Opens.inclusion (inf_le_left : W ⊓ S ≤ W))
        (Opens.isOpenEmbedding_of_le inf_le_left)
      = (T.restrict S).comap (Opens.inclusion (inf_le_right : W ⊓ S ≤ S))
        (Opens.isOpenEmbedding_of_le inf_le_right) := by
    set Q : Opens W := ⟨Subtype.val ⁻¹' S, S.isOpen.preimage continuous_subtype_val⟩ with hQ
    let e : (W ⊓ S : Opens P) → Q := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
    have v : IsOpenEmbedding (Subtype.val : Q → W) := Q.isOpen.isOpenEmbedding_subtypeVal
    have vW : IsOpenEmbedding (Subtype.val : W → P) := W.isOpen.isOpenEmbedding_subtypeVal
    have eo : IsOpenEmbedding e := by
      refine IsOpenEmbedding.of_comp e (vW.comp v) ?_
      exact (W ⊓ S).isOpen.isOpenEmbedding_subtypeVal
    have h := congrArg (fun τ : DiffStructure I Q => τ.comap e eo) (compat Q fun z hz => hz)
    simp only [DiffStructure.restrict, comap_comp] at h ⊢
    exact h
  have compat' : ∀ i j,
      (r i).comap (Opens.inclusion (inf_le_left : V i ⊓ V j ≤ V i))
          (Opens.isOpenEmbedding_of_le inf_le_left)
        = (r j).comap (Opens.inclusion (inf_le_right : V i ⊓ V j ≤ V j))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
    have swap : ∀ i j : Fin 2,
        (r i).comap (Opens.inclusion (inf_le_left : V i ⊓ V j ≤ V i))
            (Opens.isOpenEmbedding_of_le inf_le_left)
          = (r j).comap (Opens.inclusion (inf_le_right : V i ⊓ V j ≤ V j))
            (Opens.isOpenEmbedding_of_le inf_le_right) →
        (r j).comap (Opens.inclusion (inf_le_left : V j ⊓ V i ≤ V j))
            (Opens.isOpenEmbedding_of_le inf_le_left)
          = (r i).comap (Opens.inclusion (inf_le_right : V j ⊓ V i ≤ V i))
            (Opens.isOpenEmbedding_of_le inf_le_right) := by
      intro i j h
      have le : V j ⊓ V i ≤ V i ⊓ V j := (inf_comm _ _).le
      have := congrArg (fun τ : DiffStructure I (V i ⊓ V j : Opens P) =>
        τ.comap (Opens.inclusion le) (Opens.isOpenEmbedding_of_le le)) h
      simp only [comap_comp] at this
      exact this.symm
    exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, c01⟩,
      Fin.forall_fin_two.2 ⟨swap 0 1 c01, rfl⟩⟩
  have cv : ∀ z : P, ∃ i, z ∈ V i := fun z => by
    rcases cov z with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  obtain ⟨Θ, hΘ⟩ := exists_glue V cv r compat'
  exact ⟨Θ, hΘ 0, hΘ 1⟩

theorem exists_chart_of_restrict {m : ℕ} {P : Type*} [TopologicalSpace P]
    (Θ : DiffStructure ((manifoldModel (m + 1)).prod (𝓡∂ 1)) (P × unitInterval))
    (W : Opens (P × unitInterval)) (z : W) {A : Prop}
    (h : ∃ c ∈ (Θ.restrict W).atlas, z ∈ c.source ∧ (CornerAt c z ↔ A)) :
    ∃ e ∈ Θ.atlas, (z : P × unitInterval) ∈ e.source ∧ (CornerAt e (z : P × unitInterval) ↔ A) := by
  obtain ⟨c, hc, zc, iff⟩ := h
  have hv : IsOpenEmbedding (Subtype.val : W → P × unitInterval) :=
    W.isOpen.isOpenEmbedding_subtypeVal
  have : Nonempty W := ⟨z⟩
  set g := hv.toOpenPartialHomeomorph (Subtype.val : W → P × unitInterval) with hg
  have me : g.symm.trans c ∈ Θ.atlas := (mem_atlas_comap_iff Θ hv c).1 hc
  have gz : g.symm z.1 = z := g.left_inv (by simp [hg])
  refine ⟨g.symm.trans c, me, ⟨by simp [hg], by
    change g.symm z.1 ∈ c.source
    rwa [gz]⟩, ?_⟩
  refine Iff.trans ?_ iff
  change (manifoldModel (m + 1) (c (g.symm z.1)).1 ∈ _ ∧ (𝓡∂ 1) (c (g.symm z.1)).2 ∈ _) ↔ _
  rw [gz]
  exact Iff.rfl

theorem ofChartedSpace_comap_eq {E H N P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] {f : N → P}
    (hf : IsOpenEmbedding f) (fs : ContMDiff I I ∞ f) {g : P → N}
    (gs : ContMDiffOn I I ∞ g (range f)) (left : LeftInverse g f) :
    (ofChartedSpace I P).comap f hf = ofChartedSpace I N :=
  comap_eq_of_smooth hf (smooth_ofChartedSpace fs) left
    (smoothOn_ofChartedSpace_general gs hf.isOpen_range)

theorem exists_sheet_engulf {k n q : ℕ} (hq : 3 ≤ q)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (ManifoldHalfSpace (q + 1)) M]
    [IsManifold (manifoldModel (q + 1)) ∞ M]
    (hπ : ∀ x : M, ∃ r : ℕ, Nonempty (FundamentalGroup M x ≃* Multiplicative (Fin r → ℤ)))
    (f : M → EuclideanSpace ℝ (Fin k)) (u : M → EuclideanSpace ℝ (Fin n))
    (fs : ContMDiff (manifoldModel (q + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ f)
    (us : ContMDiff (manifoldModel (q + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ u)
    (f1 : ∀ m, ‖f m‖ ≤ 1)
    (fb : ∀ m, ‖f m‖ = 1 ↔ m ∈ (manifoldModel (q + 1)).boundary M) (u1 : ∀ m, ‖u m‖ = 1)
    (Ω : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))) (Ωo : IsOpen Ω)
    (χi : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → M × ℝ)
    (χis : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (lineModel (q + 1)) ∞ χi Ω)
    (inΩ : ∀ p : M × ℝ, ((2 : ℝ) • f p.1, Real.exp p.2 • u p.1) ∈ Ω ↔ ‖f p.1‖ < 1)
    (left : ∀ p : M × ℝ, ‖f p.1‖ < 1 → χi ((2 : ℝ) • f p.1, Real.exp p.2 • u p.1) = p)
    (right : ∀ z ∈ Ω, ((2 : ℝ) • f (χi z).1, Real.exp (χi z).2 • u (χi z).1) = z)
    {τ σ : DiffStructure (manifoldModel (q + 1 + 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))}
    (hτ : (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))).SmoothOn τ id univ)
    (hτ' : τ.SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))) id univ)
    (Γ : τ.Concordance σ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (U : Opens ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval))
    (hU : ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      2 - δ < ‖w.1.1‖ ∨ (w.2 : ℝ) < δ → w ∈ U)
    (hΓ : Γ.total.restrict U = (τ.prod interval).restrict U)
    (K : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval))
    (hK : IsCompact K) (hK0 : ∀ w ∈ K, ‖w.1.1‖ = 2 ∨ w.2 = 0 → ‖w.1.2‖ < 2) :
    ∃ θ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval ≃ₜ
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      Γ.total.Smooth Γ.total θ ∧ Γ.total.Smooth Γ.total θ.symm ∧
      (∃ C : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval),
        IsCompact C ∧ (∀ w ∈ C, w.1 ∈ Ω ∧ ‖w.1.1‖ < 2 ∧ 0 < (w.2 : ℝ)) ∧ ∀ w ∉ C, θ w = w) ∧
      (∀ w, (θ w).2 = 1 ↔ w.2 = 1) ∧
      ∀ w ∈ K, w.1 ∈ Ω → (θ.symm w).1 ∈ Ω ∧ ‖(θ.symm w).1.2‖ < 2 := by
  classical
  set ψ0 : M × ℝ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) :=
    fun p => ((2 : ℝ) • f p.1, Real.exp p.2 • u p.1) with hψ0
  have nx : ∀ p : M × ℝ, ‖(ψ0 p).1‖ = 2 * ‖f p.1‖ := fun p => by
    change ‖(2 : ℝ) • f p.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  have ny : ∀ p : M × ℝ, ‖(ψ0 p).2‖ = Real.exp p.2 := fun p => by
    change ‖Real.exp p.2 • u p.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, u1, mul_one]
  have Ω2 : ∀ z ∈ Ω, ‖z.1‖ < 2 := by
    intro z hz
    have e := right z hz
    have a : ‖f (χi z).1‖ < 1 := (inΩ (χi z)).1 (e.symm ▸ hz)
    have b := nx (χi z)
    change ‖(ψ0 (χi z)).1‖ = _ at b
    rw [show ψ0 (χi z) = z from e] at b
    linarith
  set Mi : Opens M := ⟨{m | ‖f m‖ < 1}, isOpen_lt fs.continuous.norm continuous_const⟩ with hMi
  cases isEmpty_or_nonempty Mi with
  | inl empty =>
    have Ω0 : ∀ z, z ∉ Ω := by
      intro z hz
      have a : ‖f (χi z).1‖ < 1 := (inΩ (χi z)).1 ((right z hz).symm ▸ hz)
      exact empty.false ⟨(χi z).1, a⟩
    exact ⟨Homeomorph.refl _, smooth_id_self _, smooth_id_self _,
      ⟨∅, isCompact_empty, fun w hw => hw.elim, fun w _ => rfl⟩, fun w => Iff.rfl,
      fun w _ h => (Ω0 _ h).elim⟩
  | inr nonempty =>
  have bdi : (manifoldModel (q + 1)).boundary Mi = ∅ := by
    rw [boundary_opens]
    refine eq_empty_of_forall_notMem fun m hm => ?_
    exact m.2.ne ((fb m.1).2 hm)
  set ψ : Mi × ℝ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) :=
    fun p => ψ0 (p.1.1, p.2) with hψ
  have ψΩ : ∀ p, ψ p ∈ Ω := fun p => (inΩ _).2 p.1.2
  have inM : ∀ z ∈ Ω, (χi z).1 ∈ Mi := fun z hz => (inΩ (χi z)).1 ((right z hz).symm ▸ hz)
  have : Nonempty Mi := nonempty
  set χ' : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → Mi × ℝ :=
    fun z => Prod.map (invFun (Subtype.val : Mi → M)) id (χi z) with hχ'
  have inv : ∀ m : M, ∀ h : m ∈ Mi, invFun (Subtype.val : Mi → M) m = ⟨m, h⟩ := fun m h =>
    leftInverse_invFun Subtype.val_injective (⟨m, h⟩ : Mi)
  have ψl : ∀ p, χ' (ψ p) = p := by
    intro p
    have a : χi (ψ p) = (p.1.1, p.2) := left (p.1.1, p.2) p.1.2
    change Prod.map (invFun (Subtype.val : Mi → M)) id (χi (ψ p)) = p
    rw [a]
    exact Prod.ext (inv p.1.1 p.1.2) rfl
  have ψr : ∀ z ∈ Ω, ψ (χ' z) = z := by
    intro z hz
    have a : invFun (Subtype.val : Mi → M) (χi z).1 = ⟨(χi z).1, inM z hz⟩ := inv _ _
    change ψ0 ((invFun (Subtype.val : Mi → M) (χi z).1).1, (χi z).2) = z
    rw [a]
    exact right z hz
  have range_ψ : range ψ = Ω := by
    refine Subset.antisymm ?_ fun z hz => ⟨χ' z, ψr z hz⟩
    rintro _ ⟨p, rfl⟩
    exact ψΩ p
  have ψc : Continuous ψ := by
    have a : Continuous fun p : Mi × ℝ => p.1.1 := continuous_subtype_val.comp continuous_fst
    exact ((fs.continuous.comp a).const_smul (2 : ℝ)).prodMk
      ((Real.continuous_exp.comp continuous_snd).smul (us.continuous.comp a))
  have χ'c : ContinuousOn χ' Ω := by
    have a : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
        (lineModel (q + 1)) ∞ χ' Ω := by
      have b : ContMDiffOn (lineModel (q + 1)) (lineModel (q + 1)) ∞
          (Prod.map (invFun (Subtype.val : Mi → M)) (id : ℝ → ℝ)) ((Mi : Set M) ×ˢ univ) :=
        (contMDiffOn_invFun_val Mi).prodMap (contMDiffOn_id (I := 𝓘(ℝ, ℝ)) (s := univ))
      exact b.comp χis fun z hz => ⟨inM z hz, mem_univ _⟩
    exact a.continuousOn
  have ψe : IsOpenEmbedding ψ := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ψc
      (LeftInverse.injective ψl) fun O hO => ?_
    have e : ψ '' O = Ω ∩ χ' ⁻¹' O := by
      refine Subset.antisymm ?_ fun z hz => ⟨χ' z, hz.2, ψr z hz.1⟩
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨ψΩ p, by rwa [mem_preimage, ψl]⟩
    rw [e]
    exact χ'c.isOpen_inter_preimage Ωo hO
  let _ := τ.chartedSpace
  have := τ.isManifold
  have τeq : ofChartedSpace (manifoldModel (q + 1 + 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) = τ := by
    refine (eq_of_subset_atlas fun e he => ?_).symm
    exact IsManifold.subset_maximalAtlas (I := manifoldModel (q + 1 + 1)) (n := ∞) he
  have toτ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (manifoldModel (q + 1 + 1)) ∞
      (id : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → _) univ :=
    Concordance.contMDiffOn_of_vector_smoothOn τ id univ isOpen_univ hτ
  have ofτ : ContMDiffOn (manifoldModel (q + 1 + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) ∞
      (id : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → _) univ :=
    Concordance.contMDiffOn_vector_of_smoothOn τ id univ isOpen_univ hτ'
  have ψs : ContMDiff (lineModel (q + 1)) (manifoldModel (q + 1 + 1)) ∞ ψ := by
    have a : ContMDiff (lineModel (q + 1)) (manifoldModel (q + 1)) ∞ fun p : Mi × ℝ => p.1.1 :=
      contMDiff_subtype_val.comp contMDiff_fst
    have b : ContMDiff (lineModel (q + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) ∞ ψ :=
      ((contDiff_id.const_smul (2 : ℝ)).contMDiff.comp (fs.comp a)).prodMk_space
        ((Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul (us.comp a))
    exact contMDiffOn_univ.1 (toτ.comp b.contMDiffOn fun _ _ => mem_univ _)
  have χ's : ContMDiffOn (manifoldModel (q + 1 + 1)) (lineModel (q + 1)) ∞ χ' (range ψ) := by
    rw [range_ψ]
    have b : ContMDiffOn (lineModel (q + 1)) (lineModel (q + 1)) ∞
        (Prod.map (invFun (Subtype.val : Mi → M)) (id : ℝ → ℝ)) ((Mi : Set M) ×ˢ univ) :=
      (contMDiffOn_invFun_val Mi).prodMap (contMDiffOn_id (I := 𝓘(ℝ, ℝ)) (s := univ))
    have c : ContMDiffOn (manifoldModel (q + 1 + 1)) (lineModel (q + 1)) ∞ χi Ω :=
      χis.comp (ofτ.mono (subset_univ Ω)) fun z hz => hz
    exact b.comp c fun z hz => ⟨inM z hz, mem_univ _⟩
  set J : (Mi × ℝ) × unitInterval → (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      × unitInterval := Prod.map ψ id with hJ
  have Jo : IsOpenEmbedding J := ψe.prodMap IsOpenEmbedding.id
  set Γ0 : (ofChartedSpace (manifoldModel (q + 1 + 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))).Concordance σ := τeq.symm ▸ Γ with hΓ0
  have Γ0t : Γ0.total = Γ.total := by
    have key : ∀ (α : DiffStructure (manifoldModel (q + 1 + 1))
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))) (e : α = τ),
        (e.symm ▸ Γ : α.Concordance σ).total = Γ.total := by
      intro α e
      subst e
      rfl
    exact key _ τeq
  obtain ⟨σ', Γ', eΓ⟩ := exists_line_concordance (M := Mi) (q := q + 1) (Nat.succ_pos q) Γ0 ψe ψs
    (ψi := χ') χ's ψl Jo
  rw [Γ0t] at eΓ
  set μ := lineEquiv (q + 1) (Nat.succ_pos q) with hμ
  set ν := μ.prodRight (𝓡∂ 1) with hν
  set T := stdTotal (q + 1) M with hT
  set TM := stdTotal (q + 1) Mi with hTM
  set B := Γ'.total with hB
  have Bν : B.changeModel ν = Γ.total.comap J Jo := by
    rw [eΓ, comap_eq_comapLocal Γ.total Jo]
    exact changeModel_symm (Γ.total.comapLocal J Jo.isLocalHomeomorph) ν.symm
  set S0 : Opens ((M × ℝ) × unitInterval) := ⟨{z | 1 - δ / 4 < ‖f z.1.1‖ ∨ (z.2 : ℝ) < δ},
    (isOpen_lt continuous_const (fs.continuous.comp (continuous_fst.comp continuous_fst)).norm).union
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)⟩ with hS0
  have vM : IsOpenEmbedding (Subtype.val : Mi → M) := Mi.isOpen.isOpenEmbedding_subtypeVal
  set j1 : Mi × ℝ → M × ℝ := Prod.map Subtype.val id with hj1
  have j1o : IsOpenEmbedding j1 := vM.prodMap IsOpenEmbedding.id
  set j : (Mi × ℝ) × unitInterval → (M × ℝ) × unitInterval := Prod.map j1 id with hj
  have jo : IsOpenEmbedding j := j1o.prodMap IsOpenEmbedding.id
  have j1s : ContMDiff (lineModel (q + 1)) (lineModel (q + 1)) ∞ j1 :=
    contMDiff_subtype_val.prodMap contMDiff_id
  set i1 : M × ℝ → Mi × ℝ := Prod.map (invFun (Subtype.val : Mi → M)) id with hi1
  have i1s : ContMDiffOn (lineModel (q + 1)) (lineModel (q + 1)) ∞ i1 (range j1) := by
    have b : ContMDiffOn (lineModel (q + 1)) (lineModel (q + 1)) ∞ i1 ((Mi : Set M) ×ˢ univ) :=
      (contMDiffOn_invFun_val Mi).prodMap (contMDiffOn_id (I := 𝓘(ℝ, ℝ)) (s := univ))
    refine b.mono ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1.2, mem_univ _⟩
  have ij1 : LeftInverse i1 j1 := fun p =>
    Prod.ext (leftInverse_invFun Subtype.val_injective p.1) rfl
  have stdM : (stdLine (q + 1) M).comap j1 j1o = stdLine (q + 1) Mi :=
    ofChartedSpace_comap_eq j1o j1s i1s ij1
  have stdMt : T.comap j jo = TM := by
    rw [hT, hTM]
    change ((stdLine (q + 1) M).prod interval).comap (Prod.map j1 id)
      (j1o.prodMap IsOpenEmbedding.id) = (stdLine (q + 1) Mi).prod interval
    rw [comap_prod _ _ j1o IsOpenEmbedding.id, DiffStructure.comap_id, stdM]
  set W0 : Opens ((M × ℝ) × unitInterval) := ⟨{z | ‖f z.1.1‖ < 1},
    isOpen_lt (fs.continuous.comp (continuous_fst.comp continuous_fst)).norm continuous_const⟩
    with hW0
  set e0 : W0 → (Mi × ℝ) × unitInterval := fun z => ((⟨z.1.1.1, z.2⟩, z.1.1.2), z.1.2) with he0
  have e0o : IsOpenEmbedding e0 :=
    IsOpenEmbedding.of_comp e0 jo W0.isOpen.isOpenEmbedding_subtypeVal
  have jW : ∀ w, j w ∈ W0 := fun w => w.1.1.2
  set e0i : (Mi × ℝ) × unitInterval → W0 := fun w => ⟨j w, jW w⟩ with he0i
  have e0io : IsOpenEmbedding e0i :=
    IsOpenEmbedding.of_comp e0i W0.isOpen.isOpenEmbedding_subtypeVal jo
  have nearB : ∀ R : Opens ((Mi × ℝ) × unitInterval), (∀ w ∈ R, j w ∈ S0) →
      B.restrict R = TM.restrict R := by
    intro R hR
    have JU : ∀ w ∈ R, J w ∈ U := by
      intro w hw
      refine hU _ ?_
      rcases hR w hw with h | h
      · refine Or.inl ?_
        have a := nx (w.1.1.1, w.1.2)
        change ‖(J w).1.1‖ = 2 * ‖f w.1.1.1‖ at a
        have h' : 1 - δ / 4 < ‖f w.1.1.1‖ := h
        linarith
      · exact Or.inr h
    have a := comapLocal_restrict_eq hΓ Jo.isLocalHomeomorph R JU
    have Jsm : TM.Smooth (τ.prod interval) J := by
      have c : (stdLine (q + 1) Mi).Smooth τ ψ := by
        have d := smooth_ofChartedSpace ψs
        rwa [τeq] at d
      exact (c.comp (smooth_fst _ interval)).prodMk (smooth_snd _ interval)
    have b : TM.changeModel ν = (τ.prod interval).comapLocal J Jo.isLocalHomeomorph := by
      refine eq_comapLocal_of_smooth Jo.isLocalHomeomorph
        (Jsm.comp (smooth_id_changeModel TM ν).2) fun w => ?_
      refine ⟨range J, Prod.map χ' id, Jo.isOpen_range, mem_range_self w, ?_,
        Filter.Eventually.of_forall fun v => Prod.ext (ψl v.1) rfl⟩
      have c : τ.SmoothOn (stdLine (q + 1) Mi) χ' (range ψ) := by
        have d := smoothOn_ofChartedSpace_general χ's ψe.isOpen_range
        rwa [τeq] at d
      have d : (τ.prod interval).SmoothOn TM (Prod.map χ' id) (range J) := by
        have o : IsOpen (range J) := Jo.isOpen_range
        refine (smoothOn_iff_restrict _ _ _ ⟨range J, o⟩).2 ?_
        have v : ((τ.prod interval).restrict ⟨range J, o⟩).Smooth (τ.prod interval)
            Subtype.val := (τ.prod interval).smooth_comap o.isOpenEmbedding_subtypeVal
        have inr : ∀ y : (⟨range J, o⟩ : Opens _), y.1.1 ∈ range ψ := by
          rintro ⟨_, w, rfl⟩
          exact ⟨w.1, rfl⟩
        have a1 : ((τ.prod interval).restrict ⟨range J, o⟩).Smooth (stdLine (q + 1) Mi)
            (χ' ∘ (Prod.fst ∘ Subtype.val)) :=
          Smooth.compOn c ψe.isOpen_range ((smooth_fst τ interval).comp v) inr
        exact a1.prodMk ((smooth_snd τ interval).comp v)
      exact (smooth_id_changeModel TM ν).1.comp_smoothOn d
    have c : B.restrict R = (((τ.prod interval).comapLocal J Jo.isLocalHomeomorph).changeModel
        ν.symm).restrict R := by
      rw [eΓ]
      have v : IsOpenEmbedding (Subtype.val : R → (Mi × ℝ) × unitInterval) :=
        R.isOpen.isOpenEmbedding_subtypeVal
      unfold DiffStructure.restrict
      rw [← changeModel_comap, ← changeModel_comap]
      exact congrArg (fun α => DiffStructure.changeModel α ν.symm) a
    rw [c, ← b, changeModel_symm]
  have compatT : ∀ Q : Opens W0, (∀ z ∈ Q, (z : (M × ℝ) × unitInterval) ∈ S0) →
      (B.comap e0 e0o).restrict Q = (T.restrict W0).restrict Q := by
    intro Q hQ
    set R : Opens ((Mi × ℝ) × unitInterval) := ⟨j ⁻¹' S0, S0.isOpen.preimage jo.continuous⟩
      with hR
    have r := nearB R fun w hw => hw
    have v : IsOpenEmbedding (Subtype.val : Q → W0) := Q.isOpen.isOpenEmbedding_subtypeVal
    have ev : IsOpenEmbedding (e0 ∘ (Subtype.val : Q → W0)) := e0o.comp v
    have a : (B.comap e0 e0o).restrict Q = B.comap _ ev := comap_comp _ v e0o
    have b : (T.restrict W0).restrict Q = TM.comap _ ev := by
      rw [← stdMt]
      unfold DiffStructure.restrict
      rw [comap_comp, comap_comp]
      rfl
    rw [a, b]
    exact comap_eq_of_eq_restrict r ev fun z => hQ z.1 z.2
  have covT : ∀ z : (M × ℝ) × unitInterval, z ∈ W0 ∨ z ∈ S0 := by
    intro z
    rcases (f1 z.1.1).lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ?_)
      rw [h]
      linarith
  obtain ⟨Θ, ΘW, ΘS⟩ := exists_glue_pieces W0 S0 covT (B.comap e0 e0o) T compatT
  have Θj : Θ.comap j jo = B := by
    have a : Θ.comap j jo = (Θ.restrict W0).comap e0i e0io := by
      unfold DiffStructure.restrict
      rw [comap_comp]
      rfl
    rw [a, ΘW, comap_comp]
    have e : e0 ∘ e0i = id := rfl
    simp only [e, DiffStructure.comap_id]
  set SL1 : Opens (M × ℝ) := ⟨{p | 1 - δ / 4 < ‖f p.1‖},
    isOpen_lt continuous_const (fs.continuous.comp continuous_fst).norm⟩ with hSL1
  set WL : Opens (M × ℝ) := ⟨{p | ‖f p.1‖ < 1},
    isOpen_lt (fs.continuous.comp continuous_fst).norm continuous_const⟩ with hWL
  set d0 : WL → Mi × ℝ := fun p => (⟨p.1.1, p.2⟩, p.1.2) with hd0
  have d0o : IsOpenEmbedding d0 :=
    IsOpenEmbedding.of_comp d0 j1o WL.isOpen.isOpenEmbedding_subtypeVal
  set d0i : Mi × ℝ → WL := fun p => ⟨j1 p, p.1.2⟩ with hd0i
  have d0io : IsOpenEmbedding d0i :=
    IsOpenEmbedding.of_comp d0i WL.isOpen.isOpenEmbedding_subtypeVal j1o
  have nearσ : ∀ R : Opens (Mi × ℝ), (∀ p ∈ R, 1 - δ / 4 < ‖f p.1.1‖) →
      σ'.restrict R = (stdLine (q + 1) Mi).restrict R := by
    intro R hR
    set P : Opens ((Mi × ℝ) × unitInterval) := ⟨Prod.fst ⁻¹' R, R.isOpen.preimage continuous_fst⟩
      with hP
    have r := nearB P fun w hw => Or.inl (hR w.1 hw)
    set V : Opens unitInterval := ⟨univ, isOpen_univ⟩ with hV
    have v : IsOpenEmbedding (Subtype.val : R → Mi × ℝ) := R.isOpen.isOpenEmbedding_subtypeVal
    have w : IsOpenEmbedding (Subtype.val : V → unitInterval) := V.isOpen.isOpenEmbedding_subtypeVal
    have k : B.comap (Prod.map Subtype.val Subtype.val) (v.prodMap w)
        = ((stdLine (q + 1) Mi).restrict R).prod (interval.restrict V) := by
      rw [comap_eq_of_eq_restrict r (v.prodMap w) fun z => z.1.2, hTM]
      change ((stdLine (q + 1) Mi).prod interval).comap _ (v.prodMap w) = _
      rw [comap_prod _ _ v w]
      rfl
    exact eq_restrict_of_slice (κ := interval) Γ'.slice_one (mem_univ (1 : unitInterval)) k
  have compatσ : ∀ Q : Opens WL, (∀ z ∈ Q, (z : M × ℝ) ∈ SL1) →
      (σ'.comap d0 d0o).restrict Q = ((stdLine (q + 1) M).restrict WL).restrict Q := by
    intro Q hQ
    set R : Opens (Mi × ℝ) := ⟨j1 ⁻¹' SL1, SL1.isOpen.preimage j1o.continuous⟩ with hR
    have r := nearσ R fun p hp => hp
    have v : IsOpenEmbedding (Subtype.val : Q → WL) := Q.isOpen.isOpenEmbedding_subtypeVal
    have ev : IsOpenEmbedding (d0 ∘ (Subtype.val : Q → WL)) := d0o.comp v
    have a : (σ'.comap d0 d0o).restrict Q = σ'.comap _ ev := comap_comp _ v d0o
    have b : ((stdLine (q + 1) M).restrict WL).restrict Q = (stdLine (q + 1) Mi).comap _ ev := by
      rw [← stdM]
      unfold DiffStructure.restrict
      rw [comap_comp, comap_comp]
      rfl
    rw [a, b]
    exact comap_eq_of_eq_restrict r ev fun z => hQ z.1 z.2
  have covσ : ∀ p : M × ℝ, p ∈ WL ∨ p ∈ SL1 := by
    intro p
    rcases (f1 p.1).lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      change 1 - δ / 4 < ‖f p.1‖
      rw [h]
      linarith
  obtain ⟨σ2, σW, σS⟩ := exists_glue_pieces WL SL1 covσ (σ'.comap d0 d0o) (stdLine (q + 1) M)
    compatσ
  have σj : σ2.comap j1 j1o = σ' := by
    have a : σ2.comap j1 j1o = (σ2.restrict WL).comap d0i d0io := by
      unfold DiffStructure.restrict
      rw [comap_comp]
      rfl
    rw [a, σW, comap_comp]
    have e : d0 ∘ d0i = id := rfl
    simp only [e, DiffStructure.comap_id]
  have slices : ∀ (α : DiffStructure (lineModel (q + 1)) (M × ℝ))
      (β : DiffStructure (lineModel (q + 1)) (Mi × ℝ)) (t : unitInterval),
      α.comap j1 j1o = β → α.restrict SL1 = (stdLine (q + 1) M).restrict SL1 →
      β.IsSliceOf B t → α.IsSliceOf Θ t := by
    intro α β t hβ hS sl
    refine isSliceOf_of_cover fun x => ?_
    rcases (f1 x.1).lt_or_eq with h | h
    · refine ⟨WL, h, fun hv => ?_⟩
      have a : α.restrict WL = β.comap d0 d0o := by
        rw [← hβ, comap_comp]
        rfl
      have b : Θ.comap (Prod.map (Subtype.val : WL → M × ℝ) id) hv
          = B.comap (Prod.map d0 id) (d0o.prodMap IsOpenEmbedding.id) := by
        rw [← Θj, comap_comp]
        rfl
      rw [a, b]
      exact sl.comap d0o (d0o.prodMap IsOpenEmbedding.id) fun _ => rfl
    · refine ⟨SL1, by
        change 1 - δ / 4 < ‖f x.1‖
        rw [h]
        linarith, fun hv => ?_⟩
      have v : IsOpenEmbedding (Subtype.val : SL1 → M × ℝ) := SL1.isOpen.isOpenEmbedding_subtypeVal
      have b : Θ.comap (Prod.map (Subtype.val : SL1 → M × ℝ) id) hv
          = T.comap (Prod.map (Subtype.val : SL1 → M × ℝ) id) hv := by
        have c : Θ.restrict S0 = T.restrict S0 := ΘS
        exact comap_eq_of_eq_restrict c hv fun z => Or.inl z.1.2
      rw [hS, b]
      exact (isSliceOf_prod (stdLine (q + 1) M) interval t).comap v hv fun _ => rfl
  set A : Set (M × ℝ) := (stdLine (q + 1) M).boundary with hA
  have bdM : A = (manifoldModel (q + 1)).boundary M ×ˢ univ := by
    rw [hA, DiffStructure.boundary_eq (I := lineModel (q + 1)) (stdLine (q + 1) M),
      ModelWithCorners.boundary_prod, ModelWithCorners.Boundaryless.boundary_eq_empty]
    change (univ : Set M) ×ˢ (∅ : Set ℝ) ∪ (manifoldModel (q + 1)).boundary M ×ˢ univ = _
    rw [prod_empty, empty_union]
  have bdMi : (stdLine (q + 1) Mi).boundary = ∅ := by
    rw [DiffStructure.boundary_eq (I := lineModel (q + 1)) (stdLine (q + 1) Mi),
      ModelWithCorners.boundary_prod, ModelWithCorners.Boundaryless.boundary_eq_empty]
    change (univ : Set Mi) ×ˢ (∅ : Set ℝ) ∪ (manifoldModel (q + 1)).boundary Mi ×ˢ univ = _
    rw [prod_empty, empty_union, bdi, empty_prod]
  have corΘ : Θ.HasProductCorners A interval.boundary := by
    have cB : (B.changeModel ν).HasProductCorners (stdLine (q + 1) Mi).boundary
        interval.boundary := hasProductCorners_changeModel Γ'.corners μ ν fun _ => rfl
    have eT : T.changeModel ν = ((stdLine (q + 1) M).changeModel μ).prod interval :=
      changeModel_prod (stdLine (q + 1) M) interval μ ν fun _ => rfl
    have cT : (T.changeModel ν).HasProductCorners A interval.boundary := by
      rw [eT, hA, ← boundary_changeModel (stdLine (q + 1) M) μ]
      let _ := ((stdLine (q + 1) M).changeModel μ).chartedSpace
      rw [DiffStructure.boundary_eq (I := manifoldModel (q + 1 + 1))
        ((stdLine (q + 1) M).changeModel μ)]
      exact hasProductCorners_prod_interval _
    have cm : (Θ.changeModel ν).HasProductCorners A interval.boundary := by
      refine hasProductCorners_of_charts (k := q + 1) fun z => ?_
      rcases covT z with h | h
      swap
      · refine exists_chart_of_restrict (Θ.changeModel ν) S0 ⟨z, h⟩ ?_
        have e : (Θ.changeModel ν).restrict S0 = (T.changeModel ν).restrict S0 := by
          unfold DiffStructure.restrict
          rw [← changeModel_comap, ← changeModel_comap]
          exact congrArg (fun α => DiffStructure.changeModel α ν) ΘS
        rw [e]
        have v : IsOpenEmbedding (Subtype.val : S0 → (M × ℝ) × unitInterval) :=
          S0.isOpen.isOpenEmbedding_subtypeVal
        have : Nonempty S0 := ⟨⟨z, h⟩⟩
        obtain ⟨d, hd, zd⟩ := (T.changeModel ν).cover z
        refine ⟨_, (T.changeModel ν).mem_atlas_comap v hd, ⟨by simp, zd⟩, ?_⟩
        exact cT d hd z zd
      · refine exists_chart_of_restrict (Θ.changeModel ν) W0 ⟨z, h⟩ ?_
        have e : (Θ.changeModel ν).restrict W0 = (B.changeModel ν).comap e0 e0o := by
          rw [← changeModel_comap, ← ΘW]
          unfold DiffStructure.restrict
          rw [changeModel_comap]
        rw [e]
        have : Nonempty W0 := ⟨⟨z, h⟩⟩
        obtain ⟨d, hd, zd⟩ := (B.changeModel ν).cover (e0 ⟨z, h⟩)
        refine ⟨_, (B.changeModel ν).mem_atlas_comap e0o hd, ⟨by simp, zd⟩, ?_⟩
        have k := cB d hd _ zd
        rw [bdMi] at k
        have no : z.1 ∉ A := by
          rw [bdM]
          exact fun c => (show ‖f z.1.1‖ < 1 from h).ne ((fb _).2 c.1)
        exact iff_of_false (fun c => ((k.1 c).1).elim) fun c => no c.1
    have back := hasProductCorners_changeModel cm μ.symm ν.symm fun _ => rfl
    rwa [changeModel_symm] at back
  have sl0 : (stdLine (q + 1) M).IsSliceOf Θ 0 :=
    slices (stdLine (q + 1) M) (stdLine (q + 1) Mi) 0 stdM rfl Γ'.slice_zero
  have sl1 : σ2.IsSliceOf Θ 1 := slices σ2 σ' 1 σj σS Γ'.slice_one
  let Γ2 : (stdLine (q + 1) M).Concordance σ2 :=
    { total := Θ
      corners := corΘ
      slice_zero := sl0
      slice_one := sl1 }
  have near : Γ2.total.AgreeNear ((stdLine (q + 1) M).prod interval) (edge (q + 1) M) := by
    refine ⟨S0, ?_, ΘS⟩
    rintro z (⟨⟨hz, -⟩, -⟩ | ⟨-, hz⟩)
    · refine Or.inl ?_
      rw [(fb _).2 hz]
      linarith
    · refine Or.inr ?_
      have h0 : z.2 = 0 := hz
      change (z.2 : ℝ) < δ
      rw [h0]
      exact hδ
  obtain ⟨g, ⟨go, gc⟩, Wg, Wgo, Wge, Wgf⟩ := exists_product_of_end_concordance (q := q + 1)
    (by omega) (M := M) hπ σ2 Γ2 near
  change Θ.comap g go = T at gc
  have Teq : T = ofChartedSpace (totalModel (q + 1)) ((M × ℝ) × unitInterval) :=
    ofChartedSpace_prod_interval
  have gs : T.Smooth Θ g := by
    have h := smooth_comap Θ go
    rwa [gc] at h
  have gi : Θ.Smooth T g.symm := by
    have : Nonempty ((M × ℝ) × unitInterval) := ⟨(((Classical.arbitrary Mi).1, 0), 0)⟩
    have h := smoothOn_invFun_comap Θ go
    rw [gc, g.surjective.range_eq] at h
    have e : invFun g = g.symm := funext fun w => by
      apply g.injective
      rw [g.apply_symm_apply]
      exact invFun_eq (g.surjective w)
    rw [e] at h
    exact smooth_of_locally fun x => ⟨univ, isOpen_univ, mem_univ x, h⟩
  have gedge : ∀ a ∈ edge (q + 1) M, g a = a := fun a ha => Wgf (Wge ha)
  have g0 : ∀ (m : M) (r : ℝ), g ((m, r), 0) = ((m, r), 0) := fun m r =>
    gedge _ (Or.inr ⟨mem_univ _, rfl⟩)
  have gtop : ∀ a, (g a).2 = 1 ↔ a.2 = 1 := by
    have bd : ∀ w : (M × ℝ) × unitInterval,
        w ∈ T.boundary ↔ w ∈ edge (q + 1) M ∨ w.2 = 1 := by
      intro w
      rw [Teq, DiffStructure.boundary_eq (I := totalModel (q + 1))
        (ofChartedSpace (totalModel (q + 1)) ((M × ℝ) × unitInterval)),
        ModelWithCorners.boundary_prod, ModelWithCorners.boundary_prod, boundary_Icc,
        ModelWithCorners.Boundaryless.boundary_eq_empty]
      change w ∈ (univ : Set (M × ℝ)) ×ˢ ({⊥, ⊤} : Set unitInterval)
        ∪ ((univ : Set M) ×ˢ (∅ : Set ℝ) ∪ (manifoldModel (q + 1)).boundary M ×ˢ univ)
          ×ˢ (univ : Set unitInterval) ↔ _
      rw [prod_empty, empty_union]
      constructor
      · rintro (⟨-, h | h⟩ | ⟨h, -⟩)
        · exact Or.inl (Or.inr ⟨mem_univ _, h⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inl ⟨h, mem_univ _⟩)
      · rintro ((⟨h, -⟩ | ⟨-, h⟩) | h)
        · exact Or.inr ⟨h, mem_univ _⟩
        · exact Or.inl ⟨mem_univ _, Or.inl h⟩
        · exact Or.inl ⟨mem_univ _, Or.inr h⟩
    have inv : ∀ w, w ∈ T.boundary ↔ g w ∈ T.boundary := by
      intro w
      have b := boundary_comapLocal Θ g.isLocalHomeomorph
      rw [← comap_eq_comapLocal Θ go, gc, boundary_structure_unique Θ T] at b
      conv_lhs => rw [b]
      rfl
    have fixed : ∀ w, g w ∈ edge (q + 1) M → g w = w := fun w h => g.injective (gedge _ h)
    intro a
    constructor
    · intro h1
      by_cases he : g a ∈ edge (q + 1) M
      · rwa [fixed a he] at h1
      rcases (bd a).1 ((inv a).2 ((bd _).2 (Or.inr h1))) with h | h
      · exact absurd (by rwa [gedge a h]) he
      · exact h
    · intro h1
      by_cases he : a ∈ edge (q + 1) M
      · rwa [gedge a he]
      rcases (bd _).1 ((inv a).1 ((bd a).2 (Or.inr h1))) with h | h
      · exact absurd (by rwa [fixed a h] at h) he
      · exact h
  obtain ⟨R1, -, low⟩ := exists_end_control g g0 (Real.log 2)
  set c1 : ℝ := -R1 - 1 with hc1
  set c : ℝ := c1 - 1 with hc
  obtain ⟨R2, high, -⟩ := exists_end_control g g0 0
  have rc : Continuous fun a : (M × ℝ) × unitInterval => a.1.2 :=
    continuous_snd.comp continuous_fst
  have tc : Continuous fun a : (M × ℝ) × unitInterval => (a.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have box : ∀ a b : ℝ, IsCompact ((univ ×ˢ Icc a b : Set (M × ℝ)) ×ˢ
      (univ : Set unitInterval)) := fun a b =>
    (isCompact_univ.prod isCompact_Icc).prod isCompact_univ
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℝ, ∀ a : (M × ℝ) × unitInterval, c1 ≤ a.1.2 → c2 ≤ (g a).1.2 := by
    have cp := (box c1 (max R2 c1 + 1)).image (rc.comp g.continuous)
    obtain ⟨m2, hm2⟩ := cp.bddBelow
    refine ⟨min m2 0, fun a ha => ?_⟩
    by_cases h : a.1.2 ≤ max R2 c1 + 1
    · exact (min_le_left _ _).trans (hm2 ⟨a, ⟨⟨mem_univ _, ha, h⟩, mem_univ _⟩, rfl⟩)
    · have : R2 < a.1.2 := by
        have := le_max_left R2 c1
        linarith [not_le.1 h]
      exact (min_le_right _ _).trans (high a this).le
  set Χ : (M × ℝ) × unitInterval → (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      × unitInterval := fun z => (ψ0 z.1, z.2) with hΧ
  have ψ0c : Continuous ψ0 :=
    ((fs.continuous.comp continuous_fst).const_smul (2 : ℝ)).prodMk
      ((Real.continuous_exp.comp continuous_snd).smul (us.continuous.comp continuous_fst))
  have Χc : Continuous Χ := (ψ0c.comp continuous_fst).prodMk continuous_snd
  obtain ⟨Rk, Rk0, hRk⟩ : ∃ Rk : ℝ, 0 < Rk ∧ ∀ w ∈ K, ‖w.1.2‖ ≤ Rk := by
    obtain ⟨Rk, hRk⟩ := hK.exists_bound_of_continuousOn
      (continuous_snd.comp continuous_fst).continuousOn
    exact ⟨max Rk 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun w hw => (hRk w hw).trans (le_max_left _ _)⟩
  set Z : Set ((M × ℝ) × unitInterval) := {z | Χ z ∈ K ∧ c2 ≤ z.1.2} with hZ
  have Zc : IsCompact Z := by
    refine (box c2 (Real.log Rk)).of_isClosed_subset
      ((hK.isClosed.preimage Χc).inter (isClosed_le continuous_const rc)) fun z hz => ?_
    have a := hRk _ hz.1
    change ‖(ψ0 z.1).2‖ ≤ Rk at a
    rw [ny] at a
    exact ⟨⟨mem_univ _, hz.2, (Real.le_log_iff_exp_le Rk0).2 a⟩, mem_univ _⟩
  have gZc : IsCompact (g.symm '' Z) := Zc.image g.symm.continuous
  set A0 : Set ((M × ℝ) × unitInterval) := g.symm '' Z ∩ {a | c1 ≤ a.1.2} with hA0
  have A0c : IsCompact A0 := gZc.inter_right (isClosed_le continuous_const rc)
  obtain ⟨η1, η10, hη1⟩ : ∃ η1 : ℝ, 0 < η1 ∧ ∀ w ∈ K,
      (w.2 : ℝ) ≤ η1 ∨ |‖w.1.1‖ - 2| ≤ 2 * η1 → ‖w.1.2‖ < 2 := by
    set K2 : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval) :=
      K ∩ {w | 2 ≤ ‖w.1.2‖} with hK2'
    have K2c : IsCompact K2 := hK.inter_right
      (isClosed_le continuous_const (continuous_snd.comp continuous_fst).norm)
    rcases K2.eq_empty_or_nonempty with e | e
    · exact ⟨1, one_pos, fun w hw _ => not_le.1 fun h => by
        have : w ∈ K2 := ⟨hw, h⟩
        rw [e] at this
        exact this⟩
    have qc : Continuous fun w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
        × unitInterval => min (w.2 : ℝ) (|‖w.1.1‖ - 2| / 2) :=
      (continuous_subtype_val.comp continuous_snd).min
        (((continuous_fst.comp continuous_fst).norm.sub continuous_const).abs.div_const 2)
    obtain ⟨w0, hw0, mn⟩ := K2c.exists_isMinOn e qc.continuousOn
    have pos : 0 < min (w0.2 : ℝ) (|‖w0.1.1‖ - 2| / 2) := by
      refine lt_min ?_ ?_
      · refine lt_of_le_of_ne w0.2.2.1 fun h => ?_
        exact not_lt.2 hw0.2 (hK0 w0 hw0.1 (Or.inr (Subtype.ext h.symm)))
      · refine div_pos (abs_pos.2 (sub_ne_zero.2 fun h => ?_)) two_pos
        exact not_lt.2 hw0.2 (hK0 w0 hw0.1 (Or.inl h))
    refine ⟨min (w0.2 : ℝ) (|‖w0.1.1‖ - 2| / 2) / 2, half_pos pos, fun w hw h => not_le.1
      fun hy => ?_⟩
    have a : min (w0.2 : ℝ) (|‖w0.1.1‖ - 2| / 2) ≤ min (w.2 : ℝ) (|‖w.1.1‖ - 2| / 2) :=
      mn ⟨hw, hy⟩
    have b := min_le_left (w.2 : ℝ) (|‖w.1.1‖ - 2| / 2)
    have c := min_le_right (w.2 : ℝ) (|‖w.1.1‖ - 2| / 2)
    rcases h with h | h <;> linarith
  obtain ⟨Ra, hRa⟩ : ∃ Ra : ℝ, ∀ a ∈ g.symm '' Z, a.1.2 ≤ Ra := by
    obtain ⟨Ra, hRa⟩ := (gZc.image rc).bddAbove
    exact ⟨Ra, fun a ha => hRa ⟨a, ha, rfl⟩⟩
  obtain ⟨m3, m30, hm3⟩ : ∃ m3 : ℝ, 0 < m3 ∧ ∀ a : (M × ℝ) × unitInterval,
      c1 ≤ a.1.2 → a.1.2 ≤ max Ra c1 → (a.2 : ℝ) < m3 ∨ 1 - m3 < ‖f a.1.1‖ → a ∈ Wg := by
    set Bx := ((univ ×ˢ Icc c1 (max Ra c1) : Set (M × ℝ)) ×ˢ (univ : Set unitInterval)) ∩ Wgᶜ
      with hBx
    have Bc : IsCompact Bx := (box _ _).inter_right Wgo.isClosed_compl
    rcases Bx.eq_empty_or_nonempty with e | e
    · exact ⟨1, one_pos, fun a h1 h2 _ => by_contra fun h => by
        have : a ∈ Bx := ⟨⟨⟨mem_univ _, h1, h2⟩, mem_univ _⟩, h⟩
        rw [e] at this
        exact this⟩
    have qc : Continuous fun a : (M × ℝ) × unitInterval => min (a.2 : ℝ) (1 - ‖f a.1.1‖) :=
      tc.min (continuous_const.sub (fs.continuous.comp (continuous_fst.comp continuous_fst)).norm)
    obtain ⟨a0, ha0, mn⟩ := Bc.exists_isMinOn e qc.continuousOn
    have pos : 0 < min (a0.2 : ℝ) (1 - ‖f a0.1.1‖) := by
      refine lt_min ?_ ?_
      · refine lt_of_le_of_ne a0.2.2.1 fun h => ?_
        exact ha0.2 (Wge (Or.inr ⟨mem_univ _, Subtype.ext h.symm⟩))
      · refine sub_pos.2 (lt_of_le_of_ne (f1 _) fun h => ?_)
        exact ha0.2 (Wge (Or.inl ⟨⟨(fb _).1 h, mem_univ _⟩, mem_univ _⟩))
    refine ⟨_, pos, fun a h1 h2 h3 => by_contra fun h => ?_⟩
    have le : min (a0.2 : ℝ) (1 - ‖f a0.1.1‖) ≤ min (a.2 : ℝ) (1 - ‖f a.1.1‖) :=
      mn ⟨⟨⟨mem_univ _, h1, h2⟩, mem_univ _⟩, h⟩
    have b := min_le_left (a.2 : ℝ) (1 - ‖f a.1.1‖)
    have d := min_le_right (a.2 : ℝ) (1 - ‖f a.1.1‖)
    rcases h3 with h3 | h3 <;> linarith
  set η0 := min (m3 / 2) η1 with hη0
  have η00 : 0 < η0 := lt_min (half_pos m30) η10
  set φ : (M × ℝ) × unitInterval →
      ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) :=
    fun a => (1 - (a.2 : ℝ), f a.1.1, Real.exp (a.1.2 - c) • u a.1.1) with hφ
  have φy : ∀ a, ‖(φ a).2.2‖ = Real.exp (a.1.2 - c) := fun a => by
    change ‖Real.exp (a.1.2 - c) • u a.1.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, u1, mul_one]
  have φc : Continuous φ :=
    (continuous_const.sub tc).prodMk ((fs.continuous.comp (continuous_fst.comp
      continuous_fst)).prodMk ((Real.continuous_exp.comp (rc.sub continuous_const)).smul
        (us.continuous.comp (continuous_fst.comp continuous_fst))))
  set Far : Set ((M × ℝ) × unitInterval) := {a | η0 ≤ (a.2 : ℝ) ∧ ‖f a.1.1‖ ≤ 1 - η0} with hFar
  have Farc : IsClosed Far := (isClosed_le continuous_const tc).inter
    (isClosed_le (fs.continuous.comp (continuous_fst.comp continuous_fst)).norm continuous_const)
  set Aset := φ '' (A0 ∩ Far) with hAset
  have Asetc : IsCompact Aset := (A0c.inter_right Farc).image φc
  have big : ∀ a ∈ A0, Real.exp 1 ≤ ‖(φ a).2.2‖ := by
    intro a ha
    rw [φy]
    refine Real.exp_le_exp.2 ?_
    have : c1 ≤ a.1.2 := ha.2
    linarith
  have e1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hAs : Aset ⊆ Icc 0 1 ×ˢ closedBall 0 1 ×ˢ {y | 1 < ‖y‖} := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨⟨sub_nonneg.2 a.2.2.2, sub_le_self _ a.2.2.1⟩,
      mem_closedBall_zero_iff.2 (f1 _), e1.trans_le (big a ha.1)⟩
  have same : Aset \ {p | ‖p.2.2‖ < Real.exp 1} = Aset := by
    refine Subset.antisymm sdiff_subset fun p hp => ⟨hp, fun h => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hp
    exact not_lt.2 (big a ha.1) h
  have hdis : Disjoint (Aset \ {p | ‖p.2.2‖ < Real.exp 1})
      {p | ‖p.2.1‖ = 1 ∨ p.1 = 1} := by
    rw [same]
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ (h | h)
    · change ‖f a.1.1‖ = 1 at h
      have : ‖f a.1.1‖ ≤ 1 - η0 := ha.2.2
      linarith
    · change 1 - (a.2 : ℝ) = 1 at h
      have : η0 ≤ (a.2 : ℝ) := ha.2.1
      linarith
  obtain ⟨α, αfix, ⟨Kα, Kαc, -, -, αout⟩, αsub, αrad, αsmall, L, Lc, LO, αfar⟩ :=
    exists_diffeomorph_engulf_of_handle e1 Aset hAs (same.symm ▸ Asetc) hdis
  have radial : ∀ p, (α p).1 = p.1 ∧ (α p).2.1 = p.2.1 ∧ ∃ d : ℝ, 0 < d ∧ (α p).2.2 = d • p.2.2 := by
    intro p
    obtain ⟨d, d0, e⟩ := αrad p
    exact ⟨(αfix p).1, (αfix p).2, 1 + d, by linarith, e⟩
  have radiali : ∀ p, (α.symm p).1 = p.1 ∧ (α.symm p).2.1 = p.2.1 ∧
      ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ (α.symm p).2.2 = d • p.2.2 := by
    intro p
    have ap : α (α.symm p) = p := α.apply_symm_apply p
    have a1 := (αfix (α.symm p)).1
    have a2 := (αfix (α.symm p)).2
    obtain ⟨d, d0, e⟩ := αrad (α.symm p)
    rw [ap] at a1 a2 e
    have p1 : 0 < 1 + d := by linarith
    refine ⟨a1.symm, a2.symm, (1 + d)⁻¹, inv_pos.2 p1, inv_le_one_of_one_le₀ (by linarith), ?_⟩
    rw [e, inv_smul_smul₀ p1.ne']
  set lev : (ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) →
      ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) → (M × ℝ) × unitInterval →
      (M × ℝ) × unitInterval :=
    fun γ a => ((a.1.1, c + Real.log ‖(γ (φ a)).2.2‖), a.2) with hlev
  have ynz : ∀ γ : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) →
      ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
      (∀ p, (γ p).1 = p.1 ∧ (γ p).2.1 = p.2.1 ∧ ∃ d : ℝ, 0 < d ∧ (γ p).2.2 = d • p.2.2) →
      ∀ a, 0 < ‖(γ (φ a)).2.2‖ ∧ φ (lev γ a) = γ (φ a) := by
    intro γ hγ a
    obtain ⟨h1, h2, d, d0, e⟩ := hγ (φ a)
    have nv : ‖(γ (φ a)).2.2‖ = d * Real.exp (a.1.2 - c) := by
      rw [e, norm_smul, Real.norm_of_nonneg d0.le, φy]
    have pos : 0 < ‖(γ (φ a)).2.2‖ := by
      rw [nv]
      exact mul_pos d0 (Real.exp_pos _)
    refine ⟨pos, Prod.ext h1.symm (Prod.ext h2.symm ?_)⟩
    change Real.exp (c + Real.log ‖(γ (φ a)).2.2‖ - c) • u a.1.1 = (γ (φ a)).2.2
    rw [add_sub_cancel_left, Real.exp_log pos, nv, e, mul_smul]
  have levinv : ∀ γ γ' : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) →
      ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
      (∀ p, (γ p).1 = p.1 ∧ (γ p).2.1 = p.2.1 ∧ ∃ d : ℝ, 0 < d ∧ (γ p).2.2 = d • p.2.2) →
      (∀ p, γ' (γ p) = p) → ∀ a, lev γ' (lev γ a) = a := by
    intro γ γ' hγ inv a
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change c + Real.log ‖(γ' (φ (lev γ a))).2.2‖ = a.1.2
    rw [(ynz γ hγ a).2, inv, φy, Real.log_exp]
    ring
  have radiali' : ∀ p, (α.symm p).1 = p.1 ∧ (α.symm p).2.1 = p.2.1 ∧
      ∃ d : ℝ, 0 < d ∧ (α.symm p).2.2 = d • p.2.2 := fun p =>
    ⟨(radiali p).1, (radiali p).2.1, by
      obtain ⟨d, d0, -, e⟩ := (radiali p).2.2
      exact ⟨d, d0, e⟩⟩
  set β := lev α with hβ
  set β' := lev α.symm with hβ'
  have β'β : ∀ a, β' (β a) = a := levinv α α.symm radial α.symm_apply_apply
  have ββ' : ∀ a, β (β' a) = a := levinv α.symm α radiali' α.apply_symm_apply
  have levs : ∀ γ : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) →
      ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ γ →
      (∀ p, (γ p).1 = p.1 ∧ (γ p).2.1 = p.2.1 ∧ ∃ d : ℝ, 0 < d ∧ (γ p).2.2 = d • p.2.2) →
      ContMDiff (totalModel (q + 1)) (totalModel (q + 1)) ∞ (lev γ) := by
    intro γ γs hγ
    have a1 : ContMDiff (totalModel (q + 1)) (manifoldModel (q + 1)) ∞
        fun a : (M × ℝ) × unitInterval => a.1.1 := contMDiff_fst.comp contMDiff_fst
    have a2 : ContMDiff (totalModel (q + 1)) 𝓘(ℝ, ℝ) ∞ fun a : (M × ℝ) × unitInterval => a.1.2 :=
      contMDiff_snd.comp contMDiff_fst
    have a3 : ContMDiff (totalModel (q + 1)) 𝓘(ℝ, ℝ) ∞
        fun a : (M × ℝ) × unitInterval => (a.2 : ℝ) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_snd
    have ps : ContMDiff (totalModel (q + 1))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) ∞ φ :=
      (contMDiff_const.sub a3).prodMk_space ((fs.comp a1).prodMk_space
        ((Real.contDiff_exp.contMDiff.comp (a2.sub contMDiff_const)).smul (us.comp a1)))
    have ys : ContMDiff (totalModel (q + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        fun a => (γ (φ a)).2.2 :=
      ((contDiff_snd.comp contDiff_snd).comp γs).contMDiff.comp ps
    have nz : ∀ a, (γ (φ a)).2.2 ≠ 0 := fun a => norm_pos_iff.1 (ynz γ hγ a).1
    have lv : ContMDiff (totalModel (q + 1)) 𝓘(ℝ, ℝ) ∞
        fun a => c + Real.log ‖(γ (φ a)).2.2‖ := by
      intro a
      have b : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => c + Real.log ‖y‖)
          (γ (φ a)).2.2 :=
        contDiffAt_const.add ((contDiffAt_norm ℝ (nz a)).log (norm_ne_zero_iff.2 (nz a)))
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (g := fun y => c + Real.log ‖y‖)
        (f := fun a => (γ (φ a)).2.2) a b.contMDiffAt (ys a)
    exact (a1.prodMk lv).prodMk contMDiff_snd
  have βm : ContMDiff (totalModel (q + 1)) (totalModel (q + 1)) ∞ β :=
    levs α α.contMDiff.contDiff radial
  have β'm : ContMDiff (totalModel (q + 1)) (totalModel (q + 1)) ∞ β' :=
    levs α.symm α.symm.contMDiff.contDiff radiali'
  have βs : T.Smooth T β := by
    rw [Teq]
    exact smooth_ofChartedSpace βm
  have β's : T.Smooth T β' := by
    rw [Teq]
    exact smooth_ofChartedSpace β'm
  set βh : (M × ℝ) × unitInterval ≃ₜ (M × ℝ) × unitInterval :=
    { toFun := β
      invFun := β'
      left_inv := β'β
      right_inv := ββ'
      continuous_toFun := βm.continuous
      continuous_invFun := β'm.continuous } with hβh
  obtain ⟨Rα, hRα⟩ := Kαc.exists_bound_of_continuousOn
    (continuous_snd.comp continuous_snd).continuousOn
  set Rm : ℝ := max Rα 1 + 1 with hRm
  have Rm1 : 1 < Rm := by
    have := le_max_right Rα 1
    linarith
  set Cβ : Set ((M × ℝ) × unitInterval) :=
    {a | (1 - (a.2 : ℝ), f a.1.1) ∈ L ∧ c ≤ a.1.2 ∧ a.1.2 ≤ c + Real.log Rm} with hCβ
  have Cβc : IsCompact Cβ := by
    refine (box c (c + Real.log Rm)).of_isClosed_subset ?_ fun a ha =>
      ⟨⟨mem_univ _, ha.2.1, ha.2.2⟩, mem_univ _⟩
    exact (Lc.isClosed.preimage ((continuous_const.sub tc).prodMk
      (fs.continuous.comp (continuous_fst.comp continuous_fst)))).inter
      ((isClosed_le continuous_const rc).inter (isClosed_le rc continuous_const))
  have βid : ∀ a ∉ Cβ, β a = a := by
    intro a ha
    have fix : α (φ a) = φ a → β a = a := by
      intro e
      refine Prod.ext (Prod.ext rfl ?_) rfl
      change c + Real.log ‖(α (φ a)).2.2‖ = a.1.2
      rw [e, φy, Real.log_exp]
      ring
    by_cases hL : (1 - (a.2 : ℝ), f a.1.1) ∈ L
    swap
    · exact fix (αfar (φ a) hL)
    by_cases h1 : c ≤ a.1.2
    swap
    · refine fix (αsmall (φ a) ?_)
      rw [φy]
      exact Real.exp_le_one_iff.2 (by linarith [not_le.1 h1])
    have h2 : c + Real.log Rm < a.1.2 := not_le.1 fun h => ha ⟨hL, h1, h⟩
    have y : Rm < ‖(φ a).2.2‖ := by
      rw [φy]
      have := Real.exp_lt_exp.2 (show Real.log Rm < a.1.2 - c by linarith)
      rwa [Real.exp_log (zero_lt_one.trans Rm1)] at this
    refine fix (αout (φ a) ⟨⟨sub_nonneg.2 a.2.2.2, sub_le_self _ a.2.2.1⟩,
      mem_closedBall_zero_iff.2 (f1 _), Rm1.trans y⟩ fun k => ?_)
    have b : ‖(φ a).2.2‖ ≤ Rα := hRα _ k
    have := le_max_left Rα 1
    linarith
  have Cβint : ∀ a ∈ Cβ, a ∉ edge (q + 1) M := by
    intro a ha h
    have l := LO ha.1
    rcases h with ⟨⟨h, -⟩, -⟩ | ⟨-, h⟩
    · have k1 := mem_ball_zero_iff.1 l.2
      change ‖f a.1.1‖ < 1 at k1
      exact k1.ne ((fb _).2 h)
    · have k1 : 1 - (a.2 : ℝ) < 1 := l.1
      have h0 : a.2 = 0 := h
      rw [h0] at k1
      norm_num at k1
  set θ1 : (M × ℝ) × unitInterval ≃ₜ (M × ℝ) × unitInterval := g.symm.trans (βh.trans g)
    with hθ1
  have θ1a : ∀ w, θ1 w = g (β (g.symm w)) := fun _ => rfl
  have θ1i : ∀ w, θ1.symm w = g (β' (g.symm w)) := fun _ => rfl
  set D := g '' Cβ with hD
  have Dc : IsCompact D := Cβc.image g.continuous
  have θ1id : ∀ w ∉ D, θ1 w = w := by
    intro w hw
    have k : g.symm w ∉ Cβ := fun h => hw ⟨_, h, g.apply_symm_apply w⟩
    rw [θ1a, βid _ k, g.apply_symm_apply]
  have Dint : ∀ w ∈ D, w ∉ edge (q + 1) M := by
    rintro _ ⟨a, ha, rfl⟩ h
    have e : g a = a := g.injective (gedge _ h)
    rw [e] at h
    exact Cβint a ha h
  have DW : D ⊆ W0 := by
    intro w hw
    change ‖f w.1.1‖ < 1
    refine lt_of_le_of_ne (f1 _) fun h => ?_
    exact Dint w hw (Or.inl ⟨⟨(fb _).1 h, mem_univ _⟩, mem_univ _⟩)
  have Dt : ∀ w ∈ D, 0 < (w.2 : ℝ) := by
    intro w hw
    refine lt_of_le_of_ne w.2.2.1 fun h => ?_
    exact Dint w hw (Or.inr ⟨mem_univ _, Subtype.ext h.symm⟩)
  have θ1W : ∀ w, w ∈ W0 ↔ θ1 w ∈ W0 := by
    intro w
    constructor
    · intro h
      by_contra k
      have a := θ1id (θ1 w) fun m => k (DW m)
      rw [θ1.injective a] at k
      exact k h
    · intro h
      by_contra k
      rw [θ1id w fun m => k (DW m)] at h
      exact k h
  set e0h : W0 ≃ₜ (Mi × ℝ) × unitInterval :=
    { toFun := e0
      invFun := e0i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := e0o.continuous
      continuous_invFun := e0io.continuous } with he0h
  set θ2 : (Mi × ℝ) × unitInterval ≃ₜ (Mi × ℝ) × unitInterval :=
    e0h.symm.trans ((θ1.subtype θ1W).trans e0h) with hθ2
  have jθ : ∀ w, j (θ2 w) = θ1 (j w) := fun _ => rfl
  have jθi : ∀ w, j (θ2.symm w) = θ1.symm (j w) := by
    intro w
    refine θ1.injective ?_
    rw [θ1.apply_symm_apply, ← jθ, θ2.apply_symm_apply]
  have : Nonempty ((Mi × ℝ) × unitInterval) := ⟨((Classical.arbitrary Mi, 0), 0)⟩
  have down : ∀ (h : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval)
      (k : (Mi × ℝ) × unitInterval → (Mi × ℝ) × unitInterval),
      Θ.Smooth Θ h → (∀ w, j (k w) = h (j w)) → B.Smooth B k := by
    intro h k hs e
    have a : Θ.SmoothOn B (invFun j) (range j) := by
      have h := smoothOn_invFun_comap Θ jo
      rwa [Θj] at h
    have b : B.Smooth Θ j := by
      have h := smooth_comap Θ jo
      rwa [Θj] at h
    have d := Smooth.compOn a jo.isOpen_range (hs.comp b) fun w => ⟨k w, e w⟩
    have f' : invFun j ∘ h ∘ j = k := funext fun w => by
      change invFun j (h (j w)) = k w
      rw [← e]
      exact leftInverse_invFun jo.injective _
    rwa [f'] at d
  have θ1s : Θ.Smooth Θ θ1 := gs.comp (βs.comp gi)
  have θ1is : Θ.Smooth Θ θ1.symm := gs.comp (β's.comp gi)
  have θ2s : B.Smooth B θ2 := down θ1 θ2 θ1s jθ
  have θ2is : B.Smooth B θ2.symm := down θ1.symm θ2.symm θ1is jθi
  set B' := Γ.total.comap J Jo with hB'
  have up : ∀ k : (Mi × ℝ) × unitInterval → (Mi × ℝ) × unitInterval, B.Smooth B k →
      B'.Smooth B' k := by
    intro k ks
    rw [← Bν]
    exact (smooth_id_changeModel B ν).1.comp (ks.comp (smooth_id_changeModel B ν).2)
  set C0 := j ⁻¹' D with hC0
  have Dj : D ⊆ range j := fun w hw => ⟨e0 ⟨w, DW hw⟩, rfl⟩
  have C0c : IsCompact C0 := jo.isInducing.isCompact_preimage' Dc Dj
  have θ2id : ∀ w ∉ C0, θ2 w = w := fun w hw => jo.injective (by
    rw [jθ, θ1id _ hw])
  obtain ⟨H, HJ, Hid⟩ := exists_homeomorph_extend_compact Jo θ2 C0c θ2id
  have HiJ : ∀ y, H.symm (J y) = J (θ2.symm y) := fun y => by
    refine H.injective ?_
    rw [H.apply_symm_apply, HJ, θ2.apply_symm_apply]
  have Hiid : ∀ x ∉ J '' C0, H.symm x = x := fun x hx => by
    conv_lhs => rw [← Hid x hx]
    exact H.symm_apply_apply x
  have outer : ∀ (h : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval →
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval)
      (κ : (Mi × ℝ) × unitInterval → (Mi × ℝ) × unitInterval), B'.Smooth B' κ →
      (∀ y, h (J y) = J (κ y)) → (∀ x ∉ J '' C0, h x = x) → Γ.total.Smooth Γ.total h := by
    intro h κ κs e out
    refine smooth_of_locally fun x => ?_
    by_cases hx : x ∈ range J
    · refine ⟨range J, Jo.isOpen_range, hx, ?_⟩
      have a : Γ.total.SmoothOn B' (invFun J) (range J) := smoothOn_invFun_comap Γ.total Jo
      have b : B'.Smooth Γ.total J := smooth_comap Γ.total Jo
      have d : Γ.total.SmoothOn Γ.total ((J ∘ κ) ∘ invFun J) (range J) :=
        smoothOn_comp_general ((b.comp κs).smoothOn univ) a (mapsTo_univ _ _)
      refine d.congr_fun fun w hw => ?_
      change h w = J (κ (invFun J w))
      rw [← e, invFun_eq hw]
    · have cl : IsClosed (J '' C0) := (C0c.image Jo.continuous).isClosed
      refine ⟨(J '' C0)ᶜ, cl.isOpen_compl, fun c => hx (image_subset_range _ _ c), ?_⟩
      exact ((smooth_id_self Γ.total).smoothOn _).congr_fun fun w hw => out w hw
  have Hs : Γ.total.Smooth Γ.total H := outer H θ2 (up _ θ2s) HJ Hid
  have His : Γ.total.Smooth Γ.total H.symm := outer H.symm θ2.symm (up _ θ2is) HiJ Hiid
  refine ⟨H, Hs, His, ⟨J '' C0, C0c.image Jo.continuous, ?_, Hid⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨ψΩ y.1, Ω2 _ (ψΩ y.1), Dt _ hy⟩
  · intro w
    by_cases hw : w ∈ range J
    · obtain ⟨y, rfl⟩ := hw
      rw [HJ]
      change (θ2 y).2 = 1 ↔ y.2 = 1
      have a : (θ2 y).2 = (θ1 (j y)).2 := congrArg Prod.snd (jθ y)
      rw [a, θ1a, gtop]
      change (g.symm (j y)).2 = 1 ↔ (j y).2 = 1
      rw [← gtop (g.symm (j y)), g.apply_symm_apply]
    · rw [Hid w fun c => hw (image_subset_range _ _ c)]
  · intro w hwK hwΩ
    set y : (Mi × ℝ) × unitInterval := (χ' w.1, w.2) with hy
    have Jy : J y = w := Prod.ext (ψr _ hwΩ) rfl
    have e : H.symm w = J (θ2.symm y) := by rw [← Jy, HiJ]
    refine ⟨e.symm ▸ ψΩ _, ?_⟩
    rw [e]
    set a := g.symm (j y) with ha
    set b := β' a with hb
    have jb : j (θ2.symm y) = g b := by rw [jθi, θ1i]
    have goal : (g b).1.2 < Real.log 2 → ‖(J (θ2.symm y)).1.2‖ < 2 := by
      intro h
      have q : ‖(J (θ2.symm y)).1.2‖ = Real.exp ((j (θ2.symm y)).1.2) := ny _
      rw [q, jb]
      exact (Real.lt_log_iff_exp_lt two_pos).1 h
    refine goal ?_
    have ga : g a = j y := g.apply_symm_apply _
    have Χj : Χ (j y) = w := Jy
    have ble : b.1.2 ≤ a.1.2 := by
      obtain ⟨d, d0, d1, k1⟩ := (radiali (φ a)).2.2
      change c + Real.log ‖(α.symm (φ a)).2.2‖ ≤ a.1.2
      rw [k1, norm_smul, Real.norm_of_nonneg d0.le, φy,
        Real.log_mul d0.ne' (Real.exp_pos _).ne', Real.log_exp]
      have := Real.log_nonpos d0.le d1
      linarith
    by_cases hb1 : b.1.2 < c1
    · exact low b (by linarith)
    have hb1' : c1 ≤ b.1.2 := not_lt.1 hb1
    have ha1 : c1 ≤ a.1.2 := hb1'.trans ble
    have aZ : j y ∈ Z := ⟨Χj.symm ▸ hwK, ga ▸ hc2 a ha1⟩
    have aA0 : a ∈ A0 := ⟨⟨_, aZ, rfl⟩, ha1⟩
    have aRa : a.1.2 ≤ Ra := hRa a aA0.1
    by_cases hat : a ∈ Far
    · obtain ⟨p, hp, ep⟩ := αsub (show φ a ∈ Aset from ⟨a, ⟨aA0, hat⟩, rfl⟩)
      have inv : α.symm (φ a) = p := by rw [← ep, α.symm_apply_apply]
      have py : ‖p.2.2‖ < Real.exp 1 := hp.2.2.2
      have p0 : 0 < ‖p.2.2‖ := zero_lt_one.trans hp.2.2.1
      have : b.1.2 < c1 := by
        change c + Real.log ‖(α.symm (φ a)).2.2‖ < c1
        rw [inv]
        have := (Real.log_lt_iff_lt_exp p0).2 py
        linarith
      exact absurd this hb1
    have m4 := min_le_left (m3 / 2) η1
    have m5 := min_le_right (m3 / 2) η1
    have edge3 : (a.2 : ℝ) < m3 ∨ 1 - m3 < ‖f a.1.1‖ := by
      rcases not_and_or.1 hat with k | k
      · exact Or.inl (by linarith [not_le.1 k])
      · exact Or.inr (by linarith [not_le.1 k])
    have aW : a ∈ Wg := hm3 a ha1 (aRa.trans (le_max_left _ _)) edge3
    have ae : a = j y := (Wgf aW).symm.trans ga
    have aw : a.2 = w.2 := congrArg Prod.snd ae
    have wy : ‖w.1.2‖ < 2 := by
      refine hη1 w hwK ?_
      rcases not_and_or.1 hat with k | k
      · refine Or.inl ?_
        rw [← aw]
        linarith [not_le.1 k]
      · have wx : ‖w.1.1‖ = 2 * ‖f a.1.1‖ := by
          rw [← Χj, ← ae]
          exact nx _
        refine Or.inr ?_
        rw [wx, abs_sub_comm, abs_of_nonneg (by linarith [f1 a.1.1])]
        linarith [not_le.1 k]
    have alog : a.1.2 < Real.log 2 := by
      refine (Real.lt_log_iff_exp_lt two_pos).2 ?_
      have q : ‖w.1.2‖ = Real.exp a.1.2 := by
        rw [← Χj, ← ae]
        exact ny _
      rwa [q] at wy
    have bW : b ∈ Wg := hm3 b hb1' (ble.trans (aRa.trans (le_max_left _ _))) edge3
    rw [show g b = b from Wgf bW]
    exact ble.trans_lt alog

end Novikov
