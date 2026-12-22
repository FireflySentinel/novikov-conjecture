module

public import Novikov.SmoothStructure.Handle.LayerBase

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing HandleDomain

open scoped Classical

theorem exists_torus_pullback {k n q : ℕ} (h : k + n = q + 1 + 1) (c : ℝ)
    {τ σ : DiffStructure (manifoldModel (q + 1 + 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))}
    (hτ : (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))).SmoothOn τ id univ)
    (hτ' : τ.SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))) id univ)
    (Γ : τ.Concordance σ)
    (α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (αs : ContDiff ℝ ∞ α)
    (αp : ∀ (y : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℤ),
      α (y + WithLp.toLp 2 (fun i => 8 * (v i : ℝ))) = α y)
    (αi : ∀ y : EuclideanSpace ℝ (Fin n),
      (n = 0 ∨ ∃ i, |y i - 8 * (round (y i / 8) : ℝ)| < 3) → Injective (fderiv ℝ α y))
    (αid : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 2 → α y = y)
    (U : Opens ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval))
    (hU : Γ.total.restrict U = (τ.prod interval).restrict U)
    (h0 : ∀ x, (x, (0 : unitInterval)) ∈ U)
    (hcol : ∀ (x : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) (t : unitInterval),
      c * 2 < ‖x.1‖ → ‖x.1‖ ≤ 2 → x.2 ∈ range α → (x, t) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∃ (b : (⟨torusGood h, isOpen_torusGood h⟩ : Opens (TorusDomain h)) →
          EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
        (Flh : IsLocalHomeomorph (Prod.map b (id : unitInterval → unitInterval)))
        (σ' : DiffStructure (manifoldModel (q + 1 + 1))
          (⟨torusGood h, isOpen_torusGood h⟩ : Opens (TorusDomain h)))
        (ΓW : (ofChartedSpace (manifoldModel (q + 1 + 1))
          (⟨torusGood h, isOpen_torusGood h⟩ : Opens (TorusDomain h))).Concordance σ'),
        ΓW.total = Γ.total.comapLocal (Prod.map b id) Flh ∧
        (∀ (z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
          (hz : cover h z ∈ torusGood h), ‖z.1‖ < 2 → ‖z.2‖ < 2 → b ⟨cover h z, hz⟩ = z) ∧
        ∀ Q : Opens ((⟨torusGood h, isOpen_torusGood h⟩ : Opens (TorusDomain h)) × unitInterval),
          (∀ z ∈ Q, (z.2 : ℝ) < δ ∨ c < ‖first (torusConstraint h) z.1.1‖) →
          ΓW.total.restrict Q = (ofChartedSpace ((manifoldModel (q + 1 + 1)).prod (𝓡∂ 1))
            ((⟨torusGood h, isOpen_torusGood h⟩ : Opens (TorusDomain h)) × unitInterval)).restrict
              Q := by
  set X := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) with hX
  set V := TorusDomain h with hV
  let JT := (manifoldModel (q + 1 + 1)).prod (𝓡∂ 1)
  let S := ofChartedSpace 𝓘(ℝ, X) X
  obtain ⟨β, βc, βcov, βs, βinv, αc, βb⟩ := exists_torus_map h α αs αp αi
  have small : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ x : X, ‖x.1‖ ≤ 2 → x.2 ∈ range α →
      ∀ t : unitInterval, (t : ℝ) < δ → (x, t) ∈ U := by
    have cpt : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin k)) 2 ×ˢ range α) :=
      (isCompact_closedBall _ _).prod αc
    have ev : ∀ᶠ t : unitInterval in 𝓝 0,
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 2 ×ˢ range α, (x, t) ∈ U := by
      refine cpt.eventually_forall_of_forall_eventually fun x _ => ?_
      have m : (x, (0 : unitInterval)) ∈ U := h0 x
      have s : ∀ᶠ z : unitInterval × X in 𝓝 (0, x), (z.2, z.1) ∈ U :=
        continuous_swap.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds m)
      exact s
    obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 ev
    refine ⟨min ε (1 / 4), lt_min ε0 (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      fun x h1 h2 t ht => hε ?_ x ⟨mem_closedBall_zero_iff.2 h1, h2⟩⟩
    rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1]
    exact ht.trans_le (min_le_left _ _)
  obtain ⟨δ, δ0, δ2, hδ⟩ := small
  set W : Opens V := ⟨torusGood h, isOpen_torusGood h⟩ with hW
  set b : W → X := fun p => β p.1 with hb
  have blh : IsLocalHomeomorph b := by
    intro p
    obtain ⟨e, pe, es, ec, -⟩ := βinv p.1 p.2
    have v : IsOpenEmbedding (Subtype.val : W → V) := W.isOpen.isOpenEmbedding_subtypeVal
    have : Nonempty W := ⟨p⟩
    refine ⟨(v.toOpenPartialHomeomorph _).trans e, ⟨by simp, pe⟩, ?_⟩
    funext w
    change β w.1 = e w.1
    rw [ec]
  have std_b : ofChartedSpace (manifoldModel (q + 1 + 1)) W = τ.comapLocal b blh := by
    refine eq_comapLocal_of_smooth blh ?_ fun p => ?_
    · have a : (ofChartedSpace (manifoldModel (q + 1 + 1)) W).SmoothOn S b univ := by
        refine smoothOn_ofChartedSpace_general ?_ isOpen_univ
        refine βs.comp contMDiff_subtype_val.contMDiffOn fun w _ => ?_
        exact w.2.1
      have c : (ofChartedSpace (manifoldModel (q + 1 + 1)) W).SmoothOn τ b univ := by
        have d := smoothOn_comp_general hτ a (mapsTo_univ b univ)
        exact d
      exact smooth_of_locally fun x => ⟨univ, isOpen_univ, mem_univ x, c⟩
    · obtain ⟨e, pe, es, ec, ei⟩ := βinv p.1 p.2
      have : Nonempty W := ⟨p⟩
      have mem : ∀ u ∈ e.target, e.symm u ∈ W := fun u hu => es (e.map_target hu)
      set g : X → W := fun u => if hu : u ∈ e.target then ⟨e.symm u, mem u hu⟩ else p with hg
      have gv : ∀ u ∈ e.target, (g u : V) = e.symm u := fun u hu => by
        simp only [hg, dite_eq_left hu]
      have bp : b p = e p.1 := by
        rw [ec]
      refine ⟨e.target, g, e.open_target, bp ▸ e.map_source pe, ?_, ?_⟩
      · have gs : ContMDiffOn 𝓘(ℝ, X) (manifoldModel (q + 1 + 1)) ∞ g e.target := by
          intro u hu
          have val : ContMDiffWithinAt 𝓘(ℝ, X) (manifoldModel (q + 1 + 1)) ∞
              (fun v => (g v : V)) e.target u := (ei u hu).congr gv (gv u hu)
          have cg : ContinuousWithinAt g e.target u :=
            IsInducing.subtypeVal.continuousWithinAt_iff.2 val.continuousWithinAt
          refine contMDiffWithinAt_iff_target.2 ⟨cg, ?_⟩
          exact (contMDiffWithinAt_iff_target.1 val).2
        have a : S.SmoothOn (ofChartedSpace (manifoldModel (q + 1 + 1)) W) g e.target :=
          smoothOn_ofChartedSpace_general gs e.open_target
        have d := smoothOn_comp_general a (smoothOn_mono_set hτ' (subset_univ e.target))
          (mapsTo_id e.target)
        exact d
      · have o : (Subtype.val : W → V) ⁻¹' e.source ∈ 𝓝 p :=
          continuous_subtype_val.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds pe)
        filter_upwards [o] with y hy
        have m : b y ∈ e.target := by
          have a := e.map_source hy
          rwa [ec] at a
        refine Subtype.ext ?_
        rw [gv _ m]
        have a : b y = e y.1 := by
          rw [ec]
        rw [a]
        exact e.left_inv hy
  have Flh : IsLocalHomeomorph (Prod.map b (id : unitInterval → unitInterval)) := by
    intro w
    obtain ⟨e, we, ee⟩ := blh w.1
    refine ⟨e.prod (OpenPartialHomeomorph.refl unitInterval), ⟨we, mem_univ _⟩, funext fun z => ?_⟩
    exact Prod.ext (congrFun ee z.1) rfl
  set SW := ofChartedSpace (manifoldModel (q + 1 + 1)) W with hSW
  set STW := ofChartedSpace JT (W × unitInterval) with hSTW
  have std_prod : STW = (τ.prod interval).comapLocal (Prod.map b id) Flh := by
    have e : STW = SW.prod interval := ofChartedSpace_prod_interval.symm
    refine eq_of_smooth_id ?_ ?_
    · refine smooth_into_comapLocal (τ.prod interval) Flh continuous_id ?_
      rw [e, std_b]
      exact ((smooth_comapLocal τ blh).comp (smooth_fst _ _)).prodMk (smooth_snd _ _)
    · rw [e, std_b]
      have c := smooth_comapLocal (τ.prod interval) Flh
      refine Smooth.prodMk ?_ ((smooth_snd τ interval).comp c)
      exact smooth_into_comapLocal τ blh continuous_fst ((smooth_fst τ interval).comp c)
  set ΓW : SW.Concordance (σ.comapLocal b blh) :=
    { total := Γ.total.comapLocal (Prod.map b id) Flh
      corners := std_b ▸ (Γ.comapLocal blh Flh).corners
      slice_zero := std_b.symm ▸ (Γ.comapLocal blh Flh).slice_zero
      slice_one := (Γ.comapLocal blh Flh).slice_one } with hΓW
  have near : ∀ Q : Opens (W × unitInterval),
      (∀ z ∈ Q, (z.2 : ℝ) < δ ∨ c < ‖first (torusConstraint h) z.1.1‖) →
      ΓW.total.restrict Q = STW.restrict Q := by
    intro Q hQ
    change (Γ.total.comapLocal (Prod.map b id) Flh).restrict Q = _
    rw [std_prod]
    refine comapLocal_restrict_eq hU Flh Q fun z hz => ?_
    have b1 : ‖(b z.1).1‖ ≤ 2 := by
      change ‖(β z.1.1).1‖ ≤ 2
      rw [(βb _).1, norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith [norm_first_le (torusConstraint h) z.1.1]
    have b2 : (b z.1).2 ∈ range α := (βb _).2
    rcases hQ z hz with ht | ho
    · exact hδ _ b1 b2 _ ht
    · refine hcol _ _ ?_ b1 b2
      change c * 2 < ‖(β z.1.1).1‖
      have v : ‖(β z.1.1).1‖ = 2 * ‖first (torusConstraint h) z.1.1‖ := by
        rw [(βb _).1, norm_smul, Real.norm_of_nonneg zero_le_two]
      rw [v]
      linarith
  refine ⟨δ, δ0, δ2, b, Flh, _, ΓW, rfl, fun z hz z1 z2 => ?_, near⟩
  change β (cover h z) = z
  rw [βcov _ z1.le, αid _ z2.le]

end Novikov
