module

public import Novikov.SmoothStructure.Handle.Solve
public import Novikov.SmoothStructure.Handle.Engulf

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing HandleDomain

open scoped Classical

def halveFirst (k n : ℕ) :
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ)⁻¹ (by norm_num))).prodCongr
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))

theorem exists_solved_handle {k n q : ℕ} (h : k + n = q + 1 + 1) (hq : 3 ≤ q)
    {τ σ : DiffStructure (manifoldModel (q + 1 + 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))}
    (hτ : (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))).SmoothOn τ id univ)
    (hτ' : τ.SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))) id univ)
    (Γ : τ.Concordance σ)
    (hΓ : Γ.total.AgreeNear (τ.prod interval) {x | 1 ≤ ‖x.1.1‖ ∨ x.2 = 0})
    (α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (αs : ContDiff ℝ ∞ α)
    (αp : ∀ (y : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℤ),
      α (y + WithLp.toLp 2 (fun i => 8 * (v i : ℝ))) = α y)
    (αi : ∀ y : EuclideanSpace ℝ (Fin n),
      (n = 0 ∨ ∃ i, |y i - 8 * (round (y i / 8) : ℝ)| < 3) → Injective (fderiv ℝ α y))
    (αid : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 2 → α y = y) :
    ∃ (G : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval ≃ₜ
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval) (δ : ℝ),
      0 < δ ∧
      (∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
        1 - δ ≤ ‖w.1.1‖ ∨ (w.2 : ℝ) ≤ δ → G w = w) ∧
      (∀ w, (G w).2 = 1 ↔ w.2 = 1) ∧
      (∃ C, ∀ w, ‖(G w).1 - w.1‖ ≤ C) ∧
      (∀ w ∈ (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ×ˢ (univ : Set unitInterval),
          ‖(G w).1‖ < 2) ∧
      (τ.prod interval).IsImbeddingNear Γ.total G
        ((closedBall 0 1 ×ˢ closedBall 0 1) ×ˢ univ) := by
  set X := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) with hX
  obtain ⟨U, hJU, hU⟩ := hΓ
  obtain ⟨-, -, -, -, -, αc, -⟩ := HandleDomain.exists_torus_map (k := k) (n := n)
    (q := q + 1) h α αs αp αi
  have collar : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (x : X) (t : unitInterval), c < ‖x.1‖ →
      ‖x.1‖ ≤ 1 → x.2 ∈ range α → (x, t) ∈ U := by
    set L : Set (X × unitInterval) :=
      ((closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ range α) ×ˢ univ) \ U with hL
    have Lc : IsCompact L := (((isCompact_closedBall _ _).prod αc).prod isCompact_univ).diff U.isOpen
    have lt : ∀ w ∈ L, ‖w.1.1‖ < 1 := by
      intro w hw
      have a := mem_closedBall_zero_iff.1 hw.1.1.1
      refine lt_of_le_of_ne a fun c => hw.2 (hJU (Or.inl ?_))
      exact c.symm.le
    have : ∃ r : ℝ, r < 1 ∧ ∀ w ∈ L, ‖w.1.1‖ ≤ r := by
      rcases L.eq_empty_or_nonempty with e | ne
      · exact ⟨0, one_pos, fun w hw => by simp [e] at hw⟩
      obtain ⟨w, wL, wm⟩ := Lc.exists_isMaxOn ne
        (continuous_fst.comp continuous_fst).norm.continuousOn
      exact ⟨‖w.1.1‖, lt w wL, fun z hz => wm hz⟩
    obtain ⟨r, r1, hr⟩ := this
    refine ⟨max ((r + 1) / 2) (1 / 2), lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      max_lt (by linarith) (by norm_num), fun x t h1 h2 h3 => ?_⟩
    by_contra c
    have a := hr (x, t) ⟨⟨⟨mem_closedBall_zero_iff.2 h2, h3⟩, mem_univ _⟩, c⟩
    have b : (r + 1) / 2 < ‖x.1‖ := lt_of_le_of_lt (le_max_left _ _) h1
    have d : ‖x.1‖ ≤ r := a
    linarith
  obtain ⟨c, c0, c1, hc⟩ := collar
  set F : X ≃ₜ X := (halveFirst k n).toHomeomorph with hF
  have Fv : ∀ x : X, F x = ((2 : ℝ)⁻¹ • x.1, x.2) := fun x => rfl
  have Fiv : ∀ x : X, F.symm x = ((2 : ℝ) • x.1, x.2) := fun x => by
    refine F.injective ?_
    rw [F.apply_symm_apply, Fv]
    exact Prod.ext (inv_smul_smul₀ two_ne_zero _).symm rfl
  have Fn : ∀ x : X, ‖(F x).1‖ = ‖x.1‖ / 2 := fun x => by
    rw [Fv]
    change ‖(2 : ℝ)⁻¹ • x.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    ring
  set FI : X × unitInterval ≃ₜ X × unitInterval := F.prodCongr (Homeomorph.refl _) with hFI
  have Flh : IsLocalHomeomorph F := F.isLocalHomeomorph
  have FFlh : IsLocalHomeomorph (Prod.map F (id : unitInterval → unitInterval)) :=
    FI.isLocalHomeomorph
  set τs := τ.comapLocal F Flh with hτs
  set σs := σ.comapLocal F Flh with hσs
  set Γs : τs.Concordance σs := Γ.comapLocal Flh FFlh with hΓs
  set S := ofChartedSpace 𝓘(ℝ, X) X with hS
  have SF : S.Smooth S F := smooth_ofChartedSpace (halveFirst k n).contDiff.contMDiff
  have SFi : S.Smooth S F.symm := smooth_ofChartedSpace (halveFirst k n).symm.contDiff.contMDiff
  have hτs1 : S.SmoothOn τs id univ := by
    refine smoothOn_into_comapLocal τ Flh isOpen_univ continuousOn_id ?_
    have d := smoothOn_comp_general hτ (SF.smoothOn univ) (mapsTo_univ F univ)
    exact d
  have hτs2 : τs.SmoothOn S id univ := by
    have a : τs.SmoothOn S F univ := by
      have d := smoothOn_comp_general hτ' ((smooth_comapLocal τ Flh).smoothOn univ)
        (mapsTo_univ F univ)
      exact d
    have b : τs.SmoothOn S (F.symm ∘ F) univ :=
      smoothOn_comp_general (SFi.smoothOn univ) a (mapsTo_univ _ _)
    exact b.congr_fun fun x _ => (F.symm_apply_apply x).symm
  set Us : Opens (X × unitInterval) := ⟨FI ⁻¹' U, U.isOpen.preimage FI.continuous⟩ with hUs
  have prodF : (τ.prod interval).comapLocal (Prod.map F id) FFlh = τs.prod interval := by
    have a := comap_prod τ (interval : DiffStructure (𝓡∂ 1) unitInterval) F.isOpenEmbedding
      IsOpenEmbedding.id
    rw [DiffStructure.comap_id, comap_eq_comapLocal, comap_eq_comapLocal] at a
    exact a
  have hUs' : Γs.total.restrict Us = (τs.prod interval).restrict Us := by
    rw [← prodF]
    exact comapLocal_restrict_eq hU FFlh Us fun z hz => hz
  have h0 : ∀ x : X, (x, (0 : unitInterval)) ∈ Us := fun x =>
    show FI (x, 0) ∈ U from hJU (Or.inr rfl)
  have hcol : ∀ (x : X) (t : unitInterval), c * 2 < ‖x.1‖ → ‖x.1‖ ≤ 2 → x.2 ∈ range α →
      (x, t) ∈ Us := by
    intro x t h1 h2 h3
    change FI (x, t) ∈ U
    refine hc (F x) t ?_ ?_ h3
    · rw [Fn]
      linarith
    · rw [Fn]
      linarith
  set BI : Set (X × unitInterval) := {w | ‖w.1.1‖ < 2 ∧ ‖w.1.2‖ < 2} with hBI
  obtain ⟨G, ⟨δG, δG0, Gid⟩, Gtop, Giff, ⟨C, GC⟩, Gs, Gsi⟩ :=
    exists_lifted_solution h c hq hτs1 hτs2 Γs α αs αp αi αid c1 Us hUs' h0 hcol BI hBI
  set δ1 := min δG (1 / 4) with hδ1
  have d10 : 0 < δ1 := lt_min δG0 (by norm_num)
  have d14 : δ1 ≤ 1 / 4 := min_le_right _ _
  have d1G : δ1 ≤ δG := min_le_left _ _
  have Gid1 : ∀ w : X × unitInterval, 2 - δ1 ≤ ‖w.1.1‖ ∨ (w.2 : ℝ) ≤ δ1 → G w = w := by
    intro w hw
    refine Gid w ?_
    rcases hw with a | a
    · exact Or.inl (le_trans (by linarith) a)
    · exact Or.inr (a.trans d1G)
  have Gsid : ∀ w : X × unitInterval, 2 - δ1 ≤ ‖w.1.1‖ ∨ (w.2 : ℝ) ≤ δ1 → G.symm w = w :=
    fun w hw => by
      conv_lhs => rw [← Gid1 w hw]
      exact G.symm_apply_apply w
  set T := τs.prod interval with hT
  set Γ3t := T.comap G.symm G.symm.isOpenEmbedding with hΓ3t
  have bdτ : τs.boundary = ∅ := by
    have L : X ≃L[ℝ] EuclideanSpace ℝ (Fin (q + 1 + 1)) := ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, h])
    exact @boundary_eq_empty_of_isOpenEmbedding (q + 1 + 1) X _ τs.chartedSpace L
      L.toHomeomorph.isOpenEmbedding
  have Gtop' : ∀ w, (G.symm w).2 = 1 ↔ w.2 = 1 := fun w => by
    conv_rhs => rw [← G.apply_symm_apply w]
    exact (Gtop _).symm
  set g1 : X ≃ₜ X :=
    { toFun := fun x => (G (x, 1)).1
      invFun := fun x => (G.symm (x, 1)).1
      left_inv := fun x => by
        change (G.symm ((G (x, 1)).1, 1)).1 = x
        have a : ((G (x, 1)).1, (1 : unitInterval)) = G (x, 1) :=
          Prod.ext rfl ((Gtop _).2 rfl).symm
        rw [a, G.symm_apply_apply]
      right_inv := fun x => by
        change (G ((G.symm (x, 1)).1, 1)).1 = x
        have a : ((G.symm (x, 1)).1, (1 : unitInterval)) = G.symm (x, 1) :=
          Prod.ext rfl ((Gtop' _).2 rfl).symm
        rw [a, G.apply_symm_apply]
      continuous_toFun := continuous_fst.comp (G.continuous.comp
        (continuous_id.prodMk continuous_const))
      continuous_invFun := continuous_fst.comp (G.symm.continuous.comp
        (continuous_id.prodMk continuous_const)) } with hg1
  set σ3 := τs.comap g1.symm g1.symm.isOpenEmbedding with hσ3
  have corners : Γ3t.HasProductCorners τs.boundary interval.boundary := by
    refine hasProductCorners_of_charts (k := q + 1) fun z => ?_
    obtain ⟨e, he, ez⟩ := T.cover (G.symm z)
    have : Nonempty (X × unitInterval) := ⟨z⟩
    refine ⟨_, T.mem_atlas_comap G.symm.isOpenEmbedding he, ⟨mem_univ _, ez⟩, ?_⟩
    rw [bdτ]
    refine iff_of_false (fun cn => ?_) fun hh => hh.1
    have p := @hasProductCorners_prod_interval (q + 1) X _ τs.chartedSpace τs e he (G.symm z) ez
    have m := (p.1 cn).1
    change (G.symm z).1 ∈ τs.boundary at m
    rw [bdτ] at m
    exact m
  have d13 : ∀ W : Opens (X × unitInterval), (∀ w ∈ W, 2 - δ1 < ‖w.1.1‖ ∨ (w.2 : ℝ) < δ1) →
      T.restrict W = Γ3t.restrict W := fun W hW =>
    restrict_of_id (SY := T) (Ψ := G) W fun z hz => Gsid z ((hW z hz).imp le_of_lt le_of_lt)
  have z0 : τs.IsSliceOf Γ3t 0 := by
    set O : Opens (X × unitInterval) := ⟨{w | (w.2 : ℝ) < δ1},
      isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩ with hO
    have a : τs.IsSliceOf T 0 := isSliceOf_prod _ _ _
    refine a.of_restrict_eq (O := O) (d13 O fun w hw => Or.inr hw) fun x => ?_
    change ((0 : unitInterval) : ℝ) < δ1
    rw [Set.Icc.coe_zero]
    exact d10
  have z1 : σ3.IsSliceOf Γ3t 1 := by
    have a : τs.IsSliceOf T 1 := isSliceOf_prod _ _ _
    refine a.comap g1.symm.isOpenEmbedding G.symm.isOpenEmbedding fun x => ?_
    exact Prod.ext rfl ((Gtop' _).2 rfl)
  set Γ3 : τs.Concordance σ3 :=
    { total := Γ3t, corners := corners, slice_zero := z0, slice_one := z1 } with hΓ3
  set U3 : Opens (X × unitInterval) := ⟨{w | 2 - δ1 < ‖w.1.1‖ ∨ (w.2 : ℝ) < δ1},
    (isOpen_lt continuous_const (continuous_fst.comp continuous_fst).norm).union
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)⟩ with hU3
  set K : Set (X × unitInterval) := G '' ((closedBall (0 : EuclideanSpace ℝ (Fin k)) 2 ×ˢ
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ×ˢ univ) with hK
  have Kc : IsCompact K :=
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_univ).image
      G.continuous
  have le2 : ∀ w : X × unitInterval, ‖w.1.1‖ ≤ 2 → ‖(G w).1.1‖ ≤ 2 := by
    intro w hw
    rcases lt_or_eq_of_le hw with a | a
    · exact ((Giff w).1 a).le
    · rw [Gid1 w (Or.inl (by linarith))]
      exact hw
  have K2 : ∀ w ∈ K, ‖w.1.1‖ ≤ 2 := by
    rintro _ ⟨w, hw, rfl⟩
    exact le2 w (mem_closedBall_zero_iff.1 hw.1.1)
  have K0 : ∀ w ∈ K, ‖w.1.1‖ = 2 ∨ w.2 = 0 → ‖w.1.2‖ < 2 := by
    rintro _ ⟨w, hw, rfl⟩ hc'
    have y1 := mem_closedBall_zero_iff.1 hw.1.2
    have fix : G w = w := by
      rcases hc' with a | a
      · refine Gid1 w (Or.inl ?_)
        have b : ¬‖w.1.1‖ < 2 := fun d => ((Giff w).1 d).ne a
        linarith [not_lt.1 b]
      · refine G.injective (Gid1 (G w) (Or.inr ?_))
        rw [a, Set.Icc.coe_zero]
        exact d10.le
    rw [fix]
    linarith
  obtain ⟨θ, θs, θsi, ⟨δθ, δθ0, θid⟩, θtop, ⟨R, θR⟩, θiff, θK⟩ :=
    exists_engulf h hq hτs1 hτs2 Γ3 d10 (lt_of_le_of_lt d14 (by norm_num)) U3 (fun w hw => hw)
      (d13 U3 fun w hw => hw).symm K Kc K2 K0
  have θsid : ∀ w : X × unitInterval, 2 - δθ ≤ ‖w.1.1‖ ∨ (w.2 : ℝ) ≤ δθ → θ.symm w = w :=
    fun w hw => by
      conv_lhs => rw [← θid w hw]
      exact θ.symm_apply_apply w
  set G' : X × unitInterval ≃ₜ X × unitInterval := G.trans θ.symm with hG'
  set m := min δ1 δθ with hm
  have m0 : 0 < m := lt_min d10 δθ0
  have G'id : ∀ w : X × unitInterval, 2 - m ≤ ‖w.1.1‖ ∨ (w.2 : ℝ) ≤ m → G' w = w := by
    intro w hw
    have a : G w = w := Gid1 w (hw.imp (le_trans (by linarith [min_le_left δ1 δθ]))
      fun b => b.trans (min_le_left _ _))
    change θ.symm (G w) = w
    rw [a]
    exact θsid w (hw.imp (le_trans (by linarith [min_le_right δ1 δθ]))
      fun b => b.trans (min_le_right _ _))
  have G'top : ∀ w, (G' w).2 = 1 ↔ w.2 = 1 := by
    intro w
    have a : (θ.symm (G w)).2 = 1 ↔ (G w).2 = 1 := by
      conv_rhs => rw [← θ.apply_symm_apply (G w)]
      exact (θtop _).symm
    exact a.trans (Gtop w)
  have G'C : ∃ C', ∀ w, ‖(G' w).1 - w.1‖ ≤ C' := by
    have cpt : IsCompact ((closedBall (0 : EuclideanSpace ℝ (Fin k)) 2 ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + C)) ×ˢ (univ : Set unitInterval)) :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_univ
    obtain ⟨C1, hC1⟩ := cpt.exists_bound_of_continuousOn
      (f := fun w => (G' w).1 - w.1)
      ((continuous_fst.comp G'.continuous).sub continuous_fst).continuousOn
    refine ⟨max (max C C1) 0, fun w => ?_⟩
    by_cases a : 2 ≤ ‖w.1.1‖
    · rw [G'id w (Or.inl (by linarith)), sub_self, norm_zero]
      exact le_max_right _ _
    by_cases b : ‖w.1.2‖ ≤ R + C
    · exact (hC1 w ⟨⟨mem_closedBall_zero_iff.2 (not_le.1 a).le, mem_closedBall_zero_iff.2 b⟩,
        mem_univ _⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    have far : R ≤ ‖(G w).1.2‖ := by
      have d : ‖(G w).1.2 - w.1.2‖ ≤ C := (norm_snd_le ((G w).1 - w.1)).trans (GC w)
      have e := norm_sub_norm_le w.1.2 (G w).1.2
      rw [norm_sub_rev] at e
      linarith [not_le.1 b]
    have e : G' w = G w := by
      change θ.symm (G w) = G w
      conv_lhs => rw [← θR (G w) far]
      exact θ.symm_apply_apply _
    rw [e]
    exact (GC w).trans ((le_max_left _ _).trans (le_max_left _ _))
  set G'' : X × unitInterval ≃ₜ X × unitInterval := FI.symm.trans (G'.trans FI) with hG''
  have G''v : ∀ w, G'' w = FI (G' (FI.symm w)) := fun w => rfl
  have FIs : ∀ w : X × unitInterval, FI.symm w = (((2 : ℝ) • w.1.1, w.1.2), w.2) := fun w =>
    Prod.ext (Fiv w.1) rfl
  have FIsn : ∀ w : X × unitInterval, ‖(FI.symm w).1.1‖ = 2 * ‖w.1.1‖ := fun w => by
    rw [FIs]
    change ‖(2 : ℝ) • w.1.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  have G''id : ∀ w : X × unitInterval, 1 - m / 2 ≤ ‖w.1.1‖ ∨ (w.2 : ℝ) ≤ m / 2 →
      G'' w = w := by
    intro w hw
    have a : G' (FI.symm w) = FI.symm w := by
      refine G'id _ ?_
      rcases hw with b | b
      · refine Or.inl ?_
        rw [FIsn]
        linarith
      · exact Or.inr (b.trans (by linarith))
    rw [G''v, a, FI.apply_symm_apply]
  have le2' : ∀ w : X × unitInterval, ‖w.1.1‖ ≤ 2 → ‖(G' w).1.1‖ ≤ 2 := by
    intro w hw
    rcases lt_or_eq_of_le hw with a | a
    · have b := (Giff w).1 a
      have d : ‖(θ.symm (G w)).1.1‖ < 2 := by
        rw [θiff, θ.apply_symm_apply]
        exact b
      exact d.le
    · rw [G'id w (Or.inl (by linarith))]
      exact hw
  have B1 : ∀ w ∈ (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ×ˢ (univ : Set unitInterval),
      ‖(G' (FI.symm w)).1.1‖ ≤ 2 ∧ ‖(G' (FI.symm w)).1.2‖ < 2 := by
    intro w hw
    have x1 := mem_closedBall_zero_iff.1 hw.1.1
    have y1 := mem_closedBall_zero_iff.1 hw.1.2
    have x2 : ‖(FI.symm w).1.1‖ ≤ 2 := by
      rw [FIsn]
      linarith
    refine ⟨le2' _ x2, θK _ ⟨FI.symm w, ⟨⟨mem_closedBall_zero_iff.2 x2, ?_⟩, mem_univ _⟩, rfl⟩⟩
    rw [FIs]
    exact mem_closedBall_zero_iff.2 y1
  refine ⟨G'', m / 2, half_pos m0, G''id, fun w => ?_, ?_, fun w hw => ?_, ?_⟩
  · have a : (FI.symm w).2 = w.2 := by
      rw [FIs]
    change (G' (FI.symm w)).2 = 1 ↔ _
    rw [G'top, a]
  · obtain ⟨C', hC'⟩ := G'C
    refine ⟨max C' 0, fun w => ?_⟩
    have e : (G'' w).1 - w.1 = halveFirst k n ((G' (FI.symm w)).1 - (FI.symm w).1) := by
      rw [map_sub]
      have a : halveFirst k n (FI.symm w).1 = w.1 := F.apply_symm_apply w.1
      rw [a]
      rfl
    rw [e]
    refine (le_trans ?_ (hC' (FI.symm w))).trans (le_max_left _ _)
    set z := (G' (FI.symm w)).1 - (FI.symm w).1
    change ‖((2 : ℝ)⁻¹ • z.1, z.2)‖ ≤ ‖z‖
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le_max ?_ le_rfl
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    linarith [norm_nonneg z.1]
  · obtain ⟨a, b⟩ := B1 w hw
    have e : (G'' w).1 = F (G' (FI.symm w)).1 := rfl
    rw [e, Prod.norm_def, Fn]
    refine max_lt (by linarith) ?_
    exact b
  set U1 : Opens (X × unitInterval) := ⟨(fun w => G' (FI.symm w)) ⁻¹' BI,
    (show IsOpen BI from (isOpen_lt (continuous_fst.comp continuous_fst).norm
      continuous_const).inter (isOpen_lt (continuous_snd.comp continuous_fst).norm
        continuous_const)).preimage (G'.continuous.comp FI.symm.continuous)⟩ with hU1
  set U2 : Opens (X × unitInterval) := U ⊓ ⟨{w | 1 - m / 2 < ‖w.1.1‖},
    isOpen_lt continuous_const (continuous_fst.comp continuous_fst).norm⟩ with hU2
  set ST := τ.prod interval with hST
  set Q : Opens (X × unitInterval) := U1 ⊔ U2 with hQ
  have eq : (Γ.total.comap G'' G''.isOpenEmbedding).restrict Q = ST.restrict Q := by
    refine restrict_eq_of_two (Q1 := U1) (Q2 := U2) (fun w hw => hw) ?_ ?_
    · have FiT : ST.Smooth T FI.symm := by
        have a : ST.Smooth (ST.comapLocal (Prod.map F id) FFlh) FI.symm := by
          refine smooth_into_comapLocal ST FFlh FI.symm.continuous ?_
          have e : (Prod.map F id) ∘ FI.symm = id := funext fun w => FI.apply_symm_apply w
          rw [e]
          exact smooth_id_self _
        exact prodF ▸ a
      have FT : T.Smooth ST FI := by
        have a : (ST.comapLocal (Prod.map F id) FFlh).Smooth ST FI := smooth_comapLocal ST FFlh
        exact prodF ▸ a
      have FG : Γs.total.Smooth Γ.total FI := smooth_comapLocal Γ.total FFlh
      have FGi : Γ.total.Smooth Γs.total FI.symm := by
        refine smooth_into_comapLocal Γ.total FFlh FI.symm.continuous ?_
        have e : (Prod.map F id) ∘ FI.symm = id := funext fun w => FI.apply_symm_apply w
        rw [e]
        exact smooth_id_self _
      have T3 : T.Smooth Γ3t G := by
        refine smooth_into_comap G.symm.isOpenEmbedding ?_
        have e : G.symm ∘ G = id := funext G.symm_apply_apply
        rw [e]
        exact smooth_id_self _
      have G'f : T.Smooth Γ3t G' := θsi.comp T3
      have G'b : Γ3t.Smooth T G'.symm := (smooth_comap T G.symm.isOpenEmbedding).comp θs
      have to3 : Γ3t.SmoothOn Γs.total id BI := by
        have a : Γ3t.SmoothOn T G.symm BI :=
          (smooth_comap T G.symm.isOpenEmbedding).smoothOn BI
        have b : Γ3t.SmoothOn Γs.total (G ∘ G.symm) BI :=
          smoothOn_comp_general Gs a fun z hz => by
            change G (G.symm z) ∈ BI
            rwa [G.apply_symm_apply]
        exact b.congr_fun fun z _ => (G.apply_symm_apply z).symm
      have from3 : Γs.total.SmoothOn Γ3t id BI := by
        have BIo : IsOpen BI := U1.isOpen.preimage (show Continuous fun w => FI (G'.symm w) from
          FI.continuous.comp G'.symm.continuous) |> fun _ =>
            (isOpen_lt (continuous_fst.comp continuous_fst).norm continuous_const).inter
              (isOpen_lt (continuous_snd.comp continuous_fst).norm continuous_const)
        refine (smoothOn_iff_restrict _ _ _ ⟨BI, BIo⟩).2
          (smooth_into_comap G.symm.isOpenEmbedding ?_)
        exact (smoothOn_iff_restrict _ _ _ ⟨BI, BIo⟩).1 Gsi
      refine restrict_eq_of_smoothOn_id ?_ ?_
      · set A := Γ.total.comap G'' G''.isOpenEmbedding with hA
        have a : A.SmoothOn Γ.total G'' U1 := (smooth_comap Γ.total G''.isOpenEmbedding).smoothOn _
        have b : A.SmoothOn Γs.total (FI.symm ∘ G'') U1 :=
          smoothOn_comp_general (FGi.smoothOn univ) a (mapsTo_univ _ _)
        have d : A.SmoothOn Γ3t (id ∘ FI.symm ∘ G'') U1 :=
          smoothOn_comp_general from3 b fun z hz => by
            change FI.symm (FI (G' (FI.symm z))) ∈ BI
            rw [FI.symm_apply_apply]
            exact hz
        have e : A.SmoothOn T (G'.symm ∘ id ∘ FI.symm ∘ G'') U1 :=
          smoothOn_comp_general (G'b.smoothOn univ) d (mapsTo_univ _ _)
        have f : A.SmoothOn ST (FI ∘ G'.symm ∘ id ∘ FI.symm ∘ G'') U1 :=
          smoothOn_comp_general (FT.smoothOn univ) e (mapsTo_univ _ _)
        refine f.congr_fun fun w _ => ?_
        change w = FI (G'.symm (FI.symm (FI (G' (FI.symm w)))))
        rw [FI.symm_apply_apply, G'.symm_apply_apply, FI.apply_symm_apply]
      · have a : ST.SmoothOn Γ3t (G' ∘ FI.symm) U1 :=
          (G'f.comp FiT).smoothOn _
        have b : ST.SmoothOn Γs.total (id ∘ G' ∘ FI.symm) U1 :=
          smoothOn_comp_general to3 a fun z hz => hz
        have d : ST.SmoothOn Γ.total (FI ∘ id ∘ G' ∘ FI.symm) U1 :=
          smoothOn_comp_general (FG.smoothOn univ) b (mapsTo_univ _ _)
        have e : ST.SmoothOn Γ.total G'' U1 := d.congr_fun fun w _ => rfl
        refine (smoothOn_iff_restrict _ _ _ U1).2 (smooth_into_comap G''.isOpenEmbedding ?_)
        exact (smoothOn_iff_restrict _ _ _ U1).1 e
    · have le : ∀ w : U2, G'' w.1 = w.1 := fun w => G''id _ (Or.inl (le_of_lt w.2.2))
      have v : IsOpenEmbedding (Subtype.val : U2 → X × unitInterval) :=
        U2.isOpen.isOpenEmbedding_subtypeVal
      have e : (Γ.total.comap G'' G''.isOpenEmbedding).restrict U2 = Γ.total.restrict U2 :=
        (comap_comp _ _ _).trans (comap_congr _ (funext le) _ _)
      rw [e]
      exact comap_eq_of_eq_restrict hU v fun w => w.2.1
  refine ⟨Q, fun w hw => ?_, ⟨G''.isOpenEmbedding.comp Q.isOpen.isOpenEmbedding_subtypeVal, ?_⟩⟩
  · obtain ⟨a, b⟩ := B1 w hw
    rcases lt_or_eq_of_le a with a' | a'
    · exact Or.inl ⟨a', b⟩
    have x2 : ‖(FI.symm w).1.1‖ = 2 := by
      have x1 := mem_closedBall_zero_iff.1 hw.1.1
      refine le_antisymm (by rw [FIsn]; linarith) (not_lt.1 fun c' => ?_)
      have d : ‖(θ.symm (G (FI.symm w))).1.1‖ < 2 := by
        rw [θiff, θ.apply_symm_apply]
        exact (Giff _).1 c'
      exact d.ne a'
    have x1 : ‖w.1.1‖ = 1 := by
      rw [FIsn] at x2
      linarith
    refine Or.inr ⟨hJU (Or.inl x1.symm.le), ?_⟩
    change 1 - m / 2 < ‖w.1.1‖
    rw [x1]
    linarith
  · exact (comap_comp _ _ _).symm.trans eq

end Novikov
