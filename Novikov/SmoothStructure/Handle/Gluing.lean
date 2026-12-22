module

public import Novikov.SmoothStructure.Handle.Fill
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric MeasureTheory
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing

open scoped Classical

theorem comap_eq_comapLocal {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [TopologicalSpace N]
    (τ : DiffStructure I N) {f : M → N} (hf : IsOpenEmbedding f) :
    τ.comap f hf = τ.comapLocal f hf.isLocalHomeomorph := by
  cases isEmpty_or_nonempty M
  · exact Subsingleton.elim _ _
  exact eq_comapLocal_of_smooth hf.isLocalHomeomorph (smooth_comap _ _) fun y =>
    ⟨_, invFun f, hf.isOpen_range, mem_range_self _, smoothOn_invFun_comap _ hf,
      Filter.Eventually.of_forall (leftInverse_invFun hf.injective)⟩

theorem boundary_opens {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (O : Opens M) : I.boundary O = Subtype.val ⁻¹' I.boundary M := by
  ext y
  rfl

theorem ofChartedSpace_comap_opens {p : ℕ} {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace p) V] [IsManifold (manifoldModel p) ∞ V] (O : Opens V)
    (hv : IsOpenEmbedding (Prod.map (Subtype.val : O → V) (id : unitInterval → _))) :
    (ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval)).comap _ hv
      = ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (O × unitInterval) := by
  cases isEmpty_or_nonempty O
  · exact Subsingleton.elim _ _
  set JT := (manifoldModel p).prod (𝓡∂ 1) with hJT
  have s1 : (ofChartedSpace JT (O × unitInterval)).Smooth
      (ofChartedSpace JT (V × unitInterval)) (Prod.map (Subtype.val : O → V) id) :=
    smooth_ofChartedSpace (contMDiff_subtype_val.prodMap contMDiff_id)
  refine comap_eq_of_smooth hv s1 (g := invFun (Prod.map Subtype.val id))
    (leftInverse_invFun hv.injective) ?_
  refine smoothOn_ofChartedSpace_general ?_ hv.isOpen_range
  rintro _ ⟨z, rfl⟩
  have c : ContMDiffOn JT JT ∞ (Prod.map (invFun (Subtype.val : O → V)) id)
      ((O : Set V) ×ˢ univ) :=
    (contMDiffOn_invFun_val O).prodMap
      (contMDiffOn_id (I := 𝓡∂ 1) (M := unitInterval) (s := univ))
  have g : ∀ w : O × unitInterval, invFun (Prod.map (Subtype.val : O → V) id)
      (Prod.map Subtype.val id w) = w := leftInverse_invFun hv.injective
  have r : ∀ w : O × unitInterval, Prod.map (invFun (Subtype.val : O → V)) id
      (Prod.map Subtype.val (id : unitInterval → _) w) = w := fun w =>
    Prod.ext (leftInverse_invFun Subtype.val_injective w.1) rfl
  refine ((c _ ⟨z.1.2, mem_univ _⟩).mono ?_).congr ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact ⟨w.1.2, mem_univ _⟩
  · rintro _ ⟨w, rfl⟩
    rw [g, r]
  · rw [g, r]

theorem isSliceOf_of_cover {E H E' H' M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [TopologicalSpace P] {σ : DiffStructure I M}
    {Θ : DiffStructure (I.prod J) (M × P)} {p : P}
    (h : ∀ x : M, ∃ O : Opens M, x ∈ O ∧ ∀ hv : IsOpenEmbedding
      (Prod.map (Subtype.val : O → M) (id : P → P)), (σ.restrict O).IsSliceOf (Θ.comap _ hv) p) :
    σ.IsSliceOf Θ p := by
  have emb : ∀ O : Opens M, IsOpenEmbedding (Prod.map (Subtype.val : O → M) (id : P → P)) :=
    fun O => O.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have sm : σ.Smooth Θ fun y => (y, p) := by
    refine smooth_of_locally fun x => ?_
    obtain ⟨O, xO, hO⟩ := h x
    refine ⟨O, O.isOpen, xO, (smoothOn_iff_restrict _ _ _ O).2 ?_⟩
    have j : (σ.restrict O).Smooth (Θ.comap _ (emb O)) fun y => (y, p) := by
      let _ := (σ.restrict O).chartedSpace
      let _ := (Θ.comap _ (emb O)).chartedSpace
      exact (hO (emb O)).1
    exact (Θ.smooth_comap (emb O)).comp j
  refine ⟨sm, fun x => ?_⟩
  obtain ⟨O, xO, hO⟩ := h x
  have hv : IsOpenEmbedding (Subtype.val : O → M) := O.isOpen.isOpenEmbedding_subtypeVal
  have j : (σ.restrict O).Smooth (Θ.comap _ (emb O)) fun y => (y, p) := by
    let _ := (σ.restrict O).chartedSpace
    let _ := (Θ.comap _ (emb O)).chartedSpace
    exact (hO (emb O)).1
  have cl : σ.restrict O = σ.comapLocal Subtype.val hv.isLocalHomeomorph :=
    comap_eq_comapLocal σ hv
  set y : O := ⟨x, xO⟩ with hy
  let _ := (σ.restrict O).chartedSpace
  let _ := σ.chartedSpace
  let _ := Θ.chartedSpace
  let _ := (Θ.comap _ (emb O)).chartedSpace
  have sv : (σ.restrict O).Smooth σ Subtype.val := smooth_comap _ hv
  have dv : MDifferentiableAt I I (Subtype.val : O → M) y :=
    ((sv : ContMDiff I I ∞ (Subtype.val : O → M)) y).mdifferentiableAt (by simp)
  have dj : MDifferentiableAt I (I.prod J) (fun z : M => (z, p)) x :=
    ((sm : ContMDiff I (I.prod J) ∞ fun z : M => (z, p)) x).mdifferentiableAt (by simp)
  have djO : MDifferentiableAt I (I.prod J) (fun z : O => (z, p)) y :=
    ((j : ContMDiff I (I.prod J) ∞ fun z : O => (z, p)) y).mdifferentiableAt (by simp)
  have dF : MDifferentiableAt (I.prod J) (I.prod J) (Prod.map (Subtype.val : O → M) (id : P → P))
      (y, p) :=
    ((Θ.smooth_comap (emb O) : ContMDiff (I.prod J) (I.prod J) ∞
      (Prod.map (Subtype.val : O → M) (id : P → P))) (y, p)).mdifferentiableAt (by simp)
  have iF : Injective (mfderiv (I.prod J) (I.prod J) (Prod.map (Subtype.val : O → M) (id : P → P))
      (y, p)) := by
    have := injective_mfderiv_comapLocal Θ (emb O).isLocalHomeomorph (y, p)
    rw [← comap_eq_comapLocal] at this
    exact this
  have iv : Surjective (mfderiv I I (Subtype.val : O → M) y) := by
    have i : Injective (mfderiv I I (Subtype.val : O → M) y) := by
      have := injective_mfderiv_comapLocal σ hv.isLocalHomeomorph y
      rw [← cl] at this
      exact this
    exact LinearMap.injective_iff_surjective.1 (show Injective
      (mfderiv I I (Subtype.val : O → M) y : E →L[ℝ] E).toLinearMap from i)
  have c : Injective (mfderiv I (I.prod J) ((fun z : M => (z, p)) ∘ Subtype.val) y) := by
    have e : ((fun z : M => (z, p)) ∘ (Subtype.val : O → M))
        = Prod.map Subtype.val id ∘ fun z : O => (z, p) := rfl
    rw [e, mfderiv_comp y dF djO]
    exact iF.comp ((hO (emb O)).2 y)
  rw [mfderiv_comp y dj dv] at c
  intro a b hab
  obtain ⟨a', rfl⟩ := iv a
  obtain ⟨b', rfl⟩ := iv b
  exact congrArg _ (c hab)

theorem exists_prod_concordance {k : ℕ} {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) V] [IsManifold (manifoldModel (k + 1)) ∞ V] :
    ∃ Γ : (ofChartedSpace (manifoldModel (k + 1)) V).Concordance
        (ofChartedSpace (manifoldModel (k + 1)) V),
      Γ.total = ofChartedSpace ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (V × unitInterval) := by
  set S := ofChartedSpace (manifoldModel (k + 1)) V with hS
  have e := ofChartedSpace_prod_interval (I := manifoldModel (k + 1)) (M := V)
  have sl : ∀ t, S.IsSliceOf (S.prod interval) t := fun t => isSliceOf_prod _ _ _
  have corners : (S.prod interval).HasProductCorners S.boundary interval.boundary := by
    have h := hasProductCorners_prod_interval (m := k) S
    rwa [show S.boundary = (manifoldModel (k + 1)).boundary V from S.boundary_eq]
  refine ⟨{ total := S.prod interval, corners := corners, slice_zero := sl 0,
            slice_one := sl 1 }, e⟩

theorem concordance_top_unique {k : ℕ} (hk : 0 < k) {V : Type} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) V] [IsManifold (manifoldModel (k + 1)) ∞ V]
    {σ σ' : DiffStructure (manifoldModel (k + 1)) V}
    (Γ : (ofChartedSpace (manifoldModel (k + 1)) V).Concordance σ)
    (Γ' : (ofChartedSpace (manifoldModel (k + 1)) V).Concordance σ') (h : Γ.total = Γ'.total)
    (hΓ : Γ.total.AgreeNear
      (ofChartedSpace ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (V × unitInterval))
      (edgeSet (k + 1) V)) : σ = σ' := by
  have key : ∀ (α β : DiffStructure (manifoldModel (k + 1)) V)
      (A : (ofChartedSpace (manifoldModel (k + 1)) V).Concordance α)
      (B : (ofChartedSpace (manifoldModel (k + 1)) V).Concordance β), A.total = B.total →
      A.total.AgreeNear
        (ofChartedSpace ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (V × unitInterval))
        (edgeSet (k + 1) V) → α.Smooth β id := by
    intro α β A B e hA
    refine smooth_of_locally fun x => ?_
    by_cases hx : x ∈ (manifoldModel (k + 1)).boundary V
    · obtain ⟨W, xW, hW⟩ := exists_std_near_boundary α A hA hx
      obtain ⟨W', xW', hW'⟩ := exists_std_near_boundary β B (e ▸ hA) hx
      refine ⟨W ∩ W', W.isOpen.inter W'.isOpen, ⟨xW, xW'⟩, ?_⟩
      have a : α.SmoothOn (ofChartedSpace (manifoldModel (k + 1)) V) id W :=
        smoothOn_id_of_restrict_eq hW
      have b : (ofChartedSpace (manifoldModel (k + 1)) V).SmoothOn β id W' :=
        smoothOn_id_of_restrict_eq hW'.symm
      exact smoothOn_comp_general b (smoothOn_mono_set a inter_subset_left) fun y hy => hy.2
    · obtain ⟨c, hc, d, hd, xd, data⟩ := exists_top_data_interior hk α A hx
      obtain ⟨c', hc', d', hd', xd', data'⟩ := exists_top_data_interior hk β B hx
      set N : Set V := d.source ∩ d'.source with hN
      have No : IsOpen N := d.open_source.inter d'.open_source
      refine ⟨N, No, ⟨xd, xd'⟩, ?_⟩
      have j : α.Smooth A.total fun y => (y, (1 : unitInterval)) := by
        let _ := α.chartedSpace
        let _ := A.total.chartedSpace
        exact A.slice_one.1
      let _ := α.chartedSpace
      let _ := A.total.chartedSpace
      have := α.isManifold
      have := A.total.isManifold
      let _ : ChartedSpace (ManifoldHalfSpace (k + 1)) (Recharted V) := β.chartedSpace
      have : IsManifold (manifoldModel (k + 1)) ∞ (Recharted V) := β.isManifold
      have c's : ContMDiffOn ((manifoldModel (k + 1)).prod (𝓡∂ 1))
          ((manifoldModel (k + 1)).prod (𝓡∂ 1)) ∞ c' c'.source :=
        A.total.contMDiffOn_of_mem_atlas (e ▸ hc')
      have a : ContMDiffOn (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞
          (fun y => (c' (y, (1 : unitInterval))).1) N := by
        have cj := c's.comp
          (j : ContMDiff (manifoldModel (k + 1)) ((manifoldModel (k + 1)).prod (𝓡∂ 1)) ∞
            fun y => (y, (1 : unitInterval))).contMDiffOn
          fun y (hy : y ∈ N) => (data' y hy.2).1
        have m := ((manifoldModel (k + 1)).prod (𝓡∂ 1)).contMDiff.comp_contMDiffOn cj
        have f1 : ContMDiffOn (manifoldModel (k + 1)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
            (fun y => manifoldModel (k + 1) (c' (y, (1 : unitInterval))).1) N :=
          (contDiff_fst.contMDiff (f := (Prod.fst :
            (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) → Fin (k + 1) → ℝ))).comp_contMDiffOn m
        refine ((manifoldModel (k + 1)).contMDiffOn_symm.comp f1 fun y _ => mem_range_self _).congr
          fun y _ => ?_
        exact ((manifoldModel (k + 1)).left_inv _).symm
      have b : ContMDiffOn (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞
          (fun u => (show Recharted V from d'.symm u)) d'.target :=
        β.contMDiffOn_symm_of_mem_atlas hd'
      have v : ∀ y ∈ N, (c' (y, (1 : unitInterval))).1 = d' y := fun y hy => by
        rw [(data' y hy.2).2]
      have goal : ContMDiffOn (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞
          (fun y : V => (show Recharted V from y)) N := by
        refine (b.comp a fun y hy => ?_).congr fun y hy => ?_
        · change (c' (y, (1 : unitInterval))).1 ∈ d'.target
          rw [v y hy]
          exact d'.map_source hy.2
        · change y = d'.symm (c' (y, (1 : unitInterval))).1
          rw [v y hy, d'.left_inv hy.2]
      exact goal
  exact eq_of_smooth_id (key σ σ' Γ Γ' h hΓ) (key σ' σ Γ' Γ h.symm (h ▸ hΓ))

theorem exists_concordance_of_local {k : ℕ} (hk : 0 < k) {V : Type} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) V] [IsManifold (manifoldModel (k + 1)) ∞ V]
    (Θ : DiffStructure ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (V × unitInterval))
    (hΘ : Θ.AgreeNear
      (ofChartedSpace ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (V × unitInterval))
      (edgeSet (k + 1) V))
    (h : ∀ x ∉ (manifoldModel (k + 1)).boundary V, ∃ O : Opens V, x ∈ O ∧
      ∃ (σ : DiffStructure (manifoldModel (k + 1)) O)
        (Γ : (ofChartedSpace (manifoldModel (k + 1)) O).Concordance σ),
        ∀ hv : IsOpenEmbedding (Prod.map (Subtype.val : O → V) (id : unitInterval → _)),
          Γ.total = Θ.comap _ hv) :
    ∃ (σ : DiffStructure (manifoldModel (k + 1)) V)
      (Γ : (ofChartedSpace (manifoldModel (k + 1)) V).Concordance σ), Γ.total = Θ := by
  let JT := (manifoldModel (k + 1)).prod (𝓡∂ 1)
  let ST := ofChartedSpace JT (V × unitInterval)
  have hΘ' := hΘ
  obtain ⟨U, hEU, hU⟩ := hΘ'
  have emb : ∀ O : Opens V, IsOpenEmbedding
      (Prod.map (Subtype.val : O → V) (id : unitInterval → _)) := fun O =>
    O.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have pieces : ∀ x : V, ∃ O : Opens V, x ∈ O ∧
      ∃ (σ : DiffStructure (manifoldModel (k + 1)) O)
        (Γ : (ofChartedSpace (manifoldModel (k + 1)) O).Concordance σ),
        Γ.total = Θ.comap _ (emb O) := by
    intro x
    by_cases hx : x ∈ (manifoldModel (k + 1)).boundary V
    · have o : IsOpen {y : V | ∀ t : unitInterval, (y, t) ∈ U} := by
        refine isOpen_iff_mem_nhds.2 fun y hy => ?_
        have : ∀ᶠ z in 𝓝 y, ∀ t ∈ (univ : Set unitInterval), (z, t) ∈ U := by
          refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
          exact U.isOpen.mem_nhds (hy t)
        exact this.mono fun z hz t => hz t (mem_univ t)
      set O : Opens V := ⟨_, o⟩ with hO
      have xO : x ∈ O := fun t => hEU (Or.inl ⟨hx, mem_univ _⟩)
      obtain ⟨Γ, eΓ⟩ := exists_prod_concordance (k := k) (V := O)
      refine ⟨O, xO, _, Γ, ?_⟩
      have a : Θ.comap _ (emb O) = ST.comap _ (emb O) := by
        set P : Opens (V × unitInterval) := U with hP
        exact comap_eq_of_eq_restrict (S := P) hU (emb O) fun z => z.1.2 z.2
      rw [eΓ, a]
      exact (ofChartedSpace_comap_opens O (emb O)).symm
    · obtain ⟨O, xO, σ, Γ, e⟩ := h x hx
      exact ⟨O, xO, σ, Γ, e (emb O)⟩
  choose O xO σ Γ eΓ using pieces
  have compat : ∀ i j : V,
      (σ i).comap (Opens.inclusion (inf_le_left : O i ⊓ O j ≤ O i))
          (Opens.isOpenEmbedding_of_le inf_le_left)
        = (σ j).comap (Opens.inclusion (inf_le_right : O i ⊓ O j ≤ O j))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
    intro i j
    set P := O i ⊓ O j with hP
    have down : ∀ (l : V) (hl : P ≤ O l), ∃ A : (ofChartedSpace (manifoldModel (k + 1)) P).Concordance
        ((σ l).comap (Opens.inclusion hl) (Opens.isOpenEmbedding_of_le hl)),
        A.total = Θ.comap _ (emb P) := by
      intro l hl
      set f := Opens.inclusion hl with hf
      have fe : IsOpenEmbedding f := Opens.isOpenEmbedding_of_le hl
      have Fe : IsOpenEmbedding (Prod.map f (id : unitInterval → _)) :=
        fe.prodMap IsOpenEmbedding.id
      have std : (ofChartedSpace (manifoldModel (k + 1)) (O l)).comap f fe
          = ofChartedSpace (manifoldModel (k + 1)) P := by
        cases isEmpty_or_nonempty P
        · exact Subsingleton.elim _ _
        refine comap_eq_of_smooth fe (smooth_ofChartedSpace (contMDiff_inclusion hl))
          (g := invFun f) (leftInverse_invFun fe.injective) ?_
        refine smoothOn_ofChartedSpace_general ?_ fe.isOpen_range
        rintro _ ⟨z, rfl⟩
        have a : ContMDiffAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞
            (invFun f) (f z) := by
          refine (contMDiffAt_subtype_iff (U := O l) (x := f z)
            (f := fun y => if hy : y ∈ P then (⟨y, hy⟩ : P) else z)).2 ?_
            |>.congr_of_eventuallyEq ?_
          · have c : ContMDiff (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞
                (fun w : P => if hw : w.1 ∈ P then (⟨w.1, hw⟩ : P) else z) :=
              contMDiff_id.congr fun w => by rw [dite_eq_left w.2]; rfl
            exact (contMDiffAt_subtype_iff (U := P) (x := z)).1 (c z)
          · have m : range f ∈ 𝓝 (f z) := fe.isOpen_range.mem_nhds (mem_range_self z)
            filter_upwards [m] with y hy
            obtain ⟨w, rfl⟩ := hy
            rw [leftInverse_invFun fe.injective]
            have q : (f w).1 ∈ P := w.2
            rw [dite_eq_left q]
        exact a.contMDiffWithinAt
      have bd : (ofChartedSpace (manifoldModel (k + 1)) P).boundary
          = f ⁻¹' (ofChartedSpace (manifoldModel (k + 1)) (O l)).boundary := by
        rw [(ofChartedSpace (manifoldModel (k + 1)) P).boundary_eq,
          (ofChartedSpace (manifoldModel (k + 1)) (O l)).boundary_eq, boundary_opens,
          boundary_opens]
        rfl
      have corners : ((Γ l).total.comap _ Fe).HasProductCorners
          (ofChartedSpace (manifoldModel (k + 1)) P).boundary interval.boundary := by
        rw [bd]
        exact HasProductCorners.comap (k := k) (Γ l).corners Fe fun _ => rfl
      have z0 : (ofChartedSpace (manifoldModel (k + 1)) P).IsSliceOf ((Γ l).total.comap _ Fe) 0 := by
        rw [← std]
        exact (Γ l).slice_zero.comap fe Fe fun _ => rfl
      refine ⟨{ total := (Γ l).total.comap _ Fe, corners := corners, slice_zero := z0,
                slice_one := (Γ l).slice_one.comap fe Fe fun _ => rfl }, ?_⟩
      change (Γ l).total.comap _ Fe = _
      rw [eΓ l, comap_comp]
      rfl
    obtain ⟨A, hA⟩ := down i inf_le_left
    obtain ⟨B, hB⟩ := down j inf_le_right
    refine concordance_top_unique hk A B (hA.trans hB.symm) ?_
    rw [hA]
    set Q : Opens (P × unitInterval) := ⟨Prod.map Subtype.val id ⁻¹' U,
      U.isOpen.preimage (emb P).continuous⟩ with hQ
    refine ⟨Q, ?_, ?_⟩
    · rintro z (⟨hz, -⟩ | ⟨-, hz⟩)
      · refine hEU (Or.inl ⟨?_, mem_univ _⟩)
        rw [boundary_opens] at hz
        exact hz
      · exact hEU (Or.inr ⟨mem_univ _, hz⟩)
    · have hw : IsOpenEmbedding (Prod.map (Subtype.val : P → V) id ∘ (Subtype.val : Q → _)) :=
        (emb P).comp Q.isOpen.isOpenEmbedding_subtypeVal
      change (Θ.comap _ (emb P)).comap _ _ = (ofChartedSpace JT (P × unitInterval)).comap _ _
      rw [← ofChartedSpace_comap_opens P (emb P), comap_comp, comap_comp]
      exact comap_eq_of_eq_restrict (S := U) hU _ fun w => w.2
  obtain ⟨σG, hσ⟩ := exists_glue O (fun x => ⟨x, xO x⟩) σ compat
  have corners : Θ.HasProductCorners (ofChartedSpace (manifoldModel (k + 1)) V).boundary
      interval.boundary := by
    refine hasProductCorners_of_charts (k := k) fun z => ?_
    set x := z.1 with hx
    have h' : (Θ.comap _ (emb (O x))).HasProductCorners
        (Subtype.val ⁻¹' (ofChartedSpace (manifoldModel (k + 1)) V).boundary)
        interval.boundary := by
      have a := (Γ x).corners
      rw [eΓ x, (ofChartedSpace (manifoldModel (k + 1)) (O x)).boundary_eq, boundary_opens,
        ← (ofChartedSpace (manifoldModel (k + 1)) V).boundary_eq] at a
      exact a
    exact exists_chart_of_comap (emb (O x)) (fun _ => rfl) h' (⟨x, xO x⟩, z.2)
  have z0 : (ofChartedSpace (manifoldModel (k + 1)) V).IsSliceOf Θ 0 := by
    have a : (ofChartedSpace (manifoldModel (k + 1)) V).IsSliceOf ST 0 := by
      have e : ST = (ofChartedSpace (manifoldModel (k + 1)) V).prod interval :=
        ofChartedSpace_prod_interval.symm
      rw [e]
      exact isSliceOf_prod _ _ _
    exact a.of_restrict_eq (O := U) hU.symm fun y => hEU (Or.inr ⟨mem_univ _, rfl⟩)
  have z1 : σG.IsSliceOf Θ 1 := by
    refine isSliceOf_of_cover fun x => ⟨O x, xO x, fun hv => ?_⟩
    rw [hσ x, ← eΓ x]
    exact (Γ x).slice_one
  exact ⟨σG, { total := Θ, corners := corners, slice_zero := z0, slice_one := z1 }, rfl⟩

end Novikov
