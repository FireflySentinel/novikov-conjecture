module

public import Novikov.SmoothStructure.Handle.Layer2
public import Novikov.SmoothStructure.Handle.Lift

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing HandleDomain

open scoped Classical

theorem smooth_of_locally_on {E H E' H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [TopologicalSpace N] {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N} {s : Set M}
    (hs : IsOpen s) (h : ∀ x ∈ s, ∃ t, IsOpen t ∧ x ∈ t ∧ σ.SmoothOn τ f t) :
    σ.SmoothOn τ f s := by
  refine (smoothOn_iff_restrict _ _ _ ⟨s, hs⟩).2 (smooth_of_locally fun x => ?_)
  obtain ⟨t, ot, xt, ht⟩ := h x.1 x.2
  refine ⟨Subtype.val ⁻¹' t, ot.preimage continuous_subtype_val, xt, ?_⟩
  exact smoothOn_comp_general ht
    ((σ.smooth_comap hs.isOpenEmbedding_subtypeVal).smoothOn _) fun _ h => h

theorem top_of_edge_fixed {p : ℕ} {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace p) V] [IsManifold (manifoldModel p) ∞ V]
    (Θ : DiffStructure ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval))
    (g : V × unitInterval ≃ₜ V × unitInterval)
    (gs : (ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval)).Smooth Θ g)
    (gi : Θ.Smooth (ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval)) g.symm)
    (fix : ∀ z ∈ edgeSet p V, g z = z) : ∀ z, (g z).2 = 1 ↔ z.2 = 1 := by
  set S := ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval) with hS
  have bd : ∀ z, z ∈ S.boundary ↔ g z ∈ S.boundary := by
    have a : S = Θ.comapLocal g g.isLocalHomeomorph := by
      refine eq_comapLocal_of_smooth _ gs fun z => ?_
      exact ⟨univ, g.symm, isOpen_univ, mem_univ _, gi.smoothOn _,
        Filter.Eventually.of_forall g.symm_apply_apply⟩
    intro z
    have b := boundary_comapLocal Θ g.isLocalHomeomorph
    rw [← a, boundary_structure_unique Θ S] at b
    conv_lhs => rw [b]
    rfl
  have mem : ∀ z : V × unitInterval, z ∈ S.boundary ↔ z ∈ edgeSet p V ∨ z.2 = 1 := by
    intro z
    rw [boundary_eq (I := (manifoldModel p).prod (𝓡∂ 1)), ModelWithCorners.boundary_prod,
      boundary_Icc]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · rcases h with h | h
        · exact Or.inl (Or.inr ⟨mem_univ _, h⟩)
        · exact Or.inr h
      · exact Or.inl (Or.inl ⟨h, mem_univ _⟩)
    · rintro ((h | h) | h)
      · exact Or.inr ⟨h.1, mem_univ _⟩
      · exact Or.inl ⟨mem_univ _, Or.inl h.2⟩
      · exact Or.inl ⟨mem_univ _, Or.inr h⟩
  intro z
  constructor
  · intro h1
    rcases (mem z).1 ((bd z).2 ((mem _).2 (Or.inr h1))) with h | h
    · rwa [fix z h] at h1
    · exact h
  · intro h1
    rcases (mem _).1 ((bd z).1 ((mem z).2 (Or.inr h1))) with h | h
    · have e : g z = z := g.injective (fix _ h)
      rwa [e]
    · exact h

theorem exists_lifted_solution {k n q : ℕ} (h : k + n = q + 1 + 1) (c : ℝ) (hq : 3 ≤ q)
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
    (hc1 : c < 1)
    (U : Opens ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval))
    (hU : Γ.total.restrict U = (τ.prod interval).restrict U)
    (h0 : ∀ x, (x, (0 : unitInterval)) ∈ U)
    (hcol : ∀ (x : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) (t : unitInterval),
      c * 2 < ‖x.1‖ → ‖x.1‖ ≤ 2 → x.2 ∈ range α → (x, t) ∈ U)
    (BI : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval))
    (hBI : BI = {w | ‖w.1.1‖ < 2 ∧ ‖w.1.2‖ < 2}) :
    ∃ G : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval ≃ₜ
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      (∃ δ > 0, ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
        2 - δ ≤ ‖w.1.1‖ ∨ (w.2 : ℝ) ≤ δ → G w = w) ∧
      (∀ w, (G w).2 = 1 ↔ w.2 = 1) ∧
      (∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
        ‖w.1.1‖ < 2 ↔ ‖(G w).1.1‖ < 2) ∧
      (∃ C, ∀ w, ‖(G w).1 - w.1‖ ≤ C) ∧
      (τ.prod interval).SmoothOn Γ.total G (G ⁻¹' BI) ∧
      Γ.total.SmoothOn (τ.prod interval) G.symm BI := by
  let X := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)
  let V := TorusDomain h
  let JT := (manifoldModel (q + 1 + 1)).prod (𝓡∂ 1)
  let SVI := ofChartedSpace JT (V × unitInterval)
  let S := ofChartedSpace 𝓘(ℝ, X) X
  obtain ⟨σ₂, Γ₂, near, P⟩ := exists_second_layer h c hq hτ hτ' Γ α αs αp αi αid hc1 U hU h0 hcol
  have pc : ∀ v : V, PathConnectedSpace V ∧
      Nonempty (FundamentalGroup V v ≃* Multiplicative (Fin n → ℤ)) :=
    fun v => exists_fundamentalGroup_torusDomain (k := k) (n := n) (q := q + 1) h v
  have : Nonempty V := ⟨cover h 0⟩
  have : PathConnectedSpace V := (pc (cover h 0)).1
  obtain ⟨g, gs, gi, W, Wo, hW, gW⟩ := exists_product_of_compact_concordance (k := q + 1)
    (by omega) (V := V) (fun v => ⟨n, (pc v).2⟩) σ₂ Γ₂ near
  have gtop := top_of_edge_fixed Γ₂.total g gs gi fun z hz => gW (hW hz)
  obtain ⟨G, Gc, Gfix, Gtop, Giff, Gbd⟩ := exists_torus_lift (q := q + 1) h g W Wo
    (fun p hp => by
      refine hW ?_
      rcases hp with a | a
      · exact Or.inl ⟨(mem_boundary_iff (torusConstraint h) p.1).2 a, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, a⟩) gW gtop
  refine ⟨G, ?_, Gtop, Giff, Gbd, ?_⟩
  · obtain ⟨δ, δ0, hδ⟩ := Gfix
    exact ⟨δ, δ0, fun w hw => hδ w.1 w.2 hw⟩
  let cI : X × unitInterval → V × unitInterval := Prod.map (cover h) id
  let BX : Opens X := ⟨{z | ‖z.1‖ < 2 ∧ ‖z.2‖ < 2},
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)⟩
  have cinj : IsOpenEmbedding fun z : BX => cover h z.1 := by
    have lh : IsLocalHomeomorph fun z : BX => cover h z.1 := by
      intro z
      obtain ⟨e, ze, ec, -, -⟩ := exists_local_cover h z.1 z.2.1
      have v : IsOpenEmbedding (Subtype.val : BX → X) := BX.isOpen.isOpenEmbedding_subtypeVal
      have : Nonempty BX := ⟨z⟩
      refine ⟨(v.toOpenPartialHomeomorph _).trans e, ⟨by simp, ze⟩, funext fun w => ?_⟩
      change cover h w.1 = e w.1
      rw [ec]
    refine lh.isOpenEmbedding_of_injective fun a b hab => Subtype.ext ?_
    obtain ⟨e1, e2⟩ := (cover_eq_iff h a.2.1.le b.2.1.le).1 hab
    refine Prod.ext e1 (PiLp.ext fun i => ?_)
    obtain ⟨m, hm⟩ := e2 i
    have na : |a.1.2 i| < 2 := by
      have c := PiLp.norm_apply_le a.1.2 i
      rw [Real.norm_eq_abs] at c
      exact c.trans_lt a.2.2
    have nb : |b.1.2 i| < 2 := by
      have c := PiLp.norm_apply_le b.1.2 i
      rw [Real.norm_eq_abs] at c
      exact c.trans_lt b.2.2
    have x := abs_lt.1 na
    have y := abs_lt.1 nb
    have m1 : (-1 : ℝ) < m := by linarith [x.1, y.2]
    have m2 : (m : ℝ) < 1 := by linarith [x.2, y.1]
    have m1' : -1 < m := by exact_mod_cast m1
    have m2' : m < 1 := by exact_mod_cast m2
    have m0 : m = 0 := by omega
    rw [hm, m0, Int.cast_zero, mul_zero, add_zero]
  let j : BX × unitInterval → V × unitInterval := Prod.map (fun z => cover h z.1) id
  have jo : IsOpenEmbedding j := cinj.prodMap IsOpenEmbedding.id
  let i : BX × unitInterval → X × unitInterval := Prod.map Subtype.val id
  have io : IsOpenEmbedding i := BX.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have PP : Γ₂.total.comap j jo = Γ.total.comap i io :=
    P BX (fun z hz => hz) j jo (fun _ => rfl) io
  have : Nonempty (BX × unitInterval) := ⟨(⟨0, by
    change ‖(0 : X).1‖ < 2 ∧ ‖(0 : X).2‖ < 2
    simp⟩, 0)⟩
  have irange : BI = range i := by
    ext w
    rw [hBI]
    constructor
    · intro hw
      exact ⟨(⟨w.1, hw⟩, w.2), rfl⟩
    · rintro ⟨v, rfl⟩
      exact v.1.2
  have BIo : IsOpen BI := irange ▸ io.isOpen_range
  have stX : S.prod interval = ofChartedSpace (𝓘(ℝ, X).prod (𝓡∂ 1)) (X × unitInterval) :=
    ofChartedSpace_prod_interval
  have toS : (τ.prod interval).Smooth (S.prod interval) id := by
    have a : τ.Smooth S id := smooth_of_locally fun x => ⟨univ, isOpen_univ, mem_univ x, hτ'⟩
    exact (a.comp (smooth_fst τ interval)).prodMk (smooth_snd τ interval)
  have ofS : (S.prod interval).Smooth (τ.prod interval) id := by
    have a : S.Smooth τ id := smooth_of_locally fun x => ⟨univ, isOpen_univ, mem_univ x, hτ⟩
    exact (a.comp (smooth_fst S interval)).prodMk (smooth_snd S interval)
  let N0 : Set (X × unitInterval) := {w | ‖w.1.1‖ < 2}
  have N0o : IsOpen N0 := isOpen_lt (continuous_fst.comp continuous_fst).norm continuous_const
  have cs : (τ.prod interval).SmoothOn SVI cI N0 := by
    have a : (S.prod interval).SmoothOn SVI cI N0 := by
      rw [stX]
      refine smoothOn_ofChartedSpace_general ?_ N0o
      exact ((contMDiff_cover_on h).prodMap
        (contMDiffOn_id (I := 𝓡∂ 1) (M := unitInterval) (s := univ))).mono
          fun w hw => ⟨hw, mem_univ _⟩
    exact smoothOn_comp_general a (toS.smoothOn N0) (mapsTo_id _)
  have rel : ∀ w : X × unitInterval, ‖w.1.1‖ < 2 → g (cI w) = cI (G w) := fun w hw =>
    (Gc w.1 w.2 hw.le).2
  have jeq : ∀ z ∈ BI, j (invFun i z) = cI z := by
    intro z hz
    rw [irange] at hz
    obtain ⟨v, rfl⟩ := hz
    rw [leftInverse_invFun io.injective]
    rfl
  refine ⟨?_, ?_⟩
  · let N : Set (X × unitInterval) := G ⁻¹' BI
    have No : IsOpen N := BIo.preimage G.continuous
    have N2 : N ⊆ N0 := fun w hw => by
      change G w ∈ BI at hw
      rw [hBI] at hw
      exact (Giff w).2 hw.1
    have gj : ∀ w ∈ N, g (cI w) = j (invFun i (G w)) := fun w hw => by
      rw [jeq _ hw]
      exact rel w (N2 hw)
    have a : (τ.prod interval).SmoothOn Γ₂.total (g ∘ cI) N :=
      smoothOn_comp_general (gs.smoothOn univ) (smoothOn_mono_set cs N2) (mapsTo_univ _ _)
    have m : MapsTo (g ∘ cI) N (range j) := fun w hw => by
      rw [comp_apply, gj w hw]
      exact mem_range_self _
    have b : (τ.prod interval).SmoothOn (Γ.total.comap i io) (invFun j ∘ g ∘ cI) N := by
      rw [← PP]
      exact smoothOn_comp_general (smoothOn_invFun_comap Γ₂.total jo) a m
    have d : (τ.prod interval).SmoothOn Γ.total (i ∘ invFun j ∘ g ∘ cI) N :=
      smoothOn_comp_general ((smooth_comap Γ.total io).smoothOn univ) b (mapsTo_univ _ _)
    refine d.congr_fun fun w hw => ?_
    rw [comp_apply, comp_apply, comp_apply, gj w hw, leftInverse_invFun jo.injective]
    exact (invFun_eq (show ∃ v, i v = G w by
      have a : G w ∈ range i := irange ▸ hw
      exact a)).symm
  · refine smooth_of_locally_on BIo fun z0 hz0 => ?_
    set w0 := G.symm z0 with hw0
    have w02 : ‖w0.1.1‖ < 2 := by
      refine (Giff w0).2 ?_
      rw [hw0, G.apply_symm_apply]
      rw [hBI] at hz0
      exact hz0.1
    obtain ⟨e, we, ec, esub, ecs⟩ := exists_local_cover h w0.1 w02
    let E : OpenPartialHomeomorph (X × unitInterval) (V × unitInterval) :=
      e.prod (OpenPartialHomeomorph.refl unitInterval)
    let N : Set (X × unitInterval) := BI ∩ G.symm ⁻¹' E.source
    have No : IsOpen N := BIo.inter (E.open_source.preimage G.symm.continuous)
    have gj : ∀ z ∈ N, g.symm (cI z) = E (G.symm z) := by
      intro z hz
      have z2 : ‖(G.symm z).1.1‖ < 2 := by
        refine (Giff _).2 ?_
        rw [G.apply_symm_apply]
        have a := hz.1
        rw [hBI] at a
        exact a.1
      have a := rel (G.symm z) z2
      rw [G.apply_symm_apply] at a
      rw [← a, g.symm_apply_apply]
      change (cover h (G.symm z).1, (G.symm z).2) = (e (G.symm z).1, (G.symm z).2)
      rw [ec]
    have c1 : Γ.total.SmoothOn Γ₂.total cI N := by
      have a : Γ.total.SmoothOn (Γ.total.comap i io) (invFun i) (range i) :=
        smoothOn_invFun_comap Γ.total io
      rw [← PP] at a
      have b : Γ.total.SmoothOn Γ₂.total (j ∘ invFun i) BI := by
        rw [irange]
        exact smoothOn_comp_general ((smooth_comap Γ₂.total jo).smoothOn univ) a (mapsTo_univ _ _)
      exact (smoothOn_mono_set b inter_subset_left).congr_fun fun z hz => (jeq z hz.1).symm
    have c2 : Γ.total.SmoothOn SVI (g.symm ∘ cI) N :=
      smoothOn_comp_general (gi.smoothOn univ) c1 (mapsTo_univ _ _)
    have Es : SVI.SmoothOn (S.prod interval) E.symm E.target := by
      rw [stX]
      refine smoothOn_ofChartedSpace_general ?_ E.open_target
      exact ecs.prodMap (contMDiffOn_id (I := 𝓡∂ 1) (M := unitInterval) (s := univ))
    have m : MapsTo (g.symm ∘ cI) N E.target := fun z hz => by
      rw [comp_apply, gj z hz]
      exact E.map_source hz.2
    have c3 : Γ.total.SmoothOn (S.prod interval) (E.symm ∘ g.symm ∘ cI) N :=
      smoothOn_comp_general Es c2 m
    have c4 : Γ.total.SmoothOn (τ.prod interval) (id ∘ E.symm ∘ g.symm ∘ cI) N :=
      smoothOn_comp_general (ofS.smoothOn univ) c3 (mapsTo_univ _ _)
    refine ⟨N, No, ⟨hz0, we, mem_univ _⟩, c4.congr_fun fun z hz => ?_⟩
    change G.symm z = E.symm (g.symm (cI z))
    rw [gj z hz, E.left_inv hz.2]

end Novikov
