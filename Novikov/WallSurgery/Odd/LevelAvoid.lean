module

public import Novikov.HomotopySphere.OddSurgery.Connectivity

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.HomotopySphere.OddSurgery (exists_displacement)

theorem exists_homotopicRel_compl {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {N L : Set X} (hN : IsOpen N) (hNL : IsOpen (N \ L)) {q m : ℕ} (hqm : q < m)
    (charts : ∀ x ∈ N ∩ L, ∃ φ : E × EuclideanSpace ℝ (Fin m) → X, IsOpenEmbedding φ ∧
      φ 0 = x ∧ ∀ z, φ z ∈ N → (φ z ∈ L ↔ z.2 = 0))
    (f : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, X)) (hf : ∀ x, f x ∈ N)
    {S : Set (closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)} (hS : IsClosed S)
    (hfS : ∀ x ∈ S, f x ∉ L) :
    ∃ f' : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, X),
      f.HomotopicRel f' S ∧ ∀ x, f' x ∈ N \ L := by
  classical
  obtain ⟨N₀, N₀c, hfN, hNN⟩ := exists_compact_between (isCompact_range f.continuous) hN
    (range_subset_iff.2 hf)
  have Zc : IsCompact (N₀ ∩ L) := by
    have e : N₀ ∩ L = N₀ \ (N \ L) := by
      ext x
      exact ⟨fun h => ⟨h.1, fun h' => h'.2 h.2⟩, fun h =>
        ⟨h.1, by_contra fun hL => h.2 ⟨hNN h.1, hL⟩⟩⟩
    rw [e]
    exact N₀c.diff hNL
  choose φ φo φ0 φL using fun x : (N₀ ∩ L : Set X) => charts x.1 ⟨hNN x.2.1, x.2.2⟩
  set W : (N₀ ∩ L : Set X) → Set X := fun i =>
    φ i '' (ball 0 1 ×ˢ ball 0 1) with hW
  obtain ⟨t, ht⟩ := Zc.elim_finite_subcover W
    (fun i => (φo i).isOpenMap _ (isOpen_ball.prod isOpen_ball)) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, 0, ⟨mem_ball_self one_pos, mem_ball_self one_pos⟩, φ0 _⟩
  set Q : (N₀ ∩ L : Set X) → Set X := fun i => φ i '' (closedBall 0 1 ×ˢ {0}) with hQ
  have Qc (i) : IsClosed (Q i) :=
    (((isCompact_closedBall _ _).prod isCompact_singleton).image (φo i).continuous).isClosed
  have step : ∀ s : Finset (N₀ ∩ L : Set X), ∃ g : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, X),
      f.HomotopicRel g S ∧ (∀ x, g x ∈ interior N₀) ∧ ∀ i ∈ s, ∀ x, g x ∉ Q i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨f, .refl _, fun x => hfN (mem_range_self x), by simp⟩
    | insert i s _ ih =>
      obtain ⟨g, hfg, hgN, hgQ⟩ := ih
      have gS : ∀ x ∈ S, g x = f x := fun x hx => by
        obtain ⟨H⟩ := hfg
        exact (H.fst_eq_snd hx).symm
      set K : Set (closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
        g ⁻¹' (φ i '' (closedBall 0 2 ×ˢ closedBall 0 2)) with hK
      have Kc : IsClosed K :=
        (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
          (φo i).continuous).isClosed.preimage g.continuous
      have : CompactSpace K := isCompact_iff_compactSpace.1 Kc.isCompact
      set e := (φo i).toOpenPartialHomeomorph (φ i) with he
      have Kr (x : K) : g x.1 ∈ range (φ i) := image_subset_range _ _ x.2
      set ψ : K → E × EuclideanSpace ℝ (Fin m) := fun x => e.symm (g x.1) with hψ
      have φψ (x : K) : φ i (ψ x) = g x.1 := by
        obtain ⟨z, hz⟩ := Kr x
        change φ i (e.symm (g x.1)) = g x.1
        rw [← hz]
        exact congrArg (φ i) ((φo i).toOpenPartialHomeomorph_left_inv (φ i))
      have ψc : Continuous ψ := by
        refine e.continuousOn_symm.comp_continuous (g.continuous.comp continuous_subtype_val)
          fun x => ?_
        rw [he, IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact Kr x
      set V : Set (K × EuclideanSpace ℝ (Fin m)) :=
        (fun p => φ i ((ψ p.1).1, (ψ p.1).2 + p.2)) ⁻¹'
          (interior N₀ \ ⋃ j ∈ s, Q j) with hV
      have Vo : IsOpen V := by
        refine (isOpen_interior.sdiff (s.finite_toSet.isClosed_biUnion fun j _ => Qc j)).preimage
          ((φo i).continuous.comp ?_)
        exact (continuous_fst.comp (ψc.comp continuous_fst)).prodMk
          ((continuous_snd.comp (ψc.comp continuous_fst)).add continuous_snd)
      have V0 : (univ : Set K) ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin m))) ⊆ V := by
        rintro ⟨x, v⟩ ⟨-, hv⟩
        rw [mem_singleton_iff] at hv
        subst hv
        change φ i ((ψ x).1, (ψ x).2 + 0) ∈ interior N₀ \ ⋃ j ∈ s, Q j
        rw [add_zero, Prod.mk.eta, φψ]
        refine ⟨hgN _, fun h => ?_⟩
        obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
        exact hgQ j hj _ h
      obtain ⟨u, v, -, vo, uu, v0, uv⟩ :=
        generalized_tube_lemma isCompact_univ isCompact_singleton Vo V0
      obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 vo 0 (v0 rfl)
      set ε := min (r / 3) (1 / 2) with hε
      have ε0 : 0 < ε := lt_min (by positivity) (by norm_num)
      have ε1 : ε ≤ 1 / 2 := min_le_right _ _
      have εr : 2 * ε < r := by
        have : ε ≤ r / 3 := min_le_left _ _
        linarith
      set G : K → EuclideanSpace ℝ (Fin m) := fun x => ε⁻¹ • (ψ x).2 with hG
      have Gc : Continuous G := (continuous_snd.comp ψc).const_smul ε⁻¹
      have εG (x : K) : ε • G x = (ψ x).2 := smul_inv_smul₀ ε0.ne' _
      set A : Set K := {x | x.1 ∈ S} ∪ {x | 1 / 4 ≤ ‖G x‖} with hA
      have Ac : IsClosed A :=
        (hS.preimage continuous_subtype_val).union (isClosed_le continuous_const Gc.norm)
      have eK : Continuous fun x : K => WithLp.ofLp x.1.1 :=
        (PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_subtype_val)
      obtain ⟨d, dc, -, dsmall, dA, dne⟩ := exists_displacement
        (fun x : K => WithLp.ofLp x.1.1) eK
        (fun a b h => Subtype.ext (Subtype.ext (WithLp.ofLp_injective 2 h))) hqm univ G
        Gc.continuousOn (by
          exact (isClosed_le Gc.norm continuous_const |>.isCompact).of_isClosed_subset
            ((isClosed_univ.inter (isClosed_le Gc.norm continuous_const))) fun x hx => hx.2)
        A Ac (by
          rintro x (hx | hx) - h0
          · have h2 : (ψ x).2 = 0 := by rw [← εG, h0, smul_zero]
            have hm : φ i (ψ x) ∈ N := by
              rw [φψ]
              exact hNN (interior_subset (hgN _))
            have h3 := (φL i _ hm).2 h2
            rw [φψ, gS _ hx] at h3
            exact hfS _ hx h3
          · change 1 / 4 ≤ ‖G x‖ at hx
            rw [h0, norm_zero] at hx
            norm_num at hx)
      have dcont : Continuous d := continuousOn_univ.1 dc
      set β : E → ℝ := fun y => max 0 (min 1 (3 - 2 * ‖y‖)) with hβ
      have βc : Continuous β :=
        continuous_const.max (continuous_const.min
          (continuous_const.sub (continuous_const.mul continuous_norm)))
      have β0 (y : E) : 0 ≤ β y := le_max_left _ _
      have β1 (y : E) : β y ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have βone (y : E) (hy : ‖y‖ ≤ 1) : β y = 1 := by
        have : min 1 (3 - 2 * ‖y‖) = 1 := min_eq_left (by linarith)
        simp only [hβ, this, max_eq_right zero_le_one]
      have βzero (y : E) (hy : 3 / 2 ≤ ‖y‖) : β y = 0 :=
        max_eq_left ((min_le_right _ _).trans (by linarith))
      set D : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 → EuclideanSpace ℝ (Fin m) :=
        fun x => if h : x ∈ K then (ε * β (ψ ⟨x, h⟩).1) • d ⟨x, h⟩ else 0 with hD
      have DK (x : K) : D x.1 = (ε * β (ψ x).1) • d x := dite_eq_left x.2
      have dzero (x : K) (hx : 1 / 4 ≤ ‖G x‖) : d x = 0 := dA x (.inr hx) (mem_univ _)
      have Dnorm (x) : ‖D x‖ ≤ 2 * ε := by
        by_cases h : x ∈ K
        swap
        · simp only [hD, dite_eq_right h, norm_zero]
          positivity
        rw [show D x = _ from DK ⟨x, h⟩]
        by_cases hx : 1 / 4 ≤ ‖G ⟨x, h⟩‖
        · rw [dzero _ hx, smul_zero, norm_zero]
          positivity
        have hx' : ‖G ⟨x, h⟩‖ < 1 := (not_le.1 hx).trans (by norm_num)
        have h₁ := dsmall ⟨x, h⟩ (mem_univ _) 1 zero_le_one le_rfl hx'
        rw [one_smul] at h₁
        have h₂ : ‖d ⟨x, h⟩‖ ≤ 2 := by
          have := norm_sub_le (G ⟨x, h⟩ + d ⟨x, h⟩) (G ⟨x, h⟩)
          rw [add_sub_cancel_left] at this
          linarith
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ε0.le (β0 _)), mul_comm 2]
        exact mul_le_mul (mul_le_of_le_one_right ε0.le (β1 _)) h₂ (norm_nonneg _) ε0.le
      set C : Set (closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
        g ⁻¹' (φ i '' (closedBall 0 (3 / 2) ×ˢ closedBall 0 ε)) with hC
      set O : Set (closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
        g ⁻¹' (φ i '' (ball 0 2 ×ˢ ball 0 2)) with hO
      have Cc : IsClosed C :=
        (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
          (φo i).continuous).isClosed.preimage g.continuous
      have Oo : IsOpen O := ((φo i).isOpenMap _ (isOpen_ball.prod isOpen_ball)).preimage g.continuous
      have OK : O ⊆ K := preimage_mono (image_mono (prod_mono ball_subset_closedBall
        ball_subset_closedBall))
      have CO : C ⊆ O := preimage_mono (image_mono (prod_mono
        (closedBall_subset_ball (by norm_num)) (closedBall_subset_ball (by linarith))))
      have memC (x : K) : x.1 ∈ C ↔ ‖(ψ x).1‖ ≤ 3 / 2 ∧ ‖(ψ x).2‖ ≤ ε := by
        change g x.1 ∈ φ i '' _ ↔ _
        rw [← φψ x, (φo i).injective.mem_set_image, mem_prod, mem_closedBall_zero_iff,
          mem_closedBall_zero_iff]
      have DC (x) (hx : x ∉ C) : D x = 0 := by
        by_cases h : x ∈ K
        swap
        · exact dite_eq_right h
        rw [show D x = _ from DK ⟨x, h⟩]
        rcases not_and_or.1 (mt (memC ⟨x, h⟩).2 hx) with h₁ | h₂
        · rw [βzero _ (not_le.1 h₁).le, mul_zero, zero_smul]
        · rw [dzero, smul_zero]
          rw [← εG, norm_smul, Real.norm_of_nonneg ε0.le] at h₂
          have : 1 < ‖G ⟨x, h⟩‖ := by
            refine lt_of_mul_lt_mul_left ?_ ε0.le
            rw [mul_one]
            exact not_le.1 h₂
          linarith
      set H : I × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 → X := fun p =>
        if h : p.2 ∈ K then φ i ((ψ ⟨p.2, h⟩).1, (ψ ⟨p.2, h⟩).2 + (p.1 : ℝ) • D p.2)
        else g p.2 with hH
      have HK (a : I) (x : K) : H (a, x.1) = φ i ((ψ x).1, (ψ x).2 + (a : ℝ) • D x.1) :=
        dite_eq_left x.2
      have Hfix (a : I) (x) (hx : (a : ℝ) • D x = 0) : H (a, x) = g x := by
        by_cases h : x ∈ K
        swap
        · exact dite_eq_right h
        rw [show H (a, x) = _ from HK a ⟨x, h⟩, hx, add_zero, Prod.mk.eta, φψ]
      have Hc : Continuous H := by
        refine continuous_iff_continuousAt.2 fun p => ?_
        by_cases hp : p.2 ∈ O
        · have hU : IsOpen {p : I × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 | p.2 ∈ O} :=
            Oo.preimage continuous_snd
          refine ContinuousOn.continuousAt
            (s := {p : I × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 | p.2 ∈ O}) ?_
            (hU.mem_nhds hp)
          rw [continuousOn_iff_continuous_domRestrict]
          have hk : Continuous fun w : {p : I × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 |
              p.2 ∈ O} => (⟨w.1.2, OK w.2⟩ : K) :=
            (continuous_snd.comp continuous_subtype_val).subtype_mk _
          have hDc : Continuous fun w : {p : I × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 |
              p.2 ∈ O} => D w.1.2 := by
            have e' : (fun w : {p : I × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 |
                p.2 ∈ O} => D w.1.2) = fun w => (ε * β (ψ ⟨w.1.2, OK w.2⟩).1) •
                  d ⟨w.1.2, OK w.2⟩ := funext fun w => DK ⟨w.1.2, OK w.2⟩
            rw [e']
            exact (continuous_const.mul (βc.comp (continuous_fst.comp (ψc.comp hk)))).smul
              (dcont.comp hk)
          have e' : ({p : I × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 | p.2 ∈ O}.domRestrict H)
              = fun w => φ i ((ψ ⟨w.1.2, OK w.2⟩).1, (ψ ⟨w.1.2, OK w.2⟩).2 +
                (w.1.1 : ℝ) • D w.1.2) := funext fun w => HK w.1.1 ⟨w.1.2, OK w.2⟩
          rw [e']
          exact (φo i).continuous.comp ((continuous_fst.comp (ψc.comp hk)).prodMk
            ((continuous_snd.comp (ψc.comp hk)).add
              ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).smul
                hDc)))
        · have hpC : p.2 ∉ C := fun h => hp (CO h)
          refine (g.continuous.comp continuous_snd).continuousAt.congr
            (Filter.eventuallyEq_of_mem ((Cc.isOpen_compl.preimage continuous_snd).mem_nhds hpC)
              fun w hw => ?_)
          exact (Hfix w.1 w.2 (by rw [DC _ hw, smul_zero])).symm
      let g' : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, X) :=
        ⟨fun x => H (1, x), Hc.comp (continuous_const.prodMk continuous_id)⟩
      have DS (x) (hx : x ∈ S) : D x = 0 := by
        by_cases h : x ∈ K
        swap
        · exact dite_eq_right h
        rw [show D x = _ from DK ⟨x, h⟩, dA ⟨x, h⟩ (.inl hx) (mem_univ _), smul_zero]
      have gg' : g.HomotopicRel g' S :=
        ⟨{ toFun := H
           continuous_toFun := Hc
           map_zero_left := fun x => Hfix 0 x (by rw [Set.Icc.coe_zero, zero_smul])
           map_one_left := fun _ => rfl
           prop' := fun a x hx => Hfix a x (by rw [DS x hx, smul_zero]) }⟩
      have g'K (x : K) : g' x.1 = φ i ((ψ x).1, (ψ x).2 + D x.1) := by
        change H (1, x.1) = _
        rw [HK, Set.Icc.coe_one, one_smul]
      have g'out (x) (hx : x ∉ K) : g' x = g x := dite_eq_right hx
      have g'V (x : K) : g' x.1 ∈ interior N₀ \ ⋃ j ∈ s, Q j := by
        rw [g'K]
        refine uv (show (x, D x.1) ∈ u ×ˢ v from ⟨uu (mem_univ _), hr ?_⟩)
        rw [mem_ball_zero_iff]
        exact (Dnorm _).trans_lt εr
      refine ⟨g', hfg.trans gg', fun x => ?_, fun j hj x h => ?_⟩
      · by_cases hx : x ∈ K
        · exact (g'V ⟨x, hx⟩).1
        · rw [g'out x hx]
          exact hgN x
      rcases Finset.mem_insert.1 hj with rfl | hj
      swap
      · by_cases hx : x ∈ K
        · exact (g'V ⟨x, hx⟩).2 (mem_iUnion₂.2 ⟨j, hj, h⟩)
        · rw [g'out x hx] at h
          exact hgQ j hj x h
      obtain ⟨⟨y, w⟩, ⟨hy, hw⟩, e₁⟩ := h
      rw [mem_singleton_iff] at hw
      change w = 0 at hw
      subst hw
      rw [mem_closedBall_zero_iff] at hy
      by_cases hx : x ∈ K
      swap
      · rw [g'out x hx] at e₁
        refine hx ⟨(y, 0), ⟨mem_closedBall_zero_iff.2 (hy.trans one_le_two), ?_⟩, e₁⟩
        exact mem_closedBall_self zero_le_two
      rw [g'K ⟨x, hx⟩] at e₁
      have e₂ := Prod.ext_iff.1 ((φo j).injective e₁)
      have ey : y = (ψ ⟨x, hx⟩).1 := e₂.1
      have ez : 0 = (ψ ⟨x, hx⟩).2 + D x := e₂.2
      rw [show D x = _ from DK ⟨x, hx⟩, βone _ (ey ▸ hy), mul_one, ← εG, ← smul_add] at ez
      exact dne ⟨x, hx⟩ (mem_univ _) ((smul_eq_zero.1 ez.symm).resolve_left ε0.ne')
  obtain ⟨g, hfg, hgN, hgQ⟩ := step t
  refine ⟨g, hfg, fun x => ⟨hNN (interior_subset (hgN x)), fun hL => ?_⟩⟩
  obtain ⟨i, hi, z, ⟨hz₁, hz₂⟩, e⟩ :=
    mem_iUnion₂.1 (ht ⟨interior_subset (hgN x), hL⟩)
  have hz : z.2 = 0 := (φL i z (e ▸ hNN (interior_subset (hgN x)))).1 (e ▸ hL)
  exact hgQ i hi x ⟨z, ⟨ball_subset_closedBall hz₁, hz⟩, e⟩

theorem exists_interior_chart {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J 1 M] {m : ℕ} (hm : finrank ℝ E = m) {x : M}
    (hx : J.IsInteriorPoint x) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ φ : EuclideanSpace ℝ (Fin m) → M, IsOpenEmbedding φ ∧ φ 0 = x ∧ ∀ v, φ v ∈ U := by
  set c := extChartAt J x with hc
  obtain ⟨e⟩ : Nonempty (EuclideanSpace ℝ (Fin m) ≃L[ℝ] E) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [hm])
  have hxs : x ∈ c.source := mem_extChartAt_source x
  have h₁ : c.target ∈ 𝓝 (c x) := by
    have h := J.isInteriorPoint_iff.1 hx
    exact mem_interior_iff_mem_nhds.1 h
  have h₂ : c.symm ⁻¹' U ∈ 𝓝 (c x) := by
    refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
    rwa [c.left_inv hxs]
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1
    (show (fun v => c x + e v) ⁻¹' (c.target ∩ c.symm ⁻¹' U) ∈ 𝓝 0 by
      refine (continuous_const.add e.continuous).continuousAt.preimage_mem_nhds ?_
      have hz : c x + e 0 = c x := by rw [map_zero, add_zero]
      change _ ∈ 𝓝 (c x + e 0)
      rw [hz]
      exact inter_mem h₁ h₂)
  set β := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin m)) r with hβ
  have βs : β.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have βt : β.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ r0
  have βm (v) : β v ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r := βt ▸ β.map_source (βs ▸ mem_univ v)
  have βo : IsOpenEmbedding β := β.isOpenEmbedding βs
  set w : EuclideanSpace ℝ (Fin m) → E := fun v => c x + e (β v) with hw
  have wo : IsOpenEmbedding w :=
    ((Homeomorph.addLeft (c x)).isOpenEmbedding.comp e.toHomeomorph.isOpenEmbedding).comp βo
  have wt (v) : w v ∈ c.target := (hr (βm v)).1
  have left (v) : c (c.symm (w v)) = w v := c.right_inv (wt v)
  have src (v) : c.symm (w v) ∈ c.source := c.map_target (wt v)
  refine ⟨fun v => c.symm (w v), ?_, ?_, fun v => (hr (βm v)).2⟩
  · refine .of_continuous_injective_isOpenMap ?_ (fun a b h => wo.injective ?_) fun s hs => ?_
    · exact (continuousOn_extChartAt_symm x).comp_continuous wo.continuous wt
    · rw [← left a, ← left b]
      exact congrArg c h
    · have e' : (fun v => c.symm (w v)) '' s = c.source ∩ c ⁻¹' (w '' s) := by
        ext y
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨src v, v, hv, (left v).symm⟩
        · rintro ⟨hy, v, hv, hvy⟩
          refine ⟨v, hv, ?_⟩
          change c.symm (w v) = y
          rw [hvy, c.left_inv hy]
      rw [e', hc, extChartAt_source]
      exact isOpen_extChartAt_preimage x (wo.isOpenMap _ hs)
  · have β0 : β 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
    change c.symm (c x + e (β 0)) = x
    rw [β0, map_zero, add_zero, c.left_inv hxs]

end Novikov.WallSurgery.Odd
