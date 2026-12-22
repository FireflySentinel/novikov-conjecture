module

public import Novikov.TopologicalBordism.Thom.Contraction
public import Novikov.TopologicalBordism.TwistedRealization
public import Novikov.RealizationHomology
public import Novikov.RealizationSubcomplex
public import Novikov.FiniteOrderRealization
public import OAI.CategoryTheory.Thomason.Simplicial.RealizationCellClosure
public import OAI.Topology.HomotopyGroup.Hurewicz
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.TietzeExtension

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology Function Module
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped unitInterval Topology

namespace Novikov

open MicrobundleThomSpace

variable {B E X : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace X] {k : ℕ}
  {ξ : TopologicalMicrobundle B E (Fin k → ℝ)}

theorem isClosed_zeroSection_prodSpace (hr : IsClosed (range ξ.sectionMap)) :
    IsClosed (zeroSection (ξ.prodSpace X)) := by
  refine isClosed_zeroSection_of_isClosed_range (ξ.prodSpace X) ?_
  have e : range (ξ.prodSpace X).sectionMap = Prod.fst ⁻¹' range ξ.sectionMap := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, rfl⟩
    · rintro ⟨b, hb⟩
      exact ⟨(b, q.2), Prod.ext hb rfl⟩
  rw [e]
  exact hr.preimage continuous_fst

section GeneralPosition

variable {S F : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_small_nonvanishing {e : S → F} (he : IsClosedEmbedding e) (hF : finrank ℝ F < k)
    {O K P : Set S} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) (hP : IsCompact P)
    (hPK : P ⊆ interior K) (v : O → Fin k → ℝ) (hv : Continuous v) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : C(S, Fin k → ℝ), (∀ s ∉ K, u s = 0) ∧ (∀ s, ‖u s‖ < ε) ∧
      ∀ s (h : s ∈ O), s ∈ P → v ⟨s, h⟩ + u s ≠ 0 := by
  classical
  obtain ⟨K', hK', hKK', hK'O⟩ := exists_compact_between hK hO hKO
  obtain ⟨φ, hφ1, hφ0, -, hφI⟩ := exists_continuous_one_zero_of_isCompact hP
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hPK)
  obtain ⟨ψ, hψ1, hψ0, -, -⟩ := exists_continuous_one_zero_of_isCompact hK
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKK')
  let V : S → Fin k → ℝ := fun s => if h : s ∈ O then ψ s • v ⟨s, h⟩ else 0
  have hV : Continuous V := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    by_cases hs : s ∈ O
    · refine ContinuousOn.continuousAt (s := O) ?_ (hO.mem_nhds hs)
      rw [continuousOn_iff_continuous_domRestrict]
      have h : O.domRestrict V = fun y : O => ψ y.1 • v y := funext fun y => dite_eq_left y.2
      rw [h]
      exact (ψ.continuous.comp continuous_subtype_val).smul hv
    · have h : V =ᶠ[𝓝 s] fun _ => 0 := by
        refine Filter.eventuallyEq_of_mem (hK'.isClosed.isOpen_compl.mem_nhds
          fun h => hs (hK'O h)) fun y hy => ?_
        by_cases hyO : y ∈ O
        · have : ψ y = 0 := hψ0 fun h => hy (interior_subset h)
          exact (dite_eq_left hyO).trans (by rw [this, zero_smul])
        · exact dite_eq_right hyO
      exact continuousAt_const.congr h.symm
  obtain ⟨W, hW⟩ := ContinuousMap.exists_extension he ⟨V, hV⟩
  have hW' (s : S) : W (e s) = V s := DFunLike.congr_fun hW s
  have hε3 : (0 : ℝ) < ε / 3 := by positivity
  obtain ⟨h, hh, happ, -⟩ := W.continuous.exists_contDiff_approx (1 : ℕ∞) (ε := fun _ => ε / 3)
    continuous_const fun _ => hε3
  have hdense : Dense (range h)ᶜ := by
    refine Differentiable.dense_compl_range_of_finrank_lt_finrank
      (hh.differentiable (by simp)) ?_
    rwa [finrank_fin_fun]
  obtain ⟨w, hw, hwr⟩ := hdense.exists_dist_lt 0 hε3
  rw [dist_zero_left] at hwr
  let g : S → Fin k → ℝ := fun s => h (e s) - w
  have hg : Continuous g := (hh.continuous.comp he.continuous).sub continuous_const
  refine ⟨⟨fun s => φ s • (g s - V s), φ.continuous.smul (hg.sub hV)⟩, fun s hs => ?_,
    fun s => ?_, fun s hsO hsP => ?_⟩
  · have : φ s = 0 := hφ0 fun h => hs (interior_subset h)
    change φ s • (g s - V s) = 0
    rw [this, zero_smul]
  · change ‖φ s • (g s - V s)‖ < ε
    have h1 : ‖g s - V s‖ < ε := by
      have h2 : ‖h (e s) - V s‖ < ε / 3 := by
        rw [← dist_eq_norm, ← hW']
        exact happ (e s)
      have h3 : g s - V s = (h (e s) - V s) - w := sub_right_comm _ _ _
      rw [h3]
      exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
    rw [norm_smul, Real.norm_of_nonneg (hφI s).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hφI s).2) h1
  · have h1 : φ s = 1 := hφ1 hsP
    have h2 : ψ s = 1 := hψ1 (interior_subset (hPK hsP))
    have h3 : V s = v ⟨s, hsO⟩ := by
      exact (dite_eq_left hsO).trans (by rw [h2, one_smul])
    change v ⟨s, hsO⟩ + φ s • (g s - V s) ≠ 0
    rw [h1, one_smul, h3, add_sub_cancel]
    intro h0
    exact hw ⟨e s, sub_eq_zero.mp h0⟩

theorem exists_push_piece (hr : IsClosed (range ξ.sectionMap)) {e : S → F}
    (he : IsClosedEmbedding e) (hF : finrank ℝ F < k)
    (j : RadialChart ξ.projection ξ.sectionMap k) (d : C(S, MicrobundleThomSpace (ξ.prodSpace X)))
    {P Q : Set S} (hP : IsCompact P) (hQ : IsCompact Q)
    (hPj : ∀ s ∈ P, ∃ q, d s = of (ξ.prodSpace X) q ∧ ξ.projection q.1 ∈ j.base)
    (hQz : ∀ s ∈ Q, d s ∉ zeroSection (ξ.prodSpace X)) :
    ∃ d' : C(S, MicrobundleThomSpace (ξ.prodSpace X)),
      Nonempty (d.HomotopyRel d' (d ⁻¹' {infinity (ξ.prodSpace X)})) ∧
      (∀ s q, d s = of (ξ.prodSpace X) q →
        ∃ q', d' s = of (ξ.prodSpace X) q' ∧ ξ.projection q'.1 = ξ.projection q.1) ∧
      ∀ s ∈ P ∪ Q, d' s ∉ zeroSection (ξ.prodSpace X) := by
  classical
  let η := ξ.prodSpace X
  let W : Set (E × X) := {q | ξ.projection q.1 ∈ j.base}
  have hW : IsOpen W := j.isOpen_base.preimage (ξ.projection.continuous.comp continuous_fst)
  let O : Set S := d ⁻¹' (of η '' W)
  have hO : IsOpen O := ((isOpenEmbedding_of η).isOpenMap _ hW).preimage d.continuous
  have hPO : P ⊆ O := fun s hs => by
    obtain ⟨q, hq, hqb⟩ := hPj s hs
    exact ⟨q, hqb, hq.symm⟩
  let em := (isOpenEmbedding_of η).isEmbedding.toHomeomorph
  have hrange (y : O) : d y.1 ∈ range (of η) := by
    obtain ⟨q, -, hq⟩ := y.2
    exact ⟨q, hq⟩
  let q : O → E × X := fun y => em.symm ⟨d y.1, hrange y⟩
  have hq : Continuous q := em.symm.continuous.comp
    ((d.continuous.comp continuous_subtype_val).subtype_mk _)
  have hqd (y : O) : of η (q y) = d y.1 := congrArg Subtype.val (em.apply_symm_apply ⟨_, hrange y⟩)
  have hqW (y : O) : ξ.projection (q y).1 ∈ j.base := by
    obtain ⟨p, hp, hpe⟩ := y.2
    have h : q y = p := (isOpenEmbedding_of η).injective ((hqd y).trans hpe.symm)
    rw [h]
    exact hp
  let v : O → Fin k → ℝ := fun y => j.coordinate (q y).1 (hqW y)
  let b : O → j.base := fun y => ⟨ξ.projection (q y).1, hqW y⟩
  have hb : Continuous b :=
    (ξ.projection.continuous.comp (continuous_fst.comp hq)).subtype_mk _
  have hv : Continuous v := by
    have h : Continuous fun y : O => j.equiv ⟨(q y).1, hqW y⟩ :=
      j.equiv.continuous.comp ((continuous_fst.comp hq).subtype_mk _)
    exact continuous_snd.comp h
  let moved : (Fin k → ℝ) × O → MicrobundleThomSpace η := fun p =>
    of η ((j.equiv.symm (b p.2, v p.2 + p.1)).1, (q p.2).2)
  have hmoved : Continuous moved := by
    refine (isOpenEmbedding_of η).continuous.comp (Continuous.prodMk ?_
      (continuous_snd.comp (hq.comp continuous_snd)))
    exact continuous_subtype_val.comp (j.equiv.symm.continuous.comp
      ((hb.comp continuous_snd).prodMk ((hv.comp continuous_snd).add continuous_fst)))
  have hmoved0 (y : O) : moved (0, y) = d y.1 := by
    have h : (j.equiv.symm (b y, v y + 0)).1 = (q y).1 := by
      rw [add_zero]
      exact j.symm_coordinate (q y).1 (hqW y)
    change of η ((j.equiv.symm (b y, v y + 0)).1, (q y).2) = d y.1
    rw [h]
    exact hqd y
  obtain ⟨K, hKc, hPK, hKO⟩ := exists_compact_between hP hO hPO
  have hZ : IsClosed (zeroSection η) := isClosed_zeroSection_prodSpace hr
  have htube : ∃ ε > (0 : ℝ), ∀ (w : Fin k → ℝ), ‖w‖ < ε → ∀ y : O, y.1 ∈ Q → y.1 ∈ K →
      moved (w, y) ∉ zeroSection η := by
    let T : Set O := Subtype.val ⁻¹' (Q ∩ K)
    have hT : IsCompact T := by
      refine IsEmbedding.subtypeVal.isCompact_iff.mpr ?_
      rw [Subtype.image_preimage_val, inter_eq_right.mpr (inter_subset_right.trans hKO)]
      exact hQ.inter hKc
    have hsub : ({0} : Set (Fin k → ℝ)) ×ˢ T ⊆ moved ⁻¹' (zeroSection η)ᶜ := by
      rintro ⟨w, y⟩ ⟨hw, hy⟩
      have h0 : w = 0 := hw
      subst h0
      change moved (0, y) ∉ zeroSection η
      rw [hmoved0]
      exact hQz _ hy.1
    obtain ⟨U, V, hU, -, h0U, hTV, hUV⟩ := generalized_tube_lemma isCompact_singleton hT
      (hZ.isOpen_compl.preimage hmoved) hsub
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 (h0U rfl)
    refine ⟨ε, hε, fun w hw y hyQ hyK => hUV ⟨hball ?_, hTV ⟨hyQ, hyK⟩⟩⟩
    rwa [Metric.mem_ball, dist_zero_right]
  obtain ⟨ε, hε, htube⟩ := htube
  obtain ⟨u, huK, huε, huP⟩ := exists_small_nonvanishing he hF hO hKc hKO hP hPK v hv hε
  let H : I × S → MicrobundleThomSpace η := fun p =>
    if h : p.2 ∈ O then moved ((p.1 : ℝ) • u p.2, ⟨p.2, h⟩) else d p.2
  have hHout (t : I) (s : S) (hs : s ∉ K) : H (t, s) = d s := by
    by_cases h : s ∈ O
    · have h1 : (t : ℝ) • u s = 0 := by rw [huK s hs, smul_zero]
      change (if h : s ∈ O then moved ((t : ℝ) • u s, ⟨s, h⟩) else d s) = d s
      rw [dite_eq_left h, h1]
      exact hmoved0 ⟨s, h⟩
    · exact dite_eq_right h
  have hH : Continuous H := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p.2 ∈ O
    · refine ContinuousOn.continuousAt (s := Prod.snd ⁻¹' O) ?_
        ((hO.preimage continuous_snd).mem_nhds hp)
      rw [continuousOn_iff_continuous_domRestrict]
      let y : (Prod.snd ⁻¹' O : Set (I × S)) → O := fun z => ⟨z.1.2, z.2⟩
      have hy : Continuous y := (continuous_snd.comp continuous_subtype_val).subtype_mk _
      have h : (Prod.snd ⁻¹' O).domRestrict H =
          fun z => moved ((z.1.1 : ℝ) • u z.1.2, y z) := funext fun z => dite_eq_left z.2
      rw [h]
      exact hmoved.comp (((continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val)).smul (u.continuous.comp (continuous_snd.comp
          continuous_subtype_val))).prodMk hy)
    · have h : H =ᶠ[𝓝 p] fun z => d z.2 := by
        refine Filter.eventuallyEq_of_mem ((hKc.isClosed.isOpen_compl.preimage
          continuous_snd).mem_nhds fun h => hp (hKO h)) fun z hz => ?_
        exact hHout z.1 z.2 hz
      exact (d.continuous.comp continuous_snd).continuousAt.congr h.symm
  have hH0 (s : S) : H (0, s) = d s := by
    by_cases h : s ∈ O
    · have h1 : ((0 : I) : ℝ) • u s = 0 := zero_smul ℝ _
      change (if h : s ∈ O then moved (((0 : I) : ℝ) • u s, ⟨s, h⟩) else d s) = d s
      rw [dite_eq_left h, h1]
      exact hmoved0 ⟨s, h⟩
    · exact dite_eq_right h
  let d' : C(S, MicrobundleThomSpace η) :=
    ⟨fun s => H (1, s), hH.comp (continuous_const.prodMk continuous_id)⟩
  have hd'O (s : S) (h : s ∈ O) : d' s = moved (u s, ⟨s, h⟩) := by
    have h1 : ((1 : I) : ℝ) • u s = u s := one_smul ℝ _
    change (if h : s ∈ O then moved (((1 : I) : ℝ) • u s, ⟨s, h⟩) else d s) = _
    rw [dite_eq_left h, h1]
  refine ⟨d', ⟨{ toFun := H, continuous_toFun := hH, map_zero_left := hH0,
                  map_one_left := fun _ => rfl, prop' := ?_ }⟩, fun s p hp => ?_, fun s hs => ?_⟩
  · intro t s hs
    have h : s ∉ O := by
      rintro ⟨w, -, hw⟩
      have h1 : d s = infinity η := hs
      rw [h1] at hw
      exact Option.some_ne_none w hw
    exact dite_eq_right h
  · by_cases h : s ∈ O
    · have e₁ : q ⟨s, h⟩ = p := (isOpenEmbedding_of η).injective ((hqd ⟨s, h⟩).trans hp)
      refine ⟨_, hd'O s h, ?_⟩
      change ξ.projection (j.equiv.symm (b ⟨s, h⟩, v ⟨s, h⟩ + u s)).1 = ξ.projection p.1
      rw [j.projection_symm]
      change ξ.projection (q ⟨s, h⟩).1 = _
      rw [e₁]
    · exact ⟨p, (dite_eq_right h).trans hp, rfl⟩
  · by_cases h : s ∈ O
    · rw [hd'O s h]
      by_cases hsP : s ∈ P
      · rintro ⟨c, hc⟩
        have h1 := (isOpenEmbedding_of η).injective hc
        have h2 : ξ.sectionMap c.1 = (j.equiv.symm (b ⟨s, h⟩, v ⟨s, h⟩ + u s)).1 :=
          congrArg Prod.fst h1
        have h3 : c.1 = (b ⟨s, h⟩).1 := by
          have := congrArg ξ.projection h2
          rwa [ξ.projection_section, j.projection_symm] at this
        obtain ⟨hz, hz0⟩ := j.zero (b ⟨s, h⟩)
        have h4 : (⟨ξ.sectionMap (b ⟨s, h⟩).1, hz⟩ : ξ.projection ⁻¹' j.base) =
            j.equiv.symm (b ⟨s, h⟩, v ⟨s, h⟩ + u s) :=
          Subtype.ext ((congrArg ξ.sectionMap h3).symm.trans h2)
        rw [h4, j.equiv.apply_symm_apply] at hz0
        exact huP s h hsP (Prod.mk.inj hz0).2
      · have hsQ : s ∈ Q := hs.resolve_left hsP
        by_cases hsK : s ∈ K
        · exact htube (u s) (huε s) ⟨s, h⟩ hsQ hsK
        · have h1 : moved (u s, ⟨s, h⟩) = d s := by
            rw [huK s hsK]
            exact hmoved0 ⟨s, h⟩
          rw [h1]
          exact hQz s hsQ
    · have h1 : d' s = d s := dite_eq_right h
      rw [h1]
      exact hQz s (hs.resolve_left fun hsP => h (hPO hsP))

theorem exists_homotopy_avoiding_zeroSection (hr : IsClosed (range ξ.sectionMap))
    (hξ : ∀ b, ∃ j : RadialChart ξ.projection ξ.sectionMap k, b ∈ j.base) {e : S → F}
    (he : IsClosedEmbedding e) (hF : finrank ℝ F < k)
    (c : C(S, MicrobundleThomSpace (ξ.prodSpace X))) :
    ∃ d : C(S, MicrobundleThomSpace (ξ.prodSpace X)),
      Nonempty (c.HomotopyRel d (c ⁻¹' {infinity (ξ.prodSpace X)})) ∧
      ∀ s, d s ∉ zeroSection (ξ.prodSpace X) := by
  classical
  let η := ξ.prodSpace X
  let Z : Set S := c ⁻¹' zeroSection η
  have hZc : IsCompact Z :=
    ((isClosed_zeroSection_prodSpace hr).preimage c.continuous).isCompact
  have hlocal (s : S) (hs : s ∈ Z) : ∃ j : RadialChart ξ.projection ξ.sectionMap k,
      ∃ P : Set S, IsCompact P ∧ s ∈ interior P ∧
        ∀ y ∈ P, ∃ q, c y = of η q ∧ ξ.projection q.1 ∈ j.base := by
    obtain ⟨p, hp⟩ := hs
    obtain ⟨j, hj⟩ := hξ p.1
    have hW : IsOpen {q : E × X | ξ.projection q.1 ∈ j.base} :=
      j.isOpen_base.preimage (ξ.projection.continuous.comp continuous_fst)
    have hsO : s ∈ c ⁻¹' (of η '' {q : E × X | ξ.projection q.1 ∈ j.base}) := by
      refine ⟨(ξ.sectionMap p.1, p.2), ?_, hp⟩
      change ξ.projection (ξ.sectionMap p.1) ∈ j.base
      rwa [ξ.projection_section]
    obtain ⟨P, hPc, hsP, hPO⟩ := exists_compact_between isCompact_singleton
      (((isOpenEmbedding_of η).isOpenMap _ hW).preimage c.continuous) (singleton_subset_iff.mpr hsO)
    refine ⟨j, P, hPc, hsP rfl, fun y hy => ?_⟩
    obtain ⟨q, hq, hqy⟩ := hPO hy
    exact ⟨q, hqy.symm, hq⟩
  choose j P hPc hsP hPj using hlocal
  obtain ⟨t, ht⟩ := hZc.elim_finite_subcover (fun s : Z => interior (P s.1 s.2))
    (fun _ => isOpen_interior) fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, hsP s hs⟩
  let Q : Set S := (⋃ s ∈ t, interior (P s.1 s.2))ᶜ
  have hQc : IsCompact Q :=
    (isOpen_biUnion fun _ _ => isOpen_interior).isClosed_compl.isCompact
  have hstep (l : Finset Z) : ∃ d : C(S, MicrobundleThomSpace η),
      Nonempty (c.HomotopyRel d (c ⁻¹' {infinity η})) ∧
      (∀ s q, c s = of η q → ∃ q', d s = of η q' ∧ ξ.projection q'.1 = ξ.projection q.1) ∧
      ∀ s ∈ Q ∪ ⋃ z ∈ l, P z.1 z.2, d s ∉ zeroSection η := by
    induction l using Finset.induction_on with
    | empty =>
      refine ⟨c, ⟨ContinuousMap.HomotopyRel.refl c _⟩, fun s q h => ⟨q, h, rfl⟩, fun s hs h => ?_⟩
      have hsQ : s ∈ Q := by simpa using hs
      exact hsQ (ht h)
    | insert z l _ ih =>
      obtain ⟨d, ⟨G⟩, hbase, hav⟩ := ih
      have hQ' : IsCompact (Q ∪ ⋃ z ∈ l, P z.1 z.2) :=
        hQc.union (l.isCompact_biUnion fun z _ => hPc z.1 z.2)
      obtain ⟨d', ⟨G'⟩, hbase', hav'⟩ := exists_push_piece hr he hF (j z.1 z.2) d (hPc z.1 z.2) hQ'
        (fun s hs => by
          obtain ⟨q, hq, hqj⟩ := hPj z.1 z.2 s hs
          obtain ⟨q', hq', e'⟩ := hbase s q hq
          exact ⟨q', hq', e' ▸ hqj⟩) hav
      have hinf (s : S) (hs : s ∈ c ⁻¹' {infinity η}) : d s = infinity η :=
        (G.eq_snd 0 hs).symm.trans ((G.eq_fst 0 hs).trans hs)
      let G'' : d.HomotopyRel d' (c ⁻¹' {infinity η}) :=
        { toHomotopy := G'.toHomotopy
          prop' := fun a s hs => G'.prop a s (hinf s hs) }
      refine ⟨d', ⟨G.trans G''⟩, fun s q h => ?_, fun s hs => ?_⟩
      · obtain ⟨q', hq', e'⟩ := hbase s q h
        obtain ⟨q'', hq'', e''⟩ := hbase' s q' hq'
        exact ⟨q'', hq'', e''.trans e'⟩
      · refine hav' s ?_
        rw [Finset.set_biUnion_insert] at hs
        rcases hs with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  obtain ⟨d, hd, -, hav⟩ := hstep t
  refine ⟨d, hd, fun s => hav s ?_⟩
  by_cases h : s ∈ ⋃ z ∈ t, interior (P z.1 z.2)
  · exact Or.inr (iUnion₂_mono (fun _ _ => interior_subset) h)
  · exact Or.inl h

end GeneralPosition

def RadialChart.restrict (j : RadialChart ξ.projection ξ.sectionMap k) (K : Set B) :
    RadialChart (thomRestrictProjection ξ K) (thomRestrictSection ξ K) k where
  base := Subtype.val ⁻¹' j.base
  isOpen_base := j.isOpen_base.preimage continuous_subtype_val
  equiv :=
    { toFun := fun z => (⟨thomRestrictProjection ξ K z.1, z.2⟩, j.coordinate z.1.1 z.2)
      invFun := fun p =>
        ⟨⟨(j.equiv.symm (⟨p.1.1.1, p.1.2⟩, p.2)).1, by
            change ξ.projection _ ∈ K
            rw [j.projection_symm]
            exact p.1.1.2⟩, by
          change ξ.projection _ ∈ j.base
          rw [j.projection_symm]
          exact p.1.2⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (j.symm_coordinate z.1.1 z.2))
      right_inv := fun p => by
        refine Prod.ext (Subtype.ext (Subtype.ext (j.projection_symm _ _))) ?_
        exact j.coordinate_symm _ _ _
      continuous_toFun := by
        refine Continuous.prodMk ((continuous_thomRestrictProjection.comp
          continuous_subtype_val).subtype_mk _) ?_
        have h : Continuous fun z : thomRestrictProjection ξ K ⁻¹' (Subtype.val ⁻¹' j.base) =>
            j.equiv ⟨z.1.1, z.2⟩ :=
          j.equiv.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
        exact continuous_snd.comp h
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
          (j.equiv.symm.continuous.comp (Continuous.prodMk ?_ continuous_snd))) _) _
        exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _ }
  projection _ := rfl
  zero b := by
    obtain ⟨h, e⟩ := j.zero ⟨b.1.1, b.2⟩
    have hb : thomRestrictProjection ξ K (thomRestrictSection ξ K b.1) = b.1 :=
      Subtype.ext (ξ.projection_section _)
    refine ⟨show thomRestrictProjection ξ K (thomRestrictSection ξ K b.1) ∈ Subtype.val ⁻¹' j.base by
      rw [hb]
      exact b.2, Prod.ext (Subtype.ext hb) ?_⟩
    have h₂ := congrArg Prod.snd e
    exact h₂

theorem exists_radialAtlas (hξ : ∀ b, ∃ j : RadialChart ξ.projection ξ.sectionMap k, b ∈ j.base)
    (K : Set B) [CompactSpace K] [T2Space K] :
    ∃ m, Nonempty (RadialAtlas (thomRestrictProjection ξ K) (thomRestrictSection ξ K) k m) := by
  choose j hj using hξ
  obtain ⟨t, ht⟩ := (isCompact_univ (X := K)).elim_finite_subcover
    (fun b : K => ((j b.1).restrict K).base) (fun b => ((j b.1).restrict K).isOpen_base)
    fun b _ => mem_iUnion.mpr ⟨b, hj b.1⟩
  let n := t.card
  let pt : Fin n → K := fun i => (t.equivFin.symm i).1
  let U : Fin n → Set K := fun i => ((j (pt i).1).restrict K).base
  have hU : univ ⊆ ⋃ i, U i := fun b hb => by
    obtain ⟨a, ha, h⟩ := mem_iUnion₂.mp (ht hb)
    refine mem_iUnion.mpr ⟨t.equivFin ⟨a, ha⟩, ?_⟩
    have e : pt (t.equivFin ⟨a, ha⟩) = a := by
      change (t.equivFin.symm (t.equivFin ⟨a, ha⟩)).1 = a
      rw [Equiv.symm_apply_apply]
    change b ∈ ((j (pt (t.equivFin ⟨a, ha⟩)).1).restrict K).base
    rw [e]
    exact h
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U
    (fun i => ((j (pt i).1).restrict K).isOpen_base) hU
  refine ⟨n, ⟨{ chart := fun i => (j (pt i).1).restrict K
                weight := fun i => f i
                support := fun i => tsupport (f i)
                isCompact_support := fun i => (isClosed_tsupport _).isCompact
                support_subset := hf
                weight_nonneg := f.nonneg
                weight_zero := fun i b hb => image_eq_zero_of_notMem_tsupport hb
                weight_large := fun b => ?_ }⟩⟩
  have hsum : ∑ i, f i b = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (mem_univ b)
  by_contra h
  push Not at h
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    obtain ⟨i, -⟩ := mem_iUnion.mp (hU (mem_univ b))
    exact ⟨i, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun i _ => h i
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at hlt
  exact absurd hlt (not_lt.mpr (div_self_le_one _))

theorem exists_nullhomotopy_of_avoids [CompactSpace X] [T2Space X]
    (hξ : ∀ b, ∃ j : RadialChart ξ.projection ξ.sectionMap k, b ∈ j.base)
    (K : Set B) (hK : IsClosed K) (hKc : IsCompact K) [T2Space K] {S : Type*} [TopologicalSpace S]
    [CompactSpace S] (c : C(S, MicrobundleThomSpace (ξ.prodSpace X)))
    (hcK : ∀ s (q : E × X), c s = of (ξ.prodSpace X) q → ξ.projection q.1 ∈ K)
    (hc : ∀ s, c s ∉ zeroSection (ξ.prodSpace X)) :
    ∃ H : C(I × S, MicrobundleThomSpace (ξ.prodSpace X)), (∀ s, H (0, s) = c s) ∧
      (∀ s, H (1, s) = infinity (ξ.prodSpace X)) ∧
      (∀ t s, c s = infinity (ξ.prodSpace X) → H (t, s) = infinity (ξ.prodSpace X)) ∧
      ∀ t s, H (t, s) ∉ zeroSection (ξ.prodSpace X) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  obtain ⟨m, ⟨R⟩⟩ := exists_radialAtlas hξ K
  exact R.exists_nullhomotopy hK hKc c hcK fun s z x h hz => by
    refine hc s ⟨((thomRestrictProjection ξ K z).1, x), ?_⟩
    rw [h]
    exact congrArg (fun y : E => of (ξ.prodSpace X) (y, x)) (congrArg Subtype.val hz).symm

def ThomContractible {B E : Type} [TopologicalSpace B] [TopologicalSpace E] {k : ℕ}
    (ξ : TopologicalMicrobundle B E (Fin k → ℝ)) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [CompactSpace S]
    (c : C(S, MicrobundleThomSpace (ξ.prodSpace X))),
    (∀ s, c s ∉ zeroSection (ξ.prodSpace X)) →
    ∃ H : C(I × S, MicrobundleThomSpace (ξ.prodSpace X)), (∀ s, H (0, s) = c s) ∧
      (∀ s, H (1, s) = infinity (ξ.prodSpace X)) ∧
      (∀ t s, c s = infinity (ξ.prodSpace X) → H (t, s) = infinity (ξ.prodSpace X)) ∧
      ∀ t s, H (t, s) ∉ zeroSection (ξ.prodSpace X)

theorem thomContractible_of_compact [CompactSpace B] [T2Space B] [CompactSpace X] [T2Space X]
    (hξ : ∀ b, ∃ j : RadialChart ξ.projection ξ.sectionMap k, b ∈ j.base) :
    ThomContractible ξ X := fun _ _ _ c hc =>
  have : CompactSpace (univ : Set B) := isCompact_iff_compactSpace.mp isCompact_univ
  exists_nullhomotopy_of_avoids hξ univ isClosed_univ isCompact_univ c (fun _ _ _ => mem_univ _) hc

theorem vanishes_thomSpace (hr : IsClosed (range ξ.sectionMap))
    (hξ : ∀ b, ∃ j : RadialChart ξ.projection ξ.sectionMap k, b ∈ j.base)
    (hc : ThomContractible ξ X) (n : ℕ) (hn : n < k) :
    Hurewicz.Vanishes (infinity (ξ.prodSpace X)) n := by
  intro f
  let p : Simplex n → Fin n → ℝ := fun s i => (s : Fin (n + 1) → ℝ) i.succ
  have hp : Continuous p := continuous_pi fun i =>
    (continuous_apply i.succ).comp continuous_subtype_val
  have hinj : Function.Injective p := by
    intro s t h
    have hs : ∑ i, (s : Fin (n + 1) → ℝ) i = 1 := s.2.2
    have ht : ∑ i, (t : Fin (n + 1) → ℝ) i = 1 := t.2.2
    rw [Fin.sum_univ_succ] at hs ht
    have h' (i : Fin n) : (s : Fin (n + 1) → ℝ) i.succ = (t : Fin (n + 1) → ℝ) i.succ := congrFun h i
    refine Subtype.ext (funext fun i => ?_)
    refine Fin.cases ?_ h' i
    rw [Finset.sum_congr rfl fun i _ => h' i] at hs
    exact add_right_cancel (hs.trans ht.symm)
  have hF : finrank ℝ (Fin n → ℝ) < k := by rwa [finrank_fin_fun]
  obtain ⟨d, ⟨G⟩, hd⟩ := exists_homotopy_avoiding_zeroSection hr hξ (hp.isClosedEmbedding hinj)
    hF f.simplex
  have hinf (s : Simplex n) (hs : f.simplex s = infinity (ξ.prodSpace X)) :
      d s = infinity (ξ.prodSpace X) :=
    (G.eq_snd 0 hs).symm.trans ((G.eq_fst 0 hs).trans hs)
  obtain ⟨H, h0, h1, hrel, -⟩ := hc (Simplex n) d hd
  let G' : d.HomotopyRel (ContinuousMap.const (Simplex n) (infinity (ξ.prodSpace X)))
      (f.simplex ⁻¹' {infinity (ξ.prodSpace X)}) :=
    { toFun := H
      continuous_toFun := H.continuous
      map_zero_left := h0
      map_one_left := h1
      prop' := fun t s hs => (hrel t s (hinf s hs)).trans (hinf s hs).symm }
  exact ⟨{ toHomotopy := (G.trans G').toHomotopy
           prop' := fun t s hs => (G.trans G').prop t s (f.boundary_eq s hs) }⟩

section Realization

variable {T : SSet.{0}}

theorem isClosed_of_subset_range_normalLabel_injective {ι : Type} (b : ι → RealizationModel T)
    (hb : Function.Injective fun i => realizationNormalLabel T (b i)) {D : Set (RealizationModel T)}
    (hD : D ⊆ range b) : IsClosed D := by
  have hq : IsQuotientMap (fun r : RealizationRaw T =>
      (Quot.mk (RealizationRelation T) r : RealizationModel T)) := isQuotientMap_quot_mk
  refine hq.isClosed_preimage.mp ?_
  change IsClosed ((fun r : Σ n : SimplexCategory, Σ _ : T.obj (op n), SimplexWeight n =>
    (Quot.mk (RealizationRelation T) r : RealizationModel T)) ⁻¹' D)
  refine isClosed_sigma_iff.mpr fun n => isClosed_sigma_iff.mpr fun x => ?_
  have hE : (D ∩ range (realizationModelMk T n x)).Finite := by
    have hinj : InjOn (realizationNormalLabel T) (D ∩ range (realizationModelMk T n x)) := by
      intro y hy z hz h
      obtain ⟨i, rfl⟩ := hD hy.1
      obtain ⟨l, rfl⟩ := hD hz.1
      exact congrArg b (hb h)
    refine Finite.of_finite_image ((realizationModelSimplex_normalLabels_finite T n x).subset ?_) hinj
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨u, rfl⟩ := hy.2
    exact ⟨u, rfl⟩
  have he : (realizationModelMk T n x) ⁻¹' D =
      ⋃ z ∈ D ∩ range (realizationModelMk T n x), (realizationModelMk T n x) ⁻¹' {z} := by
    ext u
    constructor
    · exact fun h => mem_iUnion₂.mpr ⟨_, ⟨h, u, rfl⟩, rfl⟩
    · intro h
      obtain ⟨z, hz, e⟩ := mem_iUnion₂.mp h
      change realizationModelMk T n x u ∈ D
      rw [show realizationModelMk T n x u = z from e]
      exact hz.1
  change IsClosed ((realizationModelMk T n x) ⁻¹' D)
  rw [he]
  exact hE.isClosed_biUnion fun z _ => realizationModelSimplex_closedFibers T n x z

variable {ξ : TopologicalMicrobundle (RealizationModel T) E (Fin k → ℝ)}

theorem t1Space_total_of_radialChart
    (hξ : ∀ b, ∃ j : RadialChart ξ.projection ξ.sectionMap k, b ∈ j.base) : T1Space E := by
  have := realizationModel_t1Space T
  refine ⟨fun z => isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun y hy => ?_)⟩
  obtain ⟨j, hj⟩ := hξ (ξ.projection y)
  have hopen : IsOpen (ξ.projection ⁻¹' j.base) := j.isOpen_base.preimage ξ.projection.continuous
  by_cases hz : z ∈ ξ.projection ⁻¹' j.base
  · have : T1Space (ξ.projection ⁻¹' j.base) := j.equiv.symm.t1Space
    refine ⟨Subtype.val '' ({⟨z, hz⟩}ᶜ : Set (ξ.projection ⁻¹' j.base)), ?_,
      hopen.isOpenMap_subtype_val _ isOpen_compl_singleton, ⟨y, hj⟩, fun h => ?_, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩ h
      exact hw (Subtype.ext h)
    · exact hy (congrArg Subtype.val h)
  · exact ⟨_, fun w hw h => hz (show z ∈ ξ.projection ⁻¹' j.base from h ▸ hw), hopen, hj⟩

theorem exists_finite_subcomplex_thomImage [T1Space X]
    (hξ : ∀ b, ∃ j : RadialChart ξ.projection ξ.sectionMap k, b ∈ j.base) {S : Type*}
    [TopologicalSpace S] [CompactSpace S] (c : C(S, MicrobundleThomSpace (ξ.prodSpace X))) :
    ∃ A : T.Subcomplex, SSet.Finite A ∧ ∀ s (q : E × X), c s = of (ξ.prodSpace X) q →
      ξ.projection q.1 ∈ range (realizationModelMap A.ι) := by
  have := realizationModel_t1Space T
  have := t1Space_total_of_radialChart hξ
  let η := ξ.prodSpace X
  let I₀ := {p : S × (E × X) // c p.1 = of η p.2}
  let lab : I₀ → SimplexLabel T := fun p => realizationNormalLabel T (ξ.projection p.1.2.1)
  have hfin : (range lab).Finite := by
    have hch (l : range lab) : ∃ p : I₀, lab p = l.1 := l.2
    choose p hp using hch
    let b : range lab → RealizationModel T := fun l => ξ.projection (p l).1.2.1
    have hbinj : Function.Injective fun l => realizationNormalLabel T (b l) := fun l l' h =>
      Subtype.ext ((hp l).symm.trans (h.trans (hp l')))
    have hbcl (D : Set (RealizationModel T)) (hD : D ⊆ range b) : IsClosed D :=
      isClosed_of_subset_range_normalLabel_injective b hbinj hD
    let q : range lab → E × X := fun l => (p l).1.2
    have hqcl (D : Set (E × X)) (hD : D ⊆ range q) : IsClosed D := by
      refine isClosed_of_closure_subset fun y hy => ?_
      have hyb : ξ.projection y.1 ∈ (fun w => ξ.projection w.1) '' D := by
        have hcl : IsClosed ((fun w : E × X => ξ.projection w.1) '' D) := by
          refine hbcl _ ?_
          rintro _ ⟨w, hw, rfl⟩
          obtain ⟨l, rfl⟩ := hD hw
          exact ⟨l, rfl⟩
        have h : ξ.projection y.1 ∈ closure ((fun w : E × X => ξ.projection w.1) '' D) :=
          image_closure_subset_closure_image (s := D)
            (ξ.projection.continuous.comp continuous_fst) (mem_image_of_mem _ hy)
        rwa [hcl.closure_eq] at h
      obtain ⟨w, hw, e⟩ := hyb
      obtain ⟨l, rfl⟩ := hD hw
      let V : Set (RealizationModel T) := (range b \ {b l})ᶜ
      have hV : IsOpen V := (hbcl _ sdiff_subset).isOpen_compl
      have hyV : ξ.projection y.1 ∈ V := by
        rw [← e]
        exact fun h => h.2 rfl
      have h1 : y ∈ closure ({q l} : Set (E × X)) := by
        refine mem_closure_iff.mpr fun W hW hyW => ?_
        obtain ⟨w, ⟨hwW, hwV⟩, hwD⟩ := mem_closure_iff.mp hy _
          (hW.inter (hV.preimage (ξ.projection.continuous.comp continuous_fst))) ⟨hyW, hyV⟩
        obtain ⟨m, rfl⟩ := hD hwD
        have hm : b m = b l := by
          by_contra h
          exact hwV ⟨mem_range_self m, h⟩
        have hml : m = l := hbinj (congrArg (realizationNormalLabel T) hm)
        exact ⟨q l, hml ▸ hwW, rfl⟩
      rw [closure_singleton] at h1
      rw [show y = q l from h1]
      exact hw
    have hproper : ProperOver η (range q) := by
      refine (IsClosedEmbedding.of_continuous_injective_isClosedMap
        (continuous_restrict_projection η (range q)) ?_ fun C hC => ?_).isProperMap
      · rintro ⟨_, l, rfl⟩ ⟨_, m, rfl⟩ h
        have hm : b l = b m := congrArg Prod.fst h
        exact Subtype.ext (congrArg q (hbinj (congrArg (realizationNormalLabel T) hm)))
      · refine isClosed_of_closure_subset fun y hy => ?_
        have hy1 : y.1 ∈ Prod.fst '' ((range q).domRestrict η.projection '' C) := by
          have hcl : IsClosed (Prod.fst '' ((range q).domRestrict η.projection '' C)) := by
            refine hbcl _ ?_
            rintro _ ⟨_, ⟨⟨_, l, rfl⟩, -, rfl⟩, rfl⟩
            exact ⟨l, rfl⟩
          have h : y.1 ∈ closure (Prod.fst '' ((range q).domRestrict η.projection '' C)) :=
            image_closure_subset_closure_image continuous_fst (mem_image_of_mem _ hy)
          rwa [hcl.closure_eq] at h
        obtain ⟨_, ⟨⟨w, hwq⟩, hwC, rfl⟩, e⟩ := hy1
        obtain ⟨l, rfl⟩ := hwq
        let V : Set (RealizationModel T) := (range b \ {b l})ᶜ
        have hV : IsOpen V := (hbcl _ sdiff_subset).isOpen_compl
        have hyV : y.1 ∈ V := by
          rw [← e]
          exact fun h => h.2 rfl
        have h1 : y ∈ closure ({η.projection (q l)} : Set (RealizationModel T × X)) := by
          refine mem_closure_iff.mpr fun W hW hyW => ?_
          obtain ⟨w, ⟨hwW, hwV⟩, ⟨_, m, rfl⟩, -, rfl⟩ := mem_closure_iff.mp hy _
            (hW.inter (hV.preimage continuous_fst)) ⟨hyW, hyV⟩
          have hm : b m = b l := by
            by_contra h
            exact hwV ⟨mem_range_self m, h⟩
          have hml : m = l := hbinj (congrArg (realizationNormalLabel T) hm)
          exact ⟨η.projection (q l), hml ▸ hwW, rfl⟩
        rw [closure_singleton] at h1
        exact ⟨_, hwC, (show y = η.projection (q l) from h1).symm⟩
    have hcl : IsClosed (of η '' range q) := by
      have hpre : of η ⁻¹' (of η '' range q)ᶜ = (range q)ᶜ := by
        rw [preimage_compl, preimage_image_eq _ (isOpenEmbedding_of η).injective]
      refine isOpen_compl_iff.mp ⟨?_, fun _ => ?_⟩
      · rw [hpre]
        exact (hqcl _ subset_rfl).isOpen_compl
      · rw [hpre, compl_compl]
        exact hproper
    have hsub : of η '' range q ⊆ range c := by
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact ⟨(p l).1.1, (p l).2⟩
    have hc : IsCompact (of η '' range q) :=
      (isCompact_range c.continuous).of_isClosed_subset hcl hsub
    have hqc : IsCompact (range q) := (isOpenEmbedding_of η).isEmbedding.isCompact_iff.mpr hc
    have hbc : IsCompact (range b) := by
      have h := hqc.image (ξ.projection.continuous.comp continuous_fst)
      rwa [← range_comp] at h
    have h := realizationModel_compact_normalLabels_finite T hbc
    refine h.subset fun l hl => ⟨b ⟨l, hl⟩, mem_range_self _, hp ⟨l, hl⟩⟩
  let : Finite (range lab) := hfin.to_subtype
  let simplexSubcomplex (l : SimplexLabel T) : T.Subcomplex := by
    rcases l with ⟨n, x⟩
    cases n using SimplexCategory.rec with
    | _ n => exact SSet.Subcomplex.ofSimplex x
  let A := ⨆ l : range lab, simplexSubcomplex l.1
  have hfinite (l : SimplexLabel T) : SSet.Finite (simplexSubcomplex l) := by
    rcases l with ⟨n, x⟩
    cases n using SimplexCategory.rec with
    | _ n => exact inferInstanceAs (SSet.Finite (SSet.Subcomplex.ofSimplex x))
  have hmem (l : SimplexLabel T) : l.2 ∈ (simplexSubcomplex l).obj (op l.1) := by
    rcases l with ⟨n, x⟩
    cases n using SimplexCategory.rec with
    | _ n => exact SSet.Subcomplex.mem_ofSimplex_obj x
  refine ⟨A, (SSet.finite_iSup_iff (fun l : range lab => simplexSubcomplex l.1)).mpr
    (fun l => hfinite l.1), fun s w hw => ?_⟩
  let z := ξ.projection w.1
  let r := realizationNormalForm T z
  have hl : realizationNormalLabel T z ∈ range lab := ⟨⟨(s, w), hw⟩, rfl⟩
  have hle : simplexSubcomplex (realizationNormalLabel T z) ≤ A :=
    le_iSup (fun l : range lab => simplexSubcomplex l.1) ⟨_, hl⟩
  have hm : r.2.1 ∈ A.obj (op r.1) := hle _ (hmem ⟨r.1, r.2.1⟩)
  refine ⟨realizationModelMk A r.1 ⟨r.2.1, hm⟩ r.2.2, ?_⟩
  rw [realizationModelMap_mk]
  exact realizationNormalForm_represents T z

variable [CompactSpace X] [T2Space X]

theorem exists_thomSpace_nullhomotopy_of_avoids
    (hξ : ∀ b, ∃ j : RadialChart ξ.projection ξ.sectionMap k, b ∈ j.base)
    {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (c : C(S, MicrobundleThomSpace (ξ.prodSpace X)))
    (hc : ∀ s, c s ∉ zeroSection (ξ.prodSpace X)) :
    ∃ H : C(I × S, MicrobundleThomSpace (ξ.prodSpace X)), (∀ s, H (0, s) = c s) ∧
      (∀ s, H (1, s) = infinity (ξ.prodSpace X)) ∧
      (∀ t s, c s = infinity (ξ.prodSpace X) → H (t, s) = infinity (ξ.prodSpace X)) ∧
      ∀ t s, H (t, s) ∉ zeroSection (ξ.prodSpace X) := by
  obtain ⟨A, hA, hcK⟩ := exists_finite_subcomplex_thomImage hξ c
  have hι := realizationModel_subcomplex_closedEmbedding A
  have : CompactSpace (RealizationModel (A : SSet.{0})) :=
    realizationModel_compactSpace_of_finite (A : SSet.{0})
  let K : Set (RealizationModel T) := range (realizationModelMap A.ι)
  have : T2Space (SSet.toTop.obj (A : SSet.{0})) :=
    OAI.Thomason.Construction.RealizationPrism.finite_realization_t2Space _
  have : T2Space (RealizationModel (A : SSet.{0})) :=
    (TopCat.homeoOfIso (realizationModelIso (A : SSet.{0}))).t2Space
  have : T2Space K := hι.isEmbedding.toHomeomorph.t2Space
  exact exists_nullhomotopy_of_avoids hξ K hι.isClosed_range (isCompact_range hι.continuous) c hcK hc

theorem thomContractible_of_radialChart
    (hξ : ∀ b, ∃ j : RadialChart ξ.projection ξ.sectionMap k, b ∈ j.base) :
    ThomContractible ξ X := fun _ _ _ c hc => exists_thomSpace_nullhomotopy_of_avoids hξ c hc

end Realization

theorem SimplicialTwist.exists_radialChart {T : SSet.{0}} (τ : SimplicialTwist T k)
    (h : ∀ b : RealizationModel T, ∃ c : τ.Chart, b ∈ c.baseSet) (b : RealizationModel T) :
    ∃ j : RadialChart (τ.microbundle h).projection (τ.microbundle h).sectionMap k, b ∈ j.base := by
  obtain ⟨c, hb⟩ := h b
  refine ⟨{ base := c.baseSet
            isOpen_base := c.isOpen_baseSet
            equiv := c.homeomorph
            projection := fun z => c.coord_fst z.1
            zero := fun y => ?_ }, hb⟩
  have hy : τ.zeroSection y.1 ∈ c.totalSet := by
    change τ.projection (τ.zeroSection y.1) ∈ c.baseSet
    rw [τ.projection_zeroSection]
    exact y.2
  have e : c.coord (τ.zeroSection y.1) = (y.1, 0) := by
    obtain ⟨y, hy'⟩ := y
    obtain ⟨⟨n, x, t⟩, rfl⟩ := Quot.mk_surjective y
    change c.coord (τ.point n x t 0) = (realizationModelMk T n x t, 0)
    rw [c.coord_point n x t 0 hy', c.F_zero]
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg Prod.snd e
  exact ⟨hy, Prod.ext (Subtype.ext h₁) h₂⟩

end Novikov
