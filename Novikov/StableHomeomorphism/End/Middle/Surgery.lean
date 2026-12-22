module

public import Novikov.StableHomeomorphism.End.Middle.Induction

@[expose] public section

noncomputable section

open Set Function Topology Metric
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.Fibering Novikov.Fibering.ChapterVI
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

namespace Cut

theorem level_reverse (s : Cut m W) : s.reverse.level = s.level := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact ⟨u, show s.map (u, 0) = s.map (u, -0) by rw [neg_zero]⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨u, show s.map (u, -0) = s.map (u, 0) by rw [neg_zero]⟩

theorem quasiIso_pairMap_level [T2Space W] (s t : Cut m W) (hst : s.side ⊆ interior t.side) :
    (pairMap
      (U := (Subtype.val ⁻¹' s.side : Set t.side) ∩ Subtype.val ⁻¹' s.coside)
      (V := (Subtype.val ⁻¹' s.coside : Set t.side))
      (U' := (Subtype.val ⁻¹' s.side : Set t.side))
      (V' := (Subtype.val ⁻¹' s.side : Set t.side) ∪ Subtype.val ⁻¹' s.coside)
      (ContinuousMap.id t.side) inter_subset_left subset_union_right).QuasiIso := by
  obtain ⟨ε, hε, hcol⟩ := t.exists_collar_interior s hst
  set A : Set t.side := Subtype.val ⁻¹' s.side with hA
  set Y : Set t.side := Subtype.val ⁻¹' s.coside with hY
  set O : Set t.side := Subtype.val ⁻¹' (s.side ∪ s.bicollar (Ioi (-(ε / 2)))) with hO
  have hOo : IsOpen O :=
    (s.isOpen_side_union_bicollar (by linarith)).preimage continuous_subtype_val
  have hAO : A ⊆ O := fun x hx => Or.inl hx
  have hcover (x : t.side) : x ∈ A ∪ Y := by
    have h : x.1 ∈ s.side ∪ s.coside := by rw [s.side_union_coside]; trivial
    exact h
  let g (τ : I) (v : ℝ) : ℝ := max v 0 + (τ : ℝ) * min v 0
  have gpos (τ : I) (v : ℝ) (hv : 0 ≤ v) : g τ v = v := by
    simp only [g, max_eq_left hv, min_eq_right hv, mul_zero, add_zero]
  have gneg (τ : I) (v : ℝ) (hv : v ≤ 0) : g τ v = (τ : ℝ) * v := by
    simp only [g, max_eq_right hv, min_eq_left hv, zero_add]
  have gle (τ : I) (v : ℝ) (hv : v ≤ 0) : v ≤ g τ v ∧ g τ v ≤ 0 := by
    rw [gneg τ v hv]
    exact ⟨by nlinarith [τ.2.2], mul_nonpos_of_nonneg_of_nonpos τ.2.1 hv⟩
  have hoff (τ : I) (x : W) (hx : x ∈ s.side) : s.slide (g τ) x = x :=
    s.slide_eq_self fun u v h => gpos τ v ((s.mem_side u v).1 (h ▸ hx))
  have hrange (x : W) (hx : x ∈ s.side ∪ s.bicollar (Ioi (-(ε / 2)))) :
      x ∈ interior s.side ∨ x ∈ range s.map := by
    rcases hx with hx | ⟨p, _, hp⟩
    · by_cases h : x ∈ interior s.side
      · exact Or.inl h
      · obtain ⟨u, hu⟩ := s.mem_level hx h
        exact Or.inr ⟨(u, 0), hu⟩
    · exact Or.inr ⟨p, hp⟩
  have hmoved (τ : I) (x : W) (hx : x ∈ s.side ∪ s.bicollar (Ioi (-(ε / 2)))) (hxt : x ∈ t.side) :
      s.slide (g τ) x ∈ t.side ∧ s.slide (g τ) x ∈ s.side ∪ s.bicollar (Ioi (-(ε / 2))) := by
    by_cases h : x ∈ s.side
    · rw [hoff τ x h]
      exact ⟨hxt, Or.inl h⟩
    rcases hx with hx | ⟨⟨u, v⟩, ⟨-, hv⟩, rfl⟩
    · exact (h hx).elim
    have hv0 : v < 0 := not_le.1 fun h' => h ((s.mem_side u v).2 h')
    have hg := gle τ v hv0.le
    have hv' : -(ε / 2) < v := hv
    rw [s.slide_map]
    refine ⟨interior_subset (hcol u _ ⟨by linarith, by linarith⟩), Or.inr ?_⟩
    exact (s.map_mem_bicollar u _).2 (show -(ε / 2) < g τ v by linarith)
  have hgc : Continuous fun q : (I × (O ∩ (A ∪ Y) : Set t.side)) × ℝ => g q.1.1 q.2 :=
    (continuous_snd.max continuous_const).add
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_snd.min continuous_const))
  have hsc : Continuous fun p : I × (O ∩ (A ∪ Y) : Set t.side) => s.slide (g p.1) p.2.1.1 :=
    s.continuous_slide (f := fun p : I × (O ∩ (A ∪ Y) : Set t.side) => p.2.1.1)
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      (g := fun p => g p.1) hgc (V := interior s.side) isOpen_interior
      (fun p hp => hoff p.1 _ (interior_subset hp)) (fun p => hrange _ p.2.2.1)
  let H : C(I × (O ∩ (A ∪ Y) : Set t.side), t.side) :=
    ⟨fun p => ⟨s.slide (g p.1) p.2.1.1, (hmoved p.1 _ p.2.2.1 p.2.1.2).1⟩, hsc.subtype_mk _⟩
  have h1 (x : (O ∩ (A ∪ Y) : Set t.side)) : H (1, x) = x.1 := by
    refine Subtype.ext (s.slide_eq_self fun u v _ => ?_)
    change max v 0 + ((1 : I) : ℝ) * min v 0 = v
    rw [Set.Icc.coe_one, one_mul, max_add_min, add_zero]
  have h0 (x : (O ∩ (A ∪ Y) : Set t.side)) : H (0, x) ∈ A := by
    change s.slide (g 0) x.1.1 ∈ s.side
    by_cases h : x.1.1 ∈ range s.map
    · obtain ⟨⟨u, v⟩, hp⟩ := h
      rw [← hp, s.slide_map, s.mem_side]
      change 0 ≤ max v 0 + ((0 : I) : ℝ) * min v 0
      rw [Set.Icc.coe_zero, zero_mul, add_zero]
      exact le_max_right _ _
    · rw [s.slide_off _ h]
      rcases x.2.1 with h' | ⟨p, _, hp⟩
      · exact h'
      · exact (h ⟨p, hp⟩).elim
  have hHO (τ : I) (x : (O ∩ (A ∪ Y) : Set t.side)) : H (τ, x) ∈ O ∩ (A ∪ Y) :=
    ⟨(hmoved τ _ x.2.1 x.1.2).2, hcover _⟩
  have hfix (τ : I) (x : (O ∩ (A ∪ Y) : Set t.side)) (hx : x.1 ∈ A) : H (τ, x) = x.1 :=
    Subtype.ext (hoff τ _ hx)
  have hHY (τ : I) (x : (O ∩ (A ∪ Y) : Set t.side)) (hx : x.1 ∈ Y) : H (τ, x) ∈ Y := by
    change s.slide (g τ) x.1.1 ∈ s.coside
    by_cases h : x.1.1 ∈ range s.map
    · obtain ⟨⟨u, v⟩, hp⟩ := h
      have hx' : x.1.1 ∈ s.coside := hx
      rw [← hp, s.mem_coside] at hx'
      rw [← hp, s.slide_map, s.mem_coside]
      exact (gle τ v hx').2
    · rw [s.slide_off _ h]
      exact hx
  exact ClosedExcision.quasiIso_pairMap_of_retract (A := A) (Y := Y)
    (s.isClosed.preimage continuous_subtype_val) hOo hAO H h1 h0 hHO hfix hHY

variable (h : W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ)
  [IsManifold (closedModel (m + 2)) ∞ W]

include h

theorem exists_surgery (hm : 4 ≤ m) (c s : Cut m W) [SimplyConnectedSpace c.S]
    [SimplyConnectedSpace s.S] (hsub : s.side ⊆ interior c.side) (hcpt : IsCompact (region c s))
    (hlow : ∀ i < m, Subsingleton ((Relative.complex ℤ s.sideLevel).Homology i))
    (y : Homology ℤ s.side 2)
    (hy : Homology.map ℤ (⟨Set.inclusion (hsub.trans interior_subset),
      continuous_inclusion _⟩ : C(s.side, c.side)) 2 y = 0) :
    ∃ t : Cut m W, ∃ hst : s.side ⊆ interior t.side, t.side ⊆ interior c.side ∧
      SimplyConnectedSpace t.S ∧
      (∀ i, i ≠ 3 → Subsingleton
        ((Relative.complex ℤ (Subtype.val ⁻¹' s.side : Set t.side)).Homology i)) ∧
      ∃ a : (Relative.complex ℤ (Subtype.val ⁻¹' s.side : Set t.side)).Homology 3,
        (∀ x, ∃ k : ℤ, x = k • a) ∧
        (supportedComplex ℤ (Subtype.val ⁻¹' s.side : Set t.side)).shortExact.connecting 2 a =
          Relative.subspaceEquiv ℤ (Subtype.val ⁻¹' s.side : Set t.side) 2
            (Homology.map ℤ (⟨fun x => ⟨⟨x.1, interior_subset (hst x.2)⟩, x.2⟩,
              (continuous_subtype_val.subtype_mk _).subtype_mk _⟩ :
              C(s.side, (Subtype.val ⁻¹' s.side : Set t.side))) 2 y) := by
  have : T2Space W := h.symm.t2Space
  have : SecondCountableTopology W := h.secondCountableTopology
  have := simplyConnectedSpace_of_homeomorph hm h
  obtain ⟨y', hy'⟩ := s.surjective_homology_toSide h 1 (by omega) y
  obtain ⟨w, hw, hwy⟩ : ∃ (w : Chains ℤ s.S 2) (hw : w ∈ (singularComplex ℤ s.S).cycles 2),
      (singularComplex ℤ s.S).cycleClass w hw = y' :=
    (singularComplex ℤ s.S).exists_representative 2 y'
  have hsc : s.side ⊆ c.side := hsub.trans interior_subset
  have hlev (u : s.S) : (⟨s.map (u, 0), hsc ((s.mem_side u 0).2 le_rfl)⟩ : c.side) ∈
      c.beyond s := (s.mem_coside u 0).2 le_rfl
  let j : C(s.S, c.beyond s) :=
    ⟨fun u => ⟨⟨s.map (u, 0), hsc ((s.mem_side u 0).2 le_rfl)⟩, hlev u⟩,
      (s.continuous_level.subtype_mk _).subtype_mk _⟩
  have hj0 : Homology.map ℤ j 2 y' = 0 := by
    have hrel : Subsingleton ((Relative.complex ℤ (c.beyond s)).Homology 3) := by
      obtain ⟨e⟩ := c.nonempty_excision s hsc 3
      have := hlow 3 (by omega)
      exact e.symm.injective.subsingleton
    have E := (supportedComplex ℤ (c.beyond s)).shortExact
    have h1 : (supportedComplex ℤ (c.beyond s)).inclusion.homologyMap 2
        (Relative.subspaceEquiv ℤ (c.beyond s) 2 (Homology.map ℤ j 2 y')) = 0 := by
      rw [Relative.inclusion_subspaceEquiv, ← LinearMap.comp_apply, ← Homology.map_comp,
        show (Chains.inclusion (c.beyond s)).comp j =
          (⟨Set.inclusion hsc, continuous_inclusion _⟩ : C(s.side, c.side)).comp s.toSide from
          ContinuousMap.ext fun _ => rfl, Homology.map_comp, LinearMap.comp_apply, hy', hy]
    obtain ⟨q, hq⟩ := (E.exact_left 2 _).1 h1
    rw [Subsingleton.elim q 0, map_zero] at hq
    exact (Relative.subspaceEquiv ℤ (c.beyond s) 2).injective (hq.symm.trans (map_zero _).symm)
  have hjw : (inducedMap ℤ j).f 2 w ∈ (singularComplex ℤ (c.beyond s)).cycles 2 :=
    (inducedMap ℤ j).maps_cycles hw
  have hjc : (singularComplex ℤ (c.beyond s)).cycleClass _ hjw = 0 := by
    rw [← (inducedMap ℤ j).homologyMap_cycleClass hw, hwy]
    exact hj0
  obtain ⟨c0, hc0⟩ : ∃ c0 : Chains ℤ (c.beyond s) 3,
      boundary ℤ 2 c0 = push ℤ j 2 w :=
    ((singularComplex ℤ (c.beyond s)).cycleClass_eq_zero_iff hjw).1 hjc
  set C := s.reverse with hC
  set D := c.reverse with hD
  have hCside : C.side = s.coside := rfl
  have hDside : D.side = c.coside := rfl
  have hDcos : D.coside = c.side := c.coside_reverse
  have hClev : C.level = s.level := s.level_reverse
  have : SimplyConnectedSpace C.S := ‹SimplyConnectedSpace s.S›
  have : SimplyConnectedSpace D.S := ‹SimplyConnectedSpace c.S›
  have hsub' : D.side ⊆ interior C.side := by
    change c.coside ⊆ interior s.coside
    rw [s.interior_coside]
    exact fun x hx hxs => hx (hsub hxs)
  have hDC : D.side ⊆ C.side := hsub'.trans interior_subset
  have hcpt' : IsCompact (region C D) := by
    have e : region C D = region c s := by
      change s.coside ∩ D.coside = c.side ∩ s.coside
      rw [hDcos, inter_comm]
    rw [e]
    exact hcpt
  have hlow' (i : ℕ) (hi : i < 2) :
      Subsingleton ((pairComplex C.sideLevel (C.beyond D)).Homology i) := by
    refine subsingleton_pair_of_triple (C.sideLevel_subset_beyond D hsub') i
      (C.subsingleton_relative_low h hm C.isSimplyConnected_of_level i (by omega)) ?_
    obtain ⟨e⟩ := C.nonempty_excision D hDC (i + 1)
    have := D.subsingleton_relative_low h hm D.isSimplyConnected_of_level (i + 1) (by omega)
    exact e.symm.injective.subsingleton
  let ψ : C(c.beyond s, C.side) :=
    ⟨fun x => ⟨x.1.1, x.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  set c1 : Chains ℤ C.side 3 := push ℤ ψ 3 c0 with hc1
  have hc1V : c1 ∈ supportedIn ℤ (C.beyond D) 3 :=
    push_supportedIn ℤ ψ (show MapsTo ψ univ (C.beyond D) from fun x _ => by
      change x.1.1 ∈ D.coside
      rw [hDcos]
      exact x.1.2) _ (mem_supportedIn_univ c0)
  have hνm (u : s.S) : (ψ (j u)) ∈ C.sideLevel := by
    change s.map (u, 0) ∈ C.level
    rw [hClev]
    exact ⟨u, rfl⟩
  let ν : C(s.S, C.sideLevel) := ⟨fun u => ⟨ψ (j u), hνm u⟩,
    (ψ.continuous.comp j.continuous).subtype_mk _⟩
  have hbd1 : boundary ℤ 2 c1 = push ℤ (Chains.inclusion C.sideLevel) 2 (push ℤ ν 2 w) := by
    rw [hc1, ← push_boundary, hc0, push_comp, push_comp]
    rfl
  have hc1U : boundary ℤ 2 c1 ∈ supportedIn ℤ C.sideLevel 2 := by
    rw [hbd1]
    exact push_supportedIn ℤ (Chains.inclusion C.sideLevel)
      (show MapsTo (Chains.inclusion C.sideLevel) univ C.sideLevel from fun x _ => x.2) _
      (mem_supportedIn_univ _)
  let c1V : (supportedComplex ℤ (C.beyond D)).complex.M 3 := ⟨c1, hc1V⟩
  have hκc : (pairSub C.sideLevel (C.beyond D)).projection.f 3 c1V ∈
      (pairComplex C.sideLevel (C.beyond D)).cycles 3 :=
    (Subcomplex.projection_mem_cycles _).2 hc1U
  set κ := (pairComplex C.sideLevel (C.beyond D)).cycleClass _ hκc with hκ
  obtain ⟨e, hDe, heC, hesc, hvan, a, hgen, ha⟩ :=
    C.exists_handle_exchange D hsub' hcpt' (r := 2) le_rfl (by omega) hlow' κ
  set t := e.reverse with ht
  have htside : t.side = e.coside := rfl
  have hst : s.side ⊆ interior t.side := by
    change s.side ⊆ interior e.coside
    rw [e.interior_coside]
    intro x hx hxe
    have h1 := heC hxe
    change x ∈ interior s.coside at h1
    rw [s.interior_coside] at h1
    exact h1 hx
  have htc : t.side ⊆ interior c.side := by
    intro x hx
    by_contra h'
    exact hx (hDe h')
  refine ⟨t, hst, htc, hesc, ?_⟩
  set A : Set t.side := Subtype.val ⁻¹' s.side with hA
  set Y : Set t.side := Subtype.val ⁻¹' s.coside with hY
  set L : Set (C.beyond e) := Subtype.val ⁻¹' C.sideLevel with hL
  let ιC : C(C.beyond e, C.side) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιt : C(C.beyond e, t.side) := ⟨fun x => ⟨x.1.1, x.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hιt : IsEmbedding ιt :=
    IsEmbedding.of_comp ιt.continuous continuous_subtype_val
      (show IsEmbedding fun x : C.beyond e => x.1.1 from
        IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hιtr : range ιt = Y := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact z.1.2
    · intro hx
      exact ⟨⟨⟨x.1, hx⟩, x.2⟩, rfl⟩
  have hLt : L = ιt ⁻¹' (A ∩ Y) := by
    ext x
    change x.1.1 ∈ C.level ↔ x.1.1 ∈ s.side ∧ x.1.1 ∈ s.coside
    rw [hClev]
    exact ⟨fun hx => ⟨s.level_subset_side hx, s.level_subset_coside hx⟩,
      fun hx => s.mem_level hx.1 hx.2⟩
  obtain ⟨ea, hea, heaf⟩ := ClosedExcision.quasiIso_embeddingPair ιC IsEmbedding.subtypeVal
    (U := C.sideLevel) (V := C.beyond e) (W := L) Subtype.range_coe rfl
  obtain ⟨eb, heb, hebf⟩ := ClosedExcision.quasiIso_embeddingPair ιt hιt (U := A ∩ Y) (V := Y)
    (W := L) hιtr hLt
  have hcover : range (ContinuousMap.id t.side) = A ∪ Y := by
    refine range_id.trans (Eq.symm (eq_univ_of_forall fun x => ?_))
    have h' : x.1 ∈ s.side ∪ s.coside := by rw [s.side_union_coside]; trivial
    exact h'
  obtain ⟨ec, hec, hecf⟩ := ClosedExcision.quasiIso_embeddingPair (ContinuousMap.id t.side)
    IsEmbedding.id (U := A) (V := A ∪ Y) (W := A) hcover rfl
  have hpm := quasiIso_pairMap_level s t hst
  let Φ (n : ℕ) : (pairComplex C.sideLevel (C.beyond e)).Homology n ≃ₗ[ℤ]
      (Relative.complex ℤ A).Homology n :=
    (((ea.homologyEquiv hea n).symm.trans (eb.homologyEquiv heb n)).trans
      (ChainMap.homologyEquiv _ hpm n)).trans (ec.homologyEquiv hec n).symm
  refine ⟨fun i hi => ?_, Φ 3 a, fun x => ?_, ?_⟩
  · have := hvan i hi
    exact (Φ i).symm.injective.subsingleton
  · obtain ⟨k, hk⟩ := hgen ((Φ 3).symm x)
    exact ⟨k, by rw [← map_zsmul, ← hk, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨aT, haT⟩ := (hea 3).surjective a
  obtain ⟨z0, hz0, hz0a⟩ := (Relative.complex ℤ L).exists_representative 3 aT
  obtain ⟨z, rfl⟩ : ∃ z : Chains ℤ (C.beyond e) 3,
      (supportedComplex ℤ L).projection.f 3 z = z0 :=
    (supportedComplex ℤ L).shortExact.surjective 3 z0
  have hz : boundary ℤ 2 z ∈ supportedIn ℤ L 2 := (Subcomplex.projection_mem_cycles _).1 hz0
  obtain ⟨q, hq⟩ := exists_push_eq_of_supported L 2 _ hz
  change push ℤ (Chains.inclusion L) 2 q = boundary ℤ 2 z at hq
  have hqc : q ∈ (singularComplex ℤ L).cycles 2 := by
    refine injective_push ℤ (Chains.inclusion L) Subtype.val_injective 1 ?_
    change push ℤ (Chains.inclusion L) 1 (boundary ℤ 1 q) = push ℤ (Chains.inclusion L) 1 0
    rw [push_boundary, hq, map_zero]
    exact (singularComplex ℤ (C.beyond e)).d_sq 1 z
  have hμm (u : s.S) : s.map (u, 0) ∈ C.side := by
    change s.map (u, 0) ∈ s.coside
    exact (s.mem_coside u 0).2 le_rfl
  have hμe (u : s.S) : (⟨s.map (u, 0), hμm u⟩ : C.side) ∈ C.beyond e := by
    change s.map (u, 0) ∈ t.side
    exact interior_subset (hst ((s.mem_side u 0).2 le_rfl))
  have hμl (u : s.S) : (⟨⟨s.map (u, 0), hμm u⟩, hμe u⟩ : C.beyond e) ∈ L := by
    change s.map (u, 0) ∈ C.level
    rw [hClev]
    exact ⟨u, rfl⟩
  let μ : C(s.S, L) := ⟨fun u => ⟨⟨⟨s.map (u, 0), hμm u⟩, hμe u⟩, hμl u⟩,
    ((s.continuous_level.subtype_mk _).subtype_mk _).subtype_mk _⟩
  let lC : C(L, C.sideLevel) := ⟨fun x => ⟨x.1.1, x.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hμs : Surjective μ := fun x => by
    have hx : x.1.1.1 ∈ s.level := hClev ▸ x.2
    obtain ⟨u, hu⟩ := hx
    exact ⟨u, Subtype.ext (Subtype.ext (Subtype.ext hu))⟩
  have hμi : Injective μ := fun u v huv =>
    s.injective_level (congrArg (fun x : L => x.1.1.1) huv)
  set μe : s.S ≃ₜ L := Continuous.homeoOfEquivCompactToT2 (X := s.S) (Y := L)
    (f := Equiv.ofBijective μ ⟨hμi, hμs⟩) μ.continuous with hμe'
  have hlCi : Injective (Homology.map ℤ lC 2) := by
    have hlCinj : Injective lC := fun u v huv =>
      Subtype.ext (Subtype.ext (congrArg (fun x : C.sideLevel => x.1) huv))
    have hlCs : Surjective lC := fun x => by
      have hx : x.1.1 ∈ s.level := hClev ▸ x.2
      obtain ⟨u, hu⟩ := hx
      exact ⟨μ u, Subtype.ext (Subtype.ext hu)⟩
    have : CompactSpace L := μe.compactSpace
    set le : L ≃ₜ C.sideLevel := Continuous.homeoOfEquivCompactToT2 (X := L) (Y := C.sideLevel)
      (f := Equiv.ofBijective lC ⟨hlCinj, hlCs⟩) lC.continuous with hle
    have h' : (le.symm : C(C.sideLevel, L)).comp lC = ContinuousMap.id L :=
      ContinuousMap.ext le.symm_apply_apply
    refine LeftInverse.injective (g := Homology.map ℤ (le.symm : C(C.sideLevel, L)) 2)
      fun x => ?_
    rw [← LinearMap.comp_apply, ← Homology.map_comp, h', Homology.map_id, LinearMap.id_apply]
  have hκincl : (tripleIncl C.sideLevel (C.beyond D)).homologyMap 3 κ =
      (Relative.complex ℤ C.sideLevel).cycleClass
        ((supportedComplex ℤ C.sideLevel).projection.f 3 c1)
        ((Subcomplex.projection_mem_cycles _).2 hc1U) := by
    rw [hκ, ChainMap.homologyMap_cycleClass]
    rfl
  have hzC : boundary ℤ 2 (push ℤ ιC 3 z) ∈ supportedIn ℤ C.sideLevel 2 := by
    rw [← push_boundary]
    exact push_supportedIn ℤ ιC (show MapsTo ιC L C.sideLevel from fun _ hx => hx) _ hz
  have haincl : (tripleIncl C.sideLevel (C.beyond e)).homologyMap 3 a =
      (Relative.complex ℤ C.sideLevel).cycleClass
        ((supportedComplex ℤ C.sideLevel).projection.f 3 (push ℤ ιC 3 z))
        ((Subcomplex.projection_mem_cycles _).2 hzC) := by
    have h1 : a = (pairComplex C.sideLevel (C.beyond e)).cycleClass _
        (ea.maps_cycles hz0) := by
      rw [← ea.homologyMap_cycleClass hz0, hz0a, haT]
    rw [h1, ChainMap.homologyMap_cycleClass]
    have h2 : ea.f 3 ((supportedComplex ℤ L).projection.f 3 z) =
        Submodule.Quotient.mk ⟨push ℤ ιC 3 z, _⟩ := heaf 3 z
    congr 1
    rw [h2]
    rfl
  have hzq : boundary ℤ 2 (push ℤ ιC 3 z) =
      push ℤ (Chains.inclusion C.sideLevel) 2 (push ℤ lC 2 q) := by
    rw [← push_boundary, ← hq, push_comp, push_comp]
    rfl
  have hlq : push ℤ lC 2 q ∈ (singularComplex ℤ C.sideLevel).cycles 2 :=
    (inducedMap ℤ lC).maps_cycles hqc
  have hνw : push ℤ ν 2 w ∈ (singularComplex ℤ C.sideLevel).cycles 2 :=
    (inducedMap ℤ ν).maps_cycles hw
  have hconn (x : Chains ℤ C.side 3) (v : Chains ℤ C.sideLevel 2)
      (hv : v ∈ (singularComplex ℤ C.sideLevel).cycles 2)
      (hx : boundary ℤ 2 x = push ℤ (Chains.inclusion C.sideLevel) 2 v)
      (hxc : (supportedComplex ℤ C.sideLevel).projection.f 3 x ∈
        (Relative.complex ℤ C.sideLevel).cycles 3) :
      (supportedComplex ℤ C.sideLevel).shortExact.connecting 2
          ((Relative.complex ℤ C.sideLevel).cycleClass _ hxc) =
        Relative.subspaceEquiv ℤ C.sideLevel 2
          ((singularComplex ℤ C.sideLevel).cycleClass v hv) := by
    have h1 := (supportedComplex ℤ C.sideLevel).shortExact.connecting_apply (n := 2)
      (x := (Chains.subspaceMap ℤ C.sideLevel).f 2 v) (y := x) hx.symm
    refine h1.trans ?_
    exact ((Chains.subspaceMap ℤ C.sideLevel).homologyMap_cycleClass hv).symm
  have hqw : (singularComplex ℤ L).cycleClass q hqc = Homology.map ℤ μ 2 y' := by
    refine hlCi ?_
    have h1 := congrArg ((supportedComplex ℤ C.sideLevel).shortExact.connecting 2)
      (haincl.symm.trans (ha.trans hκincl))
    rw [hconn _ _ hlq hzq, hconn _ _ hνw hbd1] at h1
    have h2 := (Relative.subspaceEquiv ℤ C.sideLevel 2).injective h1
    have h3 : Homology.map ℤ lC 2 ((singularComplex ℤ L).cycleClass q hqc) =
        (singularComplex ℤ C.sideLevel).cycleClass _ hlq :=
      (inducedMap ℤ lC).homologyMap_cycleClass hqc
    have h4 : Homology.map ℤ ν 2 y' = (singularComplex ℤ C.sideLevel).cycleClass _ hνw := by
      rw [← hwy]
      exact (inducedMap ℤ ν).homologyMap_cycleClass hw
    rw [h3, h2, ← h4, ← LinearMap.comp_apply, ← Homology.map_comp]
    exact congrArg (fun f : C(s.S, C.sideLevel) => Homology.map ℤ f 2 y')
      (ContinuousMap.ext fun _ => rfl)
  let α : C(s.side, A) := ⟨fun x => ⟨⟨x.1, interior_subset (hst x.2)⟩, x.2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hlAm (x : L) : ιt x.1 ∈ A := (Set.ext_iff.1 hLt x.1 |>.1 x.2).1
  let lA : C(L, A) := ⟨fun x => ⟨ιt x.1, hlAm x⟩,
    (ιt.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hlq' : push ℤ lA 2 q ∈ (singularComplex ℤ A).cycles 2 := (inducedMap ℤ lA).maps_cycles hqc
  have hzt : boundary ℤ 2 (push ℤ ιt 3 z) = push ℤ (Chains.inclusion A) 2 (push ℤ lA 2 q) := by
    rw [← push_boundary, ← hq, push_comp, push_comp]
    rfl
  have hztc : (supportedComplex ℤ A).projection.f 3 (push ℤ ιt 3 z) ∈
      (Relative.complex ℤ A).cycles 3 := by
    refine (Subcomplex.projection_mem_cycles _).2 ?_
    change boundary ℤ 2 (push ℤ ιt 3 z) ∈ supportedIn ℤ A 2
    rw [hzt]
    exact push_supportedIn ℤ (Chains.inclusion A)
      (show MapsTo (Chains.inclusion A) univ A from fun x _ => x.2) _ (mem_supportedIn_univ _)
  have hΦ : Φ 3 a = (Relative.complex ℤ A).cycleClass _ hztc := by
    have h1 : (ea.homologyEquiv hea 3).symm a = (Relative.complex ℤ L).cycleClass _ hz0 := by
      refine (LinearEquiv.symm_apply_eq _).2 ?_
      change a = ea.homologyMap 3 _
      rw [hz0a, haT]
    change (ec.homologyEquiv hec 3).symm ((ChainMap.homologyEquiv _ hpm 3)
      ((eb.homologyEquiv heb 3) ((ea.homologyEquiv hea 3).symm a))) = _
    rw [h1, LinearEquiv.symm_apply_eq]
    change (pairMap (ContinuousMap.id t.side) _ _).homologyMap 3
        (eb.homologyMap 3 ((Relative.complex ℤ L).cycleClass _ hz0)) =
      ec.homologyMap 3 ((Relative.complex ℤ A).cycleClass _ hztc)
    rw [ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass,
      ChainMap.homologyMap_cycleClass]
    have h2 : eb.f 3 ((supportedComplex ℤ L).projection.f 3 z) =
        Submodule.Quotient.mk ⟨push ℤ ιt 3 z, _⟩ := hebf 3 z
    have h3 : ec.f 3 ((supportedComplex ℤ A).projection.f 3 (push ℤ ιt 3 z)) =
        Submodule.Quotient.mk ⟨push ℤ (ContinuousMap.id t.side) 3 (push ℤ ιt 3 z), _⟩ :=
      hecf 3 (push ℤ ιt 3 z)
    congr 1
    rw [h2, h3]
    rfl
  have h1 := (supportedComplex ℤ A).shortExact.connecting_apply (n := 2)
    (x := (Chains.subspaceMap ℤ A).f 2 (push ℤ lA 2 q)) (y := push ℤ ιt 3 z)
    hzt.symm
  rw [hΦ]
  refine h1.trans (((Chains.subspaceMap ℤ A).homologyMap_cycleClass hlq').symm.trans ?_)
  change Relative.subspaceEquiv ℤ A 2 ((singularComplex ℤ A).cycleClass _ hlq') =
    Relative.subspaceEquiv ℤ A 2 (Homology.map ℤ α 2 y)
  congr 1
  have h2 : Homology.map ℤ lA 2 ((singularComplex ℤ L).cycleClass q hqc) =
      (singularComplex ℤ A).cycleClass _ hlq' :=
    (inducedMap ℤ lA).homologyMap_cycleClass hqc
  rw [← h2, hqw, ← hy', ← LinearMap.comp_apply, ← Homology.map_comp, ← LinearMap.comp_apply,
    ← Homology.map_comp]
  exact congrArg (fun f : C(s.S, A) => Homology.map ℤ f 2 y') (ContinuousMap.ext fun _ => rfl)

end Cut

end Novikov.EndCollar
