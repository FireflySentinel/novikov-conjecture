module

public import Novikov.WallSurgery.Normal.BelowMiddle.Defs
public import Novikov.WallSurgery.Even.Defs
public import Novikov.Fibering.CircleCover
public import Novikov.TopologicalBordism.FiniteRetract

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Normal

universe u v w

open Novikov.TopologicalMicrobundle Novikov.WallSurgery.Even

theorem isEuclideanNeighborhoodRetract_of_finite_cwComplex (X : Type v) [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] :
    IsEuclideanNeighborhoodRetract X := by
  classical
  have : _root_.Finite (Σ n, RelCWComplex.cell (univ : Set X) n) :=
    RelCWComplex.finite_cells_of_finite
  have := Fintype.ofFinite (Σ n, RelCWComplex.cell (univ : Set X) n)
  let K (d : Σ n, RelCWComplex.cell (univ : Set X) n) : Set X := RelCWComplex.closedCell d.1 d.2
  let Y (S : Finset (Σ n, RelCWComplex.cell (univ : Set X) n)) : Set X := ⋃ d ∈ S, K d
  have hK (S) : IsCompact (Y S) :=
    S.finite_toSet.isCompact_biUnion fun _ _ => RelCWComplex.isCompact_closedCell
  have key : ∀ (N : ℕ) (S : Finset (Σ n, RelCWComplex.cell (univ : Set X) n)), S.card = N →
      (∀ c ∈ S, RelCWComplex.cellFrontier c.1 c.2 ⊆ ⋃ d ∈ S, ⋃ _ : d.1 < c.1, K d) →
      IsEuclideanNeighborhoodRetract (Y S) := by
    intro N
    induction N with
    | zero =>
      intro S hS _
      have e : Y S = ∅ := by simp [Y, Finset.card_eq_zero.1 hS]
      have : IsEmpty (Y S) := ⟨fun y => notMem_empty y.1 (e ▸ y.2)⟩
      exact isEuclideanNeighborhoodRetract_of_isEmpty _
    | succ N ih =>
      intro S hS hb
      obtain ⟨c, hc, hmax⟩ := S.exists_max_image (fun d => d.1)
        (Finset.card_pos.1 (by omega))
      let S' := S.erase c
      have low : ∀ d ∈ S, ∀ e ∈ S, e.1 < d.1 → e ∈ S' := fun d hd e he h =>
        Finset.mem_erase.2 ⟨fun hec => (h.trans_le (hmax d hd)).ne (congrArg Sigma.fst hec), he⟩
      have hb' : ∀ d ∈ S', RelCWComplex.cellFrontier d.1 d.2 ⊆
          ⋃ e ∈ S', ⋃ _ : e.1 < d.1, K e := by
        intro d hd x hx
        have hdS := Finset.mem_of_mem_erase hd
        obtain ⟨e, he, h⟩ := mem_iUnion₂.1 (hb d hdS hx)
        obtain ⟨hlt, hxe⟩ := mem_iUnion.1 h
        exact mem_iUnion₂.2 ⟨e, low d hdS e he hlt, mem_iUnion.2 ⟨hlt, hxe⟩⟩
      have hS' := ih S' (by rw [Finset.card_erase_of_mem hc, hS]; rfl) hb'
      have disj : ∀ (n : ℕ) (d : Σ n, RelCWComplex.cell (univ : Set X) n), d.1 = n → d ∈ S →
          d ≠ c → Disjoint (K d) (RelCWComplex.openCell c.1 c.2) := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ihn =>
          intro d hdn hd hdc
          change Disjoint (RelCWComplex.closedCell d.1 d.2) _
          rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell, disjoint_union_left]
          refine ⟨disjoint_left.2 fun x hx hxc => ?_,
            RelCWComplex.disjoint_openCell_of_ne hdc⟩
          obtain ⟨e, he, h⟩ := mem_iUnion₂.1 (hb d hd hx)
          obtain ⟨hlt, hxe⟩ := mem_iUnion.1 h
          have hec : e ≠ c := (Finset.mem_erase.1 (low d hd e he hlt)).1
          exact disjoint_left.1 (ihn e.1 (hdn ▸ hlt) e rfl he hec) hxe hxc
      have disj' : ∀ x ∈ Y S', x ∉ RelCWComplex.openCell c.1 c.2 := by
        intro x hx hxc
        obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hx
        obtain ⟨hdc, hdS⟩ := Finset.mem_erase.1 hd
        exact disjoint_left.1 (disj d.1 d rfl hdS hdc) hxd hxc
      have sub : Y S' ⊆ Y S := biUnion_subset_biUnion_left fun d hd => Finset.mem_of_mem_erase hd
      have hcsub : K c ⊆ Y S := subset_biUnion_of_mem (u := K) hc
      have : CompactSpace (Y S) := isCompact_iff_compactSpace.1 (hK S)
      let X' : Set (Y S) := Subtype.val ⁻¹' Y S'
      have hX' : IsClosed X' := (hK S').isClosed.preimage continuous_subtype_val
      have hX'r : IsEuclideanNeighborhoodRetract X' := by
        let e : Y S' ≃ₜ X' :=
          { toFun := fun x => ⟨⟨x.1, sub x.2⟩, x.2⟩
            invFun := fun x => ⟨x.1.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
            continuous_invFun :=
              (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
        exact hS'.of_homeomorph e
      let G : RadialGauge (Fin c.1 → ℝ) :=
        { μ := fun v => ‖v‖
          continuous := continuous_norm
          smul := fun a v ha => by rw [norm_smul, Real.norm_of_nonneg ha]
          pos := fun v hv => norm_pos_iff.2 hv }
      let p (v : Fin c.1 → ℝ) : Fin c.1 → ℝ := (max 1 ‖v‖)⁻¹ • v
      have hm (v : Fin c.1 → ℝ) : 0 < max 1 ‖v‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hp (v) : p v ∈ closedBall (0 : Fin c.1 → ℝ) 1 := by
        rw [mem_closedBall_zero_iff]
        change ‖(max 1 ‖v‖)⁻¹ • v‖ ≤ 1
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (hm v).le, inv_mul_le_one₀ (hm v)]
        exact le_max_right _ _
      have hpc : Continuous p :=
        ((continuous_const.max continuous_norm).inv₀ fun v => (hm v).ne').smul continuous_id
      have hpeq (v : Fin c.1 → ℝ) (hv : ‖v‖ ≤ 1) : p v = v := by
        change (max 1 ‖v‖)⁻¹ • v = v
        rw [max_eq_left hv, inv_one, one_smul]
      let Φ : C(Fin c.1 → ℝ, Y S) :=
        ⟨fun v => ⟨RelCWComplex.map c.1 c.2 (p v), hcsub (mem_image_of_mem _ (hp v))⟩,
          ((RelCWComplex.continuousOn c.1 c.2).comp_continuous hpc hp).subtype_mk _⟩
      have hΦ (v) (hv : ‖v‖ ≤ 1) : (Φ v).1 = RelCWComplex.map c.1 c.2 v :=
        congrArg (RelCWComplex.map c.1 c.2) (hpeq v hv)
      have front (v : Fin c.1 → ℝ) (hv : ‖v‖ = 1) : (Φ v).1 ∈ Y S' := by
        have h : (Φ v).1 ∈ RelCWComplex.cellFrontier c.1 c.2 := by
          rw [hΦ v hv.le]
          exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hv)
        obtain ⟨d, hd, h'⟩ := mem_iUnion₂.1 (hb c hc h)
        obtain ⟨hlt, hxd⟩ := mem_iUnion.1 h'
        exact mem_iUnion₂.2 ⟨d, low c hc d hd hlt, hxd⟩
      have inner (v : Fin c.1 → ℝ) (hv : ‖v‖ < 1) : (Φ v).1 ∈ RelCWComplex.openCell c.1 c.2 := by
        rw [hΦ v hv.le]
        exact mem_image_of_mem _ (mem_ball_zero_iff.2 hv)
      refine isEuclideanNeighborhoodRetract_of_cell G X' hX' hX'r Φ (fun v hv => front v hv)
        (fun v w hv hw h => ?_) (fun v hv h => disj' _ h (inner v hv)) (fun y => ?_)
      · change ‖v‖ < 1 at hv
        change ‖w‖ ≤ 1 at hw
        rcases hw.eq_or_lt with hw1 | hw1
        · exact absurd (inner v hv) (disj' _ (h ▸ front w hw1))
        · have h' : RelCWComplex.map c.1 c.2 v = RelCWComplex.map c.1 c.2 w := by
            rw [← hΦ v hv.le, ← hΦ w hw1.le, h]
          refine (RelCWComplex.map c.1 c.2).injOn ?_ ?_ h'
          · rw [RelCWComplex.source_eq]
            exact mem_ball_zero_iff.2 hv
          · rw [RelCWComplex.source_eq]
            exact mem_ball_zero_iff.2 hw1
      · obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.1 y.2
        by_cases hdc : d = c
        · subst hdc
          obtain ⟨v, hv, e⟩ := hyd
          have hv' : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
          exact Or.inr ⟨v, hv', Subtype.ext ((hΦ v hv').trans e)⟩
        · exact Or.inl (mem_iUnion₂.2 ⟨d, Finset.mem_erase.2 ⟨hdc, hd⟩, hyd⟩)
  have hY : Y Finset.univ = univ := by
    refine eq_univ_of_forall fun x => ?_
    have h : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n),
        RelCWComplex.closedCell n j := by
      rw [CWComplex.union]
      exact mem_univ x
    obtain ⟨n, j, hx⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨⟨n, j⟩, Finset.mem_univ _, hx⟩
  have h := key _ Finset.univ rfl fun c _ x hx => by
    obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_closedCell c.1 c.2
    obtain ⟨m, hm, h⟩ := mem_iUnion₂.1 (hJ hx)
    obtain ⟨j, -, hxj⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨⟨m, j⟩, Finset.mem_univ _, mem_iUnion.2 ⟨hm, hxj⟩⟩
  exact h.of_homeomorph ((Homeomorph.setCongr hY).trans (Homeomorph.Set.univ X))

theorem exists_universalCover_of_isEuclideanNeighborhoodRetract {X : Type v} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [PathConnectedSpace X] (h : IsEuclideanNeighborhoodRetract X) :
    ∃ (π : Type) (_ : Group π), Nonempty (UniversalCover π X) := by
  obtain ⟨N, V, hV, i, r, hr⟩ := h
  have nbhd : ∀ {U : Set X}, IsOpen U → ∀ {x : X}, x ∈ U →
      ∃ B : Set (Fin N → ℝ), ∃ hBV : B ⊆ V, Convex ℝ B ∧ IsOpen B ∧ (i x).1 ∈ B ∧
        ∀ v (hv : v ∈ B), r ⟨v, hBV hv⟩ ∈ U := by
    intro U hU x hx
    have hW : IsOpen (Subtype.val '' (r ⁻¹' U)) :=
      hV.isOpenMap_subtype_val _ (hU.preimage r.continuous)
    have hix : (i x).1 ∈ Subtype.val '' (r ⁻¹' U) :=
      ⟨i x, show r (i x) ∈ U by rwa [hr], rfl⟩
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hW _ hix
    have hBV : ball (i x).1 ε ⊆ V := fun v hv => by
      obtain ⟨w, -, rfl⟩ := hB hv
      exact w.2
    refine ⟨_, hBV, convex_ball _ _, isOpen_ball, mem_ball_self hε, fun v hv => ?_⟩
    obtain ⟨w, hw, e⟩ := hB hv
    have : w = ⟨v, hBV hv⟩ := Subtype.ext e
    exact this ▸ hw
  let ι : C(X, Fin N → ℝ) := ⟨fun x => (i x).1, continuous_subtype_val.comp i.continuous⟩
  have joined : ∀ (B : Set (Fin N → ℝ)) (hBV : B ⊆ V), Convex ℝ B → ∀ a b : X,
      ι a ∈ B → ι b ∈ B → ∃ γ : Path a b, ∀ t, ∃ v, ∃ hv : v ∈ B, γ t = r ⟨v, hBV hv⟩ := by
    intro B hBV hc a b ha hb
    have mem (t : I) : Path.segment (ι a) (ι b) t ∈ B := by
      refine hc.segment_subset ha hb ?_
      rw [← Path.range_segment]
      exact mem_range_self t
    refine ⟨{ toFun := fun t => r ⟨_, hBV (mem t)⟩
              continuous_toFun := r.continuous.comp
                ((Path.segment (ι a) (ι b)).continuous.subtype_mk _)
              source' := ?_
              target' := ?_ }, fun t => ⟨_, mem t, rfl⟩⟩
    · refine Eq.trans (congrArg r (Subtype.ext ?_)) (hr a)
      exact (Path.segment (ι a) (ι b)).source
    · refine Eq.trans (congrArg r (Subtype.ext ?_)) (hr b)
      exact (Path.segment (ι a) (ι b)).target
  have : LocallyPathConnectedSpace X := by
    refine ⟨fun x => ⟨fun s => ⟨fun hs => ?_, fun ⟨t, ⟨ht, _⟩, hts⟩ =>
      Filter.mem_of_superset ht hts⟩⟩⟩
    obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.1 hs
    obtain ⟨B, hBV, hc, hB, hxB, hBU⟩ := nbhd hU hxU
    refine ⟨pathComponentIn U x, ⟨?_, isPathConnected_pathComponentIn hxU⟩,
      pathComponentIn_subset.trans hUs⟩
    refine Filter.mem_of_superset ((hB.preimage ι.continuous).mem_nhds hxB) fun y hy => ?_
    obtain ⟨γ, hγ⟩ := joined B hBV hc x y hxB hy
    refine ⟨γ, fun t => ?_⟩
    obtain ⟨v, hv, e⟩ := hγ t
    exact e ▸ hBU v hv
  have : Novikov.Fibering.HasGoodSets X := by
    refine ⟨fun {U} hU x hx => ?_⟩
    obtain ⟨B, hBV, hc, hB, hxB, hBU⟩ := nbhd hU hx
    let W : Set X := ι ⁻¹' B
    have hWU : W ⊆ U := fun y hy => hr y ▸ hBU (ι y) hy
    refine ⟨pathComponentIn W x, ⟨(hB.preimage ι.continuous).pathComponentIn x,
      isPathConnected_pathComponentIn (show x ∈ W from hxB), fun a b p q hp hq => ?_⟩,
      mem_pathComponentIn_self hxB, pathComponentIn_subset.trans hWU⟩
    have hpW (t) : ι (p t) ∈ B := pathComponentIn_subset (F := W) (hp (mem_range_self t))
    have hqW (t) : ι (q t) ∈ B := pathComponentIn_subset (F := W) (hq (mem_range_self t))
    have mix (s t : I) : (1 - (s : ℝ)) • ι (p t) + (s : ℝ) • ι (q t) ∈ B :=
      hc (hpW t) (hqW t) (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
    have hc₁ : Continuous fun w : I × I =>
        (1 - (w.1 : ℝ)) • ι (p w.2) + (w.1 : ℝ) • ι (q w.2) := by
      refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (ι.continuous.comp (p.continuous.comp continuous_snd))).add ?_
      exact (continuous_subtype_val.comp continuous_fst).smul
        (ι.continuous.comp (q.continuous.comp continuous_snd))
    have fix (z : X) (v : Fin N → ℝ) (hv : v ∈ V) (e : v = ι z) : r ⟨v, hv⟩ = z :=
      (congrArg r (Subtype.ext e)).trans (hr z)
    refine ⟨{ toFun := fun w => r ⟨_, hBV (mix w.1 w.2)⟩
              continuous_toFun := r.continuous.comp (hc₁.subtype_mk _)
              map_zero_left := fun t => fix _ _ _ ?_
              map_one_left := fun t => fix _ _ _ ?_
              prop' := fun s t ht => ?_ }⟩
    · change (1 - ((0 : I) : ℝ)) • ι (p t) + ((0 : I) : ℝ) • ι (q t) = ι (p t)
      simp
    · change (1 - ((1 : I) : ℝ)) • ι (p t) + ((1 : I) : ℝ) • ι (q t) = ι (q t)
      simp
    · change r ⟨_, hBV (mix s t)⟩ = p t
      refine fix _ _ _ ?_
      have e : q t = p t := by
        rcases ht with rfl | ht
        · rw [p.source, q.source]
        · rw [mem_singleton_iff] at ht
          rw [ht, p.target, q.target]
      rw [e, ← add_smul, sub_add_cancel, one_smul]
  have ιinj : Injective ι := fun a b h => by
    have h' : i a = i b := Subtype.ext h
    rw [← hr a, ← hr b, h']
  have : Small.{0} X := small_of_injective ιinj
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have : Small.{0} (Path x₀ x₀) :=
    small_of_injective (β := I → X) (f := fun p t => p t) fun p q h => DFunLike.coe_injective h
  have : Small.{0} (FundamentalGroup X x₀) :=
    small_of_surjective (α := Path x₀ x₀) (β := FundamentalGroup X x₀)
      (f := fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) fun g => by
        obtain ⟨p, hp⟩ := Quotient.mk_surjective (FundamentalGroup.toPath g)
        exact ⟨p, congrArg FundamentalGroup.fromPath hp⟩
  let e : Shrink.{0} (FundamentalGroup X x₀) ≃* FundamentalGroup X x₀ := Shrink.mulEquiv
  let : MulAction (Shrink.{0} (FundamentalGroup X x₀)) (Novikov.Fibering.PathCover x₀) :=
    MulAction.compHom _ e.toMonoidHom
  have hq := Novikov.Fibering.isQuotientCoveringMap_pathCover (x₀ := x₀)
  have hcs : ContinuousConstSMul (Shrink.{0} (FundamentalGroup X x₀))
      (Novikov.Fibering.PathCover x₀) :=
    ⟨fun g => hq.continuous_const_smul (e g)⟩
  have := Novikov.Fibering.simplyConnectedSpace_pathCover (x₀ := x₀)
  refine ⟨Shrink.{0} (FundamentalGroup X x₀), inferInstance,
    ⟨{ space := Novikov.Fibering.PathCover x₀
       proj := ⟨fun a => a.1, Novikov.Fibering.continuous_fst_pathCover⟩
       isQuotientCoveringMap :=
        { toIsQuotientMap := hq.toIsQuotientMap
          toContinuousConstSMul := hcs
          apply_eq_iff_mem_orbit := fun {a b} => ?_
          disjoint := fun a => ?_ } }⟩⟩
  · refine hq.apply_eq_iff_mem_orbit.trans ⟨fun ⟨g, hg⟩ => ⟨e.symm g, ?_⟩, fun ⟨g, hg⟩ => ⟨e g, hg⟩⟩
    change e (e.symm g) • b = a
    rw [e.apply_symm_apply]
    exact hg
  · obtain ⟨U, hU, h⟩ := hq.disjoint a
    refine ⟨U, hU, fun g hg => ?_⟩
    exact e.injective ((h (e g) hg).trans (map_one e).symm)

end Novikov.WallSurgery.Normal
