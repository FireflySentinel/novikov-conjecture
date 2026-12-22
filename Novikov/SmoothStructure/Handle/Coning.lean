module

public import Novikov.SmoothStructure.Handle.ConingCollar
public import Novikov.SmoothStructure.Handle.ConingBall

@[expose] public section

noncomputable section

open Set Function Topology Metric Bornology unitInterval

namespace Novikov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ConingData.exists_coned_ball [FiniteDimensional ℝ E]
    (hrank : 1 < Module.rank ℝ (E × ℝ)) (d : ConingData E) :
    ∃ κ : closedBall (0 : E × ℝ) 1 → E × I, Continuous κ ∧ Injective κ ∧ range κ = d.ball ∧
      ∀ w : closedBall (0 : E × ℝ) 1, ‖(w : E × ℝ)‖ = 1 →
        κ w = d.F (coningBoxPoint d.r d.a w) := by
  have : CompactSpace d.ball := isCompact_iff_compactSpace.mp d.isCompact_ball
  obtain ⟨eS, heS⟩ := d.exists_sphereHomeomorph
  obtain ⟨C⟩ := d.exists_collar eS heS
  set c : sphere (0 : E × ℝ) 1 × I → E × I := fun q => (C.map (eS q.1, q.2)).1 with hc
  have hcc : Continuous c :=
    continuous_subtype_val.comp (C.closedEmbedding.continuous.comp
      ((eS.continuous.comp continuous_fst).prodMk continuous_snd))
  have hci : Injective c := by
    intro q q' h
    have h1 := C.closedEmbedding.injective (Subtype.ext h)
    exact Prod.ext (eS.injective (Prod.mk.inj h1).1) (Prod.mk.inj h1).2
  have hcX : ∀ q, c q ∈ d.ball := fun q => (C.map (eS q.1, q.2)).2
  have hc0 : ∀ s, c (s, 0) = d.F (coningBoxPoint d.r d.a s) := fun s => by
    change (C.map (eS s, 0)).1 = _
    rw [C.zero, heS]
  have hW : d.ball \ range (fun s => c (s, 0)) = {p | d.M p < 1} := by
    ext p
    constructor
    · rintro ⟨hp, hnp⟩
      refine lt_of_le_of_ne (show d.M p ≤ 1 from hp) fun h => hnp ?_
      refine ⟨eS.symm ⟨⟨p, hp⟩, h⟩, ?_⟩
      change (C.map (eS (eS.symm ⟨⟨p, hp⟩, h⟩), 0)).1 = p
      rw [eS.apply_symm_apply, C.zero]
    · intro hp
      refine ⟨le_of_lt (show d.M p < 1 from hp), ?_⟩
      rintro ⟨s, rfl⟩
      have h1 : d.M (c (s, 0)) = 1 := (C.mem_iff (eS s, 0)).mpr rfl
      exact (ne_of_lt (show d.M (c (s, 0)) < 1 from hp)) h1
  have hW01 : ∀ p ∈ d.ball \ range (fun s => c (s, 0)), 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 := by
    rw [hW]
    exact fun p hp => d.level_mem_of_M_lt p hp
  have hopen : ∀ O : Set (sphere (0 : E × ℝ) 1 × I), IsOpen O →
      (∀ q ∈ O, q.2 ≠ 0 ∧ (q.2 : ℝ) < 1) → IsOpen (c '' O) := by
    intro O hO h01
    have he : c '' O = Subtype.val '' (C.map '' (Prod.map eS id '' O)) := by
      simp only [image_image]
      rfl
    have h01' : ∀ q ∈ Prod.map eS id '' O, (q : d.face × I).2 ≠ 0 ∧ (q.2 : ℝ) < 1 := by
      rintro _ ⟨q, hq, rfl⟩
      exact h01 q hq
    rw [he]
    exact d.isOpen_image_collar C _ ((eS.isOpenMap.prodMap IsOpenMap.id) _ hO) h01'
  have hK : IsCompact (d.ball \ c '' {q | (q.2 : ℝ) < 1 / 2}) := by
    have he : c '' {q | (q.2 : ℝ) < 1 / 2} =
        Subtype.val '' (C.map '' {q | (q.2 : ℝ) < 1 / 2}) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨_, ⟨(eS q.1, q.2), hq, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        refine ⟨(eS.symm q.1, q.2), hq, ?_⟩
        change (C.map (eS (eS.symm q.1), q.2)).1 = (C.map q).1
        rw [eS.apply_symm_apply]
    rw [he]
    exact d.isCompact_ball_diff_collar C
  obtain ⟨φ, hφ, hφr, hφm⟩ := exists_inner_ball hrank d.ball c hcc hci hcX
    (hW ▸ d.isOpen_M_lt) hW01 hopen hK
  obtain ⟨κ, hκc, hκi, hκr, hκs⟩ := exists_glued_ball d.ball c hcc hci hcX φ hφ hφr hφm
  refine ⟨κ, hκc, hκi, hκr, fun w hw => ?_⟩
  rw [hκs w hw, hc0]

theorem exists_coned_homeomorph [FiniteDimensional ℝ E] (hrank : 1 < Module.rank ℝ (E × ℝ))
    (ψ : {x : E | x ≠ 0} × I ≃ₜ {x : E | x ≠ 0} × I) {r a b : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (h0 : ∀ z, z.2 = 0 → ψ z = z)
    (hfix : ∀ z, ‖(z.1 : E)‖ < 2 * r → (z.2 : ℝ) < b → ψ z = z)
    (htop : ∀ z, (ψ z).2 = 1 ↔ z.2 = 1) :
    ∃ Φ : E × I ≃ₜ E × I, (∀ z : E × I, r ≤ ‖z.1‖ ∨ (z.2 : ℝ) ≤ a →
        Φ z = puncturedExtension ψ z) ∧ ∀ z, (Φ z).2 = 1 ↔ z.2 = 1 := by
  classical
  obtain ⟨κ, hκc, hκinj, hκr, hκs⟩ :=
    ConingData.exists_coned_ball hrank ⟨ψ, r, a, b, hr, ha, hab, hb, h0, hfix, htop⟩
  change range κ = {p | ‖coningBoxCoord r a (puncturedExtension ψ.symm p)‖ ≤ 1} at hκr
  change ∀ w : closedBall (0 : E × ℝ) 1, ‖(w : E × ℝ)‖ = 1 →
    κ w = puncturedExtension ψ (coningBoxPoint r a w) at hκs
  have ha1 : a < 1 := hab.trans hb
  set F : E × I → E × I := puncturedExtension ψ with hF
  set G : E × I → E × I := puncturedExtension ψ.symm with hG
  have hGF : ∀ z, G (F z) = z := puncturedExtension_leftInverse ψ
  have hFG : ∀ p, F (G p) = p := puncturedExtension_rightInverse ψ
  set N : E × I → ℝ := fun z => ‖coningBoxCoord r a z‖ with hN
  have hbm : ∀ z, N z ≤ 1 → coningBoxCoord r a z ∈ closedBall (0 : E × ℝ) 1 := fun z hz =>
    mem_closedBall_zero_iff.mpr hz
  set Φ : E × I → E × I := fun z => if hz : N z ≤ 1 then κ ⟨_, hbm z hz⟩ else F z with hΦ
  have hΦin : ∀ (z : E × I) (hz : N z ≤ 1), Φ z = κ ⟨_, hbm z hz⟩ := fun z hz => dite_eq_left hz
  have hΦout : ∀ z : E × I, ¬ N z ≤ 1 → Φ z = F z := fun z hz => dite_eq_right hz
  have hfar : ∀ z : E × I, r ≤ ‖z.1‖ ∨ (z.2 : ℝ) ≤ a → 1 ≤ N z := by
    intro z hz
    refine not_lt.mp fun h => ?_
    have h1 := (norm_coningBoxCoord_lt_iff hr ha1 z).mp h
    rcases hz with h2 | h2
    · exact h1.1.not_ge h2
    · exact h1.2.1.not_ge h2
  have hΦsph : ∀ z, N z = 1 → Φ z = F z := by
    intro z hz
    rw [hΦin z hz.le, hκs _ hz, coningBoxPoint_coningBoxCoord hr ha1]
  have hΦfar : ∀ z : E × I, r ≤ ‖z.1‖ ∨ (z.2 : ℝ) ≤ a → Φ z = F z := by
    intro z hz
    by_cases h : N z ≤ 1
    · exact hΦsph z (le_antisymm h (hfar z hz))
    · exact hΦout z h
  have hXin : ∀ (z : E × I) (hz : N z ≤ 1), ‖coningBoxCoord r a (G (Φ z))‖ ≤ 1 := by
    intro z hz
    have h1 : Φ z ∈ range κ := by
      rw [hΦin z hz]
      exact mem_range_self _
    rwa [hκr] at h1
  have hinj : Injective Φ := by
    intro z z' h
    by_cases hz : N z ≤ 1 <;> by_cases hz' : N z' ≤ 1
    · rw [hΦin z hz, hΦin z' hz'] at h
      have h1 := congrArg (fun w : closedBall (0 : E × ℝ) 1 => coningBoxPoint r a (w : E × ℝ))
          (hκinj h)
      simpa only [coningBoxPoint_coningBoxCoord hr ha1] using h1
    · have h1 := hXin z hz
      rw [h, hΦout z' hz', hGF] at h1
      exact absurd h1 hz'
    · have h1 := hXin z' hz'
      rw [← h, hΦout z hz, hGF] at h1
      exact absurd h1 hz
    · rw [hΦout z hz, hΦout z' hz'] at h
      exact (puncturedExtension_leftInverse ψ).injective h
  have hsurj : Surjective Φ := by
    intro p
    by_cases hp : ‖coningBoxCoord r a (G p)‖ ≤ 1
    · have h1 : p ∈ range κ := by
        rw [hκr]
        exact hp
      obtain ⟨w, hw⟩ := h1
      have h2 : coningBoxCoord r a (coningBoxPoint r a (w : E × ℝ)) = w :=
        coningBoxCoord_coningBoxPoint hr ha.le ha1 (mem_closedBall_zero_iff.mp w.2)
      have h3 : N (coningBoxPoint r a w) ≤ 1 := by
        change ‖coningBoxCoord r a (coningBoxPoint r a (w : E × ℝ))‖ ≤ 1
        rw [h2]
        exact mem_closedBall_zero_iff.mp w.2
      refine ⟨coningBoxPoint r a w, ?_⟩
      rw [hΦin _ h3, ← hw]
      exact congrArg κ (Subtype.ext h2)
    · exact ⟨G p, (hΦout (G p) hp).trans (hFG p)⟩
  have hbox : IsClosed {z | N z ≤ 1} :=
    isClosed_le (continuous_coningBoxCoord r a).norm continuous_const
  have hfarc : IsClosed {z : E × I | r ≤ ‖z.1‖ ∨ (z.2 : ℝ) ≤ a} :=
    (isClosed_le continuous_const continuous_fst.norm).union
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hcin : ContinuousOn Φ {z | N z ≤ 1} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun z : {z | N z ≤ 1} => κ ⟨_, hbm z.1 z.2⟩ :=
      hκc.comp (((continuous_coningBoxCoord r a).comp continuous_subtype_val).subtype_mk _)
    exact h1.congr fun z => (hΦin z.1 z.2).symm
  have hcout : ContinuousOn Φ {z : E × I | r ≤ ‖z.1‖ ∨ (z.2 : ℝ) ≤ a} := by
    have h1 : ContinuousOn F {z : E × I | r ≤ ‖z.1‖ ∨ (z.2 : ℝ) ≤ a} := by
      intro z hz
      refine (continuousAt_puncturedExtension ψ ψ.continuous (by linarith : 0 < 2 * r) hfix z
        ?_).continuousWithinAt
      rcases hz with h | h
      · exact Or.inl (norm_pos_iff.mp (hr.trans_le h))
      · exact Or.inr (h.trans_lt hab)
    exact h1.congr hΦfar
  have hcover : {z | N z ≤ 1} ∪ {z : E × I | r ≤ ‖z.1‖ ∨ (z.2 : ℝ) ≤ a} = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : N z ≤ 1
    · exact Or.inl hz
    refine Or.inr (not_not.mp fun h => hz ((norm_coningBoxCoord_le_iff hr ha1 z).mpr ?_))
    rw [mem_ofPred_eq, not_or, not_le, not_le] at h
    exact ⟨h.1.le, h.2.le⟩
  have hΦc : Continuous Φ := by
    refine continuousOn_univ.mp ?_
    rw [← hcover]
    exact hcin.union_of_isClosed hcout hbox hfarc
  have hboxc : IsCompact {z | N z ≤ 1} := by
    refine IsCompact.of_isClosed_subset ((isCompact_closedBall (0 : E) r).prod
      (isCompact_univ (X := I))) hbox fun z hz => ⟨?_, mem_univ _⟩
    exact mem_closedBall_zero_iff.mpr ((norm_coningBoxCoord_le_iff hr ha1 z).mp hz).1
  have hclosed : IsClosedMap Φ := by
    intro C hC
    have he : Φ '' C = Φ '' (C ∩ {z | N z ≤ 1}) ∪
        G ⁻¹' (C ∩ {z : E × I | r ≤ ‖z.1‖ ∨ (z.2 : ℝ) ≤ a}) := by
      have h1 : G ⁻¹' (C ∩ {z : E × I | r ≤ ‖z.1‖ ∨ (z.2 : ℝ) ≤ a}) =
          Φ '' (C ∩ {z : E × I | r ≤ ‖z.1‖ ∨ (z.2 : ℝ) ≤ a}) := by
        rw [image_congr (fun z hz => hΦfar z hz.2)]
        exact (congrFun (image_eq_preimage_of_inverse (puncturedExtension_leftInverse ψ)
          (puncturedExtension_rightInverse ψ)) _).symm
      rw [h1, ← image_union, ← inter_union_distrib_left, hcover, inter_univ]
    rw [he]
    refine IsClosed.union ((hboxc.inter_left hC).image_of_continuousOn
      (hcin.mono inter_subset_right)).isClosed ?_
    exact isClosed_preimage_puncturedExtension ψ hr hab h0 hfix (hC.inter hfarc) fun z hz => hz.2
  refine ⟨(Equiv.ofBijective Φ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hΦc hclosed,
    hΦfar, fun z => ?_⟩
  change (Φ z).2 = 1 ↔ z.2 = 1
  have hFtop : ∀ z, (F z).2 = 1 ↔ z.2 = 1 := puncturedExtension_top ψ htop
  have htopsph : ∀ z : E × I, N z ≤ 1 → z.2 = 1 → N z = 1 := by
    intro z hz h
    refine le_antisymm hz (not_lt.mp fun h1 => ?_)
    have h2 := ((norm_coningBoxCoord_lt_iff hr ha1 z).mp h1).2.2
    rw [h] at h2
    exact lt_irrefl _ h2
  by_cases hz : N z ≤ 1
  swap
  · rw [hΦout z hz]
    exact hFtop z
  constructor
  · intro h
    have h1 : (G (Φ z)).2 = 1 := (hFtop _).mp (by rwa [hFG])
    have h2 : N (G (Φ z)) ≤ 1 := hXin z hz
    have h3 : Φ (G (Φ z)) = Φ z := (hΦsph _ (htopsph _ h2 h1)).trans (hFG _)
    rwa [hinj h3] at h1
  · intro h
    rw [hΦsph z (htopsph z hz h)]
    exact (hFtop z).mpr h

def coningLevelValue (k t : ℝ) : ℝ := k * t / (1 + (k - 1) * t)

theorem coningLevelValue_denom_pos {k t : ℝ} (hk : 0 < k) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 + (k - 1) * t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]
    norm_num
  · nlinarith [mul_pos hk h, ht.2]

theorem coningLevelValue_mem {k t : ℝ} (hk : 0 < k) (ht : t ∈ Icc (0 : ℝ) 1) :
    coningLevelValue k t ∈ Icc (0 : ℝ) 1 := by
  have h := coningLevelValue_denom_pos hk ht
  refine ⟨div_nonneg (mul_nonneg hk.le ht.1) h.le, ?_⟩
  rw [coningLevelValue, div_le_one h]
  nlinarith [ht.2]

theorem coningLevelValue_inv {k t : ℝ} (hk : 0 < k) (ht : t ∈ Icc (0 : ℝ) 1) :
    coningLevelValue k⁻¹ (coningLevelValue k t) = t := by
  have h := (coningLevelValue_denom_pos hk ht).ne'
  have key : ∀ D : ℝ, D ≠ 0 → D = 1 + (k - 1) * t →
      k⁻¹ * (k * t / D) / (1 + (k⁻¹ - 1) * (k * t / D)) = t := by
    intro D hD he
    have h2 : k⁻¹ * (k * t / D) = t / D := by
      rw [mul_div_assoc', inv_mul_cancel_left₀ hk.ne']
    have h3 : 1 + (k⁻¹ - 1) * (k * t / D) = 1 / D := by
      rw [sub_mul, one_mul, h2, eq_div_iff hD, add_mul, sub_mul, div_mul_cancel₀ _ hD,
        div_mul_cancel₀ _ hD, one_mul, he]
      ring
    rw [h2, h3, div_div_div_cancel_right₀ hD, div_one]
  exact key _ h rfl

theorem coningLevelValue_eq_one_iff {k t : ℝ} (hk : 0 < k) (ht : t ∈ Icc (0 : ℝ) 1) :
    coningLevelValue k t = 1 ↔ t = 1 := by
  rw [coningLevelValue, div_eq_one_iff_eq (coningLevelValue_denom_pos hk ht).ne']
  constructor <;> intro h <;> linarith

theorem coningLevelValue_one (t : ℝ) : coningLevelValue 1 t = t := by
  rw [coningLevelValue, sub_self, zero_mul, add_zero, div_one, one_mul]

def coningLevelHomeomorph {Y : Type*} [TopologicalSpace Y] (k : Y → ℝ) (hk : Continuous k)
    (hk0 : ∀ y, 0 < k y) : Y × I ≃ₜ Y × I where
  toFun z := (z.1, ⟨coningLevelValue (k z.1) z.2, coningLevelValue_mem (hk0 _) z.2.2⟩)
  invFun z := (z.1, ⟨coningLevelValue (k z.1)⁻¹ z.2,
      coningLevelValue_mem (inv_pos.mpr (hk0 _)) z.2.2⟩)
  left_inv z := Prod.ext rfl (Subtype.ext (coningLevelValue_inv (hk0 _) z.2.2))
  right_inv z := Prod.ext rfl (Subtype.ext (by
    have h := coningLevelValue_inv (inv_pos.mpr (hk0 z.1)) z.2.2
    rwa [inv_inv] at h))
  continuous_toFun := by
    have h1 : Continuous fun z : Y × I => k z.1 := hk.comp continuous_fst
    have h2 : Continuous fun z : Y × I => (z.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    exact continuous_fst.prodMk (((h1.mul h2).div (continuous_const.add
      ((h1.sub continuous_const).mul h2)) fun z =>
        (coningLevelValue_denom_pos (hk0 _) z.2.2).ne').subtype_mk _)
  continuous_invFun := by
    have h1 : Continuous fun z : Y × I => (k z.1)⁻¹ :=
      (hk.comp continuous_fst).inv₀ fun z => (hk0 _).ne'
    have h2 : Continuous fun z : Y × I => (z.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    exact continuous_fst.prodMk (((h1.mul h2).div (continuous_const.add
      ((h1.sub continuous_const).mul h2)) fun z =>
        (coningLevelValue_denom_pos (inv_pos.mpr (hk0 _)) z.2.2).ne').subtype_mk _)

theorem exists_coning_fill {m : ℕ} (hm : 2 ≤ m)
    (φ : ({x : EuclideanSpace ℝ (Fin m) | x ≠ 0} × unitInterval) ≃ₜ
      ({x : EuclideanSpace ℝ (Fin m) | x ≠ 0} × unitInterval))
    (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1)
    (hid : ∀ z, (z.2 : ℝ) ≤ l → φ z = z)
    (htop : ∀ z, (φ z).2 = 1 ↔ z.2 = 1) :
    ∃ Φ : (EuclideanSpace ℝ (Fin m) × unitInterval) ≃ₜ
        (EuclideanSpace ℝ (Fin m) × unitInterval),
      (∀ z, (z.2 : ℝ) ≤ l → Φ z = z) ∧
      (∀ z, (Φ z).2 = 1 ↔ z.2 = 1) ∧
      (∀ (x : {x : EuclideanSpace ℝ (Fin m) | x ≠ 0}) (t : unitInterval), 1 ≤ ‖x.1‖ →
        Φ (x.1, t) = ((φ (x, t)).1.1, (φ (x, t)).2)) := by
  have h0 : ∀ z : {x : EuclideanSpace ℝ (Fin m) | x ≠ 0} × I, z.2 = 0 → φ z = z := fun z hz =>
    hid z (by rw [hz, Set.Icc.coe_zero]; exact hl0.le)
  obtain ⟨ε, hε, hfar⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ z : {x : EuclideanSpace ℝ (Fin m) | x ≠ 0} × I, 1 ≤ ‖z.1.1‖ → ε ≤ ‖(φ z).1.1‖ := by
    obtain ⟨ε, hε, h⟩ := exists_puncturedExtension_norm_lt φ.symm
      (fun z hz => φ.symm_apply_eq.mpr (h0 z hz).symm) one_pos
    refine ⟨ε, hε, fun z hz => not_lt.mp fun hc => ?_⟩
    have h1 := h _ hc
    rw [φ.symm_apply_apply] at h1
    exact hz.not_gt h1
  set ρ : ℝ := min ε 1 with hρ
  have hρ0 : 0 < ρ := lt_min hε one_pos
  set k : {x : EuclideanSpace ℝ (Fin m) | x ≠ 0} → ℝ := fun x =>
    1 + max 0 (min 1 (2 - 2 * ‖x.1‖ / ρ)) with hk
  have hkc : Continuous k := continuous_const.add (continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_const.mul continuous_subtype_val.norm).div_const ρ))))
  have hk1 : ∀ x, 1 ≤ k x := fun x => le_add_of_nonneg_right (le_max_left _ _)
  have hk0 : ∀ x, 0 < k x := fun x => one_pos.trans_le (hk1 x)
  have hkfar : ∀ x : {x : EuclideanSpace ℝ (Fin m) | x ≠ 0}, ρ ≤ ‖x.1‖ → k x = 1 := by
    intro x hx
    have h1 : 2 ≤ 2 * ‖x.1‖ / ρ := by
      rw [le_div_iff₀ hρ0]
      linarith
    change 1 + max 0 (min 1 (2 - 2 * ‖x.1‖ / ρ)) = 1
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), add_zero]
  have hknear : ∀ x : {x : EuclideanSpace ℝ (Fin m) | x ≠ 0}, ‖x.1‖ ≤ ρ / 2 → k x = 2 := by
    intro x hx
    have h1 : 2 * ‖x.1‖ / ρ ≤ 1 := by
      rw [div_le_one hρ0]
      linarith
    change 1 + max 0 (min 1 (2 - 2 * ‖x.1‖ / ρ)) = 2
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_add_one_eq_two]
  set e := coningLevelHomeomorph k hkc hk0 with he
  set ψ := e.symm.trans (φ.trans e) with hψ
  have hψfix : ∀ z, φ (e.symm z) = e.symm z → ψ z = z := by
    intro z hz
    change e (φ (e.symm z)) = z
    rw [hz, e.apply_symm_apply]
  have hlow : ∀ z, (z.2 : ℝ) ≤ l → ψ z = z := by
    intro z hz
    refine hψfix z (hid _ (le_trans ?_ hz))
    change coningLevelValue (k z.1)⁻¹ z.2 ≤ z.2
    have hki : 0 < (k z.1)⁻¹ := inv_pos.mpr (hk0 _)
    have hki1 : (k z.1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hk1 _)
    rw [coningLevelValue, div_le_iff₀ (coningLevelValue_denom_pos hki z.2.2)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hki1) z.2.2.1) (sub_nonneg.mpr z.2.2.2)]
  set b : ℝ := 2 * l / (1 + l) with hb
  have hlb : l < b := by
    rw [hb, lt_div_iff₀ (by linarith)]
    nlinarith
  have hb1 : b < 1 := by
    rw [hb, div_lt_one (by linarith)]
    linarith
  have hnear : ∀ z : {x : EuclideanSpace ℝ (Fin m) | x ≠ 0} × I, ‖z.1.1‖ < 2 * (ρ / 4) →
      (z.2 : ℝ) < b → ψ z = z := by
    intro z hz hzb
    refine hψfix z (hid _ ?_)
    change coningLevelValue (k z.1)⁻¹ z.2 ≤ l
    have h2 : k z.1 = 2 := hknear _ (by linarith)
    have h3 : (0 : ℝ) < 1 + (2⁻¹ - 1) * z.2 := coningLevelValue_denom_pos (by norm_num) z.2.2
    have h4 : (z.2 : ℝ) * (1 + l) < 2 * l := (lt_div_iff₀ (by linarith)).mp hzb
    rw [h2, coningLevelValue, div_le_iff₀ h3]
    nlinarith
  have hψtop : ∀ z, (ψ z).2 = 1 ↔ z.2 = 1 := by
    have h1 : ∀ z, (e z).2 = 1 ↔ z.2 = 1 := fun z => by
      rw [Subtype.ext_iff, Subtype.ext_iff]
      exact coningLevelValue_eq_one_iff (hk0 _) z.2.2
    intro z
    change (e (φ (e.symm z))).2 = 1 ↔ z.2 = 1
    rw [h1, htop, ← h1, e.apply_symm_apply]
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) := by
    refine Module.one_lt_rank_of_one_lt_finrank ?_
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    lia
  obtain ⟨Φ, hΦ, hΦtop⟩ := exists_coned_homeomorph hrank ψ (r := ρ / 4) (a := (l + b) / 2)
    (b := b) (by linarith) (by linarith) (by linarith) hb1
    (fun z hz => hlow z (by rw [hz, Set.Icc.coe_zero]; exact hl0.le)) hnear hψtop
  refine ⟨Φ, fun z hz => ?_, hΦtop, fun x t hx => ?_⟩
  · rw [hΦ z (Or.inr (by linarith))]
    by_cases h : z.1 = 0
    · exact puncturedExtension_of_eq ψ z h
    · rw [puncturedExtension_of_ne ψ z h, hlow (⟨z.1, h⟩, z.2) hz]
  · have hρ1 : ρ ≤ 1 := min_le_right _ _
    have h1 : ψ (x, t) = φ (x, t) := by
      have h2 : k x = 1 := hkfar x (hρ1.trans hx)
      have h3 : e.symm (x, t) = (x, t) := by
        refine Prod.ext rfl (Subtype.ext ?_)
        change coningLevelValue (k x)⁻¹ t = t
        rw [h2, inv_one, coningLevelValue_one]
      have h4 : k (φ (x, t)).1 = 1 := hkfar _ ((min_le_left _ _).trans (hfar (x, t) hx))
      change e (φ (e.symm (x, t))) = φ (x, t)
      rw [h3]
      refine Prod.ext rfl (Subtype.ext ?_)
      change coningLevelValue (k (φ (x, t)).1) (φ (x, t)).2 = (φ (x, t)).2
      rw [h4, coningLevelValue_one]
    rw [hΦ (x.1, t) (Or.inl (show ρ / 4 ≤ ‖x.1‖ by linarith)),
      puncturedExtension_val ψ (x, t), h1]

end Novikov
