module

public import Novikov.StableHomeomorphism.Schoenflies

@[expose] public section

noncomputable section

open Set Function Topology Metric Bornology unitInterval

namespace Novikov

variable {E : Type*} [NormedAddCommGroup E]

def coningIncl (p : E × I) : E × ℝ := (p.1, (p.2 : ℝ))

def coningProj (w : E × ℝ) : E × I := (w.1, projIcc 0 1 zero_le_one w.2)

theorem continuous_coningIncl : Continuous (coningIncl (E := E)) :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem continuous_coningProj : Continuous (coningProj (E := E)) :=
  continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)

omit [NormedAddCommGroup E] in
theorem coningProj_coningIncl (p : E × I) : coningProj (coningIncl p) = p :=
  Prod.ext rfl (projIcc_val zero_le_one p.2)

omit [NormedAddCommGroup E] in
theorem coningIncl_injective : Injective (coningIncl (E := E)) :=
  LeftInverse.injective coningProj_coningIncl

theorem isOpen_image_coningIncl {W : Set (E × I)} (hW : IsOpen W)
    (h01 : ∀ p ∈ W, 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1) : IsOpen (coningIncl '' W) := by
  have he : coningIncl '' W = {w : E × ℝ | w.2 ∈ Ioo (0 : ℝ) 1} ∩ coningProj ⁻¹' W := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨h01 p hp, ?_⟩
      rwa [mem_preimage, coningProj_coningIncl]
    · rintro ⟨hw, hp⟩
      refine ⟨coningProj w, hp, Prod.ext rfl ?_⟩
      change (projIcc (0 : ℝ) 1 zero_le_one w.2 : ℝ) = w.2
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hw)]
  rw [he]
  exact (isOpen_Ioo.preimage continuous_snd).inter (hW.preimage continuous_coningProj)

theorem coningTime_mem (v : Ioo (-1 : ℝ) 1) : 1 / 2 - (v : ℝ) / 4 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [v.2.2], by linarith [v.2.1]⟩

def coningTime (v : Ioo (-1 : ℝ) 1) : I := ⟨1 / 2 - (v : ℝ) / 4, coningTime_mem v⟩

def coningHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem continuous_coningTime : Continuous coningTime :=
  (continuous_const.sub (continuous_subtype_val.div_const 4)).subtype_mk _

theorem coningTime_zero (v : Ioo (-1 : ℝ) 1) (hv : (v : ℝ) = 0) : coningTime v = coningHalf := by
  refine Subtype.ext ?_
  change 1 / 2 - (v : ℝ) / 4 = 1 / 2
  rw [hv, zero_div, sub_zero]

theorem isOpenMap_coningTime : IsOpenMap coningTime := by
  intro W hW
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun v => 1 / 2 - v / 4
      invFun := fun t => 2 - 4 * t
      left_inv := fun v => by ring
      right_inv := fun t => by ring
      continuous_toFun := continuous_const.sub (continuous_id.div_const 4)
      continuous_invFun := continuous_const.sub (continuous_const.mul continuous_id) }
  have h1 : IsOpen (e '' (Subtype.val '' W)) :=
    e.isOpenMap _ (isOpen_Ioo.isOpenMap_subtype_val _ hW)
  have he : coningTime '' W = Subtype.val ⁻¹' (e '' (Subtype.val '' W)) := by
    rw [← image_comp]
    ext t
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, congrArg Subtype.val h⟩,
      fun ⟨v, hv, h⟩ => ⟨v, hv, Subtype.ext h⟩⟩
  rw [he]
  exact h1.preimage continuous_subtype_val

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_inner_ball (hrank : 1 < Module.rank ℝ (E × ℝ)) (X : Set (E × I))
    (c : sphere (0 : E × ℝ) 1 × I → E × I) (hcc : Continuous c)
    (hci : Injective c) (hcX : ∀ q, c q ∈ X)
    (hW : IsOpen (X \ range fun s => c (s, 0)))
    (hW01 : ∀ p ∈ X \ range fun s => c (s, 0), 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1)
    (hopen : ∀ O : Set (sphere (0 : E × ℝ) 1 × I), IsOpen O →
      (∀ q ∈ O, q.2 ≠ 0 ∧ (q.2 : ℝ) < 1) → IsOpen (c '' O))
    (hK : IsCompact (X \ c '' {q | (q.2 : ℝ) < 1 / 2})) :
    ∃ φ : closedBall (0 : E × ℝ) 1 → E × ℝ, IsEmbedding φ ∧
      range φ = coningIncl '' (X \ c '' {q | (q.2 : ℝ) < 1 / 2}) ∧
      ∀ (s : sphere (0 : E × ℝ) 1) (x : closedBall (0 : E × ℝ) 1), (x : E × ℝ) = s →
        φ x = coningIncl (c (s, coningHalf)) := by
  set h : Bicollar (E × ℝ) → E × ℝ := fun q => coningIncl (c (q.1, coningTime q.2)) with hh'
  have hcpos : ∀ q : sphere (0 : E × ℝ) 1 × I, q.2 ≠ 0 → c q ∈ X \ range fun s => c (s, 0) := by
    intro q hq
    refine ⟨hcX q, fun ⟨s, hs⟩ => hq ?_⟩
    exact (congrArg Prod.snd (hci hs)).symm
  have hh : IsOpenEmbedding h := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_coningIncl.comp (hcc.comp (continuous_fst.prodMk
        (continuous_coningTime.comp continuous_snd)))) ?_ ?_
    · intro q q' hq
      have h1 := hci (coningIncl_injective hq)
      have h2 : 1 / 2 - (q.2 : ℝ) / 4 = 1 / 2 - (q'.2 : ℝ) / 4 :=
        congrArg (fun z : sphere (0 : E × ℝ) 1 × I => (z.2 : ℝ)) h1
      have h3 : q.1 = q'.1 := congrArg (fun z : sphere (0 : E × ℝ) 1 × I => z.1) h1
      exact Prod.ext h3 (Subtype.ext (by linarith))
    · intro W hWo
      have he : h '' W = coningIncl '' (c '' (Prod.map id coningTime '' W)) := by
        simp only [image_image]
        rfl
      have h01 : ∀ q ∈ Prod.map id coningTime '' W,
          (q : sphere (0 : E × ℝ) 1 × I).2 ≠ 0 ∧ (q.2 : ℝ) < 1 := by
        rintro _ ⟨q, -, rfl⟩
        have h1 : (0 : ℝ) < 1 / 2 - (q.2 : ℝ) / 4 := by linarith [q.2.2.2]
        refine ⟨fun h => h1.ne' (congrArg Subtype.val h), ?_⟩
        change 1 / 2 - (q.2 : ℝ) / 4 < 1
        linarith [q.2.2.1]
      rw [he]
      refine isOpen_image_coningIncl
        (hopen _ ((IsOpenMap.id.prodMap isOpenMap_coningTime) _ hWo) h01) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hW01 _ (hcpos q (h01 q hq).1)
  obtain ⟨D, hDo, hDb, hDc, hDS, hWc, hfr, φ, hφ, hφr, hφm⟩ := exists_ball_of_bicollar hh hrank
  set S : Set (E × ℝ) := middleSphere h with hS
  have hmemS : ∀ w, w ∈ S ↔ ∃ s, coningIncl (c (s, coningHalf)) = w := by
    intro w
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.1, by rw [hh', ← coningTime_zero q.2 hq]⟩
    · rintro ⟨s, rfl⟩
      let v : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
      exact ⟨(s, v), rfl, by
        change coningIncl (c (s, coningTime v)) = coningIncl (c (s, coningHalf))
        rw [coningTime_zero v rfl]⟩
  set Plt : Set (E × I) := c '' {q | (q.2 : ℝ) < 1 / 2} with hPlt
  set Ple : Set (E × I) := c '' {q | (q.2 : ℝ) ≤ 1 / 2} with hPle
  set B : Set (E × I) := range fun s => c (s, 0) with hB
  have hbdPlt : B ⊆ Plt := by
    rintro _ ⟨s, rfl⟩
    refine ⟨(s, 0), ?_, rfl⟩
    change ((0 : I) : ℝ) < 1 / 2
    rw [Set.Icc.coe_zero]
    norm_num
  have hmidPlt : ∀ s, c (s, coningHalf) ∉ Plt := by
    rintro s ⟨q, hq, he⟩
    rw [hci he] at hq
    exact lt_irrefl (1 / 2 : ℝ) hq
  set Din : Set (E × ℝ) := coningIncl '' ((X \ B) \ Ple) with hDin
  set K : Set (E × I) := X \ Plt with hKdef
  set Dout : Set (E × ℝ) := (coningIncl '' K)ᶜ with hDout
  have hDino : IsOpen Din := by
    have hPlec : IsCompact Ple := by
      have : CompactSpace (sphere (0 : E × ℝ) 1) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      exact (isClosed_le (continuous_subtype_val.comp continuous_snd)
        continuous_const).isCompact.image hcc
    exact isOpen_image_coningIncl (hW.sdiff hPlec.isClosed) fun p hp => hW01 p hp.1
  have hDouto : IsOpen Dout := (hK.image continuous_coningIncl).isClosed.isOpen_compl
  have hinK : Din ⊆ coningIncl '' K := by
    refine image_mono fun p hp => ⟨hp.1.1, fun ⟨q, hq, he⟩ => hp.2 ⟨q, ?_, he⟩⟩
    exact le_of_lt (show (q.2 : ℝ) < 1 / 2 from hq)
  have hdisj : Disjoint Din Dout := disjoint_compl_right.mono_left hinK
  have hSK : S ⊆ coningIncl '' K := by
    intro w hw
    obtain ⟨s, rfl⟩ := (hmemS w).mp hw
    exact mem_image_of_mem _ ⟨hcX _, hmidPlt s⟩
  have hDinS : ∀ w ∈ Din, w ∉ S := by
    rintro _ ⟨p, hp, rfl⟩ hw
    obtain ⟨s, he⟩ := (hmemS _).mp hw
    exact hp.2 ⟨(s, coningHalf), show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl,
      coningIncl_injective he⟩
  have hcover : Sᶜ ⊆ Din ∪ Dout := by
    intro w hw
    by_cases hwK : w ∈ coningIncl '' K
    swap
    · exact Or.inr hwK
    obtain ⟨p, ⟨hp, hpP⟩, rfl⟩ := hwK
    refine Or.inl ⟨p, ⟨⟨hp, fun h => hpP (hbdPlt h)⟩, fun ⟨q, hq, he⟩ => ?_⟩, rfl⟩
    rcases lt_or_eq_of_le (show (q.2 : ℝ) ≤ 1 / 2 from hq) with hu | hu
    · exact hpP ⟨q, hu, he⟩
    · refine hw ((hmemS _).mpr ⟨q.1, ?_⟩)
      rw [← he]
      exact congrArg (fun u => coningIncl (c (q.1, u))) (Subtype.ext hu.symm)
  set W : Set (E × ℝ) := (D ∪ S)ᶜ with hWdef
  have hWo : IsOpen W := by
    have h1 : closure D = D ∪ S := by
      rw [closure_eq_self_union_frontier, hfr]
    rw [hWdef, ← h1]
    exact isClosed_closure.isOpen_compl
  have hDW : ∀ w, w ∈ S ∨ w ∈ D ∨ w ∈ W := by
    intro w
    by_cases h : w ∈ D ∪ S
    · rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hWS : W ⊆ Sᶜ := compl_subset_compl.mpr subset_union_right
  have hDside : D ⊆ Din ∨ D ⊆ Dout :=
    hDc.isPreconnected.subset_or_subset hDino hDouto hdisj (hDS.trans hcover)
  have hWside : W ⊆ Din ∨ W ⊆ Dout :=
    hWc.isPreconnected.subset_or_subset hDino hDouto hdisj (hWS.trans hcover)
  have hDinne : Din.Nonempty := by
    have hs : ((0, 1) : E × ℝ) ∈ sphere (0 : E × ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one]
    let u : I := ⟨3 / 4, by norm_num, by norm_num⟩
    have hu : u ≠ 0 := fun h => by
      have h2 := congrArg Subtype.val h
      change (3 / 4 : ℝ) = 0 at h2
      norm_num at h2
    refine ⟨_, c (⟨_, hs⟩, u), ⟨hcpos _ hu, fun ⟨q, hq, he⟩ => ?_⟩, rfl⟩
    rw [hci he] at hq
    change (3 / 4 : ℝ) ≤ 1 / 2 at hq
    norm_num at hq
  have hDoutunb : ¬ Dout ⊆ D := by
    intro hsub
    refine NormedSpace.unbounded_univ ℝ (E × ℝ)
      ((hDb.union (hK.image continuous_coningIncl).isBounded).subset fun w _ => ?_)
    by_cases hw : w ∈ coningIncl '' K
    · exact Or.inr hw
    · exact Or.inl (hsub hw)
  have hDinD : D ⊆ Din := by
    refine hDside.resolve_right fun hDout' => ?_
    have hWin : W ⊆ Din := by
      refine hWside.resolve_right fun hWout => ?_
      obtain ⟨w, hw⟩ := hDinne
      rcases hDW w with h | h | h
      · exact hDinS w hw h
      · exact disjoint_left.mp hdisj hw (hDout' h)
      · exact disjoint_left.mp hdisj hw (hWout h)
    refine hDoutunb fun w hw => ?_
    rcases hDW w with h | h | h
    · exact absurd (hSK h) hw
    · exact h
    · exact absurd hw (disjoint_left.mp hdisj (hWin h))
  have hWout : W ⊆ Dout := by
    refine hWside.resolve_left fun hWin => ?_
    refine hDoutunb fun w hw => ?_
    rcases hDW w with h | h | h
    · exact absurd (hSK h) hw
    · exact h
    · exact absurd hw (disjoint_left.mp hdisj (hWin h))
  have hDeq : D = Din := by
    refine Subset.antisymm hDinD fun w hw => ?_
    rcases hDW w with h | h | h
    · exact absurd h (hDinS w hw)
    · exact h
    · exact absurd (hWout h) (disjoint_left.mp hdisj hw)
  have hrange : range φ = coningIncl '' K := by
    rw [hφr, hDeq]
    refine Subset.antisymm (union_subset hinK hSK) fun w hw => ?_
    by_cases hwS : w ∈ S
    · exact Or.inr hwS
    refine Or.inl ((hcover hwS).resolve_right fun h => h hw)
  refine ⟨φ, hφ, hrange, fun s x hx => ?_⟩
  let v : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  refine (hφm (s, v) x rfl hx).trans ?_
  change coningIncl (c (s, coningTime v)) = coningIncl (c (s, coningHalf))
  rw [coningTime_zero v rfl]

omit [FiniteDimensional ℝ E] in
theorem exists_glued_ball (X : Set (E × I)) (c : sphere (0 : E × ℝ) 1 × I → E × I)
    (hcc : Continuous c) (hci : Injective c) (hcX : ∀ q, c q ∈ X)
    (φ : closedBall (0 : E × ℝ) 1 → E × ℝ) (hφ : IsEmbedding φ)
    (hrange : range φ = coningIncl '' (X \ c '' {q | (q.2 : ℝ) < 1 / 2}))
    (hφm : ∀ (s : sphere (0 : E × ℝ) 1) (x : closedBall (0 : E × ℝ) 1), (x : E × ℝ) = s →
      φ x = coningIncl (c (s, coningHalf))) :
    ∃ κ : closedBall (0 : E × ℝ) 1 → E × I, Continuous κ ∧ Injective κ ∧ range κ = X ∧
      ∀ (w : closedBall (0 : E × ℝ) 1) (hw : ‖(w : E × ℝ)‖ = 1),
        κ w = c (⟨w, mem_sphere_zero_iff_norm.mpr hw⟩, 0) := by
  set Plt : Set (E × I) := c '' {q | (q.2 : ℝ) < 1 / 2} with hPlt
  set K : Set (E × I) := X \ Plt with hKdef
  have hsn : ∀ s : sphere (0 : E × ℝ) 1, ‖(s : E × ℝ)‖ = 1 := fun s =>
    mem_sphere_zero_iff_norm.mp s.2
  have hφK : ∀ y, coningProj (φ y) ∈ K ∧ coningIncl (coningProj (φ y)) = φ y := by
    intro y
    obtain ⟨p, hp, he⟩ := hrange ▸ mem_range_self (f := φ) y
    rw [← he, coningProj_coningIncl]
    exact ⟨hp, rfl⟩
  have h2m : ∀ w : E × ℝ, ‖w‖ ≤ 1 / 2 → (2 : ℝ) • w ∈ closedBall (0 : E × ℝ) 1 := by
    intro w hw
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
    linarith
  have hnm : ∀ w : E × ℝ, 1 / 2 ≤ ‖w‖ → ‖w‖⁻¹ • w ∈ sphere (0 : E × ℝ) 1 := by
    intro w hw
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (by linarith : ‖w‖ ≠ 0)]
  have h1m : ∀ w : closedBall (0 : E × ℝ) 1, 1 / 2 ≤ ‖(w : E × ℝ)‖ →
      1 - ‖(w : E × ℝ)‖ ∈ Icc (0 : ℝ) 1 := fun w hw =>
    ⟨by linarith [mem_closedBall_zero_iff.mp w.2], by linarith⟩
  set f₁ : closedBall (0 : E × ℝ) 1 → E × I := fun w =>
    if hw : ‖(w : E × ℝ)‖ ≤ 1 / 2 then coningProj (φ ⟨_, h2m _ hw⟩) else (0, 0) with hf₁
  set f₂ : closedBall (0 : E × ℝ) 1 → E × I := fun w =>
    if hw : 1 / 2 ≤ ‖(w : E × ℝ)‖ then c (⟨_, hnm _ hw⟩, ⟨_, h1m w hw⟩) else (0, 0) with hf₂
  have hf₁v : ∀ (w : closedBall (0 : E × ℝ) 1) (hw : ‖(w : E × ℝ)‖ ≤ 1 / 2),
      f₁ w = coningProj (φ ⟨_, h2m _ hw⟩) := fun w hw => dite_eq_left hw
  have hf₂v : ∀ (w : closedBall (0 : E × ℝ) 1) (hw : 1 / 2 ≤ ‖(w : E × ℝ)‖),
      f₂ w = c (⟨_, hnm _ hw⟩, ⟨_, h1m w hw⟩) := fun w hw => dite_eq_left hw
  set κ : closedBall (0 : E × ℝ) 1 → E × I := fun w =>
    if ‖(w : E × ℝ)‖ ≤ 1 / 2 then f₁ w else f₂ w with hκ
  have hκ₁ : ∀ (w : closedBall (0 : E × ℝ) 1) (hw : ‖(w : E × ℝ)‖ ≤ 1 / 2),
      κ w = coningProj (φ ⟨_, h2m _ hw⟩) := fun w hw => (ite_eq_left hw).trans (hf₁v w hw)
  have hκ₂ : ∀ (w : closedBall (0 : E × ℝ) 1) (hw : 1 / 2 < ‖(w : E × ℝ)‖),
      κ w = c (⟨_, hnm _ hw.le⟩, ⟨_, h1m w hw.le⟩) := fun w hw =>
    (ite_eq_right (not_le.mpr hw)).trans (hf₂v w hw.le)
  have hκ₂P : ∀ w : closedBall (0 : E × ℝ) 1, 1 / 2 < ‖(w : E × ℝ)‖ → κ w ∈ Plt := by
    intro w hw
    rw [hκ₂ w hw]
    refine ⟨_, ?_, rfl⟩
    change 1 - ‖(w : E × ℝ)‖ < 1 / 2
    linarith
  have hnorm : Continuous fun w : closedBall (0 : E × ℝ) 1 => ‖(w : E × ℝ)‖ :=
    continuous_subtype_val.norm
  have hκc : Continuous κ := by
    refine continuous_if_le hnorm continuous_const ?_ ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun w : {w : closedBall (0 : E × ℝ) 1 | ‖(w : E × ℝ)‖ ≤ 1 / 2} =>
          coningProj (φ ⟨_, h2m _ w.2⟩) :=
        continuous_coningProj.comp (hφ.continuous.comp (((continuous_subtype_val.comp
          continuous_subtype_val).const_smul (2 : ℝ)).subtype_mk _))
      exact h1.congr fun w => (hf₁v w.1 w.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      have h0w : ∀ w : {w : closedBall (0 : E × ℝ) 1 | 1 / 2 ≤ ‖(w : E × ℝ)‖},
          ‖(w.1 : E × ℝ)‖ ≠ 0 := by
        intro w h
        have h1 : 1 / 2 ≤ ‖(w.1 : E × ℝ)‖ := w.2
        linarith
      have h1 : Continuous fun w : {w : closedBall (0 : E × ℝ) 1 | 1 / 2 ≤ ‖(w : E × ℝ)‖} =>
          c (⟨_, hnm _ w.2⟩, ⟨_, h1m w.1 w.2⟩) := by
        have h2 : Continuous fun w : {w : closedBall (0 : E × ℝ) 1 | 1 / 2 ≤ ‖(w : E × ℝ)‖} =>
            (w.1 : E × ℝ) := continuous_subtype_val.comp continuous_subtype_val
        exact hcc.comp ((((h2.norm.inv₀ h0w).smul h2).subtype_mk _).prodMk
          ((continuous_const.sub h2.norm).subtype_mk _))
      exact h1.congr fun w => (hf₂v w.1 w.2).symm
    · intro w hw
      have hw1 : ‖(w : E × ℝ)‖ ≤ 1 / 2 := hw.le
      have hw2 : 1 / 2 ≤ ‖(w : E × ℝ)‖ := hw.ge
      rw [hf₁v w hw1, hf₂v w hw2]
      have h1 : φ ⟨_, h2m _ hw1⟩ = coningIncl (c (⟨_, hnm _ hw2⟩, coningHalf)) := by
        refine hφm _ _ ?_
        change (2 : ℝ) • (w : E × ℝ) = ‖(w : E × ℝ)‖⁻¹ • (w : E × ℝ)
        rw [hw, one_div, inv_inv]
      rw [h1, coningProj_coningIncl]
      refine congrArg (fun u => c (⟨_, hnm _ hw2⟩, u)) (Subtype.ext ?_)
      change 1 / 2 = 1 - ‖(w : E × ℝ)‖
      rw [hw]
      norm_num
  have hκinj : Injective κ := by
    intro w w' he
    rcases le_or_gt ‖(w : E × ℝ)‖ (1 / 2) with hw | hw <;>
      rcases le_or_gt ‖(w' : E × ℝ)‖ (1 / 2) with hw' | hw'
    · rw [hκ₁ w hw, hκ₁ w' hw'] at he
      have h1 := congrArg coningIncl he
      rw [(hφK _).2, (hφK _).2] at h1
      have h2 := congrArg Subtype.val (hφ.injective h1)
      exact Subtype.ext (smul_right_injective (E × ℝ) (two_ne_zero (α := ℝ)) h2)
    · have h1 := hκ₂P w' hw'
      rw [← he, hκ₁ w hw] at h1
      exact absurd h1 (hφK _).1.2
    · have h1 := hκ₂P w hw
      rw [he, hκ₁ w' hw'] at h1
      exact absurd h1 (hφK _).1.2
    · rw [hκ₂ w hw, hκ₂ w' hw'] at he
      have h0 := hci he
      have h3 : 1 - ‖(w : E × ℝ)‖ = 1 - ‖(w' : E × ℝ)‖ :=
        congrArg (fun z : sphere (0 : E × ℝ) 1 × I => (z.2 : ℝ)) h0
      have h4 : ‖(w : E × ℝ)‖ = ‖(w' : E × ℝ)‖ := by linarith
      have h5 : ‖(w : E × ℝ)‖⁻¹ • (w : E × ℝ) = ‖(w' : E × ℝ)‖⁻¹ • (w' : E × ℝ) :=
        congrArg (fun z : sphere (0 : E × ℝ) 1 × I => (z.1 : E × ℝ)) h0
      rw [h4] at h5
      have h6 : ‖(w' : E × ℝ)‖⁻¹ ≠ 0 := inv_ne_zero (by linarith)
      exact Subtype.ext (smul_right_injective (E × ℝ) h6 h5)
  have hκrange : range κ = X := by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨w, rfl⟩
      rcases le_or_gt ‖(w : E × ℝ)‖ (1 / 2) with hw | hw
      · rw [hκ₁ w hw]
        exact (hφK _).1.1
      · rw [hκ₂ w hw]
        exact hcX _
    by_cases hpP : p ∈ Plt
    · obtain ⟨⟨s, u⟩, hu, he⟩ := hpP
      replace hu : (u : ℝ) < 1 / 2 := hu
      have h1 : 0 < 1 - (u : ℝ) := by linarith
      have h2 : ‖(1 - (u : ℝ)) • (s : E × ℝ)‖ = 1 - u := by
        rw [norm_smul, Real.norm_of_nonneg h1.le, hsn, mul_one]
      have h3 : (1 - (u : ℝ)) • (s : E × ℝ) ∈ closedBall (0 : E × ℝ) 1 := by
        rw [mem_closedBall_zero_iff, h2]
        linarith [u.2.1]
      have h4 : 1 / 2 < ‖(1 - (u : ℝ)) • (s : E × ℝ)‖ := by
        rw [h2]
        linarith
      refine ⟨⟨_, h3⟩, ?_⟩
      rw [hκ₂ ⟨_, h3⟩ h4, ← he]
      refine congrArg c (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · change ‖(1 - (u : ℝ)) • (s : E × ℝ)‖⁻¹ • (1 - (u : ℝ)) • (s : E × ℝ) = s
        rw [h2, inv_smul_smul₀ h1.ne']
      · change 1 - ‖(1 - (u : ℝ)) • (s : E × ℝ)‖ = u
        rw [h2, sub_sub_cancel]
    · have h1 : coningIncl p ∈ range φ := hrange ▸ mem_image_of_mem _ ⟨hp, hpP⟩
      obtain ⟨y, hy⟩ := h1
      have h2 : ‖(2⁻¹ : ℝ) • (y : E × ℝ)‖ ≤ 1 / 2 := by
        rw [norm_smul, norm_inv, Real.norm_two]
        linarith [mem_closedBall_zero_iff.mp y.2]
      have h3 : (2⁻¹ : ℝ) • (y : E × ℝ) ∈ closedBall (0 : E × ℝ) 1 :=
        mem_closedBall_zero_iff.mpr (h2.trans (by norm_num))
      refine ⟨⟨_, h3⟩, ?_⟩
      rw [hκ₁ ⟨_, h3⟩ h2]
      have h4 : (⟨_, h2m _ h2⟩ : closedBall (0 : E × ℝ) 1) = y :=
        Subtype.ext (smul_inv_smul₀ (two_ne_zero (α := ℝ)) _)
      rw [h4, hy, coningProj_coningIncl]
  refine ⟨κ, hκc, hκinj, hκrange, fun w hw => ?_⟩
  have hw2 : 1 / 2 < ‖(w : E × ℝ)‖ := by
    rw [hw]
    norm_num
  have h1 : (⟨_, h1m w hw2.le⟩ : I) = 0 := by
    refine Subtype.ext ?_
    change 1 - ‖(w : E × ℝ)‖ = 0
    rw [hw, sub_self]
  rw [hκ₂ w hw2, h1]
  refine congrArg (fun s => c (s, 0)) (Subtype.ext ?_)
  change ‖(w : E × ℝ)‖⁻¹ • (w : E × ℝ) = w
  rw [hw, inv_one, one_smul]

end Novikov
