module

public import Novikov.WallSurgery.Tori.Signature.Pinch

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace
open scoped unitInterval

namespace Novikov.CollarPinch

variable {A : Type} [TopologicalSpace A] [CompactSpace A] {S S' : Sheet A} (h : Matched S S')

abbrev Low (T : Sheet A) := {x : T.M // (T.level x : ℝ) ≤ 1 / 2}

abbrev Half (A : Type) := {z : A × I // (z.2 : ℝ) ≤ 1 / 2}

def lowLam (T : Sheet A) : C(Half A, Low T) :=
  ⟨fun z => ⟨T.lam z.1, le_of_eq_of_le (congrArg (fun a : I => (a : ℝ)) (T.level_lam z.1)) z.2⟩,
    (T.lam.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem surjective_lowLam (T : Sheet A) : Surjective (lowLam T) := fun x => by
  have hx : T.level x.1 < 1 := show (T.level x.1 : ℝ) < 1 from x.2.trans_lt (by norm_num)
  obtain ⟨a, ha⟩ := T.eq_lam_of_level_lt hx
  exact ⟨⟨(a, T.level x.1), x.2⟩, Subtype.ext ha⟩

theorem isQuotientMap_lowLam (T : Sheet A) : IsQuotientMap (lowLam T) := by
  have : CompactSpace (Half A) := isCompact_iff_compactSpace.mp
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact
  exact (lowLam T).continuous.isClosedMap.isQuotientMap (lowLam T).continuous (surjective_lowLam T)

theorem factors_lowLam (h : Matched S S') : FactorsThrough
    (⟨fun z => S'.lam z.1, S'.lam.continuous.comp continuous_subtype_val⟩ : C(Half A, S'.M))
    (lowLam S) := fun z w e =>
  (h.lam_eq_iff z.1 w.1).mp (congrArg Subtype.val e)

def transfer : C(Low S, S'.M) :=
  (isQuotientMap_lowLam S).lift _ (factors_lowLam h)

theorem transfer_lowLam (z : Half A) : transfer h (lowLam S z) = S'.lam z.1 :=
  DFunLike.congr_fun ((isQuotientMap_lowLam S).lift_comp _ (factors_lowLam h)) z

theorem level_transfer (x : Low S) : S'.level (transfer h x) = S.level x.1 := by
  obtain ⟨z, rfl⟩ := surjective_lowLam S x
  rw [transfer_lowLam, S'.level_lam]
  exact (S.level_lam z.1).symm

theorem transfer_transfer (x : Low S) (hx : (S'.level (transfer h x) : ℝ) ≤ 1 / 2) :
    transfer h.symm ⟨transfer h x, hx⟩ = x.1 := by
  obtain ⟨z, rfl⟩ := surjective_lowLam S x
  have e : (⟨transfer h (lowLam S z), hx⟩ : Low S') = lowLam S' z :=
    Subtype.ext (transfer_lowLam h z)
  rw [e, transfer_lowLam]
  rfl

abbrev Under (T : Sheet A) := {x : T.M // (T.level x : ℝ) < 1 / 2}

theorem isOpen_under (T : Sheet A) : IsOpen {x : T.M | (T.level x : ℝ) < 1 / 2} :=
  isOpen_lt (continuous_subtype_val.comp T.level.continuous) continuous_const

def underLow (T : Sheet A) : C(Under T, Low T) :=
  ⟨fun x => ⟨x.1, x.2.le⟩, continuous_subtype_val.subtype_mk _⟩

abbrev Seamwise (T : Sheet A) := Under T × Ioo (-1 : ℝ) 1

def across (z : Seamwise S) : Space h :=
  if (z.2 : ℝ) ≤ 0 then in0 h (z.1.1, projIcc 0 1 zero_le_one (1 + (z.2 : ℝ)))
  else in1 h (transfer h (underLow S z.1), projIcc 0 1 zero_le_one (1 - (z.2 : ℝ)))

theorem glue_eq (x : Under S) : in0 h (x.1, 1) = in1 h (transfer h (underLow S x), 1) := by
  obtain ⟨z, hz⟩ := surjective_lowLam S (underLow S x)
  refine (in0_eq_in1 h _ _).mpr ⟨z.1, z.2, ?_, ?_⟩
  · exact Prod.ext (congrArg Subtype.val hz).symm rfl
  · rw [← hz, transfer_lowLam]

theorem continuous_across : Continuous (across h) := by
  have ht : Continuous fun z : Seamwise S => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.if_le ?_ ?_ ht continuous_const fun z hz => ?_
  · exact (in0 h).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_projIcc.comp (continuous_const.add ht)))
  · exact (in1 h).continuous.comp (((transfer h).continuous.comp
      ((underLow S).continuous.comp continuous_fst)).prodMk
        (continuous_projIcc.comp (continuous_const.sub ht)))
  · rw [hz, add_zero, sub_zero, projIcc_right]
    exact glue_eq h z.1

theorem across_of_nonpos (z : Seamwise S) (hz : (z.2 : ℝ) ≤ 0) (u : I)
    (hu : (u : ℝ) = 1 + z.2) : across h z = in0 h (z.1.1, u) := by
  have e : projIcc 0 1 zero_le_one (1 + (z.2 : ℝ)) = u := by
    rw [← hu]
    exact projIcc_val zero_le_one u
  rw [across, ite_eq_left hz, e]

theorem across_of_nonneg (z : Seamwise S) (hz : 0 ≤ (z.2 : ℝ)) (u : I)
    (hu : (u : ℝ) = 1 - z.2) : across h z = in1 h (transfer h (underLow S z.1), u) := by
  rcases hz.lt_or_eq with hz' | hz'
  · have e : projIcc 0 1 zero_le_one (1 - (z.2 : ℝ)) = u := by
      rw [← hu]
      exact projIcc_val zero_le_one u
    rw [across, ite_eq_right (not_le.mpr hz'), e]
  · have h1 : u = 1 := Subtype.ext (by rw [hu, ← hz', sub_zero]; rfl)
    rw [across_of_nonpos h z hz'.ge 1 (by rw [← hz', add_zero]; rfl), h1]
    exact glue_eq h z.1

theorem across_eq_in0 (z : Seamwise S) (x : S.M) (u : I) :
    across h z = in0 h (x, u) ↔ z.1.1 = x ∧ (z.2 : ℝ) = u - 1 := by
  have h2 := z.2.2
  constructor
  · intro e
    rcases le_or_gt (z.2 : ℝ) 0 with hz | hz
    · let v : I := ⟨1 + z.2, by linarith [h2.1], by linarith⟩
      rw [across_of_nonpos h z hz v rfl] at e
      have e' := Prod.ext_iff.mp (in0_injective h e)
      have hv : (1 : ℝ) + z.2 = u := congrArg Subtype.val e'.2
      exact ⟨e'.1, by linarith⟩
    · let v : I := ⟨1 - z.2, by linarith [h2.2], by linarith⟩
      rw [across_of_nonneg h z hz.le v rfl] at e
      obtain ⟨c, -, -, hw⟩ := (in0_eq_in1 h _ _).mp e.symm
      have hv : (1 : ℝ) - z.2 = 1 := congrArg Subtype.val (Prod.ext_iff.mp hw).2
      linarith
  · rintro ⟨rfl, hu⟩
    exact across_of_nonpos h z (by rw [hu]; linarith [u.2.2]) u (by linarith)

theorem across_eq_in1 (z : Seamwise S) (y : S'.M) (v : I) :
    across h z = in1 h (y, v) ↔
      (∃ hy : (S'.level y : ℝ) < 1 / 2, transfer h.symm ⟨y, hy.le⟩ = z.1.1) ∧
        (z.2 : ℝ) = 1 - v := by
  have h2 := z.2.2
  have hlt : (S'.level (transfer h (underLow S z.1)) : ℝ) < 1 / 2 := by
    rw [level_transfer]
    exact z.1.2
  have hback : transfer h.symm ⟨transfer h (underLow S z.1), hlt.le⟩ = z.1.1 :=
    transfer_transfer h (underLow S z.1) hlt.le
  constructor
  · intro e
    rcases le_or_gt (z.2 : ℝ) 0 with hz | hz
    · let u : I := ⟨1 + z.2, by linarith [h2.1], by linarith⟩
      rw [across_of_nonpos h z hz u rfl] at e
      obtain ⟨c, hc, hx, hw⟩ := (in0_eq_in1 h _ _).mp e
      have hu : (1 : ℝ) + z.2 = 1 := congrArg Subtype.val (Prod.ext_iff.mp hx).2
      have hv : (v : ℝ) = 1 := congrArg Subtype.val (Prod.ext_iff.mp hw).2
      have hy : y = S'.lam c := (Prod.ext_iff.mp hw).1
      have hx' : z.1.1 = S.lam c := (Prod.ext_iff.mp hx).1
      have hyl : (S'.level y : ℝ) < 1 / 2 := by
        rw [hy, S'.level_lam, ← S.level_lam, ← hx']
        exact z.1.2
      refine ⟨⟨hyl, ?_⟩, by linarith⟩
      have e1 : (⟨y, hyl.le⟩ : Low S') = lowLam S' ⟨c, hc⟩ := Subtype.ext hy
      rw [e1, transfer_lowLam]
      exact hx'.symm
    · let u : I := ⟨1 - z.2, by linarith [h2.2], by linarith⟩
      rw [across_of_nonneg h z hz.le u rfl] at e
      have e' := Prod.ext_iff.mp (in1_injective h e)
      have hv : (1 : ℝ) - z.2 = v := congrArg Subtype.val e'.2
      obtain rfl : transfer h (underLow S z.1) = y := e'.1
      exact ⟨⟨hlt, hback⟩, by linarith⟩
  · rintro ⟨⟨hy, hx⟩, ht⟩
    have hz : 0 ≤ (z.2 : ℝ) := by
      rw [ht]
      linarith [v.2.2]
    rw [across_of_nonneg h z hz v (by linarith)]
    have hl : (S.level (transfer h.symm ⟨y, hy.le⟩) : ℝ) ≤ 1 / 2 := by
      rw [level_transfer]
      exact hy.le
    have e1 : underLow S z.1 = ⟨transfer h.symm ⟨y, hy.le⟩, hl⟩ := Subtype.ext hx.symm
    rw [e1, transfer_transfer h.symm ⟨y, hy.le⟩ hl]

theorem injective_across : Injective (across h) := fun z w e => by
  have hw := w.2.2
  rcases le_or_gt (w.2 : ℝ) 0 with hz | hz
  · let u : I := ⟨1 + w.2, by linarith [hw.1], by linarith⟩
    rw [across_of_nonpos h w hz u rfl] at e
    obtain ⟨h1, h2⟩ := (across_eq_in0 h z _ _).mp e
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (h2.trans (add_sub_cancel_left _ _)))
  · let u : I := ⟨1 - w.2, by linarith [hw.2], by linarith⟩
    have ew := across_of_nonneg h w hz.le u rfl
    obtain ⟨⟨hy, hx⟩, ht⟩ := (across_eq_in1 h z _ _).mp (e.trans ew)
    obtain ⟨⟨hy', hx'⟩, -⟩ := (across_eq_in1 h w _ _).mp ew
    exact Prod.ext (Subtype.ext (hx.symm.trans hx'))
      (Subtype.ext (ht.trans (sub_sub_cancel _ _)))

theorem isOpenMap_across : IsOpenMap (across h) := fun O hO => by
  refine (isOpen_iff_in h _).mpr ⟨?_, ?_⟩
  · let W : Set (S.M × I) := {p | (S.level p.1 : ℝ) < 1 / 2 ∧ 0 < (p.2 : ℝ)}
    have hW : IsOpen W := ((isOpen_under S).preimage continuous_fst).inter
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
    let a : W → Seamwise S := fun p =>
      (⟨p.1.1, p.2.1⟩, ⟨(p.1.2 : ℝ) - 1, by linarith [p.2.2], by linarith [p.1.2.2.2]⟩)
    have ha : Continuous a :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).sub
          continuous_const).subtype_mk _)
    have e : in0 h ⁻¹' (across h '' O) = Subtype.val '' (a ⁻¹' O) := by
      ext ⟨x, u⟩
      constructor
      · rintro ⟨z, hz, he⟩
        obtain ⟨h1, h2⟩ := (across_eq_in0 h z x u).mp he
        have hx : (S.level x : ℝ) < 1 / 2 := h1 ▸ z.1.2
        have hu : 0 < (u : ℝ) := by linarith [z.2.2.1]
        refine ⟨⟨(x, u), hx, hu⟩, ?_, rfl⟩
        have : a ⟨(x, u), hx, hu⟩ = z := Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)
        change a _ ∈ O
        rwa [this]
      · rintro ⟨p, hp, hpe⟩
        rw [← hpe]
        exact ⟨a p, hp, (across_eq_in0 h (a p) _ _).mpr ⟨rfl, rfl⟩⟩
    rw [e]
    exact hW.isOpenMap_subtype_val _ (hO.preimage ha)
  · let W : Set (S'.M × I) := {p | (S'.level p.1 : ℝ) < 1 / 2 ∧ 0 < (p.2 : ℝ)}
    have hW : IsOpen W := ((isOpen_under S').preimage continuous_fst).inter
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
    have hl (p : W) : (S.level (transfer h.symm ⟨p.1.1, p.2.1.le⟩) : ℝ) < 1 / 2 := by
      rw [level_transfer]
      exact p.2.1
    let a : W → Seamwise S := fun p =>
      (⟨transfer h.symm ⟨p.1.1, p.2.1.le⟩, hl p⟩,
        ⟨1 - (p.1.2 : ℝ), by linarith [p.1.2.2.2], by linarith [p.2.2]⟩)
    have ha : Continuous a :=
      (((transfer h.symm).continuous.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).subtype_mk _).prodMk
        ((continuous_const.sub
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
    have e : in1 h ⁻¹' (across h '' O) = Subtype.val '' (a ⁻¹' O) := by
      ext ⟨y, v⟩
      constructor
      · rintro ⟨z, hz, he⟩
        obtain ⟨⟨hy, h1⟩, h2⟩ := (across_eq_in1 h z y v).mp he
        have hv : 0 < (v : ℝ) := by linarith [z.2.2.2]
        refine ⟨⟨(y, v), hy, hv⟩, ?_, rfl⟩
        have : a ⟨(y, v), hy, hv⟩ = z := Prod.ext (Subtype.ext h1) (Subtype.ext h2.symm)
        change a _ ∈ O
        rwa [this]
      · rintro ⟨p, hp, hpe⟩
        rw [← hpe]
        exact ⟨a p, hp, (across_eq_in1 h (a p) _ _).mpr ⟨⟨p.2.1, rfl⟩, rfl⟩⟩
    rw [e]
    exact hW.isOpenMap_subtype_val _ (hO.preimage ha)

theorem isOpenEmbedding_across : IsOpenEmbedding (across h) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_across h) (injective_across h)
    (isOpenMap_across h)

omit [CompactSpace A] in
theorem isOpenEmbedding_level (T : Sheet A) (j : C(T.M × I, Space h)) (hj : Injective j)
    (hjo : ∀ O : Set (T.M × I), IsOpen O → (∀ z ∈ O, z.2 ≠ 1) → IsOpen (j '' O))
    {Z : Type} [TopologicalSpace Z] (e : Z → T.M × I) (he : IsOpenEmbedding e)
    (h1 : ∀ z, (e z).2 ≠ 1) : IsOpenEmbedding (j ∘ e) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (j.continuous.comp he.continuous)
    (hj.comp he.injective) fun O hO => ?_
  rw [image_comp]
  refine hjo _ (he.isOpenMap O hO) ?_
  rintro _ ⟨z, -, rfl⟩
  exact h1 z

def stackCoordinates (d : ℕ) : (Fin d → ℝ) × ℝ ≃ₜ (Fin (d + 1) → ℝ) :=
  (Homeomorph.prodComm _ _).trans
    (Fin.consEquivL ℝ (fun _ : Fin (d + 1) => ℝ)).toHomeomorph

def intervalChart (a b : ℝ) (hab : Nonempty (Ioo a b)) : OpenPartialHomeomorph (Ioo a b) ℝ :=
  (isOpen_Ioo.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph Subtype.val

omit [CompactSpace A] in
theorem exists_chart_piece {d : ℕ} (T : Sheet A) [ChartedSpace (Fin d → ℝ) T.M]
    (j : C(T.M × I, Space h)) (hj : Injective j)
    (hjo : ∀ O : Set (T.M × I), IsOpen O → (∀ z ∈ O, z.2 ≠ 1) → IsOpen (j '' O))
    (x : T.M) (u : I) (h0 : 0 < (u : ℝ)) (h1 : (u : ℝ) < 1) :
    ∃ φ : OpenPartialHomeomorph (Space h) (Fin (d + 1) → ℝ), j (x, u) ∈ φ.source := by
  let c : Ioo (0 : ℝ) 1 → I := fun t => ⟨t.1, t.2.1.le, t.2.2.le⟩
  have hc : IsOpenEmbedding c := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_subtype_val.subtype_mk _)
      (fun a b e => Subtype.ext (congrArg (fun w : I => (w : ℝ)) e)) fun O hO => ?_
    have e : c '' O = Subtype.val ⁻¹' (Subtype.val '' O) := by
      ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, e⟩
        exact ⟨t, ht, Subtype.ext e⟩
    rw [e]
    exact (isOpen_Ioo.isOpenMap_subtype_val O hO).preimage continuous_subtype_val
  have he : IsOpenEmbedding (Prod.map (id : T.M → T.M) c) := IsOpenEmbedding.id.prodMap hc
  have hje := isOpenEmbedding_level h T j hj hjo _ he fun z e =>
    z.2.2.2.ne (congrArg (fun w : I => (w : ℝ)) e)
  let z : T.M × Ioo (0 : ℝ) 1 := (x, ⟨u, h0, h1⟩)
  exact exists_chart_of_isOpenEmbedding _ hje
    (((chartAt (Fin d → ℝ) x).prod (intervalChart 0 1 ⟨z.2⟩)).transHomeomorph
      (stackCoordinates d)) z ⟨mem_chart_source _ _, mem_univ _⟩

theorem exists_chart_rimless {d : ℕ} [ChartedSpace (Fin d → ℝ) S.M]
    [ChartedSpace (Fin d → ℝ) S'.M] (w : Space h) (hw : w ∉ rim h) :
    ∃ φ : OpenPartialHomeomorph (Space h) (Fin (d + 1) → ℝ), w ∈ φ.source := by
  have h0 : lev h w ≠ 0 := fun e => hw (Or.inl e)
  have h1 : lev h w ≠ 1 := fun e => hw (Or.inr e)
  have key (T : Sheet A) (x : T.M) (u : I)
      (h1 : max (1 - (u : ℝ)) (1 / 2 - (T.level x : ℝ)) ≠ 1) : 0 < (u : ℝ) := by
    refine u.2.1.lt_of_ne fun e => h1 ?_
    rw [← e, sub_zero]
    exact max_eq_left (by linarith [(T.level x).2.1])
  rcases mem_range_in h w with ⟨⟨x, u⟩, rfl⟩ | ⟨⟨y, u⟩, rfl⟩
  · rcases u.2.2.lt_or_eq with hu | hu
    · exact exists_chart_piece h S (in0 h) (in0_injective h) (fun O => isOpen_image_in0 h) x u
        (key S x u h1) hu
    · obtain rfl : u = 1 := Subtype.ext hu
      have hx : (S.level x : ℝ) < 1 / 2 := by
        by_contra hx
        refine h0 ?_
        rw [lev_in0]
        change max (1 - (1 : ℝ)) (1 / 2 - (S.level x : ℝ)) = 0
        rw [sub_self]
        exact max_eq_left (by linarith [not_lt.mp hx])
      let V : Opens S.M := ⟨_, isOpen_under S⟩
      have hV : Nonempty V := ⟨⟨x, hx⟩⟩
      let z : Seamwise S := (⟨x, hx⟩, ⟨0, by norm_num, one_pos⟩)
      have e : across h z = in0 h (x, 1) :=
        (across_eq_in0 h z x 1).mpr ⟨rfl, (sub_self (1 : ℝ)).symm⟩
      rw [← e]
      refine exists_chart_of_isOpenEmbedding _ (isOpenEmbedding_across h)
        ((((chartAt (Fin d → ℝ) x).subtypeRestr hV).prod
          (intervalChart (-1) 1 ⟨z.2⟩)).transHomeomorph (stackCoordinates d)) z ⟨?_, mem_univ _⟩
      change z.1 ∈ ((chartAt (Fin d → ℝ) x).subtypeRestr hV).source
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact mem_chart_source _ x
  · rcases u.2.2.lt_or_eq with hu | hu
    · exact exists_chart_piece h S' (in1 h) (in1_injective h) (fun O => isOpen_image_in1 h) y u
        (key S' y u h1) hu
    · obtain rfl : u = 1 := Subtype.ext hu
      have hy : (S'.level y : ℝ) < 1 / 2 := by
        by_contra hy
        refine h0 ?_
        rw [lev_in1]
        change max (1 - (1 : ℝ)) (1 / 2 - (S'.level y : ℝ)) = 0
        rw [sub_self]
        exact max_eq_left (by linarith [not_lt.mp hy])
      have hx : (S.level (transfer h.symm ⟨y, hy.le⟩) : ℝ) < 1 / 2 := by
        rw [level_transfer]
        exact hy
      let x : S.M := transfer h.symm ⟨y, hy.le⟩
      let V : Opens S.M := ⟨_, isOpen_under S⟩
      have hV : Nonempty V := ⟨⟨x, hx⟩⟩
      let z : Seamwise S := (⟨x, hx⟩, ⟨0, by norm_num, one_pos⟩)
      have e : across h z = in1 h (y, 1) :=
        (across_eq_in1 h z y 1).mpr ⟨⟨hy, rfl⟩, (sub_self (1 : ℝ)).symm⟩
      rw [← e]
      refine exists_chart_of_isOpenEmbedding _ (isOpenEmbedding_across h)
        ((((chartAt (Fin d → ℝ) x).subtypeRestr hV).prod
          (intervalChart (-1) 1 ⟨z.2⟩)).transHomeomorph (stackCoordinates d)) z ⟨?_, mem_univ _⟩
      change z.1 ∈ ((chartAt (Fin d → ℝ) x).subtypeRestr hV).source
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact mem_chart_source _ x

end Novikov.CollarPinch
