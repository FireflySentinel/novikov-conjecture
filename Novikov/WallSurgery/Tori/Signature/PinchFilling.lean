module

public import Novikov.WallSurgery.Tori.Signature.PinchCollar

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval

namespace Novikov.CollarPinch

variable {A : Type} [TopologicalSpace A] [CompactSpace A]

def halfTime (v : I) : C(NNReal, I) :=
  ⟨fun s => ⟨4 * v * s / ((1 - v) + 4 * v * s + (if (v : ℝ) = 1 then 1 else 0)),
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) v.2.1) s.2)
      (add_nonneg (add_nonneg (sub_nonneg.2 v.2.2)
        (mul_nonneg (mul_nonneg (by norm_num) v.2.1) s.2)) (by split_ifs <;> norm_num)),
    div_le_one_of_le₀ (by
      have h1 := v.2.2
      have h2 : (0 : ℝ) ≤ if (v : ℝ) = 1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith) (add_nonneg (add_nonneg (sub_nonneg.2 v.2.2)
        (mul_nonneg (mul_nonneg (by norm_num) v.2.1) s.2)) (by split_ifs <;> norm_num))⟩, by
    refine Continuous.subtype_mk (Continuous.div₀ ?_ ?_ fun s => ?_) _
    · exact continuous_const.mul NNReal.continuous_coe
    · exact (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).add
        continuous_const
    · have hs : 0 ≤ 4 * (v : ℝ) * s := mul_nonneg (mul_nonneg (by norm_num) v.2.1) s.2
      split_ifs with h
      · rw [h] at hs ⊢
        linarith
      · have : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 h
        exact ne_of_gt (by linarith)⟩

theorem halfTime_val {v : I} (hv : (v : ℝ) < 1) (s : NNReal) :
    (halfTime v s : ℝ) = 4 * v * s / ((1 - v) + 4 * v * s) := by
  change 4 * (v : ℝ) * s / ((1 - v) + 4 * v * s + (if (v : ℝ) = 1 then 1 else 0)) = _
  rw [ite_eq_right hv.ne, add_zero]

theorem halfTime_pos_den {v : I} (hv : (v : ℝ) < 1) (s : NNReal) :
    0 < (1 - (v : ℝ)) + 4 * v * s := by
  have : 0 ≤ 4 * (v : ℝ) * s := mul_nonneg (mul_nonneg (by norm_num) v.2.1) s.2
  linarith

theorem halfTime_lt_one {v : I} (hv : (v : ℝ) < 1) (s : NNReal) : (halfTime v s : ℝ) < 1 := by
  rw [halfTime_val hv, div_lt_one (halfTime_pos_den hv s)]
  linarith

theorem isOpenEmbedding_halfTime {v : I} (h0 : 0 < (v : ℝ)) (hv : (v : ℝ) < 1) :
    IsOpenEmbedding (halfTime v) := by
  let g : I → NNReal := fun w => Real.toNNReal ((1 - v) * w / (4 * v * (1 - w)))
  have hg (s : NNReal) : g (halfTime v s) = s := by
    have hd := halfTime_pos_den hv s
    have h1 : 1 - (halfTime v s : ℝ) = (1 - v) / ((1 - v) + 4 * v * s) := by
      rw [halfTime_val hv, one_sub_div hd.ne', add_sub_cancel_right]
    have e : (1 - (v : ℝ)) * (halfTime v s) / (4 * v * (1 - halfTime v s)) = s := by
      rw [h1, halfTime_val hv]
      have : (1 : ℝ) - v ≠ 0 := by linarith
      have : (v : ℝ) ≠ 0 := h0.ne'
      field_simp
    change Real.toNNReal _ = s
    rw [e, Real.toNNReal_coe]
  have hf (w : I) (hw : (w : ℝ) < 1) : halfTime v (g w) = w := by
    have h1 : (0 : ℝ) < 1 - w := by linarith
    have h2 : 0 ≤ (1 - (v : ℝ)) * w / (4 * v * (1 - w)) :=
      div_nonneg (mul_nonneg (by linarith) w.2.1) (by positivity)
    refine Subtype.ext ?_
    have h3 : (g w : ℝ) = (1 - v) * w / (4 * v * (1 - w)) := Real.coe_toNNReal _ h2
    rw [halfTime_val hv, h3]
    have : (1 : ℝ) - v ≠ 0 := by linarith
    have : (v : ℝ) ≠ 0 := h0.ne'
    have h4 : 4 * (v : ℝ) * ((1 - v) * w / (4 * v * (1 - w))) = (1 - v) * w / (1 - w) := by
      field_simp
    have h5 : 1 - (v : ℝ) + (1 - v) * w / (1 - w) = (1 - v) / (1 - w) := by
      field_simp
      ring
    rw [h4, h5]
    field_simp
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (halfTime v).continuous
    (LeftInverse.injective hg) fun O hO => ?_
  have e : halfTime v '' O = {w : I | (w : ℝ) < 1} ∩ g ⁻¹' O := by
    ext w
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨halfTime_lt_one hv s, show g (halfTime v s) ∈ O by rwa [hg]⟩
    · rintro ⟨hw, hO⟩
      exact ⟨g w, hO, hf w hw⟩
  rw [e]
  have hW : IsOpen {w : I | (w : ℝ) < 1} := isOpen_lt continuous_subtype_val continuous_const
  refine ContinuousOn.isOpen_inter_preimage (continuous_real_toNNReal.comp_continuousOn ?_) hW hO
  refine ContinuousOn.div (continuous_const.mul continuous_subtype_val).continuousOn
    (continuous_const.mul (continuous_const.sub continuous_subtype_val)).continuousOn fun w hw => ?_
  have h1 : (0 : ℝ) < 1 - w := by
    have : (w : ℝ) < 1 := hw
    linarith
  positivity

variable {S S' : Sheet A} (h : Matched S S')

theorem exists_halfSpace_piece {d : ℕ} (T : Sheet A) (j : C(T.M × I, Space h)) (hj : Injective j)
    (hjo : ∀ O : Set (T.M × I), IsOpen O → (∀ z ∈ O, z.2 ≠ 1) → IsOpen (j '' O))
    (hlev : ∀ x u, lev h (j (x, u)) = max (1 - (u : ℝ)) (1 / 2 - (T.level x : ℝ)))
    (χ : C(Fin d → ℝ, T.M)) (hχ : IsOpenEmbedding χ) (v : I) (h0 : 0 < (v : ℝ))
    (h1 : (v : ℝ) < 1) :
    ∃ g : C(NNReal × (Fin d → ℝ), Space h), IsOpenEmbedding g ∧ (∀ p, g (0, p) = j (χ p, 0)) ∧
      (∀ s p, g (s, p) ∈ rim h → s = 0) ∧ g (1 / 4, 0) = j (χ 0, v) := by
  let e : C(NNReal × (Fin d → ℝ), T.M × I) :=
    ⟨fun z => (χ z.2, halfTime v z.1),
      (χ.continuous.comp continuous_snd).prodMk ((halfTime v).continuous.comp continuous_fst)⟩
  have he : IsOpenEmbedding e :=
    ((hχ.prodMap (isOpenEmbedding_halfTime h0 h1)).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding : _)
  have hlt (z : NNReal × (Fin d → ℝ)) : (e z).2 ≠ 1 := fun c =>
    (halfTime_lt_one h1 z.1).ne (congrArg (fun w : I => (w : ℝ)) c)
  have hz : halfTime v 0 = 0 := Subtype.ext (by
    rw [halfTime_val h1]
    change 4 * (v : ℝ) * 0 / _ = 0
    rw [mul_zero, zero_div])
  have hq : halfTime v (1 / 4) = v := Subtype.ext (by
    rw [halfTime_val h1]
    have e1 : 4 * (v : ℝ) * ((1 / 4 : NNReal) : ℝ) = v := by
      rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      ring
    rw [e1, sub_add_cancel, div_one])
  refine ⟨j.comp e, isOpenEmbedding_level h T j hj hjo e he hlt, fun p => ?_, fun s p hr => ?_, ?_⟩
  · change j (χ p, halfTime v 0) = _
    rw [hz]
  · have hs := halfTime_lt_one h1 s
    have hl : lev h (j (χ p, halfTime v s)) =
        max (1 - (halfTime v s : ℝ)) (1 / 2 - (T.level (χ p) : ℝ)) := hlev _ _
    have hpos : 0 < lev h (j (χ p, halfTime v s)) := by
      rw [hl]
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hone : lev h (j (χ p, halfTime v s)) = 1 := hr.resolve_left hpos.ne'
    rw [hl] at hone
    have hL := (T.level (χ p)).2.1
    have h2 : (halfTime v s : ℝ) = 0 := by
      rcases max_choice (1 - (halfTime v s : ℝ)) (1 / 2 - (T.level (χ p) : ℝ)) with c | c
      · linarith
      · linarith
    exact (isOpenEmbedding_halfTime h0 h1).injective ((Subtype.ext h2).trans hz.symm)
  · change j (χ 0, halfTime v (1 / 4)) = _
    rw [hq]

omit [CompactSpace A] in
theorem dense_interiorLevels : Dense {w : Space h | ∃ u : I, 0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧
    ((∃ x, in0 h (x, u) = w) ∨ ∃ x, in1 h (x, u) = w)} := by
  have hI : closure (Ioo (0 : I) 1) = univ := by
    rw [closure_Ioo (zero_ne_one' I)]
    exact eq_univ_of_forall fun u => ⟨u.2.1, u.2.2⟩
  intro w
  have key {X : Type} [TopologicalSpace X] (j : C(X × I, Space h)) (x : X) (u : I)
      (hj : ∀ v : I, 0 < (v : ℝ) → (v : ℝ) < 1 → j (x, v) ∈ {w : Space h |
        ∃ u : I, 0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧
          ((∃ x, in0 h (x, u) = w) ∨ ∃ x, in1 h (x, u) = w)}) :
      j (x, u) ∈ closure {w : Space h | ∃ u : I, 0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧
        ((∃ x, in0 h (x, u) = w) ∨ ∃ x, in1 h (x, u) = w)} := by
    have hc : Continuous fun v : I => j (x, v) :=
      j.continuous.comp (continuous_const.prodMk continuous_id)
    have hu : u ∈ closure (Ioo (0 : I) 1) := hI ▸ mem_univ u
    have h1 := mem_closure_image (x := u) hc.continuousAt hu
    refine closure_mono ?_ h1
    rintro _ ⟨v, hv, rfl⟩
    exact hj v hv.1 hv.2
  rcases mem_range_in h w with ⟨⟨x, u⟩, rfl⟩ | ⟨⟨x, u⟩, rfl⟩
  · exact key (in0 h) x u fun v h0 h1 => ⟨v, h0, h1, Or.inl ⟨x, rfl⟩⟩
  · exact key (in1 h) x u fun v h0 h1 => ⟨v, h0, h1, Or.inr ⟨x, rfl⟩⟩

def quarter : C(I, I) :=
  ⟨fun t => ⟨(t : ℝ) / 4, (quarter_mem t).1, (quarter_mem t).2.trans (by norm_num)⟩,
    (continuous_subtype_val.div_const _).subtype_mk _⟩

theorem quarter_injective : Function.Injective quarter := fun a b e => Subtype.ext (by
  have : (a : ℝ) / 4 = (b : ℝ) / 4 := congrArg Subtype.val e
  linarith)

variable (Q : Seam S S')

def rimRaw : C((S.M × I) ⊕ ((I × Q.P) ⊕ (S'.M × I)), Space h) :=
  ⟨Sum.elim (fun z => in0 h (z.1, quarter z.2))
    (Sum.elim (fun z => seamCollar h Q z) fun z => in1 h (z.1, quarter z.2)),
    ((in0 h).continuous.comp (continuous_fst.prodMk (quarter.continuous.comp
      continuous_snd))).sumElim ((seamCollar h Q).continuous.sumElim ((in1 h).continuous.comp
        (continuous_fst.prodMk (quarter.continuous.comp continuous_snd))))⟩

def rimSplit : ((S.M ⊕ (Q.P ⊕ S'.M)) × I) ≃ₜ (S.M × I) ⊕ ((I × Q.P) ⊕ (S'.M × I)) :=
  Homeomorph.sumProdDistrib.trans ((Homeomorph.refl _).sumCongr
    (Homeomorph.sumProdDistrib.trans
      ((Homeomorph.prodComm _ _).sumCongr (Homeomorph.refl _))))

def rimMap : C((S.M ⊕ (Q.P ⊕ S'.M)) × I, Space h) :=
  (rimRaw h Q).comp ⟨rimSplit Q, (rimSplit Q).continuous⟩

theorem rimMap_inl (x : S.M) (t : I) : rimMap h Q (Sum.inl x, t) = in0 h (x, quarter t) := rfl

theorem rimMap_seam (z : Q.P) (t : I) :
    rimMap h Q (Sum.inr (Sum.inl z), t) = seamCollar h Q (t, z) := rfl

theorem rimMap_inr (x : S'.M) (t : I) :
    rimMap h Q (Sum.inr (Sum.inr x), t) = in1 h (x, quarter t) := rfl

theorem lev_quarter (T : Sheet A) (x : T.M) (t : I) :
    max (1 - (quarter t : ℝ)) (1 / 2 - (T.level x : ℝ)) = 1 - (t : ℝ) / 4 := by
  change max (1 - (t : ℝ) / 4) _ = _
  exact max_eq_left (by linarith [t.2.2, (T.level x).2.1])

theorem lev_rimMap_side (e : S.M ⊕ (Q.P ⊕ S'.M)) (t : I) :
    lev h (rimMap h Q (e, t)) =
      Sum.elim (fun _ => 1 - (t : ℝ) / 4)
        (Sum.elim (fun _ => (t : ℝ) / 4) fun _ => 1 - (t : ℝ) / 4) e := by
  rcases e with x | z | x
  · exact lev_quarter S x t
  · exact lev_seamCollar h Q t z
  · exact lev_quarter S' x t

theorem rimMap_injective : Function.Injective (rimMap h Q) := by
  rintro ⟨e, t⟩ ⟨e', t'⟩ c
  have hl := congrArg (lev h) c
  rw [lev_rimMap_side, lev_rimMap_side] at hl
  have h1 := t.2.2
  have h2 := t'.2.2
  rcases e with x | z | x <;> rcases e' with y | w | y <;> simp only [Sum.elim_inl,
    Sum.elim_inr] at hl
  · rw [rimMap_inl, rimMap_inl] at c
    obtain ⟨e1, e2⟩ := Prod.mk.inj (in0_injective h c)
    rw [e1, quarter_injective e2]
  · linarith
  · rw [rimMap_inl, rimMap_inr] at c
    obtain ⟨a, -, d, -⟩ := (in0_eq_in1 h _ _).mp c
    have : (t : ℝ) / 4 = 1 := congrArg Subtype.val (Prod.mk.inj d).2
    linarith
  · linarith
  · rw [rimMap_seam, rimMap_seam] at c
    obtain ⟨e1, e2⟩ := Prod.mk.inj (seamCollar_injective h Q c)
    rw [e1, e2]
  · linarith
  · rw [rimMap_inr, rimMap_inl] at c
    obtain ⟨a, -, d, -⟩ := (in0_eq_in1 h _ _).mp c.symm
    have : (t' : ℝ) / 4 = 1 := congrArg Subtype.val (Prod.mk.inj d).2
    linarith
  · linarith
  · rw [rimMap_inr, rimMap_inr] at c
    obtain ⟨e1, e2⟩ := Prod.mk.inj (in1_injective h c)
    rw [e1, quarter_injective e2]

theorem exists_rimMap (w : Space h) (t : I)
    (hw : lev h w = (t : ℝ) / 4 ∨ lev h w = 1 - (t : ℝ) / 4) :
    ∃ e, rimMap h Q (e, t) = w := by
  have ht := t.2.2
  rcases hw with hw | hw
  · obtain ⟨z, hz⟩ := exists_seamCollar h Q t w hw
    exact ⟨Sum.inr (Sum.inl z), hz⟩
  · have key (T : Sheet A) (x : T.M) (u : I)
        (e : max (1 - (u : ℝ)) (1 / 2 - (T.level x : ℝ)) = 1 - (t : ℝ) / 4) : u = quarter t := by
      refine Subtype.ext ?_
      change (u : ℝ) = (t : ℝ) / 4
      have hL := (T.level x).2.1
      rcases max_choice (1 - (u : ℝ)) (1 / 2 - (T.level x : ℝ)) with c | c
      · linarith
      · linarith
    rcases mem_range_in h w with ⟨⟨x, u⟩, rfl⟩ | ⟨⟨x, u⟩, rfl⟩
    · exact ⟨Sum.inl x, by rw [rimMap_inl, key S x u hw]⟩
    · exact ⟨Sum.inr (Sum.inr x), by rw [rimMap_inr, key S' x u hw]⟩

theorem range_rimMap_zero : range (fun e => rimMap h Q (e, 0)) = rim h := by
  have h0 : ((0 : I) : ℝ) / 4 = 0 := by
    change (0 : ℝ) / 4 = 0
    rw [zero_div]
  ext w
  constructor
  · rintro ⟨e, rfl⟩
    change lev h (rimMap h Q (e, 0)) = 0 ∨ lev h (rimMap h Q (e, 0)) = 1
    rw [lev_rimMap_side, h0, sub_zero]
    rcases e with x | z | x
    exacts [Or.inr rfl, Or.inl rfl, Or.inr rfl]
  · intro hw
    exact exists_rimMap h Q w 0 (hw.imp (fun c => c.trans h0.symm)
      fun c => by rw [c, h0, sub_zero])

theorem isOpen_rimMap : IsOpen (rimMap h Q '' {z | z.2 < 1}) := by
  have e : rimMap h Q '' {z | z.2 < 1} = {w | lev h w < 1 / 4 ∨ 3 / 4 < lev h w} := by
    ext w
    constructor
    · rintro ⟨⟨c, t⟩, ht, rfl⟩
      have ht' : (t : ℝ) < 1 := ht
      change lev h (rimMap h Q (c, t)) < 1 / 4 ∨ 3 / 4 < lev h (rimMap h Q (c, t))
      rw [lev_rimMap_side]
      rcases c with x | z | x <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · intro hw
      have h0 : 0 ≤ lev h w := by
        rcases mem_range_in h w with ⟨⟨x, u⟩, rfl⟩ | ⟨⟨x, u⟩, rfl⟩
        · rw [lev_in0]
          exact le_trans (sub_nonneg.2 u.2.2) (le_max_left _ _)
        · rw [lev_in1]
          exact le_trans (sub_nonneg.2 u.2.2) (le_max_left _ _)
      have h1 : lev h w ≤ 1 := by
        rcases mem_range_in h w with ⟨⟨x, u⟩, rfl⟩ | ⟨⟨x, u⟩, rfl⟩
        · rw [lev_in0]
          exact max_le (by linarith [u.2.1]) (by linarith [(S.level x).2.1])
        · rw [lev_in1]
          exact max_le (by linarith [u.2.1]) (by linarith [(S'.level x).2.1])
      rcases hw with hw | hw
      · let t : I := ⟨4 * lev h w, by linarith, by linarith⟩
        have hl : lev h w = (t : ℝ) / 4 := by
          change lev h w = 4 * lev h w / 4
          ring
        obtain ⟨c, hc⟩ := exists_rimMap h Q w t (Or.inl hl)
        exact ⟨(c, t), show (t : ℝ) < 1 by
          change 4 * lev h w < 1
          linarith, hc⟩
      · let t : I := ⟨4 * (1 - lev h w), by linarith, by linarith⟩
        have hl : lev h w = 1 - (t : ℝ) / 4 := by
          change lev h w = 1 - 4 * (1 - lev h w) / 4
          ring
        obtain ⟨c, hc⟩ := exists_rimMap h Q w t (Or.inr hl)
        exact ⟨(c, t), show (t : ℝ) < 1 by
          change 4 * (1 - lev h w) < 1
          linarith, hc⟩
  rw [e]
  exact (isOpen_lt (lev h).continuous continuous_const).union
    (isOpen_lt continuous_const (lev h).continuous)

end Novikov.CollarPinch
