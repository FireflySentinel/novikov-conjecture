module

public import Novikov.WallSurgery.Tori.Signature.NullFillingCollar

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace
open Novikov.LefschetzDuality
open scoped unitInterval NNReal

namespace Novikov.WallSurgery.Tori

namespace FoldData

variable (D : FoldData)

def shrinkTime (τ : I) (s : ℝ≥0) (t : I) : I :=
  ⟨t * (1 - τ * (1 - min (s : ℝ) 1)), by
    have h₀ : (0 : ℝ) ≤ min (s : ℝ) 1 := le_min s.coe_nonneg zero_le_one
    have h₁ : min (s : ℝ) 1 ≤ 1 := min_le_right _ _
    have h₂ : (0 : ℝ) ≤ 1 - τ * (1 - min (s : ℝ) 1) := by
      have := mul_le_mul τ.2.2 (show 1 - min (s : ℝ) 1 ≤ 1 by linarith) (by linarith) zero_le_one
      linarith
    have h₃ : 1 - (τ : ℝ) * (1 - min (s : ℝ) 1) ≤ 1 :=
      sub_le_self _ (mul_nonneg τ.2.1 (by linarith))
    exact ⟨mul_nonneg t.2.1 h₂, (mul_le_of_le_one_left h₂ t.2.2).trans h₃⟩⟩

theorem continuous_shrinkTime : Continuous fun p : I × ℝ≥0 × I => shrinkTime p.1 p.2.1 p.2.2 := by
  refine Continuous.subtype_mk ?_ _
  have h₁ : Continuous fun p : I × ℝ≥0 × I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous fun p : I × ℝ≥0 × I => (p.2.1 : ℝ) :=
    NNReal.continuous_coe.comp (continuous_fst.comp continuous_snd)
  have h₃ : Continuous fun p : I × ℝ≥0 × I => (p.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact h₃.mul (continuous_const.sub (h₁.mul (continuous_const.sub (h₂.min continuous_const))))

theorem shrinkTime_zero (s : ℝ≥0) (t : I) : shrinkTime 0 s t = t := by
  refine Subtype.ext ?_
  change (t : ℝ) * (1 - (0 : ℝ) * (1 - min (s : ℝ) 1)) = t
  rw [zero_mul, sub_zero, mul_one]

theorem shrinkTime_of_one_le (τ : I) {s : ℝ≥0} (hs : 1 ≤ s) (t : I) : shrinkTime τ s t = t := by
  refine Subtype.ext ?_
  have h : min (s : ℝ) 1 = 1 := min_eq_right (by exact_mod_cast hs)
  change (t : ℝ) * (1 - (τ : ℝ) * (1 - min (s : ℝ) 1)) = t
  rw [h, sub_self, mul_zero, sub_zero, mul_one]

theorem shrinkTime_bottom (τ : I) (s : ℝ≥0) : shrinkTime τ s 0 = 0 := by
  refine Subtype.ext ?_
  change (0 : ℝ) * (1 - (τ : ℝ) * (1 - min (s : ℝ) 1)) = 0
  rw [zero_mul]

def block : Set (D.B × (ℝ≥0 × I)) := univ ×ˢ (Iic 1 ×ˢ univ)

theorem isCompact_block : IsCompact D.block := by
  have h : IsCompact (Iic (1 : ℝ≥0)) := by
    have e : Iic (1 : ℝ≥0) = Icc 0 1 := by
      ext s
      simp
    rw [e]
    exact isCompact_Icc
  exact isCompact_univ.prod (h.prod isCompact_univ)

theorem exists_shrink :
    ∃ H : C(I × D.X, D.X),
      (∀ τ b s t, H (τ, D.box (b, s, t)) = D.box (b, s, shrinkTime τ s t)) ∧
      ∀ τ x, x ∉ range D.box → H (τ, x) = x := by
  classical
  have hbox := D.isOpenEmbedding_box
  let e := hbox.isEmbedding.toHomeomorph
  let g : D.B × (ℝ≥0 × I) → I → D.X := fun p τ => D.box (p.1, p.2.1, shrinkTime τ p.2.1 p.2.2)
  let H : I × D.X → D.X := fun q =>
    if h : q.2 ∈ range D.box then g (e.symm ⟨q.2, h⟩) q.1 else q.2
  have hH (τ : I) (p : D.B × (ℝ≥0 × I)) : H (τ, D.box p) = g p τ := by
    have h : D.box p ∈ range D.box := mem_range_self p
    change dite _ _ _ = _
    rw [dite_eq_left h]
    exact congrArg (fun p => g p τ) (e.symm_apply_apply p)
  have hH' (τ : I) (x : D.X) (hx : x ∉ range D.box) : H (τ, x) = x := dite_eq_right hx
  set C : Set D.X := D.box '' D.block with hC
  set O : Set D.X := D.box '' (univ ×ˢ (Iio 1 ×ˢ univ)) with hO
  have hCc : IsClosed C := (D.isCompact_block.image hbox.continuous).isClosed
  have hOo : IsOpen O :=
    hbox.isOpenMap _ (isOpen_univ.prod (isOpen_Iio.prod isOpen_univ))
  have hfix (τ : I) (x : D.X) (hx : x ∉ O) : H (τ, x) = x := by
    by_cases hr : x ∈ range D.box
    · obtain ⟨⟨b, s, t⟩, rfl⟩ := hr
      have hs : 1 ≤ s := le_of_not_gt fun h => hx ⟨(b, s, t), ⟨mem_univ _, h, mem_univ _⟩, rfl⟩
      rw [hH]
      change D.box (b, s, shrinkTime τ s t) = _
      rw [shrinkTime_of_one_le τ hs]
    · exact hH' τ x hr
  have h₁ : ContinuousOn H (univ ×ˢ C) := by
    have : CompactSpace D.block := isCompact_iff_compactSpace.1 D.isCompact_block
    let k : I × D.block → I × C := Prod.map id fun p => ⟨D.box p.1, mem_image_of_mem _ p.2⟩
    have hk : IsQuotientMap k := by
      have : CompactSpace C := isCompact_iff_compactSpace.1 hCc.isCompact
      have hkc : Continuous k := continuous_id.prodMap
        ((hbox.continuous.comp continuous_subtype_val).subtype_mk _)
      refine hkc.isClosedMap.isQuotientMap hkc (surjective_id.prodMap ?_)
      rintro ⟨_, p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
    have h : Continuous fun q : I × C => H (q.1, q.2.1) := by
      refine hk.continuous_iff.2 ?_
      have e' : (fun q : I × C => H (q.1, q.2.1)) ∘ k = fun q : I × D.block => g q.2.1 q.1 :=
        funext fun q => hH q.1 q.2.1
      rw [e']
      have hp : Continuous fun q : I × D.block => q.2.1 :=
        continuous_subtype_val.comp continuous_snd
      exact hbox.continuous.comp ((continuous_fst.comp hp).prodMk
        ((continuous_fst.comp (continuous_snd.comp hp)).prodMk
          (continuous_shrinkTime.comp (continuous_fst.prodMk (continuous_snd.comp hp)))))
    rw [continuousOn_iff_continuous_domRestrict]
    let j : (univ ×ˢ C : Set (I × D.X)) → I × C := fun q => (q.1.1, ⟨q.1.2, q.2.2⟩)
    have hj : Continuous j := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact h.comp hj
  have h₂ : ContinuousOn H (univ ×ˢ Oᶜ) :=
    continuous_snd.continuousOn.congr fun q hq => hfix q.1 q.2 hq.2
  have hu : (univ : Set I) ×ˢ C ∪ univ ×ˢ Oᶜ = univ := by
    refine eq_univ_of_forall fun q => ?_
    by_cases h : q.2 ∈ O
    · obtain ⟨⟨b, s, t⟩, ⟨-, hs, -⟩, e⟩ := h
      exact Or.inl ⟨mem_univ _, (b, s, t), ⟨mem_univ _, le_of_lt hs, mem_univ _⟩, e⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  have hc : Continuous H := by
    rw [← continuousOn_univ, ← hu]
    exact h₁.union_of_isClosed h₂ (isClosed_univ.prod hCc) (isClosed_univ.prod hOo.isClosed_compl)
  exact ⟨⟨H, hc⟩, fun τ b s t => hH τ (b, s, t), hH'⟩

theorem exists_push [Nonempty D.V] :
    ∃ (ρ : C(D.X, D.Glued)) (H : C(I × D.Upper, D.Glued)),
      (∀ v, ρ (D.lower v) = D.lowerMap (D.glue v)) ∧
      (∀ b t, ρ (D.side (b, t)) = D.lowerMap (D.seam b)) ∧
      (∀ v, ρ (D.upper v) = H (1, D.mkUpper v)) ∧
      (∀ z, H (0, z) = D.upperMap z) ∧
      ∀ b, H (1, D.mkUpper (D.base' b)) = D.lowerMap (D.seam b) := by
  classical
  obtain ⟨K, hK, hK'⟩ := D.exists_shrink
  have hmem (τ : I) (x : D.X) (hx : x ∈ D.core) : K (τ, x) ∈ D.core := by
    by_cases hr : x ∈ range D.box
    · obtain ⟨⟨b, s, t⟩, rfl⟩ := hr
      rw [hK]
      exact D.box_mem_core _ _ _
    · rwa [hK' τ x hr]
  let v₀ : D.V := Classical.arbitrary D.V
  let r : D.X → D.Total := fun x => if hx : x ∈ D.core then ⟨x, hx⟩ else D.lowerTotal v₀
  have hr (x : D.X) (hx : x ∈ D.core) : r x = ⟨x, hx⟩ := dite_eq_left hx
  have hrc : Continuous r := by
    have h₁ : ContinuousOn r D.core := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : D.core.domRestrict r = id := funext fun x => hr x.1 x.2
      rw [this]
      exact continuous_id
    have h₂ : ContinuousOn r D.coreᶜ :=
      continuousOn_const.congr fun x hx => dite_eq_right hx
    rw [← continuousOn_univ, ← union_compl_self D.core]
    exact h₁.union_of_isOpen h₂ D.isOpen_core D.isClosed_core.isOpen_compl
  let ρ : C(D.X, D.Glued) := ⟨fun x => D.proj ⟨K (1, (r x).1), hmem 1 _ (r x).2⟩,
    D.proj.continuous.comp ((K.continuous.comp (continuous_const.prodMk
      (continuous_subtype_val.comp hrc))).subtype_mk _)⟩
  have hρ (x : D.X) (hx : x ∈ D.core) : ρ x = D.proj ⟨K (1, x), hmem 1 x hx⟩ := by
    change D.proj ⟨K (1, (r x).1), _⟩ = _
    refine congrArg D.proj (Subtype.ext ?_)
    change K (1, (r x).1) = K (1, x)
    rw [hr x hx]
  have hup (τ : I) (b : D.B) :
      K (τ, D.upper (D.base' b)) = D.side (b, unitInterval.symm τ) := by
    have e : D.upper (D.base' b) = D.box (b, 0, 1) := by
      rw [D.box_zero, D.side_one]
    rw [e, hK, D.box_zero]
    refine congrArg (fun t => D.side (b, t)) (Subtype.ext ?_)
    change (1 : ℝ) * (1 - (τ : ℝ) * (1 - min ((0 : ℝ≥0) : ℝ) 1)) = 1 - τ
    rw [NNReal.coe_zero, min_eq_left zero_le_one, sub_zero, mul_one, one_mul]
  let F : I × D.V' → D.Glued := fun q =>
    D.proj ⟨K (q.1, D.upper q.2), hmem q.1 _ (D.upper_mem_core q.2)⟩
  have hF : Continuous F := D.proj.continuous.comp ((K.continuous.comp (continuous_fst.prodMk
    (D.upper.continuous.comp continuous_snd))).subtype_mk _)
  have hFf : FactorsThrough F (Prod.map id D.mkUpper) := by
    rintro ⟨τ, v⟩ ⟨τ', v'⟩ h
    obtain ⟨h₁ : τ = τ', h₂⟩ := Prod.ext_iff.1 h
    subst h₁
    rcases D.mkUpper_eq_mkUpper.1 h₂ with h | ⟨b, b', h, h', e⟩
    · change v = v' at h
      rw [h]
    change v = D.base' b at h
    change v' = D.base' b' at h'
    subst h h'
    have key (b : D.B) : F (τ, D.base' b) =
        D.proj ⟨D.side (b, unitInterval.symm τ), D.side_mem_core _ _⟩ :=
      congrArg D.proj (Subtype.ext (hup τ b))
    rw [key, key]
    exact D.mk_side _ e
  have hq : IsQuotientMap (Prod.map (id : I → I) D.mkUpper) := by
    have hc : Continuous (Prod.map (id : I → I) D.mkUpper) :=
      continuous_id.prodMap D.mkUpper.continuous
    exact hc.isClosedMap.isQuotientMap hc
      (surjective_id.prodMap D.isQuotientMap_mkUpper.surjective)
  let H : C(I × D.Upper, D.Glued) :=
    IsQuotientMap.lift (f := ⟨Prod.map id D.mkUpper, hq.continuous⟩) hq ⟨F, hF⟩ hFf
  have hH (τ : I) (v : D.V') : H (τ, D.mkUpper v) = F (τ, v) :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨Prod.map id D.mkUpper, hq.continuous⟩) hq
      ⟨F, hF⟩ hFf) (τ, v)
  refine ⟨ρ, H, fun v => ?_, fun b t => ?_, fun v => ?_, fun z => ?_, fun b => ?_⟩
  · rw [hρ _ (D.lower_mem_core v), D.lowerMap_glue]
    refine congrArg D.proj (Subtype.ext ?_)
    change K (1, D.lower v) = D.lower v
    by_cases h : D.lower v ∈ range D.box
    · obtain ⟨⟨b, s, t⟩, e⟩ := h
      have hm : D.box (b, s, t) ∈ D.bdry := e ▸ D.lower_mem_bdry v
      have ht : t = 0 ∨ s = 0 ∧ t = 1 := by
        rcases (D.box_mem_bdry_iff b s t).1 hm with rfl | rfl | rfl
        · rw [D.box_zero] at e
          exact Or.inl (D.of_side_mem_lower (b, t) ⟨v, e.symm⟩)
        · exact Or.inl rfl
        · rw [D.box_upper] at e
          exact (Set.disjoint_left.1 D.disjoint ⟨v, e.symm⟩ ⟨_, rfl⟩).elim
      rcases ht with rfl | ⟨rfl, rfl⟩
      · rw [← e, hK, shrinkTime_bottom]
      · rw [D.box_zero] at e
        have h := D.of_side_mem_lower (b, 1) ⟨v, e.symm⟩
        exact absurd h one_ne_zero
    · exact hK' 1 _ h
  · have e : D.side (b, t) = D.box (b, 0, t) := (D.box_zero b t).symm
    rw [hρ _ (D.side_mem_core b t)]
    change _ = D.lowerMap (D.glue (D.base b))
    rw [D.lowerMap_glue, D.lower_base_eq]
    refine congrArg D.proj (Subtype.ext ?_)
    change K (1, D.side (b, t)) = D.side (b, 0)
    rw [e, hK, D.box_zero]
    refine congrArg (fun t => D.side (b, t)) (Subtype.ext ?_)
    change (t : ℝ) * (1 - (1 : ℝ) * (1 - min ((0 : ℝ≥0) : ℝ) 1)) = 0
    rw [NNReal.coe_zero, min_eq_left zero_le_one, sub_zero, mul_one, sub_self, mul_zero]
  · rw [hρ _ (D.upper_mem_core v), hH]
  · obtain ⟨v, rfl⟩ := D.isQuotientMap_mkUpper.surjective z
    rw [hH, D.upperMap_mkUpper]
    refine congrArg D.proj (Subtype.ext ?_)
    change K (0, D.upper v) = D.upper v
    by_cases h : D.upper v ∈ range D.box
    · obtain ⟨⟨b, s, t⟩, e⟩ := h
      rw [← e, hK, shrinkTime_zero]
    · exact hK' 0 _ h
  · rw [hH]
    change D.proj _ = D.lowerMap (D.glue (D.base b))
    rw [D.lowerMap_glue, D.lower_base_eq]
    refine congrArg D.proj (Subtype.ext ?_)
    change K (1, D.upper (D.base' b)) = D.side (b, 0)
    rw [hup, unitInterval.symm_one]

end FoldData

end Novikov.WallSurgery.Tori
