module

public import Novikov.HomotopySphere.Framed.Collapse

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere.Framed

variable {N k : ℕ} [NeZero N]

def squeeze (a b : ℝ) (ha : 0 < a) : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) where
  toFun y := update y 0 (a * y 0 + b)
  invFun y := update y 0 (a⁻¹ * (y 0 - b))
  left_inv y := by
    simp [ha.ne']
  right_inv y := by
    simp [ha.ne']
  continuous_toFun := continuous_id.update 0
    ((continuous_const.mul (continuous_apply 0)).add continuous_const)
  continuous_invFun := continuous_id.update 0
    (continuous_const.mul ((continuous_apply 0).sub continuous_const))

def squeezeMotion (b : ℝ) : Datum.Motion N where
  toFun t y := update y 0 ((1 - max 0 (min 1 t) / 2) * y 0 + b * max 0 (min 1 t))
  invFun t y := update y 0 ((1 - max 0 (min 1 t) / 2)⁻¹ * (y 0 - b * max 0 (min 1 t)))
  continuous_toFun := by
    refine continuous_fst.update 0 ?_
    fun_prop
  continuous_invFun := by
    refine continuous_fst.update 0 (Continuous.mul (Continuous.inv₀ (by fun_prop) fun p => ?_)
      (by fun_prop))
    have : max 0 (min 1 p.2) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    linarith
  left_inv t y := by
    have h : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h' : 1 - max 0 (min 1 t) / 2 ≠ 0 := by linarith
    simp [h']
  right_inv t y := by
    have h : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h' : 1 - max 0 (min 1 t) / 2 ≠ 0 := by linarith
    simp [h']

theorem update_zero_mem_cubeInterior {y : Fin N → ℝ} (hy : y ∈ cubeInterior N) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) : update y 0 c ∈ cubeInterior N := by
  intro i _
  by_cases h : i = 0
  · subst h
    simpa using hc
  · rw [update_of_ne h]
    exact hy i (mem_univ i)

namespace Datum

theorem squeeze_mem_cube (D : Datum N k) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) (1 / 2)) :
    ∀ y ∈ D.zeros, squeeze (1 / 2) b (by norm_num) y ∈ cubeInterior N := by
  intro y hy
  have h := D.zeros_subset_cube hy
  have h0 := h 0 (mem_univ _)
  refine update_zero_mem_cubeInterior h ⟨?_, ?_⟩
  · have := h0.1
    have := hb.1
    linarith
  · have := h0.2
    have := hb.2
    linarith

def place (D : Datum N k) (b : ℝ) (hb : b ∈ Icc (0 : ℝ) (1 / 2)) : Datum N k :=
  D.transport (squeeze (1 / 2) b (by norm_num)) (D.squeeze_mem_cube hb)

theorem cls_place (D : Datum N k) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) (1 / 2)) :
    (D.place b hb).cls = D.cls := by
  have hb1 : (2 * b) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ D.zeros,
      (squeezeMotion (N := N) b).toFun t y ∈ cubeInterior N := by
    intro t ht y hy
    have h := D.zeros_subset_cube hy
    have h0 := h 0 (mem_univ _)
    have hm : max 0 (min 1 t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
    change update y 0 _ ∈ cubeInterior N
    rw [hm]
    refine update_zero_mem_cubeInterior h ⟨?_, ?_⟩
    · have h1 : 0 < (1 - t / 2) * y 0 := mul_pos (by linarith [ht.2]) h0.1
      have h2 : 0 ≤ b * t := mul_nonneg hb.1 ht.1
      linarith
    · have h1 : (1 - t / 2) * y 0 < (1 - t / 2) * 1 :=
        mul_lt_mul_of_pos_left h0.2 (by linarith [ht.2])
      have h2 : b * t ≤ 1 / 2 * t := mul_le_mul_of_nonneg_right hb.2 ht.1
      linarith
  have key := D.cls_transport (squeezeMotion b) (fun y => by simp [squeezeMotion]) hz
  refine Eq.trans ?_ key
  have e : (squeezeMotion (N := N) b).at 1 = squeeze (1 / 2) b (by norm_num) := by
    refine Homeomorph.ext fun y => ?_
    change update y 0 _ = update y 0 _
    congr 1
    norm_num
  refine cls_congr ?_ fun y _ => ?_
  · rw [place, transport_zeros, transport_zeros, e]
  · change D.map ((squeeze (1 / 2) b _).symm y) = D.map (((squeezeMotion b).at 1).symm y)
    rw [e]

def low (D : Datum N k) : Datum N k := D.place 0 (by norm_num)

def high (D : Datum N k) : Datum N k := D.place (1 / 2) (by norm_num)

theorem low_dom (D : Datum N k) {y : Fin N → ℝ} (hy : y ∈ D.low.dom) : y 0 < 1 / 2 := by
  have h := (D.dom_subset hy.1) 0 (mem_univ _)
  have e : ((squeeze (1 / 2) (0 : ℝ) (by norm_num)).symm y) 0 = 2 * y 0 := by
    have h' : ((squeeze (1 / 2) (0 : ℝ) (by norm_num)).symm y) 0 = (1 / 2 : ℝ)⁻¹ * (y 0 - 0) :=
      update_self (0 : Fin N) _ y
    rw [h']
    ring
  rw [e] at h
  linarith [h.2]

theorem high_dom (D : Datum N k) {y : Fin N → ℝ} (hy : y ∈ D.high.dom) : 1 / 2 < y 0 := by
  have h := (D.dom_subset hy.1) 0 (mem_univ _)
  have e : ((squeeze (1 / 2) (1 / 2 : ℝ) (by norm_num)).symm y) 0 = 2 * y 0 - 1 := by
    have h' : ((squeeze (1 / 2) (1 / 2 : ℝ) (by norm_num)).symm y) 0 =
        (1 / 2 : ℝ)⁻¹ * (y 0 - 1 / 2) := update_self (0 : Fin N) _ y
    rw [h']
    ring
  rw [e] at h
  linarith [h.1]

open Classical in
def glue (D₀ D₁ : Datum N k) (h₀ : ∀ y ∈ D₀.dom, y 0 < 1 / 2) (h₁ : ∀ y ∈ D₁.dom, 1 / 2 < y 0) :
    Datum N k where
  dom := D₀.dom ∪ D₁.dom
  isOpen_dom := D₀.isOpen_dom.union D₁.isOpen_dom
  dom_subset := union_subset D₀.dom_subset D₁.dom_subset
  map y := if y ∈ D₀.dom then D₀.map y else D₁.map y
  continuousOn_map := by
    refine ContinuousOn.union_of_isOpen ?_ ?_ D₀.isOpen_dom D₁.isOpen_dom
    · exact D₀.continuousOn_map.congr fun y hy => ite_eq_left hy
    · refine D₁.continuousOn_map.congr fun y hy => ite_eq_right fun h => ?_
      exact lt_asymm (h₀ y h) (h₁ y hy)
  isCompact_zeros := by
    have e : {y | y ∈ D₀.dom ∪ D₁.dom ∧ (if y ∈ D₀.dom then D₀.map y else D₁.map y) = 0} =
        D₀.zeros ∪ D₁.zeros := by
      have hd : ∀ y ∈ D₁.dom, y ∉ D₀.dom := fun y hy h => lt_asymm (h₀ y h) (h₁ y hy)
      ext y
      constructor
      · rintro ⟨h | h, h0⟩
        · rw [ite_eq_left h] at h0
          exact Or.inl ⟨h, h0⟩
        · rw [ite_eq_right (hd y h)] at h0
          exact Or.inr ⟨h, h0⟩
      · rintro (⟨h, h0⟩ | ⟨h, h0⟩)
        · exact ⟨Or.inl h, by rw [ite_eq_left h]; exact h0⟩
        · exact ⟨Or.inr h, by rw [ite_eq_right (hd y h)]; exact h0⟩
    rw [e]
    exact D₀.isCompact_zeros.union D₁.isCompact_zeros

def disjointSum (D₀ D₁ : Datum N k) : Datum N k :=
  glue D₀.low D₁.high (fun _ => D₀.low_dom) fun _ => D₁.high_dom

theorem cls_disjointSum (D₀ D₁ : Datum N k) : (D₀.disjointSum D₁).cls = D₁.cls * D₀.cls := by
  classical
  obtain ⟨K₀, ε₀, a₀⟩ := D₀.exists_admissible
  obtain ⟨K₁, ε₁, a₁⟩ := D₁.exists_admissible
  set ε := min ε₀ ε₁ with hε
  have hεpos : 0 < ε := lt_min a₀.pos a₁.pos
  have b₀ := admissible_of_le a₀ hεpos (min_le_left _ _)
  have b₁ := admissible_of_le a₁ hεpos (min_le_right _ _)
  set l := squeeze (N := N) (1 / 2) 0 (by norm_num) with hl
  set h := squeeze (N := N) (1 / 2) (1 / 2) (by norm_num) with hh
  have hl0 : ∀ y : Fin N → ℝ, l.symm y = update y 0 (2 * y 0) := fun y => by
    change update y 0 _ = update y 0 _
    congr 1
    ring
  have hh0 : ∀ y : Fin N → ℝ, h.symm y = update y 0 (2 * y 0 - 1) := fun y => by
    change update y 0 _ = update y 0 _
    congr 1
    ring
  have hmem₀ : ∀ y, y ∈ l '' K₀ ↔ l.symm y ∈ K₀ := fun y => by
    rw [l.image_eq_preimage_symm]
    rfl
  have hmem₁ : ∀ y, y ∈ h '' K₁ ↔ h.symm y ∈ K₁ := fun y => by
    rw [h.image_eq_preimage_symm]
    rfl
  have hsub₀ : l '' K₀ ⊆ D₀.low.dom := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · change l.symm (l x) ∈ D₀.dom
      rw [l.symm_apply_apply]
      exact b₀.subset_dom hx
    · have c := D₀.dom_subset (b₀.subset_dom hx)
      have c0 := c 0 (mem_univ _)
      refine update_zero_mem_cubeInterior c ⟨?_, ?_⟩
      · linarith [c0.1]
      · linarith [c0.2]
  have hsub₁ : h '' K₁ ⊆ D₁.high.dom := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · change h.symm (h x) ∈ D₁.dom
      rw [h.symm_apply_apply]
      exact b₁.subset_dom hx
    · have c := D₁.dom_subset (b₁.subset_dom hx)
      have c0 := c 0 (mem_univ _)
      refine update_zero_mem_cubeInterior c ⟨?_, ?_⟩
      · linarith [c0.1]
      · linarith [c0.2]
  have hdisj : ∀ y ∈ D₁.high.dom, y ∉ D₀.low.dom := fun y hy h' =>
    lt_asymm (D₀.low_dom h') (D₁.high_dom hy)
  have hmap₀ : ∀ y ∈ D₀.low.dom, (D₀.disjointSum D₁).map y = D₀.map (l.symm y) := fun y hy =>
    ite_eq_left hy
  have hmap₁ : ∀ y ∈ D₁.high.dom, (D₀.disjointSum D₁).map y = D₁.map (h.symm y) := fun y hy =>
    ite_eq_right (hdisj y hy)
  have adm : (D₀.disjointSum D₁).Admissible (l '' K₀ ∪ h '' K₁) ε := by
    refine ⟨(b₀.isCompact.image l.continuous).union (b₁.isCompact.image h.continuous),
      union_subset_union hsub₀ hsub₁, ?_, hεpos, ?_⟩
    · rintro y ⟨hy | hy, hy0⟩
      · rw [hmap₀ y hy] at hy0
        have : l.symm y ∈ D₀.zeros := ⟨hy.1, hy0⟩
        have : y ∈ interior (l '' K₀) := by
          rw [← l.image_interior, l.image_eq_preimage_symm]
          exact b₀.zeros_subset this
        exact interior_mono subset_union_left this
      · rw [hmap₁ y hy] at hy0
        have : h.symm y ∈ D₁.zeros := ⟨hy.1, hy0⟩
        have : y ∈ interior (h '' K₁) := by
          rw [← h.image_interior, h.image_eq_preimage_symm]
          exact b₁.zeros_subset this
        exact interior_mono subset_union_right this
    · rintro y (hy | hy) hi
      · rw [hmap₀ y (hsub₀ hy)]
        refine b₀.le_norm _ ((hmem₀ y).1 hy) fun c => hi (interior_mono subset_union_left ?_)
        rw [← l.image_interior, l.image_eq_preimage_symm]
        exact c
      · rw [hmap₁ y (hsub₁ hy)]
        refine b₁.le_norm _ ((hmem₁ y).1 hy) fun c => hi (interior_mono subset_union_right ?_)
        rw [← h.image_interior, h.image_eq_preimage_symm]
        exact c
  have key : (D₀.disjointSum D₁).loop adm = GenLoop.transAt 0 (D₀.loop b₀) (D₁.loop b₁) := by
    refine GenLoop.ext _ _ fun y => ?_
    refine Eq.trans ?_ (show (if (y 0 : ℝ) ≤ 1 / 2
      then D₀.loop b₀ (update y 0 (Set.projIcc 0 1 zero_le_one (2 * y 0)))
      else D₁.loop b₁ (update y 0 (Set.projIcc 0 1 zero_le_one (2 * y 0 - 1)))) =
        GenLoop.transAt 0 (D₀.loop b₀) (D₁.loop b₁) y from rfl)
    have y0 := (y 0).2
    have hval : ∀ c : ℝ, c ∈ Icc (0 : ℝ) 1 →
        cubeVal (update y 0 (Set.projIcc 0 1 zero_le_one c)) = update (cubeVal y) 0 c := by
      intro c hc
      funext i
      by_cases hi : i = 0
      · subst hi
        simp [cubeVal, projIcc_of_mem zero_le_one hc]
      · simp [cubeVal, update_of_ne hi]
    have hv : cubeVal y 0 = y 0 := rfl
    simp only [loop_apply]
    split_ifs with hy
    · rw [hval _ ⟨by linarith [y0.1], by linarith⟩]
      have e : update (cubeVal y) 0 (2 * (y 0 : ℝ)) = l.symm (cubeVal y) := by
        rw [hl0, hv]
      rw [e]
      have hn : cubeVal y ∉ h '' K₁ := fun c => by
        have := D₁.high_dom (hsub₁ c)
        rw [hv] at this
        linarith
      unfold collapse
      by_cases hc : cubeVal y ∈ l '' K₀
      · rw [ite_eq_left (show cubeVal y ∈ l '' K₀ ∪ h '' K₁ from Or.inl hc), ite_eq_left ((hmem₀ _).1 hc),
          hmap₀ _ (hsub₀ hc)]
      · rw [ite_eq_right (show cubeVal y ∉ l '' K₀ ∪ h '' K₁ from fun c => c.elim hc hn),
          ite_eq_right fun c => hc ((hmem₀ _).2 c)]
    · have hy' : 1 / 2 < (y 0 : ℝ) := not_le.mp hy
      rw [hval _ ⟨by linarith, by linarith [y0.2]⟩]
      have e : update (cubeVal y) 0 (2 * (y 0 : ℝ) - 1) = h.symm (cubeVal y) := by
        rw [hh0, hv]
      rw [e]
      have hn : cubeVal y ∉ l '' K₀ := fun c => by
        have := D₀.low_dom (hsub₀ c)
        rw [hv] at this
        linarith
      unfold collapse
      by_cases hc : cubeVal y ∈ h '' K₁
      · rw [ite_eq_left (show cubeVal y ∈ l '' K₀ ∪ h '' K₁ from Or.inr hc), ite_eq_left ((hmem₁ _).1 hc),
          hmap₁ _ (hsub₁ hc)]
      · rw [ite_eq_right (show cubeVal y ∉ l '' K₀ ∪ h '' K₁ from fun c => c.elim hn hc),
          ite_eq_right fun c => hc ((hmem₁ _).2 c)]
  rw [cls_eq adm, cls_eq b₀, cls_eq b₁, key]
  exact (HomotopyGroup.mul_spec (i := (0 : Fin N))).symm

end Datum

end Novikov.HomotopySphere.Framed
