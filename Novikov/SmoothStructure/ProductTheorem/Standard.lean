module

public import Novikov.SmoothStructure.ProductTheorem.Stable

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure Windowblind

section Slices

variable {X : Type*} [TopologicalSpace X]

theorem isOpenEmbedding_of_prod {F : X × unitInterval → X × unitInterval} (hF : IsOpenEmbedding F)
    {e : X → X} {t : unitInterval} (ht : ∀ x, F (x, t) = (e x, t))
    (h2 : ∀ z, (F z).2 = z.2) : IsOpenEmbedding e := by
  have k : Continuous fun x : X => (x, t) := continuous_id.prodMk continuous_const
  have c : Continuous e := by
    have h : e = fun x => (F (x, t)).1 := funext fun x => by rw [ht]
    rw [h]
    exact continuous_fst.comp (hF.continuous.comp k)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap c (fun a b hab => ?_) fun O hO => ?_
  · have h : F (a, t) = F (b, t) := by rw [ht, ht, hab]
    exact congrArg Prod.fst (hF.injective h)
  · have o : IsOpen ((fun y : X => (y, t)) ⁻¹' (F '' (O ×ˢ univ))) :=
      (hF.isOpenMap _ (hO.prod isOpen_univ)).preimage (continuous_id.prodMk continuous_const)
    have eq : e '' O = (fun y : X => (y, t)) ⁻¹' (F '' (O ×ˢ univ)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨(x, t), ⟨hx, mem_univ _⟩, ht x⟩
      · rintro y ⟨⟨x, s⟩, ⟨hx, -⟩, h⟩
        have st : s = t := (h2 (x, s)).symm.trans (congrArg Prod.snd h)
        rw [st, ht] at h
        exact ⟨x, hx, congrArg Prod.fst h⟩
    rw [eq]
    exact o

end Slices

section Shift

variable {k : ℕ}

def liftHalf (a : ℝ) (y : ManifoldHalfSpace (k + 1)) (h : 0 ≤ y.1 0 + a) :
    ManifoldHalfSpace (k + 1) :=
  ⟨Function.update y.1 0 (y.1 0 + a), fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    rw [Function.update_self]
    exact h⟩

theorem liftHalf_zero (a : ℝ) (y : ManifoldHalfSpace (k + 1)) (h : 0 ≤ y.1 0 + a) :
    (liftHalf a y h).1 0 = y.1 0 + a := by
  change Function.update y.1 0 (y.1 0 + a) 0 = _
  rw [Function.update_self]

theorem liftHalf_liftHalf (a b : ℝ) (y : ManifoldHalfSpace (k + 1)) (h : 0 ≤ y.1 0 + a)
    (h' : 0 ≤ (liftHalf a y h).1 0 + b) (e : a + b = 0) : liftHalf b (liftHalf a y h) h' = y := by
  refine Subtype.ext ?_
  change Function.update (Function.update y.1 0 (y.1 0 + a)) 0
    (Function.update y.1 0 (y.1 0 + a) 0 + b) = y.1
  rw [Function.update_self, Function.update_idem, add_assoc, e, add_zero, Function.update_eq_self]

def depth (t : unitInterval) (y : ManifoldHalfSpace (k + 1)) : ℝ :=
  if (t : ℝ) = 1 then y.1 0 else min (y.1 0) ((t : ℝ) / (1 - t))

theorem half_nonneg (y : ManifoldHalfSpace (k + 1)) : 0 ≤ y.1 0 := y.2 0 rfl

theorem depth_nonneg (t : unitInterval) (y : ManifoldHalfSpace (k + 1)) : 0 ≤ depth t y := by
  unfold depth
  split_ifs
  · exact half_nonneg y
  · exact le_min (half_nonneg y) (div_nonneg t.2.1 (sub_nonneg.2 t.2.2))

theorem depth_le (t : unitInterval) (y : ManifoldHalfSpace (k + 1)) : depth t y ≤ y.1 0 := by
  unfold depth
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem continuous_depth : Continuous fun z : unitInterval × ManifoldHalfSpace (k + 1) =>
    depth z.1 z.2 := by
  have tc : Continuous fun z : unitInterval × ManifoldHalfSpace (k + 1) => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have yc : Continuous fun z : unitInterval × ManifoldHalfSpace (k + 1) => z.2.1 0 :=
    (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : (z.1 : ℝ) = 1
  · have C0 : (0 : ℝ) < z.2.1 0 + 2 := by linarith [half_nonneg z.2]
    have e1 : ∀ᶠ w : unitInterval × ManifoldHalfSpace (k + 1) in 𝓝 z,
        (z.2.1 0 + 1) / (z.2.1 0 + 2) < (w.1 : ℝ) := by
      refine tc.continuousAt.eventually_const_lt ?_
      change _ < (z.1 : ℝ)
      rw [hz, div_lt_one C0]
      linarith
    have e2 : ∀ᶠ w : unitInterval × ManifoldHalfSpace (k + 1) in 𝓝 z, w.2.1 0 < z.2.1 0 + 1 :=
      yc.continuousAt.eventually_lt_const (by linarith)
    refine yc.continuousAt.congr ?_
    filter_upwards [e1, e2] with w h1 h2
    unfold depth
    split_ifs with h
    · rfl
    have d : (0 : ℝ) < 1 - w.1 := sub_pos.2 (lt_of_le_of_ne w.1.2.2 h)
    refine (min_eq_left ?_).symm
    rw [le_div_iff₀ d]
    rw [div_lt_iff₀ C0] at h1
    have h3 := half_nonneg w.2
    nlinarith [mul_le_mul_of_nonneg_right h2.le d.le]
  · have ne : ∀ᶠ w : unitInterval × ManifoldHalfSpace (k + 1) in 𝓝 z, (w.1 : ℝ) ≠ 1 :=
      tc.continuousAt.eventually_ne hz
    have c : ContinuousAt (fun w : unitInterval × ManifoldHalfSpace (k + 1) =>
        min (w.2.1 0) ((w.1 : ℝ) / (1 - w.1))) z :=
      yc.continuousAt.min (tc.continuousAt.div (continuousAt_const.sub tc.continuousAt)
        (sub_ne_zero.2 (Ne.symm hz)))
    exact c.congr (ne.mono fun w hw => (ite_eq_right hw).symm)

def shiftConj (f : ManifoldHalfSpace (k + 1) → ManifoldHalfSpace (k + 1)) (t : unitInterval)
    (y : ManifoldHalfSpace (k + 1)) : ManifoldHalfSpace (k + 1) :=
  liftHalf (depth t y) (f (liftHalf (-depth t y) y (by linarith [depth_le t y])))
    (add_nonneg (half_nonneg _) (depth_nonneg t y))

theorem continuous_liftHalf {Z : Type*} [TopologicalSpace Z] {a : Z → ℝ}
    {y : Z → ManifoldHalfSpace (k + 1)} (ha : Continuous a) (hy : Continuous y)
    (h : ∀ z, 0 ≤ (y z).1 0 + a z) : Continuous fun z => liftHalf (a z) (y z) (h z) := by
  have yv : Continuous fun z => (y z).1 := continuous_subtype_val.comp hy
  refine Continuous.subtype_mk (yv.update 0 (((continuous_apply 0).comp yv).add ha)) _

theorem continuous_shiftConj {f : ManifoldHalfSpace (k + 1) → ManifoldHalfSpace (k + 1)}
    (hf : Continuous f) : Continuous fun z : unitInterval × ManifoldHalfSpace (k + 1) =>
      shiftConj f z.1 z.2 :=
  continuous_liftHalf continuous_depth
    (hf.comp (continuous_liftHalf continuous_depth.neg continuous_snd
      (fun z => by
        change 0 ≤ z.2.1 0 + -depth z.1 z.2
        linarith [depth_le z.1 z.2])))
    (fun z => add_nonneg (half_nonneg _) (depth_nonneg z.1 z.2))

theorem shiftConj_of_depth {f : ManifoldHalfSpace (k + 1) → ManifoldHalfSpace (k + 1)}
    (hf : ∀ y, y.1 0 = 0 → f y = y) {t : unitInterval} {y : ManifoldHalfSpace (k + 1)}
    (h : depth t y = y.1 0) : shiftConj f t y = y := by
  unfold shiftConj
  have z : (liftHalf (-depth t y) y (by linarith [depth_le t y])).1 0 = 0 := by
    rw [liftHalf_zero, h, add_neg_cancel]
  refine Eq.trans ?_ (liftHalf_liftHalf (-depth t y) (depth t y) y (by linarith [depth_le t y])
    (by rw [z, zero_add]; exact depth_nonneg t y) (neg_add_cancel _))
  congr 1
  exact hf _ z

theorem depth_shiftConj {f : ManifoldHalfSpace (k + 1) → ManifoldHalfSpace (k + 1)}
    (hf : ∀ y, y.1 0 = 0 → f y = y) (t : unitInterval) (y : ManifoldHalfSpace (k + 1)) :
    depth t (shiftConj f t y) = depth t y := by
  by_cases h : depth t y = y.1 0
  · rw [shiftConj_of_depth hf h]
  unfold depth at h
  split_ifs at h with t1
  · exact absurd rfl h
  have d : depth t y = (t : ℝ) / (1 - t) := by
    unfold depth
    rw [ite_eq_right t1]
    exact (min_choice _ _).resolve_left h
  have le : (t : ℝ) / (1 - t) ≤ (shiftConj f t y).1 0 := by
    rw [← d]
    change depth t y ≤ (liftHalf _ _ _).1 0
    rw [liftHalf_zero]
    linarith [half_nonneg (f (liftHalf (-depth t y) y (by linarith [depth_le t y])))]
  rw [d]
  unfold depth
  rw [ite_eq_right t1]
  exact min_eq_right le

theorem shiftConj_shiftConj {f g : ManifoldHalfSpace (k + 1) → ManifoldHalfSpace (k + 1)}
    (hf : ∀ y, y.1 0 = 0 → f y = y) (gf : ∀ y, g (f y) = y) (t : unitInterval)
    (y : ManifoldHalfSpace (k + 1)) : shiftConj g t (shiftConj f t y) = y := by
  have e := depth_shiftConj hf t y
  have key : liftHalf (-depth t (shiftConj f t y)) (shiftConj f t y)
      (by linarith [depth_le t (shiftConj f t y)])
      = f (liftHalf (-depth t y) y (by linarith [depth_le t y])) := by
    refine Subtype.ext ?_
    change Function.update (shiftConj f t y).1 0
      ((shiftConj f t y).1 0 + -depth t (shiftConj f t y)) = _
    rw [e]
    set w := f (liftHalf (-depth t y) y (by linarith [depth_le t y])) with hw
    change Function.update (Function.update w.1 0 (w.1 0 + depth t y)) 0
      (Function.update w.1 0 (w.1 0 + depth t y) 0 + -depth t y) = w.1
    rw [Function.update_self, Function.update_idem, add_neg_cancel_right, Function.update_eq_self]
  have back : g (liftHalf (-depth t (shiftConj f t y)) (shiftConj f t y)
      (by linarith [depth_le t (shiftConj f t y)]))
      = liftHalf (-depth t y) y (by linarith [depth_le t y]) := by
    rw [key, gf]
  refine Subtype.ext ?_
  change Function.update (g (liftHalf (-depth t (shiftConj f t y)) (shiftConj f t y)
      (by linarith [depth_le t (shiftConj f t y)]))).1 0
    ((g (liftHalf (-depth t (shiftConj f t y)) (shiftConj f t y)
      (by linarith [depth_le t (shiftConj f t y)]))).1 0 + depth t (shiftConj f t y)) = y.1
  rw [back, e]
  change Function.update (Function.update y.1 0 (y.1 0 + -depth t y)) 0
    (Function.update y.1 0 (y.1 0 + -depth t y) 0 + depth t y) = y.1
  rw [Function.update_self, Function.update_idem, neg_add_cancel_right, Function.update_eq_self]

theorem isotopicToRefl_of_fixes_boundary (f : ManifoldHalfSpace (k + 1) ≃ₜ
    ManifoldHalfSpace (k + 1)) (hf : ∀ y, y.1 0 = 0 → f y = y) : IsotopicToRefl f := by
  have hf' : ∀ y : ManifoldHalfSpace (k + 1), y.1 0 = 0 → f.symm y = y := fun y hy => by
    apply f.injective
    rw [f.apply_symm_apply, hf y hy]
  have s : Continuous fun z : unitInterval × ManifoldHalfSpace (k + 1) =>
      (unitInterval.symm z.1, z.2) :=
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd
  refine isotopicToRefl_of_slices f (fun t y => shiftConj f (unitInterval.symm t) y)
    (fun t y => shiftConj f.symm (unitInterval.symm t) y)
    (fun t y => shiftConj_shiftConj hf' f.apply_symm_apply _ _)
    (fun t y => shiftConj_shiftConj hf f.symm_apply_apply _ _)
    ((continuous_shiftConj f.continuous).comp s)
    ((continuous_shiftConj f.symm.continuous).comp s) (fun y => ?_) fun y => ?_
  · refine shiftConj_of_depth hf ?_
    rw [unitInterval.symm_zero]
    exact ite_eq_left Set.Icc.coe_one
  · have d : depth (unitInterval.symm 1) y = 0 := by
      rw [unitInterval.symm_one]
      unfold depth
      rw [ite_eq_right (show ((0 : unitInterval) : ℝ) ≠ 1 by norm_num), Set.Icc.coe_zero,
        zero_div]
      exact min_eq_right (half_nonneg y)
    have z : ∀ (a : ℝ) (w : ManifoldHalfSpace (k + 1)) (h : 0 ≤ w.1 0 + a), a = 0 →
        liftHalf a w h = w := by
      intro a w h ha
      refine Subtype.ext ?_
      change Function.update w.1 0 (w.1 0 + a) = w.1
      rw [ha, add_zero, Function.update_eq_self]
    unfold shiftConj
    rw [z _ _ _ d]
    congr 1
    exact z _ _ _ (by rw [d, neg_zero])

end Shift

section HalfIsotopy

variable {n : ℕ}

def boundaryHalf (u : Fin n → ℝ) : ManifoldHalfSpace (n + 1) :=
  ⟨Fin.cons (α := fun _ => ℝ) 0 u, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact le_rfl⟩

def tailHalf (y : ManifoldHalfSpace (n + 1)) : Fin n → ℝ := Fin.tail (α := fun _ => ℝ) y.1

def consHalf (a : ℝ) (ha : 0 ≤ a) (u : Fin n → ℝ) : ManifoldHalfSpace (n + 1) :=
  ⟨Fin.cons (α := fun _ => ℝ) a u, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact ha⟩

def extendHalf (b : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) :
    ManifoldHalfSpace (n + 1) ≃ₜ ManifoldHalfSpace (n + 1) where
  toFun y := consHalf (y.1 0) (half_nonneg y) (b (tailHalf y))
  invFun y := consHalf (y.1 0) (half_nonneg y) (b.symm (tailHalf y))
  left_inv y := by
    refine Subtype.ext ?_
    change Fin.cons (α := fun _ => ℝ) (y.1 0)
      (b.symm (Fin.tail (α := fun _ => ℝ) (Fin.cons (α := fun _ => ℝ) (y.1 0) (b (tailHalf y))))) = y.1
    rw [Fin.tail_cons, b.symm_apply_apply]
    exact Fin.cons_self_tail y.1
  right_inv y := by
    refine Subtype.ext ?_
    change Fin.cons (α := fun _ => ℝ) (y.1 0)
      (b (Fin.tail (α := fun _ => ℝ) (Fin.cons (α := fun _ => ℝ) (y.1 0) (b.symm (tailHalf y))))) = y.1
    rw [Fin.tail_cons, b.apply_symm_apply]
    exact Fin.cons_self_tail y.1
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.finCons (A := fun _ => ℝ)
      ((continuous_apply 0).comp continuous_subtype_val) (b.continuous.comp ?_)) _
    exact continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.finCons (A := fun _ => ℝ)
      ((continuous_apply 0).comp continuous_subtype_val) (b.symm.continuous.comp ?_)) _
    exact continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val

theorem isotopicToRefl_extendHalf {b : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} (hb : IsotopicToRefl b) :
    IsotopicToRefl (extendHalf b) := by
  obtain ⟨H, H0, H1⟩ := hb
  have c : ∀ G : unitInterval → (Fin n → ℝ) → (Fin n → ℝ),
      (Continuous fun z : unitInterval × (Fin n → ℝ) => G z.1 z.2) →
      Continuous fun z : unitInterval × ManifoldHalfSpace (n + 1) =>
        consHalf (z.2.1 0) (half_nonneg z.2) (G z.1 (tailHalf z.2)) := by
    intro G hG
    have v : Continuous fun z : unitInterval × ManifoldHalfSpace (n + 1) => z.2.1 :=
      continuous_subtype_val.comp continuous_snd
    refine Continuous.subtype_mk (Continuous.finCons (A := fun _ => ℝ)
      ((continuous_apply 0).comp v) (hG.comp (continuous_fst.prodMk ?_))) _
    exact continuous_pi fun i => (continuous_apply i.succ).comp v
  refine isotopicToRefl_of_slices _ (fun t y => extendHalf (H.slice t) y)
    (fun t y => extendHalf (H.slice t).symm y)
    (fun t y => (extendHalf (H.slice t)).apply_symm_apply y)
    (fun t y => (extendHalf (H.slice t)).symm_apply_apply y)
    (c (fun t u => H.slice t u) H.continuous_slice)
    (c (fun t u => (H.slice t).symm u) H.continuous_slice_symm) (fun y => ?_) fun y => ?_
  · change consHalf (y.1 0) (half_nonneg y) (H.slice 0 (tailHalf y)) = y
    rw [H0]
    exact Subtype.ext (Fin.cons_self_tail y.1)
  · change consHalf (y.1 0) (half_nonneg y) (H.slice 1 (tailHalf y))
      = consHalf (y.1 0) (half_nonneg y) (b (tailHalf y))
    rw [H1]

def negCoordinate (i : Fin (n + 1)) (hi : i ≠ 0) :
    ManifoldHalfSpace (n + 1) ≃ₜ ManifoldHalfSpace (n + 1) :=
  let f : ManifoldHalfSpace (n + 1) → ManifoldHalfSpace (n + 1) := fun y =>
    ⟨Function.update y.1 i (-y.1 i), fun j hj => by
      obtain rfl : j = 0 := Fin.ext hj
      rw [Function.update_of_ne hi.symm]
      exact half_nonneg y⟩
  have inv : Function.Involutive f := fun y => by
    refine Subtype.ext ?_
    change Function.update (Function.update y.1 i (-y.1 i)) i
      (-Function.update y.1 i (-y.1 i) i) = y.1
    rw [Function.update_self, neg_neg, Function.update_idem, Function.update_eq_self]
  have c : Continuous f := by
    refine Continuous.subtype_mk (continuous_subtype_val.update i ?_) _
    exact ((continuous_apply i).comp continuous_subtype_val).neg
  ⟨⟨f, f, inv, inv⟩, c, c⟩

theorem exists_isotopic_of_preserves_boundary (hn : 6 ≤ n) [NeZero n]
    (g : ManifoldHalfSpace (n + 1) ≃ₜ ManifoldHalfSpace (n + 1))
    (hg : ∀ y, (g y).1 0 = 0 ↔ y.1 0 = 0) :
    IsotopicToRefl g ∨ IsotopicToRefl ((negCoordinate (0 : Fin n).succ (Fin.succ_ne_zero _)).symm.trans g) := by
  have hg' : ∀ y, (g.symm y).1 0 = 0 ↔ y.1 0 = 0 := fun y => by
    rw [← hg (g.symm y), g.apply_symm_apply]
  have bt : ∀ u : Fin n → ℝ, tailHalf (boundaryHalf u) = u := fun u =>
    Fin.tail_cons (α := fun _ => ℝ) 0 u
  have tb : ∀ y : ManifoldHalfSpace (n + 1), y.1 0 = 0 → boundaryHalf (tailHalf y) = y := by
    intro y hy
    refine Subtype.ext ?_
    change Fin.cons (α := fun _ => ℝ) 0 (Fin.tail y.1) = y.1
    refine Eq.trans ?_ (Fin.cons_self_tail y.1)
    rw [hy]
  have bc : Continuous fun u : Fin n → ℝ => boundaryHalf u := by
    refine Continuous.subtype_mk (Continuous.finCons (A := fun _ => ℝ) continuous_const
      continuous_id) _
  have tc : Continuous fun y : ManifoldHalfSpace (n + 1) => tailHalf y :=
    continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
  let b : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    { toFun := fun u => tailHalf (g (boundaryHalf u))
      invFun := fun u => tailHalf (g.symm (boundaryHalf u))
      left_inv := fun u => by
        change tailHalf (g.symm (boundaryHalf (tailHalf (g (boundaryHalf u))))) = u
        rw [tb _ ((hg _).2 rfl), g.symm_apply_apply, bt]
      right_inv := fun u => by
        change tailHalf (g (boundaryHalf (tailHalf (g.symm (boundaryHalf u))))) = u
        rw [tb _ ((hg' _).2 rfl), g.apply_symm_apply, bt]
      continuous_toFun := tc.comp (g.continuous.comp bc)
      continuous_invFun := tc.comp (g.symm.continuous.comp bc) }
  have gb : ∀ u, g (boundaryHalf u) = boundaryHalf (b u) := fun u => (tb _ ((hg _).2 rfl)).symm
  have finish : ∀ (h : ManifoldHalfSpace (n + 1) ≃ₜ ManifoldHalfSpace (n + 1))
      (b' : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)), IsStableHomeomorph b' →
      (∀ u, h (boundaryHalf u) = boundaryHalf (b' u)) → IsotopicToRefl h := by
    intro h b' sb hb
    have e := isotopicToRefl_extendHalf (isotopicToRefl_of_isStableHomeomorph sb)
    have f : IsotopicToRefl (h * (extendHalf b')⁻¹) := by
      refine isotopicToRefl_of_fixes_boundary _ fun y hy => ?_
      change h ((extendHalf b').symm y) = y
      have k : (extendHalf b').symm y = boundaryHalf (b'.symm (tailHalf y)) := by
        refine Subtype.ext ?_
        change Fin.cons (α := fun _ => ℝ) (y.1 0) (b'.symm (tailHalf y))
          = Fin.cons (α := fun _ => ℝ) 0 (b'.symm (tailHalf y))
        rw [hy]
      rw [k, hb, b'.apply_symm_apply, tb y hy]
    have m := f.mul e
    rwa [inv_mul_cancel_right] at m
  rcases isStableHomeomorph_or_reflected n hn b with sb | sb
  · exact Or.inl (finish g b sb gb)
  · refine Or.inr (finish _ (b * coordinateReflection 0) sb fun u => ?_)
    change g ((negCoordinate (0 : Fin n).succ (Fin.succ_ne_zero _)).symm (boundaryHalf u))
      = boundaryHalf (b (coordinateReflection 0 u))
    rw [← gb]
    congr 1
    refine Subtype.ext ?_
    change Function.update (Fin.cons (α := fun _ => ℝ) 0 u) (0 : Fin n).succ
        (-Fin.cons (α := fun _ => ℝ) 0 u (0 : Fin n).succ)
      = Fin.cons (α := fun _ => ℝ) 0 (coordinateReflection 0 u)
    rw [Fin.cons_succ, ← Fin.cons_update]
    congr 1
    funext i
    rw [coordinateReflection_apply]

end HalfIsotopy

section Standard

theorem lineStructure_comap_neg :
    lineStructure.comap (Homeomorph.neg ℝ) (Homeomorph.neg ℝ).isOpenEmbedding = lineStructure := by
  have s : lineStructure.Smooth lineStructure (Homeomorph.neg ℝ) :=
    smooth_ofChartedSpace (contDiff_neg.contMDiff)
  refine comap_eq_of_smooth _ s (g := Homeomorph.neg ℝ) (fun x => neg_neg x) ?_
  exact s.smoothOn _

theorem shrink_data {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : Set Y}
    (hW : IsOpen W) (h0 : (0 : Y) ∈ W) :
    ∃ r > 0, ball (0 : Y) r ⊆ W ∧
      IsOpenEmbedding (fun z : Y × unitInterval =>
        (shrinkFactor r (thirds z.2) z.1 • z.1, z.2)) := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.1 hW 0 h0
  exact ⟨r, hr, sub, isOpenEmbedding_shrink hr (c := fun t => (thirds t : ℝ))
    (continuous_subtype_val.comp continuous_thirds) fun t => (thirds t).2.1⟩

theorem shrinkFactor_zero {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x : E) :
    shrinkFactor r 0 x = 1 := by
  rw [shrinkFactor, zero_mul, zero_div, add_zero, inv_one]

theorem exists_concordance_standard_interior {n : ℕ} (hn : 4 ≤ n) {K : Type*} [TopologicalSpace K]
    (c : K ≃ₜ (Fin (n + 1) → ℝ)) (Φ : DiffStructure (lineModel (n + 1)) (K × ℝ)) :
    ∃ σ : DiffStructure (manifoldModel (n + 1)) K,
      ∃ Γ : Φ.Concordance (σ.prod lineStructure), Γ.IsConditioned := by
  set σ := (halfStructure (n + 1)).comap (openHalf n ∘ c)
    ((isOpenEmbedding_openHalf n).comp c.isOpenEmbedding) with hσ
  refine ⟨σ, ?_⟩
  let q : (Fin (n + 2) → ℝ) ≃ₜ K × ℝ :=
    { toFun := fun y => (c.symm (Fin.tail (α := fun _ => ℝ) y), y 0)
      invFun := fun p => Fin.cons (α := fun _ => ℝ) p.2 (c p.1)
      left_inv := fun y => by
        change Fin.cons (α := fun _ => ℝ) (y 0) (c (c.symm (Fin.tail y))) = y
        rw [c.apply_symm_apply]
        exact Fin.cons_self_tail y
      right_inv := fun p => by
        refine Prod.ext ?_ (Fin.cons_zero (α := fun _ => ℝ) p.2 (c p.1))
        change c.symm (Fin.tail (α := fun _ => ℝ) (Fin.cons (α := fun _ => ℝ) p.2 (c p.1))) = p.1
        rw [Fin.tail_cons, c.symm_apply_apply]
      continuous_toFun := by
        refine Continuous.prodMk (c.symm.continuous.comp ?_) (continuous_apply 0)
        exact continuous_pi fun i => continuous_apply i.succ
      continuous_invFun := Continuous.finCons (A := fun _ => ℝ) continuous_snd
        (c.continuous.comp continuous_fst) }
  set S := (σ.prod lineStructure).comap q q.isOpenEmbedding with hS
  set ΦY := Φ.comap q q.isOpenEmbedding with hΦY
  let κ : (Fin (n + 2) → ℝ) → ManifoldHalfSpace (n + 2) := fun y =>
    (splitHalf n).symm (openHalf n (Fin.tail (α := fun _ => ℝ) y), y 0)
  have κq : ∀ y, κ y = (splitHalf n).symm (Prod.map (openHalf n ∘ c) id (q y)) := fun y => by
    change _ = (splitHalf n).symm (openHalf n (c (c.symm (Fin.tail y))), y 0)
    rw [c.apply_symm_apply]
  have κo : IsOpenEmbedding κ := by
    have h := (splitHalf n).symm.isOpenEmbedding.comp
      ((((isOpenEmbedding_openHalf n).comp c.isOpenEmbedding).prodMap IsOpenEmbedding.id).comp
        q.isOpenEmbedding)
    exact (funext κq : κ = _) ▸ h
  have Sκ : S = (productHalf n).comap κ κo := by
    have p : σ.prod lineStructure = ((halfStructure (n + 1)).prod lineStructure).comap
        (Prod.map (openHalf n ∘ c) id)
        (((isOpenEmbedding_openHalf n).comp c.isOpenEmbedding).prodMap IsOpenEmbedding.id) := by
      rw [comap_prod _ _ ((isOpenEmbedding_openHalf n).comp c.isOpenEmbedding)
        IsOpenEmbedding.id, DiffStructure.comap_id]
    rw [hS, p, productHalf, comap_comp, comap_comp]
    congr 1
    funext y
    change _ = splitHalf n (κ y)
    rw [κq, (splitHalf n).apply_symm_apply]
    rfl
  have range_κ : ∀ v : ManifoldHalfSpace (n + 2), 0 < v.1 0 → v ∈ range κ := by
    intro v hv
    have h : (splitHalf n v).1 ∈ range (openHalf n) := by
      rw [range_openHalf]
      change 0 < (splitHalf n v).1.1 0
      rw [splitHalf_zero]
      exact hv
    obtain ⟨x, hx⟩ := h
    refine ⟨Fin.cons (α := fun _ => ℝ) (splitHalf n v).2 x, ?_⟩
    change (splitHalf n).symm (openHalf n (Fin.tail (α := fun _ => ℝ)
      (Fin.cons (α := fun _ => ℝ) (splitHalf n v).2 x)), _) = v
    rw [Fin.tail_cons, Fin.cons_zero, hx]
    exact (splitHalf n).symm_apply_apply v
  obtain ⟨W, ψ, ψo, W0, eW⟩ := productHalf_chart n ΦY 0
  have Sb : S.boundary = ∅ := by
    rw [Sκ, boundary_comap, productHalf_boundary]
    refine eq_empty_of_forall_notMem fun y hy => ?_
    have h : (κ y).1 0 = 0 := hy
    have p : 0 < (κ y).1 0 := by
      have e : (κ y).1 0 = (openHalf n (Fin.tail (α := fun _ => ℝ) y)).1 0 := by
        rw [← splitHalf_zero]
        change ((splitHalf n) ((splitHalf n).symm _)).1.1 0 = _
        rw [(splitHalf n).apply_symm_apply]
      rw [e, openHalf_zero]
      exact Real.exp_pos _
    exact p.ne' h
  have ψpos : 0 < (ψ ⟨0, W0⟩).1 0 := by
    refine lt_of_le_of_ne (half_nonneg _) fun h => ?_
    have m : (⟨0, W0⟩ : W) ∈ ((productHalf n).comap ψ ψo).boundary := by
      rw [boundary_comap, productHalf_boundary]
      exact h.symm
    rw [← eW, DiffStructure.restrict, boundary_comap, boundary_congr ΦY S, Sb] at m
    exact m
  let U : Set (Fin (n + 2) → ℝ) := Subtype.val '' (ψ ⁻¹' range κ)
  have Uo : IsOpen U :=
    W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (κo.isOpen_range.preimage ψo.continuous)
  have UW : ∀ u : U, (u : Fin (n + 2) → ℝ) ∈ W := by
    rintro ⟨_, w, -, rfl⟩
    exact w.2
  have Uκ : ∀ u : U, ψ ⟨u.1, UW u⟩ ∈ range κ := by
    rintro ⟨_, w, hw, rfl⟩
    exact hw
  choose f hf using Uκ
  have inc : IsOpenEmbedding fun u : U => (⟨u.1, UW u⟩ : W) :=
    IsOpenEmbedding.of_comp _ W.isOpen.isOpenEmbedding_subtypeVal Uo.isOpenEmbedding_subtypeVal
  have fo : IsOpenEmbedding f := by
    refine IsOpenEmbedding.of_comp f κo ?_
    have e : κ ∘ f = ψ ∘ fun u : U => (⟨u.1, UW u⟩ : W) := funext hf
    rw [e]
    exact ψo.comp inc
  have U0 : (0 : Fin (n + 2) → ℝ) ∈ U := ⟨⟨0, W0⟩, range_κ _ ψpos, rfl⟩
  have rank : 1 < Module.rank ℝ (Fin (n + 2) → ℝ) := by
    rw [rank_fin_fun]
    exact_mod_cast (show 1 < n + 2 by omega)
  obtain ⟨g, hg⟩ := exists_homeomorph_eventuallyEq rank Uo fo ⟨0, U0⟩
  obtain ⟨V, hV, Vo, V0⟩ := _root_.eventually_nhds_iff.1 hg
  let W' : Opens (Fin (n + 2) → ℝ) := ⟨Subtype.val '' V, Uo.isOpenEmbedding_subtypeVal.isOpenMap _ Vo⟩
  have W'0 : (0 : Fin (n + 2) → ℝ) ∈ W' := ⟨⟨0, U0⟩, V0, rfl⟩
  have W'W : ∀ w : W', (w : Fin (n + 2) → ℝ) ∈ W := by
    rintro ⟨_, u, -, rfl⟩
    exact UW u
  have hW' : ΦY.restrict W' = (S.comap g g.isOpenEmbedding).restrict W' := by
    have v : IsOpenEmbedding (Subtype.val : W' → Fin (n + 2) → ℝ) :=
      W'.isOpen.isOpenEmbedding_subtypeVal
    have i : IsOpenEmbedding fun w : W' => (⟨w.1, W'W w⟩ : W) :=
      IsOpenEmbedding.of_comp _ W.isOpen.isOpenEmbedding_subtypeVal v
    have l : ΦY.restrict W' = (ΦY.restrict W).comap _ i := by
      simp only [DiffStructure.restrict, comap_comp]
      rfl
    have r : (S.comap g g.isOpenEmbedding).restrict W'
        = ((productHalf n).comap ψ ψo).comap _ i := by
      rw [Sκ, DiffStructure.restrict, comap_comp, comap_comp, comap_comp]
      congr 1
      funext w
      obtain ⟨_, u, hu, rfl⟩ := w
      change κ (g u.1) = ψ ⟨u.1, _⟩
      rw [hV u hu]
      exact hf u
    rw [l, r, eW]
  have iso : ∃ ρ : (Fin (n + 2) → ℝ) ≃ₜ (Fin (n + 2) → ℝ),
      S.comap ρ ρ.isOpenEmbedding = S ∧ IsotopicToRefl (ρ.symm.trans g) := by
    rcases isStableHomeomorph_or_reflected (n + 2) (by omega) g with sg | sg
    · refine ⟨Homeomorph.refl _, DiffStructure.comap_id S, ?_⟩
      exact isotopicToRefl_of_isStableHomeomorph sg
    · refine ⟨coordinateReflection 0, ?_, ?_⟩
      · have e : q ∘ coordinateReflection 0 = Prod.map id (Homeomorph.neg ℝ) ∘ q := by
          funext y
          refine Prod.ext ?_ ?_
          · change c.symm (Fin.tail (α := fun _ => ℝ) (coordinateReflection 0 y))
              = c.symm (Fin.tail (α := fun _ => ℝ) y)
            congr 1
          · change coordinateReflection 0 y 0 = -y 0
            rw [coordinateReflection_apply]
            simp
        have n' : (σ.prod lineStructure).comap (Prod.map id (Homeomorph.neg ℝ))
            (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)
            = σ.prod lineStructure := by
          rw [comap_prod σ lineStructure IsOpenEmbedding.id (Homeomorph.neg ℝ).isOpenEmbedding,
            DiffStructure.comap_id, lineStructure_comap_neg]
        conv_rhs => rw [hS, ← n']
        rw [hS, comap_comp, comap_comp]
        congr 1
      · have r : (coordinateReflection (0 : Fin (n + 2))).symm.trans g
            = g * coordinateReflection 0 := by
          refine Homeomorph.ext fun y => ?_
          change g ((coordinateReflection 0).symm y) = g (coordinateReflection 0 y)
          have i := congrArg (fun h : (Fin (n + 2) → ℝ) ≃ₜ (Fin (n + 2) → ℝ) =>
            h ((coordinateReflection 0).symm y)) (coordinateReflection_mul_self (0 : Fin (n + 2)))
          change coordinateReflection 0 (coordinateReflection 0 ((coordinateReflection 0).symm y))
            = (coordinateReflection 0).symm y at i
          rw [(coordinateReflection 0).apply_symm_apply] at i
          rw [i]
        rw [r]
        exact isotopicToRefl_of_isStableHomeomorph sg
  obtain ⟨ρ, hρ, iso⟩ := iso
  obtain ⟨r, hr, rW, Fo⟩ := shrink_data W'.isOpen W'0
  let F : (Fin (n + 2) → ℝ) × unitInterval → (Fin (n + 2) → ℝ) × unitInterval := fun z =>
    (shrinkFactor r (thirds z.2) z.1 • z.1, z.2)
  let e : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) := fun y => shrinkFactor r 1 y • y
  have F0 : ∀ y (t : unitInterval), (t : ℝ) < 1 / 4 → F (y, t) = (y, t) := by
    intro y t ht
    refine Prod.ext ?_ rfl
    change shrinkFactor r (thirds t) y • y = y
    rw [thirds_of_le (by linarith), Set.Icc.coe_zero, shrinkFactor_zero, one_smul]
  have F1 : ∀ y (t : unitInterval), 3 / 4 < (t : ℝ) → F (y, t) = (e y, t) := by
    intro y t ht
    refine Prod.ext ?_ rfl
    change shrinkFactor r (thirds t) y • y = shrinkFactor r 1 y • y
    rw [thirds_of_ge (by linarith), Set.Icc.coe_one]
  have eo : IsOpenEmbedding e :=
    isOpenEmbedding_of_prod Fo (t := 1) (fun y => F1 y 1 (by norm_num)) fun _ => rfl
  have eW' : ∀ y, e y ∈ W' := fun y => by
    refine rW ?_
    rw [mem_ball_zero_iff]
    have h := mul_norm_shrink_lt hr (c := 1) zero_le_one y
    rwa [one_mul] at h
  obtain ⟨Γ, hΓ⟩ := exists_concordance_of_germ (snoc_model n) ΦY S g ρ hρ iso W' hW' F Fo e eo
    F0 F1 (fun _ => rfl) eW'
  obtain ⟨Γ', hΓ', -⟩ := Γ.exists_comap (snoc_model n) hΓ q.symm.isOpenEmbedding
  have back : ∀ τ : DiffStructure (lineModel (n + 1)) (K × ℝ),
      (τ.comap q q.isOpenEmbedding).comap q.symm q.symm.isOpenEmbedding = τ := by
    intro τ
    rw [comap_comp]
    have i : q ∘ q.symm = id := funext q.apply_symm_apply
    simp only [i, DiffStructure.comap_id]
  have cast : ∀ a a' b b' : DiffStructure (lineModel (n + 1)) (K × ℝ), a = a' → b = b' →
      (∃ Γ : a.Concordance b, Γ.IsConditioned) → ∃ Γ : a'.Concordance b', Γ.IsConditioned := by
    rintro a _ b _ rfl rfl h
    exact h
  exact cast _ _ _ _ (back Φ) (back (σ.prod lineStructure)) ⟨Γ', hΓ'⟩

theorem exists_concordance_standard_boundary {n : ℕ} (hn : 5 ≤ n) {K : Type*} [TopologicalSpace K]
    (c : K ≃ₜ ManifoldHalfSpace (n + 1)) (Φ : DiffStructure (lineModel (n + 1)) (K × ℝ)) :
    ∃ σ : DiffStructure (manifoldModel (n + 1)) K,
      ∃ Γ : Φ.Concordance (σ.prod lineStructure), Γ.IsConditioned := by
  set σ := (halfStructure (n + 1)).comap c c.isOpenEmbedding with hσ
  refine ⟨σ, ?_⟩
  set q : ManifoldHalfSpace (n + 2) ≃ₜ K × ℝ :=
    (splitHalf n).trans (c.symm.prodCongr (Homeomorph.refl ℝ)) with hq
  set S := productHalf n with hS
  set ΦY := Φ.comap q q.isOpenEmbedding with hΦY
  have Sq : (σ.prod lineStructure).comap q q.isOpenEmbedding = S := by
    have p : σ.prod lineStructure = ((halfStructure (n + 1)).prod lineStructure).comap
        (Prod.map c id) (c.isOpenEmbedding.prodMap IsOpenEmbedding.id) := by
      rw [comap_prod _ _ c.isOpenEmbedding IsOpenEmbedding.id, DiffStructure.comap_id]
    rw [hS, p, productHalf, comap_comp]
    congr 1
    funext y
    refine Prod.ext ?_ rfl
    change c (c.symm (splitHalf n y).1) = (splitHalf n y).1
    rw [c.apply_symm_apply]
  obtain ⟨W, ψ, ψo, W0, eW⟩ := productHalf_chart n ΦY (boundaryHalf 0)
  have ψ0 : (ψ ⟨boundaryHalf 0, W0⟩).1 0 = 0 := by
    have m : (⟨boundaryHalf 0, W0⟩ : W) ∈ (ΦY.restrict W).boundary := by
      rw [DiffStructure.restrict, boundary_comap, boundary_congr ΦY S, hS, productHalf_boundary]
      change (boundaryHalf (0 : Fin (n + 1) → ℝ)).1 0 = 0
      rfl
    rw [eW, boundary_comap, productHalf_boundary] at m
    exact m
  obtain ⟨g, hg⟩ := exists_manifoldHalfSpace_homeomorph_eventuallyEq (m := n + 2) (by omega)
    W.isOpen ψo ⟨boundaryHalf 0, W0⟩ (fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      change (boundaryHalf (0 : Fin (n + 1) → ℝ)).1 0 = 0
      rfl)
  obtain ⟨V, hV, Vo, V0⟩ := _root_.eventually_nhds_iff.1 hg
  let W' : Opens (ManifoldHalfSpace (n + 2)) :=
    ⟨Subtype.val '' V, W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ Vo⟩
  have W'0 : boundaryHalf 0 ∈ W' := ⟨⟨_, W0⟩, V0, rfl⟩
  have W'W : ∀ w : W', (w : ManifoldHalfSpace (n + 2)) ∈ W := by
    rintro ⟨_, u, -, rfl⟩
    exact u.2
  have hW' : ΦY.restrict W' = (S.comap g g.isOpenEmbedding).restrict W' := by
    have v : IsOpenEmbedding (Subtype.val : W' → ManifoldHalfSpace (n + 2)) :=
      W'.isOpen.isOpenEmbedding_subtypeVal
    have i : IsOpenEmbedding fun w : W' => (⟨w.1, W'W w⟩ : W) :=
      IsOpenEmbedding.of_comp _ W.isOpen.isOpenEmbedding_subtypeVal v
    have l : ΦY.restrict W' = (ΦY.restrict W).comap _ i := by
      simp only [DiffStructure.restrict, comap_comp]
      rfl
    have r : (S.comap g g.isOpenEmbedding).restrict W' = (S.comap ψ ψo).comap _ i := by
      rw [DiffStructure.restrict, comap_comp, comap_comp]
      congr 1
      funext w
      obtain ⟨_, u, hu, rfl⟩ := w
      exact hV u hu
    rw [l, r, eW]
  have gb : ∀ y, (g y).1 0 = 0 ↔ y.1 0 = 0 := by
    have e : (S.comap g g.isOpenEmbedding).boundary = S.boundary := boundary_congr _ _
    rw [boundary_comap, hS, productHalf_boundary] at e
    exact fun y => Set.ext_iff.1 e y
  have iso : ∃ ρ : ManifoldHalfSpace (n + 2) ≃ₜ ManifoldHalfSpace (n + 2),
      S.comap ρ ρ.isOpenEmbedding = S ∧ IsotopicToRefl (ρ.symm.trans g) := by
    rcases exists_isotopic_of_preserves_boundary (n := n + 1) (by omega) g gb with h | h
    · exact ⟨Homeomorph.refl _, DiffStructure.comap_id S, h⟩
    · set ρ := negCoordinate (n := n + 1) (0 : Fin (n + 1)).succ (Fin.succ_ne_zero _) with hρ
      refine ⟨ρ, ?_, h⟩
      have e : splitHalf n ∘ ρ = Prod.map id (Homeomorph.neg ℝ) ∘ splitHalf n := by
        funext y
        refine Prod.ext (Subtype.ext (funext fun i => ?_)) ?_
        · change Function.update y.1 1 (-y.1 1) ((1 : Fin (n + 2)).succAbove i)
            = y.1 ((1 : Fin (n + 2)).succAbove i)
          exact Function.update_of_ne (Fin.succAbove_ne 1 i) _ _
        · change Function.update y.1 1 (-y.1 1) 1 = -y.1 1
          exact Function.update_self ..
      have n' : ((halfStructure (n + 1)).prod lineStructure).comap (Prod.map id (Homeomorph.neg ℝ))
          (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)
          = (halfStructure (n + 1)).prod lineStructure := by
        rw [comap_prod _ lineStructure IsOpenEmbedding.id (Homeomorph.neg ℝ).isOpenEmbedding,
          DiffStructure.comap_id, lineStructure_comap_neg]
      conv_rhs => rw [hS, productHalf, ← n']
      rw [hS, productHalf, comap_comp, comap_comp]
      congr 1
  obtain ⟨ρ, hρ, iso⟩ := iso
  obtain ⟨V₁, V₁o, hV₁⟩ := (IsInducing.subtypeVal (t := {v : Fin (n + 2) → ℝ |
    ∀ i : Fin (n + 2), i.val = 0 → 0 ≤ v i})).isOpen_iff.1 W'.isOpen
  have V₁0 : (0 : Fin (n + 2) → ℝ) ∈ V₁ := by
    have h : boundaryHalf (0 : Fin (n + 1) → ℝ) ∈ (W' : Set (ManifoldHalfSpace (n + 2))) := W'0
    rw [← hV₁] at h
    have z : (boundaryHalf (0 : Fin (n + 1) → ℝ)).1 = 0 := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    change (boundaryHalf (0 : Fin (n + 1) → ℝ)).1 ∈ V₁ at h
    rwa [z] at h
  obtain ⟨r, hr, rV, Fo⟩ := shrink_data V₁o V₁0
  let half : Set (Fin (n + 2) → ℝ) := {v | ∀ i : Fin (n + 2), i.val = 0 → 0 ≤ v i}
  have keep : ∀ (s : ℝ), 0 ≤ s → ∀ v : Fin (n + 2) → ℝ,
      shrinkFactor r s v • v ∈ half ↔ v ∈ half := by
    intro s hs v
    have p := shrinkFactor_pos hr hs v
    exact forall_congr' fun i => imp_congr_right fun _ =>
      ⟨fun h => nonneg_of_mul_nonneg_right h p, fun h => mul_nonneg p.le h⟩
  let F : ManifoldHalfSpace (n + 2) × unitInterval → ManifoldHalfSpace (n + 2) × unitInterval :=
    fun z => (⟨shrinkFactor r (thirds z.2) z.1.1 • z.1.1, (keep _ (thirds z.2).2.1 _).2 z.1.2⟩, z.2)
  let e : ManifoldHalfSpace (n + 2) → ManifoldHalfSpace (n + 2) := fun y =>
    ⟨shrinkFactor r 1 y.1 • y.1, (keep _ zero_le_one _).2 y.2⟩
  have Fopen : IsOpenEmbedding F := by
    let T : Set ((Fin (n + 2) → ℝ) × unitInterval) := half ×ˢ univ
    let G : (Fin (n + 2) → ℝ) × unitInterval → (Fin (n + 2) → ℝ) × unitInterval := fun z =>
      (shrinkFactor r (thirds z.2) z.1 • z.1, z.2)
    have pre : G ⁻¹' T = T := by
      ext z
      exact and_congr_left fun _ => keep _ (thirds z.2).2.1 z.1
    have R := Fo.restrictPreimage T
    let j : ManifoldHalfSpace (n + 2) × unitInterval ≃ₜ T :=
      { toFun := fun z => ⟨(z.1.1, z.2), z.1.2, mem_univ _⟩
        invFun := fun w => (⟨w.1.1, w.2.1⟩, w.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk ((continuous_subtype_val.comp
          continuous_fst).prodMk continuous_snd) _
        continuous_invFun := by
          have v : Continuous fun w : T => w.1 := continuous_subtype_val
          exact ((continuous_fst.comp v).subtype_mk _).prodMk (continuous_snd.comp v) }
    have h := (j.symm.isOpenEmbedding.comp R).comp
      ((Homeomorph.setCongr pre).symm.isOpenEmbedding.comp j.isOpenEmbedding)
    exact h
  have F0 : ∀ y (t : unitInterval), (t : ℝ) < 1 / 4 → F (y, t) = (y, t) := by
    intro y t ht
    refine Prod.ext (Subtype.ext ?_) rfl
    change shrinkFactor r (thirds t) y.1 • y.1 = y.1
    rw [thirds_of_le (by linarith), Set.Icc.coe_zero, shrinkFactor_zero, one_smul]
  have F1 : ∀ y (t : unitInterval), 3 / 4 < (t : ℝ) → F (y, t) = (e y, t) := by
    intro y t ht
    refine Prod.ext (Subtype.ext ?_) rfl
    change shrinkFactor r (thirds t) y.1 • y.1 = shrinkFactor r 1 y.1 • y.1
    rw [thirds_of_ge (by linarith), Set.Icc.coe_one]
  have eo : IsOpenEmbedding e :=
    isOpenEmbedding_of_prod Fopen (t := 1) (fun y => F1 y 1 (by norm_num)) fun _ => rfl
  have eW' : ∀ y, e y ∈ W' := fun y => by
    change e y ∈ (W' : Set (ManifoldHalfSpace (n + 2)))
    rw [← hV₁]
    refine rV ?_
    rw [mem_ball_zero_iff]
    have h := mul_norm_shrink_lt hr (c := 1) zero_le_one y.1
    rwa [one_mul] at h
  obtain ⟨Γ, hΓ⟩ := exists_concordance_of_germ (snoc_model n) ΦY S g ρ hρ iso W' hW' F Fopen e eo
    F0 F1 (fun _ => rfl) eW'
  obtain ⟨Γ', hΓ', -⟩ := Γ.exists_comap (snoc_model n) hΓ q.symm.isOpenEmbedding
  have i : q ∘ q.symm = id := funext q.apply_symm_apply
  have back : ∀ τ : DiffStructure (lineModel (n + 1)) (K × ℝ),
      (τ.comap q q.isOpenEmbedding).comap q.symm q.symm.isOpenEmbedding = τ := by
    intro τ
    rw [comap_comp]
    simp only [i, DiffStructure.comap_id]
  have cast : ∀ a a' b b' : DiffStructure (lineModel (n + 1)) (K × ℝ), a = a' → b = b' →
      (∃ Γ : a.Concordance b, Γ.IsConditioned) → ∃ Γ : a'.Concordance b', Γ.IsConditioned := by
    rintro a _ b _ rfl rfl h
    exact h
  have bS : S.comap q.symm q.symm.isOpenEmbedding = σ.prod lineStructure := by
    rw [← Sq, back]
  exact cast _ _ _ _ (back Φ) bS ⟨Γ', hΓ'⟩

end Standard

end Novikov
