module

public import Novikov.WallSurgery.Even.Defs
public import Novikov.WallSurgery.Tori.Tools
public import Mathlib.Topology.CWComplex.Classical.Finite

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Even (UniversalCover)

variable {j n : ℕ}

section Cover

instance : ContractibleSpace (Disc j) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin j)) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩

@[instance_reducible]
def targetAction (j n : ℕ) : MulAction (FreeAbelian n) (Disc j × (Fin n → ℝ)) where
  smul g x := (x.1, x.2 + fun i => (Multiplicative.toAdd g i : ℝ))
  one_smul x := by
    change (x.1, x.2 + _) = x
    exact Prod.ext rfl (funext fun i => by simp)
  mul_smul g h x := by
    change (x.1, x.2 + _) = (x.1, (x.2 + _) + _)
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [Pi.add_apply, toAdd_mul, Int.cast_add]
    ring

theorem continuous_targetAction (g : FreeAbelian n) :
    letI := targetAction j n
    Continuous fun x : Disc j × (Fin n → ℝ) => g • x := by
  let := targetAction j n
  change Continuous fun x : Disc j × (Fin n → ℝ) =>
    (x.1, x.2 + fun i => (Multiplicative.toAdd g i : ℝ))
  fun_prop

theorem isQuotientCoveringMap_target (j n : ℕ) :
    letI := targetAction j n
    IsQuotientCoveringMap (Prod.map (id : Disc j → Disc j) (torusMk (n := n)))
      (FreeAbelian n) := by
  let := targetAction j n
  have hc : Continuous (Prod.map (id : Disc j → Disc j) (torusMk (n := n))) :=
    continuous_id.prodMap (continuous_torusMk n)
  have ho : IsOpenMap (Prod.map (id : Disc j → Disc j) (torusMk (n := n))) :=
    IsOpenMap.id.prodMap (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective))
  have hs : Surjective (Prod.map (id : Disc j → Disc j) (torusMk (n := n))) :=
    surjective_id.prodMap (Surjective.piMap fun _ => QuotientAddGroup.mk_surjective)
  refine
    { toIsQuotientMap := ho.isQuotientMap hc hs
      continuous_const_smul := continuous_targetAction
      apply_eq_iff_mem_orbit := fun {x y} => ?_
      disjoint := fun e => ?_ }
  · constructor
    · intro h
      have h₁ : x.1 = y.1 := (Prod.ext_iff.1 h).1
      have h₂ : torusMk x.2 = torusMk y.2 := (Prod.ext_iff.1 h).2
      choose m hm using (torusMk_eq_iff _ _).1 h₂
      refine ⟨Multiplicative.ofAdd m, ?_⟩
      exact Prod.ext h₁.symm (funext fun i => (hm i).symm)
    · rintro ⟨g, rfl⟩
      exact Prod.ext rfl (torusMk_add_intCast y.2 (Multiplicative.toAdd g))
  · refine ⟨Prod.snd ⁻¹' ball e.2 (1 / 2),
      continuous_snd.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by norm_num)), ?_⟩
    rintro g ⟨z, ⟨w, hw, rfl⟩, hz⟩
    have h : dist (w.2 + fun i => (Multiplicative.toAdd g i : ℝ)) w.2 < 1 := by
      refine (dist_triangle_right _ _ e.2).trans_lt ?_
      have h₁ : dist (w.2 + fun i => (Multiplicative.toAdd g i : ℝ)) e.2 < 1 / 2 := hz
      have h₂ : dist w.2 e.2 < 1 / 2 := hw
      linarith
    rw [dist_self_add_left, pi_norm_lt_iff one_pos] at h
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    have hi := h i
    rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hi
    exact Int.abs_lt_one_iff.1 hi

def targetCover (j n : ℕ) : UniversalCover (FreeAbelian n) (Target j n) where
  space := Disc j × (Fin n → ℝ)
  action := targetAction j n
  continuousConstSMul := @ContinuousConstSMul.mk _ _ _ (targetAction j n).toSMul
    continuous_targetAction
  simplyConnected := inferInstanceAs (SimplyConnectedSpace (Disc j × (Fin n → ℝ)))
  proj := ⟨Prod.map id torusMk, continuous_id.prodMap (continuous_torusMk n)⟩
  isQuotientCoveringMap := isQuotientCoveringMap_target j n

end Cover

section Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

def rescale (L : E ≃L[ℝ] F) (x : E) : F := (‖x‖ / ‖L x‖) • L x

theorem norm_rescale (L : E ≃L[ℝ] F) (x : E) : ‖rescale L x‖ = ‖x‖ := by
  rw [rescale, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 (L.map_eq_zero_iff.not.2 h))

theorem rescale_symm_rescale (L : E ≃L[ℝ] F) (x : E) : rescale L.symm (rescale L x) = x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [rescale]
  have hx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h
  have hL : ‖L x‖ ≠ 0 := norm_ne_zero_iff.2 (L.map_eq_zero_iff.not.2 h)
  have h₁ : L.symm (rescale L x) = (‖x‖ / ‖L x‖) • x := by
    rw [rescale, map_smul, L.symm_apply_apply]
  have h₂ : ‖L.symm (rescale L x)‖ = ‖x‖ / ‖L x‖ * ‖x‖ := by
    rw [h₁, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  change (‖rescale L x‖ / ‖L.symm (rescale L x)‖) • L.symm (rescale L x) = x
  rw [norm_rescale, h₂, h₁, smul_smul]
  have h₃ : ‖x‖ / (‖x‖ / ‖L x‖ * ‖x‖) * (‖x‖ / ‖L x‖) = 1 := by
    field_simp
  rw [h₃, one_smul]

theorem continuous_rescale (L : E ≃L[ℝ] F) : Continuous (rescale L) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | h
  · have h0 : rescale L 0 = 0 := by simp [rescale]
    rw [ContinuousAt, h0]
    exact squeeze_zero_norm (fun y => (norm_rescale L y).le) tendsto_norm_zero
  · exact (continuous_norm.continuousAt.div
      (continuous_norm.comp L.continuous).continuousAt
      (norm_ne_zero_iff.2 (L.map_eq_zero_iff.not.2 h))).smul L.continuous.continuousAt

def rescaleHomeomorph (L : E ≃L[ℝ] F) : E ≃ₜ F where
  toFun := rescale L
  invFun := rescale L.symm
  left_inv := rescale_symm_rescale L
  right_inv y := by simpa using rescale_symm_rescale L.symm y
  continuous_toFun := continuous_rescale L
  continuous_invFun := continuous_rescale L.symm

def cubeHomeomorph (j : ℕ) : (Fin j → ℝ) ≃ₜ EuclideanSpace ℝ (Fin j) :=
  rescaleHomeomorph (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin j => ℝ).symm

theorem norm_cubeHomeomorph (x : Fin j → ℝ) : ‖cubeHomeomorph j x‖ = ‖x‖ := norm_rescale _ x

theorem norm_cubeHomeomorph_symm (y : EuclideanSpace ℝ (Fin j)) :
    ‖(cubeHomeomorph j).symm y‖ = ‖y‖ := by
  rw [← norm_cubeHomeomorph, (cubeHomeomorph j).apply_symm_apply]

end Radial

section Cells

abbrev TargetFace (j n : ℕ) := (Fin j → Option Bool) × Finset (Fin n)

abbrev FaceFree (c : TargetFace j n) := {i // c.1 i = none} ⊕ {i // i ∈ c.2}

def cubeCoord (z : Target j n) : Fin j → ℝ :=
  (cubeHomeomorph j).symm (z.1 : EuclideanSpace ℝ (Fin j))

theorem continuous_cubeCoord : Continuous (cubeCoord (j := j) (n := n)) :=
  (cubeHomeomorph j).symm.continuous.comp (continuous_subtype_val.comp continuous_fst)

theorem norm_cubeCoord (z : Target j n) : ‖cubeCoord z‖ = ‖(z.1 : EuclideanSpace ℝ (Fin j))‖ :=
  norm_cubeHomeomorph_symm _

theorem abs_cubeCoord_le (z : Target j n) (i : Fin j) : |cubeCoord z i| ≤ 1 := by
  refine (norm_le_pi_norm (cubeCoord z) i).trans ?_
  rw [norm_cubeCoord]
  exact norm_coe_disc_le z.1

def endValue (b : Bool) : ℝ := if b then 1 else -1

theorem abs_endValue (b : Bool) : |endValue b| = 1 := by
  cases b <;> simp [endValue]

def cubePoint (c : TargetFace j n) (t : FaceFree c → ℝ) (i : Fin j) : ℝ :=
  if h : c.1 i = none then t (.inl ⟨i, h⟩) else endValue ((c.1 i).getD false)

def torusLift (c : TargetFace j n) (t : FaceFree c → ℝ) (i : Fin n) : ℝ :=
  if h : i ∈ c.2 then (t (.inr ⟨i, h⟩) + 1) / 2 else 0

def facePoint (c : TargetFace j n) (t : FaceFree c → ℝ) : Target j n :=
  (discPoint (cubeHomeomorph j (cubePoint c t)), torusMk (torusLift c t))

theorem continuous_facePoint (c : TargetFace j n) : Continuous (facePoint c) := by
  refine (continuous_discPoint.comp ((cubeHomeomorph j).continuous.comp
    (continuous_pi fun i => ?_))).prodMk ((continuous_torusMk n).comp (continuous_pi fun i => ?_))
  · unfold cubePoint
    split <;> fun_prop
  · unfold torusLift
    split <;> fun_prop

theorem abs_cubePoint_le {c : TargetFace j n} {t : FaceFree c → ℝ} (ht : ∀ a, |t a| ≤ 1)
    (i : Fin j) : |cubePoint c t i| ≤ 1 := by
  unfold cubePoint
  split
  · exact ht _
  · exact (abs_endValue _).le

theorem cubeCoord_facePoint {c : TargetFace j n} {t : FaceFree c → ℝ} (ht : ∀ a, |t a| ≤ 1) :
    cubeCoord (facePoint c t) = cubePoint c t := by
  have h : ‖cubeHomeomorph j (cubePoint c t)‖ ≤ 1 := by
    rw [norm_cubeHomeomorph, pi_norm_le_iff_of_nonneg zero_le_one]
    exact abs_cubePoint_le ht
  change (cubeHomeomorph j).symm (discPoint (cubeHomeomorph j (cubePoint c t))).1 = _
  rw [discPoint_of_le h]
  exact (cubeHomeomorph j).symm_apply_apply _

def faceOf (z : Target j n) : TargetFace j n :=
  (fun i => if |cubeCoord z i| < 1 then none else some (decide (cubeCoord z i = 1)),
    (toFinite {i | z.2 i ≠ 0}).toFinset)

theorem faceOf_fst_eq_none (z : Target j n) (i : Fin j) :
    (faceOf z).1 i = none ↔ |cubeCoord z i| < 1 := by
  simp [faceOf]

theorem mem_faceOf_snd (z : Target j n) (i : Fin n) : i ∈ (faceOf z).2 ↔ z.2 i ≠ 0 :=
  Finite.mem_toFinset _

theorem torusLift_mem_Ioo {c : TargetFace j n} {t : FaceFree c → ℝ} (ht : ∀ a, |t a| < 1)
    {i : Fin n} (hi : i ∈ c.2) : torusLift c t i ∈ Ioo (0 : ℝ) 1 := by
  have h := abs_lt.1 (ht (.inr ⟨i, hi⟩))
  rw [torusLift, dite_eq_left hi]
  constructor <;> linarith [h.1, h.2]

theorem equivIco_torusLift {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (AddCircle.equivIco (1 : ℝ) 0 (x : AddCircle (1 : ℝ))).1 = x := by
  rw [AddCircle.equivIco_coe_eq (show x ∈ Ico (0 : ℝ) (0 + 1) by rwa [zero_add])]

theorem coe_ne_zero_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (x : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  have h₁ := equivIco_torusLift (Ioo_subset_Ico_self hx)
  rw [h, ← AddCircle.coe_zero, equivIco_torusLift ⟨le_rfl, one_pos⟩] at h₁
  exact hx.1.ne h₁

theorem faceOf_facePoint {c : TargetFace j n} {t : FaceFree c → ℝ} (ht : ∀ a, |t a| < 1) :
    faceOf (facePoint c t) = c := by
  have hle : ∀ a, |t a| ≤ 1 := fun a => (ht a).le
  refine Prod.ext (funext fun i => ?_) (Finset.ext fun i => ?_)
  · change (if |cubeCoord (facePoint c t) i| < 1 then none else
      some (decide (cubeCoord (facePoint c t) i = 1))) = c.1 i
    rw [cubeCoord_facePoint hle]
    rcases hc : c.1 i with _ | b
    · rw [ite_eq_left]
      rw [cubePoint, dite_eq_left hc]
      exact ht _
    · have e : cubePoint c t i = endValue b := by
        rw [cubePoint, dite_eq_right (by rw [hc]; exact Option.some_ne_none b), hc,
          Option.getD_some]
      rw [e, ite_eq_right (by rw [abs_endValue]; exact lt_irrefl 1)]
      cases b <;> norm_num [endValue]
  · rw [mem_faceOf_snd]
    change (torusLift c t i : AddCircle (1 : ℝ)) ≠ 0 ↔ i ∈ c.2
    refine ⟨fun h => ?_, fun h => coe_ne_zero_of_mem_Ioo (torusLift_mem_Ioo ht h)⟩
    by_contra hi
    exact h (by rw [torusLift, dite_eq_right hi, AddCircle.coe_zero])

def faceParam (c : TargetFace j n) (z : Target j n) : FaceFree c → ℝ :=
  Sum.elim (fun i => cubeCoord z i.1)
    (fun i => 2 * (AddCircle.equivIco (1 : ℝ) 0 (z.2 i.1)).1 - 1)

theorem faceParam_facePoint {c : TargetFace j n} {t : FaceFree c → ℝ} (ht : ∀ a, |t a| < 1) :
    faceParam c (facePoint c t) = t := by
  have hle : ∀ a, |t a| ≤ 1 := fun a => (ht a).le
  funext a
  rcases a with ⟨i, hi⟩ | ⟨i, hi⟩
  · change cubeCoord (facePoint c t) i = _
    rw [cubeCoord_facePoint hle, cubePoint, dite_eq_left hi]
  · change 2 * (AddCircle.equivIco (1 : ℝ) 0 (torusLift c t i : AddCircle (1 : ℝ))).1 - 1 = _
    rw [equivIco_torusLift (Ioo_subset_Ico_self (torusLift_mem_Ioo ht hi)), torusLift,
      dite_eq_left hi]
    ring

theorem exists_facePoint_eq (z : Target j n) :
    ∃ t : FaceFree (faceOf z) → ℝ, (∀ a, |t a| < 1) ∧ facePoint (faceOf z) t = z := by
  have hI : ∀ i, (AddCircle.equivIco (1 : ℝ) 0 (z.2 i)).1 ∈ Ico (0 : ℝ) 1 := fun i => by
    simpa using (AddCircle.equivIco (1 : ℝ) 0 (z.2 i)).2
  have hcoe : ∀ i, (((AddCircle.equivIco (1 : ℝ) 0 (z.2 i)).1 : ℝ) : AddCircle (1 : ℝ)) =
      z.2 i := fun i => AddCircle.coe_equivIco
  have ht : ∀ a, |faceParam (faceOf z) z a| < 1 := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact (faceOf_fst_eq_none z i).1 hi
    · have h0 : (AddCircle.equivIco (1 : ℝ) 0 (z.2 i)).1 ≠ 0 := fun h => by
        refine (mem_faceOf_snd z i).1 hi ?_
        rw [← hcoe i, h, AddCircle.coe_zero]
      have h1 := lt_of_le_of_ne (hI i).1 (Ne.symm h0)
      change |2 * _ - 1| < 1
      rw [abs_lt]
      constructor <;> linarith [(hI i).2]
  refine ⟨faceParam (faceOf z) z, ht, ?_⟩
  have hcube : cubePoint (faceOf z) (faceParam (faceOf z) z) = cubeCoord z := by
    funext i
    by_cases h : (faceOf z).1 i = none
    · rw [cubePoint, dite_eq_left h]
      rfl
    · have h1 : ¬|cubeCoord z i| < 1 := fun h' => h ((faceOf_fst_eq_none z i).2 h')
      have h2 : |cubeCoord z i| = 1 := le_antisymm (abs_cubeCoord_le z i) (not_lt.1 h1)
      have h3 : (faceOf z).1 i = some (decide (cubeCoord z i = 1)) := ite_eq_right h1
      rw [cubePoint, dite_eq_right h, h3, Option.getD_some]
      rcases (abs_eq zero_le_one).1 h2 with h4 | h4
      · rw [h4]
        simp [endValue]
      · rw [h4]
        norm_num [endValue]
  refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
  · change (discPoint (cubeHomeomorph j (cubePoint (faceOf z) (faceParam (faceOf z) z)))).1 = _
    rw [hcube, cubeCoord, (cubeHomeomorph j).apply_symm_apply,
      discPoint_of_le (norm_coe_disc_le z.1)]
  · change (torusLift (faceOf z) (faceParam (faceOf z) z) i : AddCircle (1 : ℝ)) = z.2 i
    by_cases h : i ∈ (faceOf z).2
    · have e : torusLift (faceOf z) (faceParam (faceOf z) z) i =
          (AddCircle.equivIco (1 : ℝ) 0 (z.2 i)).1 := by
        rw [torusLift, dite_eq_left h]
        change (2 * _ - 1 + 1) / 2 = _
        ring
      rw [e, hcoe]
    · rw [torusLift, dite_eq_right h, AddCircle.coe_zero]
      exact (not_not.1 ((mem_faceOf_snd z i).not.1 h)).symm

abbrev TargetCell (j n d : ℕ) := {c : TargetFace j n // Fintype.card (FaceFree c) = d}

def cellCoords {d : ℕ} (c : TargetCell j n d) : FaceFree c.1 ≃ Fin d :=
  Fintype.equivFinOfCardEq c.2

theorem abs_apply_lt_of_mem_ball {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ ball (0 : Fin d → ℝ) 1)
    (i : Fin d) : |x i| < 1 :=
  (norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.1 hx)

def cellMap {d : ℕ} (c : TargetCell j n d) : PartialEquiv (Fin d → ℝ) (Target j n) where
  toFun x := facePoint c.1 (x ∘ cellCoords c)
  invFun z := faceParam c.1 z ∘ (cellCoords c).symm
  source := ball 0 1
  target := (fun x => facePoint c.1 (x ∘ cellCoords c)) '' ball 0 1
  map_source' x hx := mem_image_of_mem _ hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    change faceParam c.1 (facePoint c.1 (x ∘ cellCoords c)) ∘ (cellCoords c).symm ∈ ball 0 1
    rw [faceParam_facePoint (t := x ∘ cellCoords c) fun a => abs_apply_lt_of_mem_ball hx _,
      comp_assoc, (cellCoords c).self_comp_symm, comp_id]
    exact hx
  left_inv' x hx := by
    rw [faceParam_facePoint (t := x ∘ cellCoords c) fun a => abs_apply_lt_of_mem_ball hx _,
      comp_assoc, (cellCoords c).self_comp_symm, comp_id]
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    change facePoint c.1 ((faceParam c.1 (facePoint c.1 (x ∘ cellCoords c)) ∘
      (cellCoords c).symm) ∘ cellCoords c) = _
    rw [faceParam_facePoint (t := x ∘ cellCoords c) fun a => abs_apply_lt_of_mem_ball hx _,
      comp_assoc, (cellCoords c).symm_comp_self, comp_id]

theorem faceOf_of_mem_image {d : ℕ} {c : TargetCell j n d} {z : Target j n}
    (hz : z ∈ cellMap c '' ball 0 1) : faceOf z = c.1 := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact faceOf_facePoint fun a => abs_apply_lt_of_mem_ball hx _

theorem mem_image_cellMap_faceOf (z : Target j n) {d : ℕ}
    (h : Fintype.card (FaceFree (faceOf z)) = d) :
    z ∈ cellMap ⟨faceOf z, h⟩ '' ball 0 1 := by
  obtain ⟨t, ht, e⟩ := exists_facePoint_eq z
  refine ⟨t ∘ (cellCoords ⟨faceOf z, h⟩).symm, ?_, ?_⟩
  · refine mem_ball_zero_iff.2 ((pi_norm_lt_iff one_pos).2 fun i => ?_)
    exact ht _
  · change facePoint (faceOf z) ((t ∘ (cellCoords ⟨faceOf z, h⟩).symm) ∘
      cellCoords ⟨faceOf z, h⟩) = z
    rw [comp_assoc, (cellCoords ⟨faceOf z, h⟩).symm_comp_self, comp_id, e]

theorem card_faceOf_facePoint_lt {c : TargetFace j n} {t : FaceFree c → ℝ} (ht : ∀ a, |t a| ≤ 1)
    (h : ∃ a, |t a| = 1) :
    Fintype.card (FaceFree (faceOf (facePoint c t))) < Fintype.card (FaceFree c) := by
  have h₁ : ∀ i, (faceOf (facePoint c t)).1 i = none → c.1 i = none := by
    intro i hi
    rw [faceOf_fst_eq_none, cubeCoord_facePoint ht] at hi
    by_contra hc
    rw [cubePoint, dite_eq_right hc, abs_endValue] at hi
    exact lt_irrefl 1 hi
  have h₂ : ∀ i, i ∈ (faceOf (facePoint c t)).2 → i ∈ c.2 := by
    intro i hi
    rw [mem_faceOf_snd] at hi
    by_contra hc
    refine hi ?_
    change (torusLift c t i : AddCircle (1 : ℝ)) = 0
    rw [torusLift, dite_eq_right hc, AddCircle.coe_zero]
  let f : FaceFree (faceOf (facePoint c t)) → FaceFree c :=
    Sum.map (fun i => ⟨i.1, h₁ i.1 i.2⟩) (fun i => ⟨i.1, h₂ i.1 i.2⟩)
  have hf : Injective f := Function.Injective.sumMap
    (fun a b e => Subtype.ext (congrArg (fun q : {i // c.1 i = none} => q.1) e))
    (fun a b e => Subtype.ext (congrArg (fun q : {i // i ∈ c.2} => q.1) e))
  obtain ⟨a, ha⟩ := h
  refine Fintype.card_lt_of_injective_of_notMem f hf (b := a) ?_
  rintro ⟨b, rfl⟩
  rcases b with ⟨i, hi⟩ | ⟨i, hi⟩
  · have h₃ := (faceOf_fst_eq_none _ i).1 hi
    rw [cubeCoord_facePoint ht, cubePoint, dite_eq_left (h₁ i hi)] at h₃
    exact h₃.ne ha
  · refine (mem_faceOf_snd _ i).1 hi ?_
    change (torusLift c t i : AddCircle (1 : ℝ)) = 0
    rw [torusLift, dite_eq_left (h₂ i hi)]
    change (((t (.inr ⟨i, h₂ i hi⟩) + 1) / 2 : ℝ) : AddCircle (1 : ℝ)) = 0
    rcases (abs_eq zero_le_one).1 (show |t (.inr ⟨i, h₂ i hi⟩)| = 1 from ha) with e | e
    · rw [e, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, AddCircle.coe_period]
    · rw [e, show (-1 + 1 : ℝ) / 2 = 0 by norm_num, AddCircle.coe_zero]

theorem exists_abs_eq_one_of_mem_sphere {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ sphere (0 : Fin d → ℝ) 1) : ∃ i, |x i| = 1 := by
  have h : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
    refine Finset.univ_nonempty_iff.2 (not_isEmpty_iff.1 fun _ => ?_)
    rw [Subsingleton.elim x 0, norm_zero] at h
    exact zero_ne_one h
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ hne fun i => ‖x i‖₊
  refine ⟨i, ?_⟩
  rw [Pi.norm_def, hi] at h
  exact h

instance targetCWComplex : CWComplex (univ : Set (Target j n)) :=
  CWComplex.mkFinite univ (TargetCell j n) (fun _ c => cellMap c)
    (by
      refine eventually_atTop.2 ⟨j + n + 1, fun d hd => ⟨fun c => ?_⟩⟩
      have h : Fintype.card (FaceFree c.1) ≤ j + n := by
        rw [Fintype.card_sum]
        exact add_le_add ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin j))
          ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
      rw [c.2] at h
      omega)
    (fun _ => inferInstance) (fun _ _ => rfl)
    (fun _ c => ((continuous_facePoint c.1).comp
      (continuous_pi fun _ => continuous_apply _)).continuousOn)
    (fun d c => by
      refine ContinuousOn.congr (f := fun z => faceParam c.1 z ∘ (cellCoords c).symm)
        (continuousOn_pi.2 fun i => ?_) fun _ _ => rfl
      change ContinuousOn (fun z => faceParam c.1 z ((cellCoords c).symm i)) _
      rcases h : (cellCoords c).symm i with a | a
      · exact ((continuous_apply a.1).comp continuous_cubeCoord).continuousOn
      · intro z hz
        have h0 : z.2 a.1 ≠ 0 := by
          refine (mem_faceOf_snd z a.1).1 ?_
          rw [faceOf_of_mem_image (c := c) hz]
          exact a.2
        have h1 : ContinuousAt (fun z : Target j n =>
            AddCircle.equivIco (1 : ℝ) 0 (z.2 a.1)) z :=
          ContinuousAt.comp (g := AddCircle.equivIco (1 : ℝ) 0)
            (AddCircle.continuousAt_equivIco (1 : ℝ) 0 h0)
            ((continuous_apply a.1).comp continuous_snd).continuousAt
        exact ((continuousAt_const.mul (continuous_subtype_val.continuousAt.comp h1)).sub
          continuousAt_const).continuousWithinAt)
    (by
      rintro ⟨d, c⟩ - ⟨d', c'⟩ - hne
      refine disjoint_left.2 fun z h h' => hne ?_
      have e : c.1 = c'.1 := (faceOf_of_mem_image h).symm.trans (faceOf_of_mem_image h')
      have ed : d = d' := by
        rw [← c.2, ← c'.2, e]
      subst ed
      obtain rfl : c = c' := Subtype.ext e
      rfl)
    (fun d c x hx => by
      obtain ⟨i, hi⟩ := exists_abs_eq_one_of_mem_sphere hx
      have hle : ∀ a, |(x ∘ cellCoords c) a| ≤ 1 := fun a =>
        (norm_le_pi_norm x _).trans (mem_sphere_zero_iff_norm.1 hx).le
      have hlt := card_faceOf_facePoint_lt (c := c.1) hle
        ⟨(cellCoords c).symm i, by simpa using hi⟩
      rw [c.2] at hlt
      have hz := mem_image_cellMap_faceOf (facePoint c.1 (x ∘ cellCoords c)) rfl
      exact mem_iUnion₂.2 ⟨_, hlt, mem_iUnion.2 ⟨⟨_, rfl⟩,
        image_mono ball_subset_closedBall hz⟩⟩)
    (eq_univ_of_forall fun z => mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨⟨faceOf z, rfl⟩,
      image_mono ball_subset_closedBall (mem_image_cellMap_faceOf z rfl)⟩⟩)

instance targetCWComplex_finite : RelCWComplex.Finite (univ : Set (Target j n)) :=
  CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

def targetBoundary (j n : ℕ) : RelCWComplex.Subcomplex (univ : Set (Target j n)) where
  carrier := {z | ‖(z.1 : EuclideanSpace ℝ (Fin j))‖ = 1}
  I d := {c : TargetCell j n d | ∃ i, c.1.1 i ≠ none}
  closed' := isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
    continuous_const
  union' := by
    rw [empty_union]
    refine Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨d, hd⟩ := mem_iUnion.1 hz
      obtain ⟨⟨c, i, hi⟩, hc⟩ := mem_iUnion.1 hd
      have e : faceOf z = c.1 := faceOf_of_mem_image hc
      have h₁ : ¬|cubeCoord z i| < 1 := fun h =>
        hi (by rw [← e]; exact (faceOf_fst_eq_none z i).2 h)
      refine le_antisymm (norm_coe_disc_le z.1) ?_
      rw [← norm_cubeCoord]
      exact (not_lt.1 h₁).trans (norm_le_pi_norm (cubeCoord z) i)
    · have h : cubeCoord z ∈ sphere (0 : Fin j → ℝ) 1 :=
        mem_sphere_zero_iff_norm.2 ((norm_cubeCoord z).trans hz)
      obtain ⟨i, hi⟩ := exists_abs_eq_one_of_mem_sphere h
      have h₁ : (faceOf z).1 i ≠ none := fun h' =>
        ((faceOf_fst_eq_none z i).1 h').ne hi
      exact mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨⟨⟨faceOf z, rfl⟩, i, h₁⟩,
        mem_image_cellMap_faceOf z rfl⟩⟩

end Cells

end Novikov.WallSurgery.Tori
