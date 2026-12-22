module

public import Novikov.WallSurgery.Odd.SphereSurgery
public import Novikov.WallSurgery.Odd.Transfer
public import Novikov.WallSurgery.Even.HomotopyEquivalence
public import Novikov.WallSurgery.Normal.BelowMiddle.Homotopy
public import Novikov.WallSurgery.Normal.BelowMiddle.Trace
public import Novikov.WallSurgery.Normal.Compose
public import Novikov.WallSurgery.Realization.Reverse
public import Novikov.WallSurgery.Realization.TrivialSpheres

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover IsPoincarePair)
open Novikov.WallSurgery.Realization (upperCompl lowerCompl exists_endCollar
  isLocalDiffeomorphAt_congr exists_trivial_spheres_inImmersionClass mem_boundary_iff_of_isLocalDiffeomorphAt)
open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  SurgeryTube Surgery AttachingTube HandleAttachment BoundaryParametrization IsSmoothOpenEmbedding)
open Novikov.SmoothCobordism (isSmoothEmbedding_comp_diffeomorph
  isSmoothEmbedding_diffeomorph_comp)
open Novikov.SmoothCobordism.RelativeCobordism (reverseInterval)

universe u v

theorem isLocalDiffeomorphAt_clamp {g g' : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hd : ∀ x, HasDerivAt g (g' x) x) (hpos : ∀ x, 0 < g' x) (hs : Surjective g) (t : unitInterval)
    (ht : (t : ℝ) < 1) (ht1 : g t < 1) (h0 : g 0 = 0 ∨ 0 < (t : ℝ) ∧ 0 ≤ g 0) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞
      (fun u : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (g u)) t := by
  have hm : StrictMono g := strictMono_of_hasDerivAt_pos hd hpos
  set e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective g hm hs).toHomeomorph
  have hes : ContDiff ℝ ∞ e.symm :=
    e.contDiff_symm_deriv (f' := g') (fun x => (hpos x).ne') hd hg
  have hge : ∀ x, g (e.symm x) = x := e.apply_symm_apply
  have heg : ∀ x, e.symm (g x) = x := e.symm_apply_apply
  have h00 : 0 ≤ g 0 := h0.elim (fun h => h.ge) fun h => h.2
  have val : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x := fun x a b =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨a, b⟩)
  have gnn : ∀ u : unitInterval, 0 ≤ g u := fun u => h00.trans (hm.monotone u.2.1)
  set S : Set unitInterval := {u | (u : ℝ) < 1 ∧ g u < 1 ∧ (g 0 = 0 ∨ 0 < (u : ℝ))}
  set T : Set unitInterval :=
    {v | (v : ℝ) < 1 ∧ e.symm v < 1 ∧ (g 0 = 0 ∨ 0 < e.symm v)}
  have vS : ∀ u ∈ S, (projIcc (0 : ℝ) 1 zero_le_one (g u) : ℝ) = g u := fun u hu =>
    val _ (gnn u) hu.2.1.le
  have nnT : ∀ v ∈ T, 0 ≤ e.symm v := fun v hv => by
    rcases hv.2.2 with h | h
    · refine hm.le_iff_le.1 ?_
      rw [hge, h]
      exact v.2.1
    · exact h.le
  have vT : ∀ v ∈ T, (projIcc (0 : ℝ) 1 zero_le_one (e.symm v) : ℝ) = e.symm v := fun v hv =>
    val _ (nnT v hv) hv.2.1.le
  have cv : Continuous fun u : unitInterval => (u : ℝ) := continuous_subtype_val
  have op (f : unitInterval → ℝ) (hf : Continuous f) :
      IsOpen {u : unitInterval | g 0 = 0 ∨ 0 < f u} := by
    by_cases h : g 0 = 0
    · simp only [h, true_or, ofPred_true, isOpen_univ]
    · simp only [h, false_or]
      exact isOpen_lt continuous_const hf
  have So : IsOpen S :=
    (isOpen_lt cv continuous_const).inter
      ((isOpen_lt (hg.continuous.comp cv) continuous_const).inter (op _ cv))
  have To : IsOpen T :=
    (isOpen_lt cv continuous_const).inter
      ((isOpen_lt (e.symm.continuous.comp cv) continuous_const).inter
        (op _ (e.symm.continuous.comp cv)))
  have smooth : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞
      (fun u : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (h u))
      {u | h u ∈ Icc (0 : ℝ) 1} := fun h hh =>
    contMDiffOn_projIcc.comp (hh.contMDiff.comp contMDiff_subtypeVal_Icc).contMDiffOn
      fun _ hu => hu
  let Φ : PartialDiffeomorph (𝓡∂ 1) (𝓡∂ 1) unitInterval unitInterval ∞ := {
    toFun := fun u => projIcc (0 : ℝ) 1 zero_le_one (g u)
    invFun := fun v => projIcc (0 : ℝ) 1 zero_le_one (e.symm v)
    source := S
    target := T
    map_source' := fun u hu => by
      change _ < 1 ∧ e.symm _ < 1 ∧ (_ ∨ 0 < e.symm _)
      rw [vS u hu, heg]
      exact ⟨hu.2.1, hu.1, hu.2.2⟩
    map_target' := fun v hv => by
      change _ < 1 ∧ g _ < 1 ∧ (_ ∨ 0 < (_ : ℝ))
      rw [vT v hv, hge]
      exact ⟨hv.2.1, v.2.2.lt_of_ne hv.1.ne |>.trans_le le_rfl |> fun _ => hv.1, hv.2.2⟩
    left_inv' := fun u hu => by
      change projIcc (0 : ℝ) 1 zero_le_one (e.symm (projIcc (0 : ℝ) 1 zero_le_one (g u))) = u
      rw [vS u hu, heg, projIcc_val]
    right_inv' := fun v hv => by
      change projIcc (0 : ℝ) 1 zero_le_one (g (projIcc (0 : ℝ) 1 zero_le_one (e.symm v))) = v
      rw [vT v hv, hge, projIcc_val]
    open_source := So
    open_target := To
    contMDiffOn_toFun := (smooth g hg).mono fun u hu => ⟨gnn u, hu.2.1.le⟩
    contMDiffOn_invFun := (smooth _ hes).mono fun v hv => ⟨nnT v hv, hv.2.1.le⟩ }
  exact Φ.isLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ ⟨ht, ht1, h0.imp_right fun h => h.1⟩

def collarBend (s : ℝ) : ℝ :=
  (1 - Real.smoothTransition (2 * s - 1 / 2)) * ((s + 3 / 2) / 8) +
    Real.smoothTransition (2 * s - 1 / 2) * s

theorem contDiff_collarBend : ContDiff ℝ ∞ collarBend := by
  have h : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (2 * s - 1 / 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub h).mul ((contDiff_id.add contDiff_const).div_const _)).add
    (h.mul contDiff_id)

theorem collarBend_of_le {s : ℝ} (h : s ≤ 1 / 4) : collarBend s = (s + 3 / 2) / 8 := by
  rw [collarBend, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_mul, zero_mul,
    add_zero]

theorem collarBend_of_ge {s : ℝ} (h : 3 / 4 ≤ s) : collarBend s = s := by
  rw [collarBend, Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul, one_mul,
    zero_add]

theorem exists_hasDerivAt_bend (s : ℝ) : ∃ d, 0 < d ∧ HasDerivAt collarBend d s := by
  set d := deriv Real.smoothTransition (2 * s - 1 / 2) with hd
  set x := Real.smoothTransition (2 * s - 1 / 2) with hx
  have h₀ : HasDerivAt Real.smoothTransition d (2 * s - 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h₁ : HasDerivAt (fun s : ℝ => Real.smoothTransition (2 * s - 1 / 2)) (d * 2) s := by
    have h := ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const (1 / 2)
    rw [mul_one] at h
    exact h₀.comp s h
  have h₂ : HasDerivAt (fun s : ℝ => (s + 3 / 2) / 8) (1 / 8) s :=
    ((hasDerivAt_id s).add_const (3 / 2)).div_const 8
  have h := ((h₁.const_sub 1).mul h₂).add (h₁.mul (hasDerivAt_id s))
  refine ⟨_, ?_, h⟩
  have x0 : 0 ≤ x := Real.smoothTransition.nonneg _
  have x1 : x ≤ 1 := Real.smoothTransition.le_one _
  have key : 0 ≤ d * (s - (s + 3 / 2) / 8) := by
    rcases lt_or_ge s (1 / 4) with hs | hs
    · have : d = 0 := by
        have e : Real.smoothTransition =ᶠ[𝓝 (2 * s - 1 / 2)] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (show 2 * s - 1 / 2 < 0 by linarith)] with y hy
          exact Real.smoothTransition.zero_of_nonpos hy.le
        rw [hd, e.deriv_eq, deriv_const]
      rw [this, zero_mul]
    · exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by linarith)
  change 0 < -(d * 2) * ((s + 3 / 2) / 8) + (1 - x) * (1 / 8) + (d * 2 * s + x * 1)
  nlinarith

theorem strictMono_bend : StrictMono collarBend :=
  strictMono_of_deriv_pos fun s => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_bend s
    rwa [h.deriv]

theorem surjective_bend : Surjective collarBend := by
  refine contDiff_collarBend.continuous.surjective ?_ ?_
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop (3 / 4 : ℝ)] with s hs
    exact (collarBend_of_ge hs).symm
  · have h : Tendsto (fun s : ℝ => (s + 3 / 2) / 8) atBot atBot :=
      (tendsto_atBot_add_const_right _ _ tendsto_id).atBot_div_const (by norm_num)
    refine h.congr' ?_
    filter_upwards [eventually_le_atBot (1 / 4 : ℝ)] with s hs
    exact (collarBend_of_le hs).symm

theorem bend_start : collarBend (-(3 / 2)) = 0 := by
  rw [collarBend_of_le (by norm_num)]
  norm_num

theorem bend_lt_one {s : ℝ} (h : s < 1) : collarBend s < 1 :=
  (strictMono_bend h).trans_eq (collarBend_of_ge (by norm_num))

theorem bend_mem {s : ℝ} (h₀ : -(3 / 2) ≤ s) (h₁ : s ≤ 1) : collarBend s ∈ Icc (0 : ℝ) 1 :=
  ⟨bend_start.symm.trans_le (strictMono_bend.monotone h₀),
    (strictMono_bend.monotone h₁).trans_eq (collarBend_of_ge (by norm_num))⟩

section Relabel

variable {k : ℕ} {V V' W : CompactManifold.{u} (manifoldModel (k + 1))}
  {B B' : CompactManifold.{u} (closedModel k)}

@[reducible] def relabel (c : RelativeCobordism V V' B') (φ : V ≃ₘ⟮manifoldModel (k + 1), manifoldModel (k + 1)⟯ W)
    (h : B ≃ₘ⟮closedModel k, closedModel k⟯ B') : RelativeCobordism W V' B where
  boundary₀ :=
    { toFun := fun b => φ (c.boundary₀ (h b))
      isSmoothEmbedding := isSmoothEmbedding_diffeomorph_comp φ
        (isSmoothEmbedding_comp_diffeomorph h c.boundary₀.isSmoothEmbedding)
      range_eq := by
        have e : range (fun b => φ (c.boundary₀ (h b))) =
            φ '' (manifoldModel (k + 1)).boundary V := by
          rw [← c.boundary₀.range_eq, ← h.surjective.range_comp, ← range_comp]
          rfl
        rw [e]
        ext y
        obtain ⟨x, rfl⟩ := φ.surjective y
        exact φ.injective.mem_set_image.trans
          (mem_boundary_iff_of_isLocalDiffeomorphAt (φ.isLocalDiffeomorph x)).symm }
  boundary₁ :=
    { toFun := fun b => c.boundary₁ (h b)
      isSmoothEmbedding := isSmoothEmbedding_comp_diffeomorph h c.boundary₁.isSmoothEmbedding
      range_eq := (h.surjective.range_comp _).trans c.boundary₁.range_eq }
  total := c.total
  lower y := c.lower (φ.symm y)
  upper := c.upper
  side p := c.side (h p.1, p.2)
  lower_isSmoothEmbedding :=
    isSmoothEmbedding_comp_diffeomorph φ.symm c.lower_isSmoothEmbedding
  upper_isSmoothEmbedding := c.upper_isSmoothEmbedding
  side_isSmoothEmbedding :=
    isSmoothEmbedding_comp_diffeomorph
      (h.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)) c.side_isSmoothEmbedding
  disjoint_lower_upper :=
    c.disjoint_lower_upper.mono_left (range_comp_subset_range φ.symm c.lower)
  side_zero b := by
    change c.side (h b, 0) = c.lower (φ.symm (φ (c.boundary₀ (h b))))
    rw [φ.symm_apply_apply, c.side_zero]
  side_one b := c.side_one (h b)
  eq_zero_of_side_mem_lower _ hp :=
    c.eq_zero_of_side_mem_lower _ (range_comp_subset_range φ.symm c.lower hp)
  eq_one_of_side_mem_upper _ hp := c.eq_one_of_side_mem_upper _ hp
  boundary_total := by
    have e₁ : range (fun y => c.lower (φ.symm y)) = range c.lower :=
      φ.symm.surjective.range_comp c.lower
    have e₂ : range (fun p : B × unitInterval => c.side (h p.1, p.2)) = range c.side :=
      (h.surjective.prodMap surjective_id).range_comp c.side
    rw [e₁, e₂]
    exact c.boundary_total
  isCorner_side_zero b := c.isCorner_side_zero (h b)
  isCorner_side_one b := c.isCorner_side_one (h b)

end Relabel

section Transport

variable {k q m : ℕ} {V V' W : CompactManifold.{u} (manifoldModel (k + 1))}
  {B B' : CompactManifold.{u} (closedModel k)}

theorem exists_surgeryTrace_relabel {T : SurgeryTube V q m} {s : Surgery T V'}
    {c : RelativeCobordism V V' B'} (τ : SurgeryTrace T s c)
    (φ : V ≃ₘ⟮manifoldModel (k + 1), manifoldModel (k + 1)⟯ W)
    (h : B ≃ₘ⟮closedModel k, closedModel k⟯ B') :
    ∃ (T' : SurgeryTube W q m) (s' : Surgery T' V'),
      Nonempty (SurgeryTrace T' s' (relabel c φ h)) := by
  let T' : SurgeryTube W q m :=
    { dim_eq := T.dim_eq
      toFun := fun p => φ (T.toFun p)
      isSmoothOpenEmbedding :=
        ⟨φ.toHomeomorph.isOpenEmbedding.comp T.isSmoothOpenEmbedding.isOpenEmbedding, fun x =>
          IsLocalDiffeomorphAt.comp (hg := φ.isLocalDiffeomorph (T.toFun x))
            (hf := T.isSmoothOpenEmbedding.isLocalDiffeomorph x)⟩ }
  have hcore : ∀ x, φ x ∈ T'.core ↔ x ∈ T.core := fun x => by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, φ.injective ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  have mem (y : T'.complement) : φ.symm y.1 ∈ T.complement := fun hy =>
    y.2 (by simpa only [φ.apply_symm_apply] using (hcore _).2 hy)
  let ψ : T'.complement → T.complement := fun y => ⟨φ.symm y.1, mem y⟩
  have ψl : IsLocalDiffeomorph (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ ψ := fun y =>
    isLocalDiffeomorphAt_codRestrict
      (IsLocalDiffeomorphAt.comp (hg := φ.symm.isLocalDiffeomorph y.1)
        (hf := isLocalDiffeomorphAt_val (J := manifoldModel (k + 1)) T'.complement y))
      T.complement mem
  have ψs : Surjective ψ := fun a =>
    ⟨⟨φ a.1, fun ha => a.2 ((hcore _).1 ha)⟩, Subtype.ext (φ.symm_apply_apply _)⟩
  have ψi : Injective ψ := fun a b e =>
    Subtype.ext (φ.symm.injective (congrArg Subtype.val e))
  have ψo : IsOpenEmbedding ψ :=
    .of_continuous_injective_isOpenMap ψl.isLocalHomeomorph.continuous ψi
      ψl.isLocalHomeomorph.isOpenMap
  have ψv : ∀ y : T'.complement, φ (ψ y).1 = y.1 := fun y => φ.apply_symm_apply _
  let s' : Surgery T' V' :=
    { old := s.old ∘ ψ
      new := s.new
      old_isSmoothOpenEmbedding :=
        ⟨s.old_isSmoothOpenEmbedding.isOpenEmbedding.comp ψo, fun x =>
          IsLocalDiffeomorphAt.comp (hg := s.old_isSmoothOpenEmbedding.isLocalDiffeomorph (ψ x))
            (hf := ψl x)⟩
      new_isSmoothOpenEmbedding := s.new_isSmoothOpenEmbedding
      covers := by
        rw [ψs.range_comp]
        exact s.covers
      old_eq_new := fun a x y => by
        refine (s.old_eq_new (ψ a) x y).trans (and_congr_right fun _ => exists_congr fun z =>
          and_congr_right fun _ => ?_)
        rw [← ψv a]
        exact ⟨fun e => congrArg φ e, fun e => φ.injective e⟩ }
  let Φ : (cylinder V) ≃ₘ⟮cobordismModel (k + 1), cobordismModel (k + 1)⟯ (cylinder W) :=
    φ.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)
  let tube : AttachingTube (cylinder W) q (m + 1) :=
    { dim_eq := τ.tube.dim_eq
      toFun := fun p => Φ (τ.tube.toFun p)
      isSmoothOpenEmbedding :=
        ⟨Φ.toHomeomorph.isOpenEmbedding.comp τ.tube.isSmoothOpenEmbedding.isOpenEmbedding,
          fun x => IsLocalDiffeomorphAt.comp (hg := Φ.isLocalDiffeomorph (τ.tube.toFun x))
            (hf := τ.tube.isSmoothOpenEmbedding.isLocalDiffeomorph x)⟩ }
  have hcore₂ : ∀ x, Φ x ∈ tube.core ↔ x ∈ τ.tube.core := fun x => by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, Φ.injective ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  have mem₂ (y : tube.complement) : Φ.symm y.1 ∈ τ.tube.complement := fun hy =>
    y.2 (by simpa only [Φ.apply_symm_apply] using (hcore₂ _).2 hy)
  let χ : tube.complement → τ.tube.complement := fun y => ⟨Φ.symm y.1, mem₂ y⟩
  have χl : IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ χ := fun y =>
    isLocalDiffeomorphAt_codRestrict
      (IsLocalDiffeomorphAt.comp (hg := Φ.symm.isLocalDiffeomorph y.1)
        (hf := isLocalDiffeomorphAt_val (J := cobordismModel (k + 1)) tube.complement y))
      τ.tube.complement mem₂
  have χs : Surjective χ := fun a =>
    ⟨⟨Φ a.1, fun ha => a.2 ((hcore₂ _).1 ha)⟩, Subtype.ext (Φ.symm_apply_apply _)⟩
  have χi : Injective χ := fun a b e =>
    Subtype.ext (Φ.symm.injective (congrArg Subtype.val e))
  have χo : IsOpenEmbedding χ :=
    .of_continuous_injective_isOpenMap χl.isLocalHomeomorph.continuous χi
      χl.isLocalHomeomorph.isOpenMap
  have χv : ∀ y : tube.complement, Φ (χ y).1 = y.1 := fun y => Φ.apply_symm_apply _
  have χmk : ∀ (x : V) (t : unitInterval) (hx : ((φ x, t) : W × unitInterval) ∈ tube.complement),
      ∃ h' : ((x, t) : V × unitInterval) ∈ τ.tube.complement, χ ⟨_, hx⟩ = ⟨_, h'⟩ := by
    intro x t hx
    have e : Φ.symm ((φ x, t) : W × unitInterval) = ((x, t) : V × unitInterval) :=
      Φ.symm_apply_apply ((x, t) : V × unitInterval)
    exact ⟨e ▸ mem₂ ⟨_, hx⟩, Subtype.ext e⟩
  let handle : HandleAttachment tube (relabel c φ h).total :=
    { old := τ.handle.old ∘ χ
      disc := τ.handle.disc
      rim := τ.handle.rim
      old_isSmoothOpenEmbedding :=
        ⟨τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.comp χo, fun x =>
          IsLocalDiffeomorphAt.comp
            (hg := τ.handle.old_isSmoothOpenEmbedding.isLocalDiffeomorph (χ x)) (hf := χl x)⟩
      disc_isSmoothOpenEmbedding := τ.handle.disc_isSmoothOpenEmbedding
      rim_isSmoothOpenEmbedding := τ.handle.rim_isSmoothOpenEmbedding
      covers := by
        rw [χs.range_comp]
        exact τ.handle.covers
      disc_eq_rim := τ.handle.disc_eq_rim
      old_eq_disc := fun a x z => by
        refine (τ.handle.old_eq_disc (χ a) x z).trans (and_congr_right fun _ =>
          exists_congr fun y => and_congr_right fun _ => ?_)
        rw [← χv a]
        exact ⟨fun e => congrArg Φ e, fun e => Φ.injective e⟩
      old_eq_rim := fun a x p => by
        refine (τ.handle.old_eq_rim (χ a) x p).trans (and_congr_right fun _ =>
          exists_congr fun y => and_congr_right fun _ => ?_)
        rw [← χv a]
        exact ⟨fun e => congrArg Φ e, fun e => Φ.injective e⟩ }
  refine ⟨T', s', ⟨{
    tube := tube
    tube_apply := ?_
    handle := handle
    lower_eq := ?_
    upper_old := ?_
    upper_new := ?_
    side_eq := ?_ }⟩⟩
  · intro a z
    change Φ (τ.tube.toFun (a, z)) = _
    rw [τ.tube_apply]
    rfl
  · intro y hy
    obtain ⟨x, rfl⟩ := φ.surjective y
    obtain ⟨h', e⟩ := χmk x 0 hy
    exact (congrArg c.lower (φ.symm_apply_apply x)).trans
      ((τ.lower_eq x h').trans (congrArg τ.handle.old e.symm))
  · intro a ha
    have ha' : (((ψ a).1, 1) : V × unitInterval) ∈ τ.tube.complement := by
      have e : ((φ (ψ a).1, 1) : W × unitInterval) ∈ tube.complement := by
        rw [ψv]
        exact ha
      exact (χmk _ _ e).1
    have e : χ ⟨_, ha⟩ = ⟨_, ha'⟩ := Subtype.ext rfl
    exact (τ.upper_old (ψ a) ha').trans (congrArg τ.handle.old e.symm)
  · exact τ.upper_new
  · intro b t hb
    obtain ⟨h', e⟩ := χmk (c.boundary₀ (h b)) t hb
    exact (τ.side_eq (h b) t h').trans (congrArg τ.handle.old e.symm)

end Transport

section Glue

variable {k : ℕ} {P Q R : CompactManifold.{u} (manifoldModel (k + 1))}
  {B B' : CompactManifold.{u} (closedModel k)}

theorem exists_composition_relabel (c : RelativeCobordism P Q B) (hc : c.IsProduct)
    (c' : RelativeCobordism P R B') :
    ∃ (φ : P ≃ₘ⟮manifoldModel (k + 1), manifoldModel (k + 1)⟯ Q)
      (h : B ≃ₘ⟮closedModel k, closedModel k⟯ B')
      (C : Novikov.WallSurgery.Realization.Composition c.reverse c'), C.d = relabel c' φ h := by
  classical
  obtain ⟨Φ, hΦ0, hΦs, hΦ1⟩ := hc
  have h1 (x : P) : ∃ y, c.upper y = Φ (x, 1) := by
    have : Φ (x, 1) ∈ range c.upper := hΦ1 ▸ mem_range_self x
    exact this
  choose f hf using h1
  have h2 (y : Q) : (Φ.symm (c.upper y)).2 = 1 ∧ f (Φ.symm (c.upper y)).1 = y := by
    have : c.upper y ∈ range fun x => Φ (x, 1) := hΦ1 ▸ mem_range_self y
    obtain ⟨x, hx⟩ := this
    have e : Φ.symm (c.upper y) = (x, 1) := by rw [← hx, Φ.symm_apply_apply]
    rw [e]
    exact ⟨rfl, c.upper_isSmoothEmbedding.isEmbedding.injective ((hf x).trans hx)⟩
  have fg (x : P) : (Φ.symm (c.upper (f x))).1 = x := by
    rw [hf, Φ.symm_apply_apply]
  have fs : ContMDiff (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ f := by
    refine Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding
      c.upper_isSmoothEmbedding ?_
    have e : c.upper ∘ f = fun x => Φ (x, 1) := funext hf
    rw [e]
    exact Φ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  let φ : P ≃ₘ⟮manifoldModel (k + 1), manifoldModel (k + 1)⟯ Q :=
    { toFun := f
      invFun := fun y => (Φ.symm (c.upper y)).1
      left_inv := fg
      right_inv := fun y => (h2 y).2
      contMDiff_toFun := fs
      contMDiff_invFun := contMDiff_fst.comp
        (Φ.symm.contMDiff.comp c.upper_isSmoothEmbedding.contMDiff) }
  have hφ (y : Q) : Φ (φ.symm y, 1) = c.upper y := by
    refine (hf _).symm.trans (congrArg c.upper ((h2 y).2))
  have hb (β : BoundaryParametrization B P) (β' : BoundaryParametrization B' P) :
      ∃ h : B ≃ₘ⟮closedModel k, closedModel k⟯ B', ∀ b, β' (h b) = β b := by
    have m₁ (b : B) : ∃ b', β' b' = β b := by
      have : β b ∈ range β' := by
        rw [β'.range_eq, ← β.range_eq]
        exact mem_range_self b
      exact this
    have m₂ (b' : B') : ∃ b, β b = β' b' := by
      have : β' b' ∈ range β := by
        rw [β.range_eq, ← β'.range_eq]
        exact mem_range_self b'
      exact this
    choose g₁ hg₁ using m₁
    choose g₂ hg₂ using m₂
    have s₁ : ContMDiff (closedModel k) (closedModel k) ∞ g₁ := by
      refine Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding
        β'.isSmoothEmbedding ?_
      have e : β'.toFun ∘ g₁ = β.toFun := funext hg₁
      rw [e]
      exact β.isSmoothEmbedding.contMDiff
    have s₂ : ContMDiff (closedModel k) (closedModel k) ∞ g₂ := by
      refine Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding
        β.isSmoothEmbedding ?_
      have e : β.toFun ∘ g₂ = β'.toFun := funext hg₂
      rw [e]
      exact β'.isSmoothEmbedding.contMDiff
    exact ⟨
      { toFun := g₁
        invFun := g₂
        left_inv := fun b => β.isSmoothEmbedding.isEmbedding.injective
          ((hg₂ _).trans (hg₁ b))
        right_inv := fun b => β'.isSmoothEmbedding.isEmbedding.injective
          ((hg₁ _).trans (hg₂ b))
        contMDiff_toFun := s₁
        contMDiff_invFun := s₂ }, hg₁⟩
  obtain ⟨h, hh⟩ := hb c.boundary₀ c'.boundary₀
  have hφb (b : B) : φ (c.boundary₀ b) = c.boundary₁ b := by
    refine c.upper_isSmoothEmbedding.isEmbedding.injective ((hf _).trans ?_)
    rw [hΦs, c.side_one]
  obtain ⟨E, δ, δ0, δ1, Ec, Ei, E0, Es, El, Eu, Elow⟩ := exists_endCollar c'
  have hb0 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x := fun x a b =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨a, b⟩)
  let half : unitInterval → unitInterval := fun t => projIcc (0 : ℝ) 1 zero_le_one (t / 2)
  let g₁ : unitInterval → unitInterval :=
    fun w => projIcc (0 : ℝ) 1 zero_le_one (collarBend (2 * w - 3 / 2))
  let bnd : unitInterval → unitInterval := fun s => projIcc (0 : ℝ) 1 zero_le_one (collarBend s)
  have vhalf (t : unitInterval) : (half t : ℝ) = t / 2 :=
    hb0 _ (by linarith [t.2.1]) (by linarith [t.2.2])
  have vg (w : unitInterval) : (g₁ w : ℝ) = collarBend (2 * w - 3 / 2) := by
    have m := bend_mem (s := 2 * (w : ℝ) - 3 / 2) (by linarith [w.2.1]) (by linarith [w.2.2])
    exact hb0 _ m.1 m.2
  have vσ (s : unitInterval) : (bnd s : ℝ) = collarBend s := by
    have m := bend_mem (s := (s : ℝ)) (by linarith [s.2.1]) s.2.2
    exact hb0 _ m.1 m.2
  have σi : Injective bnd := fun a b e => by
    have e' := congrArg Subtype.val e
    rw [vσ, vσ] at e'
    exact Subtype.ext (strictMono_bend.injective e')
  have σ1 : bnd 1 = 1 := Subtype.ext (by
    rw [vσ]
    exact collarBend_of_ge (by norm_num))
  have halfl (t : unitInterval) (ht : (t : ℝ) < 1) :
      IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ half t :=
    isLocalDiffeomorphAt_clamp (g := fun s => s / 2) (g' := fun _ => 1 / 2)
      (contDiff_id.div_const _) (fun s => (hasDerivAt_id s).div_const 2) (fun _ => by norm_num)
      (fun y => ⟨2 * y, by ring⟩) t ht (by linarith [t.2.2]) (.inl (by norm_num))
  have gl (w : unitInterval) (hw : (w : ℝ) < 1) :
      IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ g₁ w := by
    have hd (s : ℝ) : ∃ d, 0 < d ∧ HasDerivAt (fun s => collarBend (2 * s - 3 / 2)) d s := by
      obtain ⟨d, d0, hd⟩ := exists_hasDerivAt_bend (2 * s - 3 / 2)
      have h := ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const (3 / 2)
      rw [mul_one] at h
      have hc : HasDerivAt (fun s => collarBend (2 * s - 3 / 2)) (d * 2) s :=
        HasDerivAt.comp (h := fun s : ℝ => 2 * s - 3 / 2) s hd h
      exact ⟨d * 2, by positivity, hc⟩
    choose g' g'0 g'd using hd
    refine isLocalDiffeomorphAt_clamp (g := fun s => collarBend (2 * s - 3 / 2)) (g' := g')
      (contDiff_collarBend.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)) g'd g'0
      (fun y => ?_) w hw (bend_lt_one (by linarith)) (.inl ?_)
    · obtain ⟨x, hx⟩ := surjective_bend y
      refine ⟨(x + 3 / 2) / 2, ?_⟩
      change collarBend (2 * ((x + 3 / 2) / 2) - 3 / 2) = y
      rw [show 2 * ((x + 3 / 2) / 2) - 3 / 2 = x by ring, hx]
    · rw [show (2 : ℝ) * 0 - 3 / 2 = -(3 / 2) by ring, bend_start]
  have σl (s : unitInterval) (s0 : 0 < (s : ℝ)) (s1 : (s : ℝ) < 1) :
      IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ bnd s := by
    choose b' b'0 b'd using exists_hasDerivAt_bend
    refine isLocalDiffeomorphAt_clamp contDiff_collarBend b'd b'0 surjective_bend s s1
      (bend_lt_one s1) (.inr ⟨s0, ?_⟩)
    exact (bend_mem (by norm_num) zero_le_one).1
  let κ₁ : P × unitInterval → c.total := fun p => Φ (p.1, half p.2)
  have halfc : Continuous half := continuous_projIcc.comp (continuous_subtype_val.div_const _)
  have κ₁c : Continuous κ₁ :=
    Φ.continuous.comp (continuous_fst.prodMk (halfc.comp continuous_snd))
  have κ₁i : Injective κ₁ := fun a b e => by
    have e' := Prod.ext_iff.1 (Φ.injective e)
    refine Prod.ext e'.1 (Subtype.ext ?_)
    have e'' := congrArg Subtype.val e'.2
    rw [vhalf, vhalf] at e''
    linarith
  have half0 : half 0 = 0 := Subtype.ext (by rw [vhalf]; simp)
  have κ₁l (p : P × unitInterval) (hp : (p.2 : ℝ) < 1) :
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ₁ p := by
    have h₁ : IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
        (Prod.map (id : P → P) half) p :=
      isLocalDiffeomorphAt_prodMap
        ((Diffeomorph.refl (manifoldModel (k + 1)) P ∞).isLocalDiffeomorph p.1) (halfl p.2 hp)
    exact IsLocalDiffeomorphAt.comp (hg := Φ.isLocalDiffeomorph _) (hf := h₁)
  set d := relabel c' φ h
  set F : c.total → c'.total := fun w =>
    E ((Φ.symm w).1, g₁ (unitInterval.symm (Φ.symm w).2)) with hF
  have FΦ (x : P) (s : unitInterval) : F (Φ (x, s)) = E (x, g₁ (unitInterval.symm s)) := by
    simp only [hF, Φ.symm_apply_apply]
  set S : c'.total → c'.total := fun x =>
    if hx : ∃ p : P × unitInterval, (p.2 : ℝ) < 1 ∧ E p = x then
      E (hx.choose.1, bnd hx.choose.2) else x with hS
  have SE (p : P × unitInterval) : S (E p) = E (p.1, bnd p.2) := by
    by_cases hx : ∃ p' : P × unitInterval, (p'.2 : ℝ) < 1 ∧ E p' = E p
    · have e : hx.choose = p := Ei hx.choose_spec.2
      simp only [hS, dite_eq_left hx, e]
    · have p1 : p.2 = 1 := by
        refine Subtype.ext (le_antisymm p.2.2.2 (not_lt.1 fun hp => hx ⟨p, hp, rfl⟩))
      simp only [hS, dite_eq_right hx, p1, σ1]
      rw [← p1]
  have Sout (x : c'.total) (hx : x ∉ range E) : S x = x :=
    dite_eq_right fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩
  have Si : Injective S := by
    intro a b e
    by_cases ha : a ∈ range E
    · obtain ⟨p, rfl⟩ := ha
      by_cases hb : b ∈ range E
      · obtain ⟨p', rfl⟩ := hb
        rw [SE, SE] at e
        have e' := Prod.ext_iff.1 (Ei e)
        exact congrArg E (Prod.ext e'.1 (σi e'.2))
      · rw [SE, Sout b hb] at e
        exact absurd ⟨_, e⟩ hb
    · by_cases hb : b ∈ range E
      · obtain ⟨p', rfl⟩ := hb
        rw [SE, Sout a ha] at e
        exact absurd ⟨_, e.symm⟩ ha
      · rwa [Sout a ha, Sout b hb] at e
  have clow (x : c.total) : x ∈ upperCompl c.reverse ↔ 0 < ((Φ.symm x).2 : ℝ) := by
    obtain ⟨⟨y, s⟩, rfl⟩ := Φ.surjective x
    change Φ (y, s) ∉ range c.lower ↔ 0 < ((Φ.symm (Φ (y, s))).2 : ℝ)
    rw [Φ.symm_apply_apply]
    change Φ (y, s) ∉ range c.lower ↔ 0 < (s : ℝ)
    constructor
    · intro hx
      refine lt_of_le_of_ne s.2.1 fun e => hx ⟨y, ?_⟩
      have e' : s = 0 := Subtype.ext e.symm
      rw [e', hΦ0]
    · rintro hs ⟨z, hz⟩
      rw [← hΦ0] at hz
      have e := congrArg (fun p : P × unitInterval => (p.2 : ℝ)) (Φ.injective hz)
      exact hs.ne e
  have Elow' (p : P × unitInterval) (hp : 0 < (p.2 : ℝ)) : E p ∈ lowerCompl c' := fun hm => by
    rw [Elow p hm] at hp
    exact lt_irrefl _ hp
  let first : upperCompl c.reverse → d.total := fun a => F a.1
  let second : lowerCompl c' → d.total := fun a => S a.1
  have firstl : IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ first := by
    intro a
    obtain ⟨⟨y, s⟩, e⟩ := Φ.surjective a.1
    have es : Φ.symm a.1 = (y, s) := e ▸ Φ.symm_apply_apply (y, s)
    have s0 : 0 < (s : ℝ) := by
      have := (clow a.1).1 a.2
      rwa [es] at this
    have w1 : (unitInterval.symm s : ℝ) < 1 := by
      rw [unitInterval.coe_symm_eq]
      linarith
    have h₀ : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (fun t => g₁ (unitInterval.symm t)) s :=
      IsLocalDiffeomorphAt.comp (hg := gl _ w1) (hf := reverseInterval.isLocalDiffeomorph s)
    have h₁ : IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
        (Prod.map (id : P → P) fun t => g₁ (unitInterval.symm t)) (Φ.symm a.1) := by
      rw [es]
      exact isLocalDiffeomorphAt_prodMap
        ((Diffeomorph.refl (manifoldModel (k + 1)) P ∞).isLocalDiffeomorph y) h₀
    have h₂ : IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ E
        (Prod.map (id : P → P) (fun t => g₁ (unitInterval.symm t)) (Φ.symm a.1)) := by
      rw [es]
      refine El _ ?_
      change (g₁ (unitInterval.symm s) : ℝ) < 1
      rw [vg]
      exact bend_lt_one (by linarith)
    have h₃ : IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ F a.1 := by
      have h₄ := IsLocalDiffeomorphAt.comp (hg := h₁) (hf := Φ.symm.isLocalDiffeomorph a.1)
      exact IsLocalDiffeomorphAt.comp (hg := h₂) (hf := h₄)
    exact IsLocalDiffeomorphAt.comp (hg := h₃)
      (hf := isLocalDiffeomorphAt_val (J := cobordismModel (k + 1)) (upperCompl c.reverse) a)
  have secondl : IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
      second := by
    intro a
    have key : IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ S a.1 := by
      set K : Set c'.total := E '' {p | (p.2 : ℝ) ≤ 3 / 4} with hK
      have Kc : IsClosed K :=
        ((isClosed_le (continuous_subtype_val.comp continuous_snd)
          continuous_const).isCompact.image Ec).isClosed
      by_cases ha : a.1 ∈ K
      · obtain ⟨p, hp, e⟩ := ha
        change (p.2 : ℝ) ≤ 3 / 4 at hp
        have p0 : 0 < (p.2 : ℝ) := by
          refine lt_of_le_of_ne p.2.2.1 fun h0 => a.2 ⟨p.1, ?_⟩
          have e0 : p.2 = 0 := Subtype.ext h0.symm
          rw [← e, ← E0, ← e0]
        have p1 : (p.2 : ℝ) < 1 := by linarith
        have hl := El p p1
        set inv := hl.localInverse with hinv
        have hmem : a.1 ∈ inv.source := e ▸ hl.localInverse_mem_source
        have hia : inv a.1 = p := by
          rw [← e]
          exact hl.localInverse_left_inv hl.localInverse_mem_target
        have h₁ : IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
            inv a.1 := by
          have h := hl.localInverse_isLocalDiffeomorphAt
          rwa [e] at h
        have h₂ : IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
            (Prod.map (id : P → P) bnd) (inv a.1) := by
          rw [hia]
          exact isLocalDiffeomorphAt_prodMap
            ((Diffeomorph.refl (manifoldModel (k + 1)) P ∞).isLocalDiffeomorph p.1)
            (σl p.2 p0 p1)
        have h₃ : IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ E
            (Prod.map (id : P → P) bnd (inv a.1)) := by
          rw [hia]
          refine El _ ?_
          change (bnd p.2 : ℝ) < 1
          rw [vσ]
          exact bend_lt_one p1
        have h₄ := IsLocalDiffeomorphAt.comp (hg := h₂) (hf := h₁)
        have h₅ := IsLocalDiffeomorphAt.comp (hg := h₃) (hf := h₄)
        refine isLocalDiffeomorphAt_congr h₅ ?_
        filter_upwards [inv.open_source.mem_nhds hmem] with y hy
        have hr : E (inv y) = y := hl.localInverse_right_inv hy
        change E (Prod.map id bnd (inv y)) = S y
        conv_rhs => rw [← hr, SE]
        rfl
      · refine isLocalDiffeomorphAt_congr
          ((Diffeomorph.refl (cobordismModel (k + 1)) c'.total ∞).isLocalDiffeomorph a.1) ?_
        filter_upwards [Kc.isOpen_compl.mem_nhds ha] with y hy
        change y = S y
        by_cases hr : y ∈ range E
        · obtain ⟨p, rfl⟩ := hr
          have hp : 3 / 4 < (p.2 : ℝ) := not_le.1 fun h => hy ⟨p, h, rfl⟩
          have e : bnd p.2 = p.2 := Subtype.ext (by rw [vσ, collarBend_of_ge hp.le])
          rw [SE, e]
        · exact (Sout y hr).symm
    exact IsLocalDiffeomorphAt.comp (hg := key)
      (hf := isLocalDiffeomorphAt_val (J := cobordismModel (k + 1)) (lowerCompl c') a)
  have firsti : Injective first := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    obtain ⟨⟨y, s⟩, rfl⟩ := Φ.surjective a
    obtain ⟨⟨y', s'⟩, rfl⟩ := Φ.surjective b
    change F (Φ (y, s)) = F (Φ (y', s')) at e
    rw [FΦ, FΦ] at e
    have e' := Prod.ext_iff.1 (Ei e)
    have e'' := congrArg Subtype.val e'.2
    rw [vg, vg] at e''
    have e₃ := strictMono_bend.injective e''
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq] at e₃
    have ey : y = y' := e'.1
    have es : s = s' := Subtype.ext (by linarith)
    exact Subtype.ext (by simp only [ey, es])
  have secondi : Injective second := fun a b e => Subtype.ext (Si e)
  have cover : ∀ z : d.total, (∃ a, first a = z) ∨ ∃ b, second b = z := by
    intro z
    change c'.total at z
    by_cases hz : z ∈ range E
    · obtain ⟨⟨x, v⟩, rfl⟩ := hz
      obtain ⟨r, hr⟩ := surjective_bend v
      have r0 : -(3 / 2) ≤ r := strictMono_bend.le_iff_le.1 (by rw [bend_start, hr]; exact v.2.1)
      have r1 : r ≤ 1 := strictMono_bend.le_iff_le.1 (by
        rw [hr, collarBend_of_ge (by norm_num)]
        exact v.2.2)
      by_cases h : r < 1 / 2
      · left
        let s : unitInterval := ⟨(1 / 2 - r) / 2, by constructor <;> linarith⟩
        have s0 : 0 < (s : ℝ) := by
          change 0 < (1 / 2 - r) / 2
          linarith
        have m : Φ (x, s) ∈ upperCompl c.reverse := (clow _).2 (by rwa [Φ.symm_apply_apply])
        refine ⟨⟨_, m⟩, ?_⟩
        change F (Φ (x, s)) = E (x, v)
        rw [FΦ]
        refine congrArg E (Prod.ext rfl (Subtype.ext ?_))
        rw [vg, unitInterval.coe_symm_eq]
        change collarBend (2 * (1 - (1 / 2 - r) / 2) - 3 / 2) = v
        rw [show 2 * (1 - (1 / 2 - r) / 2) - 3 / 2 = r by ring, hr]
      · right
        have r0' : 0 < r := by linarith [not_lt.1 h]
        let s : unitInterval := ⟨r, r0'.le, r1⟩
        refine ⟨⟨E (x, s), Elow' _ r0'⟩, ?_⟩
        change S (E (x, s)) = E (x, v)
        rw [SE]
        exact congrArg E (Prod.ext rfl (Subtype.ext (by rw [vσ]; exact hr)))
    · right
      exact ⟨⟨z, fun ⟨x, hx⟩ => hz ⟨(x, 0), (E0 x).trans hx⟩⟩, Sout z hz⟩
  have matching : ∀ a b, first a = second b ↔ ∃ (q : P) (t : unitInterval), 0 < (t : ℝ) ∧
      (t : ℝ) < 1 / 2 ∧ (a : c.total) = κ₁ (q, t) ∧
        (b : c'.total) = E (q, Novikov.WallSurgery.Realization.halfFlip t) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨⟨y, s⟩, rfl⟩ := Φ.surjective a
    have s0 : 0 < (s : ℝ) :=
      (congrArg (fun p : P × unitInterval => 0 < (p.2 : ℝ)) (Φ.symm_apply_apply (y, s))).mp
        ((clow _).1 ha)
    change F (Φ (y, s)) = S b ↔ _
    rw [FΦ]
    have gs : (g₁ (unitInterval.symm s) : ℝ) = collarBend (1 / 2 - 2 * s) := by
      rw [vg, unitInterval.coe_symm_eq]
      exact congrArg collarBend (by ring)
    constructor
    · intro e
      by_cases hr : b ∈ range E
      swap
      · rw [Sout b hr] at e
        exact absurd ⟨_, e⟩ hr
      obtain ⟨⟨x, v⟩, rfl⟩ := hr
      rw [SE] at e
      have e' := Prod.ext_iff.1 (Ei e)
      have ex : y = x := e'.1
      have e'' := congrArg Subtype.val e'.2
      change (g₁ (unitInterval.symm s) : ℝ) = bnd v at e''
      rw [gs, vσ] at e''
      have ev := strictMono_bend.injective e''
      have v0 : 0 < (v : ℝ) := by
        refine lt_of_le_of_ne v.2.1 fun h0 => hb ⟨x, ?_⟩
        have e0 : v = 0 := Subtype.ext h0.symm
        rw [e0, E0]
      let t : unitInterval := ⟨2 * s, by linarith, by linarith⟩
      have t2 : (t : ℝ) < 1 / 2 := by
        change 2 * (s : ℝ) < 1 / 2
        linarith
      refine ⟨y, t, mul_pos two_pos s0, t2, ?_, ?_⟩
      · refine congrArg Φ (Prod.ext rfl (Subtype.ext ?_))
        change (s : ℝ) = half t
        rw [vhalf]
        change (s : ℝ) = 2 * s / 2
        ring
      · refine congrArg E (Prod.ext ex.symm (Subtype.ext ?_))
        rw [Novikov.WallSurgery.Realization.coe_halfFlip t2.le]
        exact ev.symm
    · rintro ⟨x, t, t0, t2, e₁, e₂⟩
      have e' := Prod.ext_iff.1 (Φ.injective e₁)
      have ex : y = x := e'.1
      have es := congrArg Subtype.val e'.2
      change (s : ℝ) = half t at es
      rw [vhalf] at es
      rw [show b = E (x, Novikov.WallSurgery.Realization.halfFlip t) from e₂, SE]
      refine congrArg E (Prod.ext ex (Subtype.ext ?_))
      change (g₁ (unitInterval.symm s) : ℝ) = bnd (Novikov.WallSurgery.Realization.halfFlip t)
      rw [gs, vσ, Novikov.WallSurgery.Realization.coe_halfFlip t2.le]
      exact congrArg collarBend (by linarith)
  have lower_eq : ∀ v, ∃ m : c.reverse.lower v ∈ upperCompl c.reverse,
      d.lower v = first ⟨c.reverse.lower v, m⟩ := by
    intro v
    have m : c.upper v ∈ upperCompl c.reverse := (clow _).2 (by
      rw [← hφ v, Φ.symm_apply_apply]
      exact one_pos)
    refine ⟨m, ?_⟩
    change c'.lower (φ.symm v) = F (c.upper v)
    rw [← hφ v, FΦ, ← E0]
    refine congrArg E (Prod.ext rfl (Subtype.ext ?_))
    change (0 : ℝ) = g₁ (unitInterval.symm 1)
    rw [vg, unitInterval.symm_one, show (2 : ℝ) * ((0 : unitInterval) : ℝ) - 3 / 2 = -(3 / 2) by
      rw [Set.Icc.coe_zero]; ring, bend_start]
  have upper_eq : ∀ v, ∃ m : c'.upper v ∈ lowerCompl c',
      d.upper v = second ⟨c'.upper v, m⟩ := by
    intro v
    have m : c'.upper v ∈ lowerCompl c' := fun hm =>
      (c'.disjoint_lower_upper.le_bot ⟨hm, mem_range_self v⟩ : _)
    refine ⟨m, (Sout _ fun ⟨p, hp⟩ => Eu p (hp ▸ mem_range_self v)).symm⟩
  have Eside (b : B') (t : unitInterval) (ht : (t : ℝ) ≤ δ) :
      ∃ s : unitInterval, (s : ℝ) = t / δ ∧ E (c'.boundary₀ b, s) = c'.side (b, t) := by
    refine ⟨⟨t / δ, div_nonneg t.2.1 δ0.le, (div_le_one δ0).2 ht⟩, rfl, ?_⟩
    refine Es b _ t ?_
    change (t : ℝ) = δ * (t / δ)
    rw [mul_div_cancel₀ _ δ0.ne']
  have Sside (b : B') (t : unitInterval) (ht : δ < (t : ℝ)) :
      S (c'.side (b, t)) = c'.side (b, t) := by
    by_cases hr : c'.side (b, t) ∈ range E
    swap
    · exact Sout _ hr
    obtain ⟨⟨x, v⟩, e⟩ := hr
    by_cases hv : (v : ℝ) < 1
    swap
    · have v1 : v = 1 := Subtype.ext (le_antisymm v.2.2 (not_lt.1 hv))
      rw [← e, SE, v1, σ1]
    exfalso
    have hxb : x ∈ range c'.boundary₀ := by
      rcases v.2.1.eq_or_lt with h0 | v0
      · have e0 : v = 0 := Subtype.ext h0.symm
        rw [e0, E0] at e
        have t0 : t = 0 := c'.eq_zero_of_side_mem_lower (b, t) ⟨x, e⟩
        rw [t0] at ht
        exact absurd ht (not_lt.2 δ0.le)
      · rw [c'.boundary₀.range_eq]
        refine Novikov.WallSurgery.Realization.fst_mem_boundary (El (x, v) hv) v0 hv ?_
        rw [e, c'.boundary_total]
        exact Or.inl (Or.inr (mem_range_self _))
    obtain ⟨b₁, rfl⟩ := hxb
    have hsv : δ * v ≤ 1 := by nlinarith [v.2.1, v.2.2]
    let s : unitInterval := ⟨δ * v, mul_nonneg δ0.le v.2.1, hsv⟩
    have e₁ : E (c'.boundary₀ b₁, v) = c'.side (b₁, s) := Es b₁ v s rfl
    have e₂ := Prod.ext_iff.1 (c'.side_isSmoothEmbedding.isEmbedding.injective (e₁.symm.trans e))
    have e₃ : δ * (v : ℝ) = t := congrArg Subtype.val e₂.2
    have : δ * (v : ℝ) ≤ δ := mul_le_of_le_one_right δ0.le v.2.2
    linarith
  have side_eq : ∀ b t, (∃ s, ∃ m : c.reverse.side (b, s) ∈ upperCompl c.reverse,
        d.side (b, t) = first ⟨_, m⟩) ∨
      ∃ b' s, c'.boundary₀ b' = c.reverse.boundary₁ b ∧
        ∃ m : c'.side (b', s) ∈ lowerCompl c', d.side (b, t) = second ⟨_, m⟩ := by
    intro b t
    have low (s : unitInterval) (s0 : 0 < (s : ℝ)) : c'.side (h b, s) ∈ lowerCompl c' :=
      fun hm => by
        have : s = 0 := c'.eq_zero_of_side_mem_lower (h b, s) hm
        rw [this] at s0
        exact lt_irrefl _ s0
    have hhalf : collarBend (1 / 2) < 1 := bend_lt_one (by norm_num)
    by_cases ht : (t : ℝ) < δ * collarBend (1 / 2)
    · left
      have htδ : (t : ℝ) ≤ δ := ht.le.trans (mul_le_of_le_one_right δ0.le hhalf.le)
      obtain ⟨v, hv, ev⟩ := Eside (h b) t htδ
      obtain ⟨r, hr⟩ := surjective_bend v
      have r0 : -(3 / 2) ≤ r := strictMono_bend.le_iff_le.1 (by rw [bend_start, hr]; exact v.2.1)
      have r2 : r < 1 / 2 := strictMono_bend.lt_iff_lt.1 (by
        rw [hr, hv, div_lt_iff₀ δ0, mul_comm]
        exact ht)
      let s : unitInterval := ⟨1 - (1 / 2 - r) / 2, by constructor <;> linarith⟩
      have es : c.reverse.side (b, s) = Φ (c.boundary₀ b, unitInterval.symm s) := (hΦs _ _).symm
      have u0 : 0 < (unitInterval.symm s : ℝ) := by
        rw [unitInterval.coe_symm_eq]
        change 0 < 1 - (1 - (1 / 2 - r) / 2)
        linarith
      have m : c.reverse.side (b, s) ∈ upperCompl c.reverse := by
        rw [es]
        exact (clow _).2 (by rwa [Φ.symm_apply_apply])
      refine ⟨s, m, ?_⟩
      change c'.side (h b, t) = F (c.reverse.side (b, s))
      rw [es, FΦ, unitInterval.symm_symm, ← ev, hh]
      refine congrArg E (Prod.ext rfl (Subtype.ext ?_))
      rw [vg]
      change (v : ℝ) = collarBend (2 * (1 - (1 / 2 - r) / 2) - 3 / 2)
      rw [show 2 * (1 - (1 / 2 - r) / 2) - 3 / 2 = r by ring, hr]
    · right
      have ht' : δ * collarBend (1 / 2) ≤ t := not_lt.1 ht
      have bpos : 0 < collarBend (1 / 2) := by
        rw [← bend_start]
        exact strictMono_bend (by norm_num)
      have tpos : 0 < (t : ℝ) := (mul_pos δ0 bpos).trans_le ht'
      refine ⟨h b, ?_⟩
      by_cases htδ : (t : ℝ) ≤ δ
      · obtain ⟨v, hv, ev⟩ := Eside (h b) t htδ
        obtain ⟨r, hr⟩ := surjective_bend v
        have r2 : 1 / 2 ≤ r := strictMono_bend.le_iff_le.1 (by
          rw [hr, hv, le_div_iff₀ δ0, mul_comm]
          exact ht')
        have r1 : r ≤ 1 := strictMono_bend.le_iff_le.1 (by
          rw [hr, collarBend_of_ge (by norm_num)]
          exact v.2.2)
        have r0 : 0 < r := by linarith
        let s : unitInterval := ⟨δ * r, mul_nonneg δ0.le r0.le,
          (mul_le_of_le_one_right δ0.le r1).trans (δ1.trans (by norm_num))⟩
        have s0 : 0 < (s : ℝ) := mul_pos δ0 r0
        obtain ⟨v', hv', ev'⟩ := Eside (h b) s (mul_le_of_le_one_right δ0.le r1)
        refine ⟨s, hh b, low s s0, ?_⟩
        change c'.side (h b, t) = S (c'.side (h b, s))
        have ev'' : (bnd v' : ℝ) = v := by
          have e : (v' : ℝ) = r := by
            rw [hv']
            exact mul_div_cancel_left₀ r δ0.ne'
          rw [vσ, e, hr]
        rw [← ev', SE, ← ev]
        exact congrArg E (Prod.ext rfl (Subtype.ext ev''.symm))
      · exact ⟨t, hh b, low t tpos, (Sside (h b) t (not_le.1 htδ)).symm⟩
  refine ⟨φ, h,
    { κ₁ := κ₁
      κ₂ := E
      continuous₁ := κ₁c
      continuous₂ := Ec
      injective₁ := κ₁i
      injective₂ := Ei
      zero₁ := fun x => by
        change Φ (x, half 0) = c.lower x
        rw [half0, hΦ0]
      zero₂ := E0
      local₁ := κ₁l
      local₂ := El
      side₁ := fun b t => ⟨unitInterval.symm (half t), by
        change Φ (c.boundary₀ b, half t) = c.side (b, unitInterval.symm (unitInterval.symm (half t)))
        rw [unitInterval.symm_symm, hΦs]⟩
      side₂ := fun b t => by
        have hle : δ * t ≤ 1 := by nlinarith [t.2.1, t.2.2]
        exact ⟨⟨δ * t, mul_nonneg δ0.le t.2.1, hle⟩, Es b t _ rfl⟩
      notMem₁ := fun p ⟨y, hy⟩ => by
        change c.upper y = Φ (p.1, half p.2) at hy
        rw [← hφ] at hy
        have e := congrArg (fun p : P × unitInterval => (p.2 : ℝ)) (Φ.injective hy)
        change (1 : ℝ) = half p.2 at e
        rw [vhalf] at e
        linarith [p.2.2.2]
      notMem₂ := Eu
      d := d
      first := first
      second := second
      first_local := firstl
      second_local := secondl
      first_injective := firsti
      second_injective := secondi
      cover := cover
      matching := matching
      boundary₀_eq := fun b => by
        change φ (c'.boundary₀ (h b)) = c.boundary₁ b
        rw [hh, hφb]
      lower_eq := lower_eq
      upper_eq := upper_eq
      side_eq := side_eq }, rfl⟩

end Glue

section Result

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

omit [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_trivial_middle_tube {n : ℕ} (V : CompactManifold.{u} (manifoldModel n)) [Nonempty V]
    (hn : n = k + 1 + k) (φ : C(V, Y)) (s : ℕ)
    (F : StableFraming (manifoldModel n) (ξ.pullback φ) s) :
    ∃ (T : SurgeryTube V (k + 1) k) (α : SphereDatum φ (k + 1)),
      InImmersionClass F α T.toFun := by
  subst hn
  obtain ⟨T, -, hT⟩ := exists_trivial_spheres_inImmersionClass (p := k) (m := k) V 1
  obtain ⟨α, -, -, hα⟩ := hT 0 Y ξ φ s F
  exact ⟨T 0, α, hα⟩

omit [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)] in
theorem isConnectedMap_of_surgeryTrace {P R : NormalMap.{u} ξ (2 * k + 1)}
    {T : SurgeryTube P.manifold (k + 1) k} {s : Surgery T R.manifold}
    {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold R.manifold B} (τ : SurgeryTrace T s c)
    (G : NormalBordism P R c) (hP : IsConnectedMap k P.map) : IsConnectedMap k R.map := by
  have e₁ : G.map.comp (lowerMap c) = P.map := ContinuousMap.ext G.map_lower
  have e₂ : G.map.comp (upperMap c) = R.map := ContinuousMap.ext G.map_upper
  have hlow : IsConnectedMap k (lowerMap c) := fun q hq =>
    τ.isConnectedBelowMap_lower q (Nat.lt_succ_of_le hq)
  have hG : IsConnectedMap k G.map := by
    intro q hq β
    obtain ⟨γ, hγ⟩ := exists_homotopic_push (j := lowerMap c) (Φ := G.map) (q := q)
      (fun r hr => hlow r (hr.trans hq)) β
    have key : ∀ (ψ : C(P.manifold, Y)) (hψ : ψ = P.map) (γ : SphereDatum ψ q),
        γ.IsTrivial := by
      rintro _ rfl γ
      exact hP q hq γ
    obtain ⟨l, hl, ⟨H⟩⟩ := key _ e₁ γ
    refine SphereDatum.IsTrivial.of_homotopic hγ ⟨(lowerMap c).comp l, fun x => ?_, ⟨?_⟩⟩
    · change lowerMap c (l (sphereToBall x)) = lowerMap c (γ.sphere x)
      rw [hl]
    · exact H
  rw [← e₂]
  exact isConnectedMap_comp τ.isConnectedMap_upper hG

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_isMiddleSurgery_of_isProduct
    (P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (hQ : IsConnectedMap k Q.map) {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B}
    (G : NormalBordism P.toNormalMap Q.toNormalMap c) (hc : c.IsProduct) :
    ∃ R : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z,
      IsMiddleSurgery P R ∧ IsMiddleSurgery Q R := by
  obtain ⟨e⟩ : Nonempty U.space := inferInstance
  have : Nonempty P.manifold := by
    have h0 : IsEmpty (Novikov.SmoothCobordism.HandleSphere 0) := inferInstance
    let α : SphereDatum P.map 0 :=
      { sphere := ⟨fun x => (h0.false x).elim, continuous_of_const fun x => (h0.false x).elim⟩
        disc := ContinuousMap.const _ (U.proj e)
        disc_sphere := fun x => (h0.false x).elim }
    obtain ⟨l, -⟩ := hP 0 (Nat.zero_le _) α
    exact ⟨l ⟨0, mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨T, α, hT⟩ := exists_trivial_middle_tube (k := k) P.manifold (by omega) P.map P.stab
    P.framing
  obtain ⟨j, V', φ', F', B', s, c', τ, G', -⟩ :=
    exists_surgery_of_inImmersionClass (k := 2 * k) P.toNormalMap α T hT
  have hb : NormalBordant P.toNormalMap ⟨V', φ', P.stab + j, F'⟩ := ⟨B', c', ⟨G'⟩⟩
  obtain ⟨dd, hdd⟩ := nonempty_degreeOneData_of_normalBordant P.toNormalMap _ hb P.degreeOne
    P.isFramingOrientation
  let R : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z :=
    { toNormalMap := ⟨V', φ', P.stab + j, F'⟩, degreeOne := dd, isFramingOrientation := hdd }
  have hR : IsConnectedMap k R.map :=
    isConnectedMap_of_surgeryTrace (R := R.toNormalMap) τ G' hP
  refine ⟨R, ⟨hP, hR, T, s, B', c', τ, ⟨G'⟩⟩, hQ, hR, ?_⟩
  obtain ⟨φ, h, C, hC⟩ := exists_composition_relabel c hc c'
  have hN : Nonempty (NormalBordism Q.toNormalMap R.toNormalMap C.d) :=
    NormalBordism.nonempty_composite G.reverse G' C
  rw [hC] at hN
  obtain ⟨T', s', ⟨τ'⟩⟩ := exists_surgeryTrace_relabel τ φ h
  exact ⟨T', s', B, relabel c' φ h, τ', hN⟩

end Result

end Novikov.WallSurgery.Odd
