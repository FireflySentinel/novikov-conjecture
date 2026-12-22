module

public import Novikov.Fibering.ChapterVI.CutSide

@[expose] public section

noncomputable section

open Set Function Topology Filter
open Novikov.SmoothCobordism Novikov.HomotopySphere Novikov.Fibering.ChapterII
open scoped Manifold ContDiff

namespace Novikov.Fibering.ChapterVI

universe u

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 2))}
  {B : CompactManifold.{u} (closedModel (k + 1))} {β : BoundaryParametrization B M}
  {g : C(M, Circle)} (hg : RegularAtOne β g)

structure BoundaryFlow (g : C(M, Circle)) where
  S : Set M
  isOpen : IsOpen S
  boundary_subset : (manifoldModel (k + 2)).boundary M ⊆ S
  map : M → ℝ → M
  contMDiff : ContMDiff ((manifoldModel (k + 2)).prod 𝓘(ℝ)) (manifoldModel (k + 2)) ∞
    (fun z : M × ℝ => map z.1 z.2)
  zero : ∀ x, map x 0 = x
  group : ∀ x s t, map (map x s) t = map x (s + t)
  mem_boundary : ∀ x t, map x t ∈ (manifoldModel (k + 2)).boundary M ↔
    x ∈ (manifoldModel (k + 2)).boundary M
  angle_map : ∀ x t, (∀ s ∈ uIcc 0 t, map x s ∈ S) → g (map x t) = g x * Circle.exp t

namespace BoundaryFlow

variable (Φ : BoundaryFlow g)

theorem nonempty (hg : RegularAtOne β g)
    (hbs : ∀ b, Surjective (mfderiv (closedModel (k + 1)) (𝓡 1) (g ∘ β) b)) :
    Nonempty (BoundaryFlow g) := by
  obtain ⟨S, Φ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_boundaryFlow hg hbs
  exact ⟨⟨S, h1, h2, Φ, h3, h4, h5, h6, h7⟩⟩

theorem continuous : Continuous fun z : M × ℝ => Φ.map z.1 z.2 := Φ.contMDiff.continuous

theorem contMDiff_slice (t : ℝ) :
    ContMDiff (manifoldModel (k + 2)) (manifoldModel (k + 2)) ∞ fun x => Φ.map x t :=
  Φ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

def V : Set M := {m | ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), Φ.map m (-s) ∈ Φ.S}

theorem isOpen_V : IsOpen Φ.V := by
  refine isOpen_iff_mem_nhds.2 fun m hm => ?_
  have h : ∀ᶠ x in 𝓝 m, ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), Φ.map x (-s) ∈ Φ.S := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : Continuous fun z : M × ℝ => Φ.map z.1 (-z.2) :=
      Φ.continuous.comp (continuous_fst.prodMk continuous_snd.neg)
    exact hc.continuousAt.preimage_mem_nhds (Φ.isOpen.mem_nhds (hm s hs))
  exact h

theorem boundary_subset_V : (manifoldModel (k + 2)).boundary M ⊆ Φ.V := fun _ hm _ _ =>
  Φ.boundary_subset ((Φ.mem_boundary _ _).2 hm)

theorem angle_back {m : M} (hm : m ∈ Φ.V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    g (Φ.map m (-t)) = g m * (Circle.exp t)⁻¹ := by
  rw [Φ.angle_map m (-t) fun s hs => ?_, Circle.exp_neg]
  rw [uIcc_of_ge (by linarith [ht.1])] at hs
  have h := hm (-s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  rwa [neg_neg] at h

theorem angle_forward {y : M} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi))
    (h : Φ.map y t ∈ Φ.V) : g (Φ.map y t) = g y * Circle.exp t := by
  refine Φ.angle_map y t fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  have h1 := h (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  rwa [Φ.group, show t + -(t - s) = s by ring] at h1

theorem map_neg_map (x : M) (t : ℝ) : Φ.map (Φ.map x t) (-t) = x := by
  rw [Φ.group, add_neg_cancel, Φ.zero]

theorem map_map_neg (x : M) (t : ℝ) : Φ.map (Φ.map x (-t)) t = x := by
  rw [Φ.group, neg_add_cancel, Φ.zero]

theorem angle_boundary (y : {m : M // g m = 1})
    (hy : y.1 ∈ (manifoldModel (k + 2)).boundary M) (t : ℝ) :
    g (Φ.map y.1 t) = Circle.exp t := by
  rw [Φ.angle_map y.1 t fun s _ => Φ.boundary_subset ((Φ.mem_boundary _ _).2 hy), y.2, one_mul]

end BoundaryFlow

section Ends

structure Endpoint where
  base : ℝ
  sign : ℝ
  sign_mul_sign : sign * sign = 1
  mem : ∀ s ∈ Ico (0 : ℝ) (2 * Real.pi), base + sign * s ∈ Icc (0 : ℝ) (2 * Real.pi)

def lowerEnd : Endpoint where
  base := 0
  sign := 1
  sign_mul_sign := one_mul 1
  mem s hs := by
    rw [zero_add, one_mul]
    exact ⟨hs.1, hs.2.le⟩

def upperEnd : Endpoint where
  base := 2 * Real.pi
  sign := -1
  sign_mul_sign := by norm_num
  mem s hs := by
    rw [neg_one_mul]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

def Endpoint.time (ε : Endpoint) (s : ℝ) : ℝ := ε.base + ε.sign * s

def Endpoint.coord (ε : Endpoint) (t : ℝ) : ℝ := ε.sign * (t - ε.base)

theorem Endpoint.time_coord (ε : Endpoint) (t : ℝ) : ε.time (ε.coord t) = t := by
  rw [time, coord, ← mul_assoc, ε.sign_mul_sign, one_mul, add_sub_cancel]

theorem Endpoint.coord_time (ε : Endpoint) (s : ℝ) : ε.coord (ε.time s) = s := by
  rw [time, coord, add_sub_cancel_left, ← mul_assoc, ε.sign_mul_sign, one_mul]

theorem Endpoint.coord_nonneg (ε : Endpoint) (hε : ε = lowerEnd ∨ ε = upperEnd) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) : 0 ≤ ε.coord t := by
  rcases hε with rfl | rfl
  · change 0 ≤ 1 * (t - 0)
    rw [one_mul, sub_zero]
    exact ht.1
  · change 0 ≤ -1 * (t - 2 * Real.pi)
    rw [neg_one_mul, neg_sub]
    exact sub_nonneg.2 ht.2

theorem Endpoint.contDiff_time (ε : Endpoint) : ContDiff ℝ ∞ ε.time :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem Endpoint.contDiff_coord (ε : Endpoint) : ContDiff ℝ ∞ ε.coord :=
  contDiff_const.mul (contDiff_id.sub contDiff_const)

end Ends

section FlowChart

variable (Φ : BoundaryFlow g) (χ : OpenPartialHomeomorph (fibre hg)
  (ManifoldHalfSpace (k + 1))) (ε : Endpoint)
  (hε : ε = lowerEnd ∨ ε = upperEnd) (y₀ : {m : M // g m = 1})

def retract (w : total hg) : {m : M // g m = 1} := by
  classical
  exact if h : g (Φ.map (w : Cut g).1.1 (-(w : Cut g).1.2)) = 1 then ⟨_, h⟩ else y₀

theorem retract_val {w : total hg} (hw : (w : Cut g).1.1 ∈ Φ.V) :
    (retract hg Φ y₀ w).1 =
      Φ.map (w : Cut g).1.1 (-(w : Cut g).1.2) := by
  classical
  have h : g (Φ.map (w : Cut g).1.1 (-(w : Cut g).1.2)) = 1 := by
    rw [Φ.angle_back hw (w : Cut g).2.2, (w : Cut g).2.1, mul_inv_cancel]
  rw [retract, dite_eq_left h]

def flowPoint (y : {m : M // g m = 1}) (t : ℝ) : Cut g := by
  classical
  exact if h : (Φ.map y.1 t, t) ∈ cutSet g then ⟨_, h⟩ else lowerPoint (g := g) y

theorem flowPoint_val {y : {m : M // g m = 1}} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi))
    (h : Φ.map y.1 t ∈ Φ.V) :
    (flowPoint Φ y t).1 = (Φ.map y.1 t, t) := by
  classical
  have h' : (Φ.map y.1 t, t) ∈ cutSet g := by
    refine ⟨?_, ht⟩
    rw [Φ.angle_forward ht h, y.2, one_mul]
  rw [flowPoint, dite_eq_left h']

def flowSource : Set (total hg) :=
  {w | (w : Cut g).1.1 ∈ Φ.V ∧ retract hg Φ y₀ w ∈ χ.source ∧
    ε.coord (w : Cut g).1.2 < 2 * Real.pi}

def flowTarget : Set (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) :=
  {v | v.1 ∈ χ.target ∧ v.2.1 0 < 2 * Real.pi ∧
    Φ.map (χ.symm v.1 : {m : M // g m = 1}).1 (ε.time (v.2.1 0)) ∈ Φ.V}

def flowToY (w : total hg) : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) :=
  (cobordismModel (k + 1)).symm
    (manifoldModel (k + 1) (χ (retract hg Φ y₀ w)),
      EuclideanSpace.single 0 (ε.coord (w : Cut g).1.2))

def flowInv (v : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) : total hg :=
  flowPoint Φ (χ.symm v.1) (ε.time (v.2.1 0))

include hε in
theorem model_flowToY (w : total hg) :
    cobordismModel (k + 1) (flowToY hg Φ χ ε y₀ w) =
      (manifoldModel (k + 1) (χ (retract hg Φ y₀ w)),
        EuclideanSpace.single 0 (ε.coord (w : Cut g).1.2)) := by
  refine (cobordismModel (k + 1)).right_inv ((cobordismModel_range_iff _).2 ⟨?_, ?_⟩)
  · exact (χ (retract hg Φ y₀ w)).2 0 rfl
  · change 0 ≤ (EuclideanSpace.single (0 : Fin 1) (ε.coord (w : Cut g).1.2)) 0
    rw [PiLp.single_eq_same]
    exact ε.coord_nonneg hε (w : Cut g).2.2

include hε in
theorem flowToY_snd (w : total hg) :
    (flowToY hg Φ χ ε y₀ w).2.1 0 = ε.coord (w : Cut g).1.2 := by
  have h := congrArg (fun p => p.2 0) (model_flowToY hg Φ χ ε hε y₀ w)
  change (flowToY hg Φ χ ε y₀ w).2.1 0 =
    (EuclideanSpace.single (0 : Fin 1) (ε.coord (w : Cut g).1.2)) 0 at h
  rwa [PiLp.single_eq_same] at h

include hε in
theorem flowToY_fst (w : total hg) :
    (flowToY hg Φ χ ε y₀ w).1 = χ (retract hg Φ y₀ w) := by
  have h := congrArg Prod.fst (model_flowToY hg Φ χ ε hε y₀ w)
  exact (manifoldModel (k + 1)).injective h

theorem flowTarget_data {v : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)}
    (hv : v ∈ flowTarget hg Φ χ ε) :
    ε.time (v.2.1 0) ∈ Icc (0 : ℝ) (2 * Real.pi) ∧
      (flowInv hg Φ χ ε v : Cut g).1 =
        (Φ.map (χ.symm v.1 : {m : M // g m = 1}).1 (ε.time (v.2.1 0)), ε.time (v.2.1 0)) := by
  have ht : ε.time (v.2.1 0) ∈ Icc (0 : ℝ) (2 * Real.pi) := ε.mem _ ⟨v.2.2, hv.2.1⟩
  exact ⟨ht, flowPoint_val Φ ht hv.2.2⟩

theorem continuousOn_retract :
    ContinuousOn (retract hg Φ y₀) {w : total hg | (w : Cut g).1.1 ∈ Φ.V} := by
  refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
  have hc : Continuous fun w : total hg => Φ.map (w : Cut g).1.1 (-(w : Cut g).1.2) :=
    Φ.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val).neg)
  exact hc.continuousOn.congr fun w hw => retract_val hg Φ y₀ hw

theorem isOpen_flowSource : IsOpen (flowSource hg Φ χ ε y₀) := by
  have h1 : IsOpen {w : total hg | (w : Cut g).1.1 ∈ Φ.V} :=
    Φ.isOpen_V.preimage (continuous_fst.comp continuous_subtype_val)
  have h2 := (continuousOn_retract hg Φ y₀).isOpen_inter_preimage h1 χ.open_source
  have h3 : IsOpen {w : total hg | ε.coord (w : Cut g).1.2 < 2 * Real.pi} :=
    isOpen_lt (ε.contDiff_coord.continuous.comp (continuous_snd.comp continuous_subtype_val))
      continuous_const
  have e : flowSource hg Φ χ ε y₀ = ({w : total hg | (w : Cut g).1.1 ∈ Φ.V} ∩
      retract hg Φ y₀ ⁻¹' χ.source) ∩
      {w : total hg | ε.coord (w : Cut g).1.2 < 2 * Real.pi} :=
    Set.ext fun w => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  exact h2.inter h3

theorem continuousOn_flowPointMap :
    ContinuousOn (fun v : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) =>
      Φ.map (χ.symm v.1 : {m : M // g m = 1}).1 (ε.time (v.2.1 0))) {v | v.1 ∈ χ.target} := by
  have h1 : ContinuousOn
      (fun v : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) =>
        (χ.symm v.1 : {m : M // g m = 1}).1) {v | v.1 ∈ χ.target} :=
    continuous_subtype_val.comp_continuousOn
      (χ.continuousOn_symm.comp continuous_fst.continuousOn fun _ h => h)
  have h2 : Continuous
      (fun v : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) =>
        ε.time (v.2.1 0)) :=
    ε.contDiff_time.continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
      (continuous_subtype_val.comp continuous_snd))
  exact Φ.continuous.comp_continuousOn (h1.prodMk h2.continuousOn)

theorem isOpen_flowTarget : IsOpen (flowTarget hg Φ χ ε) := by
  have h1 : IsOpen {v : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) |
      v.1 ∈ χ.target} := χ.open_target.preimage continuous_fst
  have h2 := (continuousOn_flowPointMap hg Φ χ ε).isOpen_inter_preimage h1 Φ.isOpen_V
  have h3 : IsOpen {v : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) |
      v.2.1 0 < 2 * Real.pi} :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const
  have e : flowTarget hg Φ χ ε =
      ({v : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) | v.1 ∈ χ.target} ∩
        (fun v => Φ.map (χ.symm v.1 : {m : M // g m = 1}).1 (ε.time (v.2.1 0))) ⁻¹' Φ.V) ∩
        {v | v.2.1 0 < 2 * Real.pi} :=
    Set.ext fun v => ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  rw [e]
  exact h2.inter h3

def flowChart : OpenPartialHomeomorph (total hg)
    (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) where
  toFun := flowToY hg Φ χ ε y₀
  invFun := flowInv hg Φ χ ε
  source := flowSource hg Φ χ ε y₀
  target := flowTarget hg Φ χ ε
  map_source' w hw := by
    refine ⟨?_, ?_, ?_⟩
    · rw [flowToY_fst hg Φ χ ε hε]
      exact χ.map_source hw.2.1
    · rw [flowToY_snd hg Φ χ ε hε]
      exact hw.2.2
    · rw [flowToY_fst hg Φ χ ε hε, flowToY_snd hg Φ χ ε hε, χ.left_inv hw.2.1,
        ε.time_coord, retract_val hg Φ y₀ hw.1, Φ.map_map_neg]
      exact hw.1
  map_target' v hv := by
    obtain ⟨ht, hval⟩ := flowTarget_data hg Φ χ ε hv
    have h1 : (flowInv hg Φ χ ε v : Cut g).1.1 ∈ Φ.V := by
      rw [hval]
      exact hv.2.2
    have h2 : retract hg Φ y₀ (flowInv hg Φ χ ε v) = χ.symm v.1 := by
      refine Subtype.ext ?_
      rw [retract_val hg Φ y₀ h1, hval, Φ.map_neg_map]
    refine ⟨h1, ?_, ?_⟩
    · rw [h2]
      exact χ.map_target hv.1
    · rw [hval]
      change ε.coord (ε.time (v.2.1 0)) < 2 * Real.pi
      rw [ε.coord_time]
      exact hv.2.1
  left_inv' w hw := by
    refine Subtype.ext ?_
    have h1 : χ.symm (flowToY hg Φ χ ε y₀ w).1 = retract hg Φ y₀ w := by
      rw [flowToY_fst hg Φ χ ε hε, χ.left_inv hw.2.1]
    have h2 : ε.time ((flowToY hg Φ χ ε y₀ w).2.1 0) = (w : Cut g).1.2 := by
      rw [flowToY_snd hg Φ χ ε hε, ε.time_coord]
    have h3 : Φ.map (retract hg Φ y₀ w : {m : M // g m = 1}).1 (w : Cut g).1.2 =
        (w : Cut g).1.1 := by
      rw [retract_val hg Φ y₀ hw.1, Φ.map_map_neg]
    change (flowPoint Φ (χ.symm (flowToY hg Φ χ ε y₀ w).1)
      (ε.time ((flowToY hg Φ χ ε y₀ w).2.1 0)) : Cut g).1 = (w : Cut g).1
    rw [h1, h2, flowPoint_val Φ (w : Cut g).2.2 (by rw [h3]; exact hw.1), h3]
  right_inv' v hv := by
    obtain ⟨ht, hval⟩ := flowTarget_data hg Φ χ ε hv
    have h1 : (flowInv hg Φ χ ε v : Cut g).1.1 ∈ Φ.V := by
      rw [hval]
      exact hv.2.2
    have h2 : retract hg Φ y₀ (flowInv hg Φ χ ε v) = χ.symm v.1 := by
      refine Subtype.ext ?_
      rw [retract_val hg Φ y₀ h1, hval, Φ.map_neg_map]
    have h3 : (flowToY hg Φ χ ε y₀ (flowInv hg Φ χ ε v)).1 = v.1 := by
      rw [flowToY_fst hg Φ χ ε hε, h2, χ.right_inv hv.1]
    have h4 : (flowToY hg Φ χ ε y₀ (flowInv hg Φ χ ε v)).2 = v.2 := by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [flowToY_snd hg Φ χ ε hε, hval]
      exact ε.coord_time _
    exact Prod.ext h3 h4
  open_source := isOpen_flowSource hg Φ χ ε y₀
  open_target := isOpen_flowTarget hg Φ χ ε
  continuousOn_toFun := by
    refine (cobordismModel (k + 1)).continuous_symm.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · refine (manifoldModel (k + 1)).continuous.comp_continuousOn (χ.continuousOn.comp
        ((continuousOn_retract hg Φ y₀).mono fun _ h => h.1) fun _ h => h.2.1)
    · have h : Continuous fun w : total hg =>
          EuclideanSpace.single (0 : Fin 1) (ε.coord (w : Cut g).1.2) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simpa using! ε.contDiff_coord.continuous.comp
          (continuous_snd.comp continuous_subtype_val)
      exact h.continuousOn
  continuousOn_invFun := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have h1 : ContinuousOn
        (fun v : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) =>
          (Φ.map (χ.symm v.1 : {m : M // g m = 1}).1 (ε.time (v.2.1 0)), ε.time (v.2.1 0)))
        (flowTarget hg Φ χ ε) := by
      refine ((continuousOn_flowPointMap hg Φ χ ε).mono fun _ h => h.1).prodMk ?_
      exact (ε.contDiff_time.continuous.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
          (continuous_subtype_val.comp continuous_snd))).continuousOn
    exact h1.congr fun v hv => (flowTarget_data hg Φ χ ε hv).2

theorem contMDiffAt_retract {w : total hg} (hw : (w : Cut g).1.1 ∈ Φ.V) :
    ContMDiffAt (cobordismModel (k + 1)) (manifoldModel (k + 1)) ∞
      (show total hg → fibre hg from retract hg Φ y₀) w := by
  have h1 : IsOpen {w : total hg | (w : Cut g).1.1 ∈ Φ.V} :=
    Φ.isOpen_V.preimage (continuous_fst.comp continuous_subtype_val)
  refine contMDiffAt_into_fibre hg
    ((continuousOn_retract hg Φ y₀).continuousAt (h1.mem_nhds hw)) ?_
  have h2 : ContMDiff (cobordismModel (k + 1)) (manifoldModel (k + 2)) ∞
      fun w : total hg => Φ.map (w : Cut g).1.1 (-(w : Cut g).1.2) :=
    Φ.contMDiff.comp ((contMDiff_total_fst hg).prodMk (contMDiff_total_snd hg).neg)
  refine h2.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [h1.mem_nhds hw] with y hy using retract_val hg Φ y₀ hy

theorem flowChart_mem_maximalAtlas
    (hχ : χ ∈ IsManifold.maximalAtlas (manifoldModel (k + 1)) ∞ (fibre hg)) :
    flowChart hg Φ χ ε hε y₀ ∈
      IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ (total hg) := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · intro w hw
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hV : (w : Cut g).1.1 ∈ Φ.V := hw.1
    have h1 : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
        (fun y => manifoldModel (k + 1) (χ (retract hg Φ y₀ y))) w :=
      ((χ.contMDiffOn_extend hχ).contMDiffAt (χ.open_source.mem_nhds hw.2.1)).comp w
        (contMDiffAt_retract hg Φ y₀ hV)
    have h2 : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (fun y : total hg => EuclideanSpace.single (0 : Fin 1) (ε.coord (y : Cut g).1.2)) w := by
      have h3 : ContDiff ℝ ∞ fun t : ℝ => EuclideanSpace.single (0 : Fin 1) (ε.coord t) := by
        refine contDiff_euclidean.2 fun i => ?_
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simpa using ε.contDiff_coord
      exact h3.contMDiff.contMDiffAt.comp w (contMDiff_total_snd hg w)
    have h3 : ContMDiffAt (cobordismModel (k + 1))
        𝓘(ℝ, (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞
        (fun y => (manifoldModel (k + 1) (χ (retract hg Φ y₀ y)),
          EuclideanSpace.single (0 : Fin 1) (ε.coord (y : Cut g).1.2))) w := h1.prodMk_space h2
    have hr (y : total hg) : (manifoldModel (k + 1) (χ (retract hg Φ y₀ y)),
        EuclideanSpace.single (0 : Fin 1) (ε.coord (y : Cut g).1.2)) ∈
        range (cobordismModel (k + 1)) := by
      rw [← model_flowToY hg Φ χ ε hε y₀ y]
      exact mem_range_self _
    exact (((cobordismModel (k + 1)).contMDiffOn_symm (n := ∞) _ (hr w)).comp w (s := univ)
      h3.contMDiffWithinAt fun y _ => hr y).contMDiffAt univ_mem
  · intro v hv
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hv' : v ∈ flowTarget hg Φ χ ε := hv
    refine contMDiffAt_into_total hg
      ((flowChart hg Φ χ ε hε y₀).continuousAt_symm hv) ?_
    have h1 : ContMDiffAt (cobordismModel (k + 1)) (manifoldModel (k + 1)) ∞
        (fun v : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) => χ.symm v.1) v :=
      by
        have h_fst : ContMDiffAt (cobordismModel (k + 1)) (manifoldModel (k + 1)) ∞
            (fun v : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) => v.1) v := by
          have h := (((manifoldModel (k + 1)).contMDiffOn_symm (n := ∞) _
            (mem_range_self v.1)).comp v (s := univ)
            ((contDiff_fst.contMDiff.comp
              ((cobordismModel (k + 1)).contMDiff (n := ∞))) v).contMDiffWithinAt
            fun y _ => mem_range_self y.1).contMDiffAt univ_mem
          exact h.congr_of_eventuallyEq
            (Eventually.of_forall fun y => ((manifoldModel (k + 1)).left_inv y.1).symm)
        exact ((contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffAt
          (χ.open_target.mem_nhds hv'.1)).comp v h_fst
    have h2 : ContMDiffAt (cobordismModel (k + 1)) (manifoldModel (k + 2)) ∞
        (fun v : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) =>
          (χ.symm v.1 : {m : M // g m = 1}).1) v :=
      (contMDiff_fibre_val hg).contMDiffAt.comp v h1
    have h3 : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞
        (fun v : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) =>
          ε.time (v.2.1 0)) v := by
      exact (((ε.contDiff_time.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).comp contDiff_snd).contMDiff.comp
          ((cobordismModel (k + 1)).contMDiff (n := ∞))).contMDiffAt
    refine (Φ.contMDiff.contMDiffAt.comp v (h2.prodMk h3)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_flowTarget hg Φ χ ε).mem_nhds hv'] with y hy
    exact congrArg Prod.fst (flowTarget_data hg Φ χ ε hy).2

end FlowChart

end Novikov.Fibering.ChapterVI
