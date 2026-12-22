module

public import Novikov.HomotopySphere.OddSurgery.Parity.Duality
public import Novikov.HomotopySphere.EvenSurgery.Hurewicz
public import Novikov.WallSurgery.Normal.Trace
public import Novikov.IntegralEuclideanLocalHomology
public import OAI.Topology.HomologySphere.HomotopyEquivalence

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace OAI.Topology.SingularHomology
open OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.WallSurgery.Normal
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.OddSurgery.Parity

universe u v

section Homology

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def homologyEquivOfHomotopy (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Homology ℚ X n ≃ₗ[ℚ] Homology ℚ Y n :=
  LinearEquiv.ofLinearMap (Homology.map ℚ e.toFun n) (Homology.map ℚ e.invFun n)
    (by rw [← Homology.map_comp, Homology.map_eq_of_homotopic ℚ e.right_inv, Homology.map_id])
    (by rw [← Homology.map_comp, Homology.map_eq_of_homotopic ℚ e.left_inv, Homology.map_id])

lemma pathConnectedSpace_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y)
    [PathConnectedSpace Y] : PathConnectedSpace X := by
  obtain ⟨H⟩ := e.left_inv
  have back (x : X) : Joined (e.invFun (e.toFun x)) x :=
    ⟨⟨⟨fun t => H (t, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.apply_zero x, H.apply_one x⟩⟩
  refine ⟨(PathConnectedSpace.nonempty (X := Y)).map e.invFun, fun x y => ?_⟩
  exact (back x).symm.trans (((PathConnectedSpace.joined (e.toFun x) (e.toFun y)).map
    e.invFun.continuous).trans (back y))

lemma bijective_projection (A : Set X) (m : ℕ) [Subsingleton (Homology ℚ A (m + 1))]
    [Subsingleton (Homology ℚ A m)] :
    Bijective ((supportedComplex ℚ A).projection.homologyMap (m + 1)) := by
  have h1 : Subsingleton ((supportedComplex ℚ A).complex.Homology (m + 1)) :=
    (Relative.subspaceEquiv ℚ A (m + 1)).symm.injective.subsingleton
  have h0 : Subsingleton ((supportedComplex ℚ A).complex.Homology m) :=
    (Relative.subspaceEquiv ℚ A m).symm.injective.subsingleton
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := ((supportedComplex ℚ A).shortExact.exact_middle (m + 1) x).1 hx
    rw [Subsingleton.elim a 0, map_zero]
  · exact ((supportedComplex ℚ A).shortExact.exact_right m z).1 (Subsingleton.elim _ _)

lemma subsingleton_homology_of_cover {P Q : Set X} (hP : IsOpen P) (hQ : IsOpen Q)
    (hc : P ∪ Q = univ) (m : ℕ) [Subsingleton (Homology ℚ P (m + 1))]
    [Subsingleton (Homology ℚ Q (m + 1))] [Subsingleton (Homology ℚ (P ∩ Q : Set X) m)] :
    Subsingleton (Homology ℚ X (m + 1)) := by
  let f : C(Q, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf : IsOpenEmbedding f := hQ.isOpenEmbedding_subtypeVal
  have hcover : range f ∪ P = univ := by
    rw [show range f = Q from Subtype.range_val, union_comm, hc]
  let e : (f ⁻¹' P : Set Q) ≃ₜ (P ∩ Q : Set X) :=
    { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have : Subsingleton (Homology ℚ (f ⁻¹' P : Set Q) m) :=
    (homologyEquivOfHomotopy e.toHomotopyEquiv m).injective.subsingleton
  have := subsingleton_relative (f ⁻¹' P) m
  have : Subsingleton (Relative.Homology ℚ P (m + 1)) :=
    (Relative.excision ℚ f hP hf hcover (m + 1)).2.subsingleton
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨a, ha⟩ := ((supportedComplex ℚ P).shortExact.exact_middle (m + 1) z).1
    (Subsingleton.elim _ _)
  have : Subsingleton ((supportedComplex ℚ P).complex.Homology (m + 1)) :=
    (Relative.subspaceEquiv ℚ P (m + 1)).symm.injective.subsingleton
  rw [← ha, Subsingleton.elim a 0, map_zero]

end Homology

section Cell

variable {n q m : ℕ} {X Y : CompactManifold.{u} (cobordismModel n)}
  {T : AttachingTube X q (m + 1)} (h : HandleAttachment T Y)

abbrev HandleCell (q m : ℕ) :=
  openUnitBall q × closedBall (0 : EuclideanSpace ℝ (Fin m)) 1

def lowCells (q m : ℕ) : Set (HandleCell q m) := {p | ‖p.2.1‖ < 1}

def highCells (q m : ℕ) : Set (HandleCell q m) := {p | 1 / 2 < ‖p.2.1‖}

lemma isOpen_lowCells (q m : ℕ) : IsOpen (lowCells q m) :=
  isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const

lemma isOpen_highCells (q m : ℕ) : IsOpen (highCells q m) :=
  isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))

def lowHomeomorph (q m : ℕ) : lowCells q m ≃ₜ openUnitBall q × openUnitBall m where
  toFun p := (p.1.1, ⟨p.1.2.1, mem_ball_zero_iff.2 p.2⟩)
  invFun d := ⟨(d.1, ⟨d.2.1, mem_closedBall_zero_iff.2 (norm_le_of_mem_openUnitBall d.2)⟩),
    mem_ball_zero_iff.1 d.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _

lemma norm_rimPoint_eq {m : ℕ} (c : handleCollar m) : ‖rimPoint c‖ = 1 - (c.1.2 : ℝ) := by
  rw [rimPoint, norm_smul, mem_sphere_zero_iff_norm.1 c.1.1.2, mul_one,
    Real.norm_of_nonneg (sub_nonneg.2 c.1.2.2.2)]

def highHomeomorph (q m : ℕ) : highCells q m ≃ₜ openUnitBall q × handleCollar m where
  toFun p := (p.1.1, ⟨(⟨‖p.1.2.1‖⁻¹ • p.1.2.1, by
      have h : 1 / 2 < ‖p.1.2.1‖ := p.2
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith)]⟩,
    ⟨1 - ‖p.1.2.1‖, sub_nonneg.2 (mem_closedBall_zero_iff.1 p.1.2.2),
      sub_le_self _ (norm_nonneg _)⟩), by
    have h : 1 / 2 < ‖p.1.2.1‖ := p.2
    change 1 - ‖p.1.2.1‖ < 1 / 2
    linarith⟩)
  invFun d := ⟨(d.1, ⟨rimPoint d.2, mem_closedBall_zero_iff.2 (norm_rimPoint_le d.2)⟩), by
    have h : (d.2.1.2 : ℝ) < 1 / 2 := d.2.2
    change 1 / 2 < ‖rimPoint d.2‖
    rw [norm_rimPoint_eq]
    linarith⟩
  left_inv p := by
    have h : 1 / 2 < ‖p.1.2.1‖ := p.2
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    change (1 - (1 - ‖p.1.2.1‖)) • (‖p.1.2.1‖⁻¹ • p.1.2.1) = p.1.2.1
    rw [sub_sub_cancel, smul_inv_smul₀ (by linarith)]
  right_inv d := by
    have h : (d.2.1.2 : ℝ) < 1 / 2 := d.2.2
    have hn := norm_rimPoint_eq d.2
    have h0 : (1 - (d.2.1.2 : ℝ)) ≠ 0 := by linarith
    refine Prod.ext rfl (Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · change ‖rimPoint d.2‖⁻¹ • rimPoint d.2 = d.2.1.1.1
      rw [hn, rimPoint, inv_smul_smul₀ h0]
    · change 1 - ‖rimPoint d.2‖ = d.2.1.2
      rw [hn, sub_sub_cancel]
  continuous_toFun := by
    have hz : Continuous fun p : highCells q m => p.1.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk
      (Continuous.prodMk (Continuous.subtype_mk ((hz.norm.inv₀ fun p => ?_).smul hz) _)
        (Continuous.subtype_mk (continuous_const.sub hz.norm) _)) _)
    have h : 1 / 2 < ‖p.1.2.1‖ := p.2
    exact (lt_trans (by norm_num) h).ne'
  continuous_invFun := by
    refine (continuous_fst.prodMk (Continuous.subtype_mk ?_ _)).subtype_mk _
    exact (continuous_const.sub (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).smul
      (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))

open Classical in
def cellMap (p : HandleCell q (m + 1)) : Y :=
  if hp : ‖p.2.1‖ ≤ 3 / 4 then
    h.disc (lowHomeomorph q (m + 1) ⟨p, hp.trans_lt (by norm_num)⟩)
  else
    h.rim (highHomeomorph q (m + 1) ⟨p, lt_trans (by norm_num) (not_le.1 hp)⟩)

lemma disc_eq_rim_high (p : HandleCell q (m + 1)) (h₁ : ‖p.2.1‖ < 1) (h₂ : 1 / 2 < ‖p.2.1‖) :
    h.disc (lowHomeomorph q (m + 1) ⟨p, h₁⟩) =
      h.rim (highHomeomorph q (m + 1) ⟨p, h₂⟩) := by
  refine (h.disc_eq_rim _ _ _ _).2 ⟨rfl, ?_⟩
  have e := (highHomeomorph q (m + 1)).symm_apply_apply ⟨p, h₂⟩
  exact (congrArg (fun a : highCells q (m + 1) => a.1.2.1) e).symm

lemma cellMap_low (p : lowCells q (m + 1)) :
    cellMap h p.1 = h.disc (lowHomeomorph q (m + 1) p) := by
  unfold cellMap
  by_cases hp : ‖p.1.2.1‖ ≤ 3 / 4
  · rw [dite_eq_left hp]
  · rw [dite_eq_right hp]
    exact (disc_eq_rim_high h p.1 p.2 (lt_trans (by norm_num) (not_le.1 hp))).symm

lemma cellMap_high (p : highCells q (m + 1)) :
    cellMap h p.1 = h.rim (highHomeomorph q (m + 1) p) := by
  unfold cellMap
  by_cases hp : ‖p.1.2.1‖ ≤ 3 / 4
  · rw [dite_eq_left hp]
    exact disc_eq_rim_high h p.1 (hp.trans_lt (by norm_num)) p.2
  · rw [dite_eq_right hp]

lemma injective_cellMap : Injective (cellMap h) := by
  have low (a b : HandleCell q (m + 1)) (ha : ‖a.2.1‖ < 1) (hb : ‖b.2.1‖ < 1)
      (e : cellMap h a = cellMap h b) : a = b := by
    rw [cellMap_low h ⟨a, ha⟩, cellMap_low h ⟨b, hb⟩] at e
    exact congrArg Subtype.val ((lowHomeomorph q (m + 1)).injective
      (h.disc_isSmoothOpenEmbedding.isOpenEmbedding.injective e))
  have high (a b : HandleCell q (m + 1)) (ha : 1 / 2 < ‖a.2.1‖) (hb : 1 / 2 < ‖b.2.1‖)
      (e : cellMap h a = cellMap h b) : a = b := by
    rw [cellMap_high h ⟨a, ha⟩, cellMap_high h ⟨b, hb⟩] at e
    exact congrArg Subtype.val ((highHomeomorph q (m + 1)).injective
      (h.rim_isSmoothOpenEmbedding.isOpenEmbedding.injective e))
  have mixed (a b : HandleCell q (m + 1)) (ha : ‖a.2.1‖ ≤ 1 / 2) (hb : 1 / 2 < ‖b.2.1‖)
      (e : cellMap h a = cellMap h b) : False := by
    have ha1 : ‖a.2.1‖ < 1 := ha.trans_lt (by norm_num)
    rw [cellMap_low h ⟨a, ha1⟩, cellMap_high h ⟨b, hb⟩] at e
    have hz := ((h.disc_eq_rim _ _ _ _).1 e).2
    have e' := (highHomeomorph q (m + 1)).symm_apply_apply ⟨b, hb⟩
    have hb' : a.2.1 = b.2.1 :=
      hz.trans (congrArg (fun c : highCells q (m + 1) => c.1.2.1) e')
    rw [hb'] at ha
    exact absurd ha (not_le.2 hb)
  intro a b e
  rcases le_or_gt ‖a.2.1‖ (1 / 2) with ha | ha <;>
    rcases le_or_gt ‖b.2.1‖ (1 / 2) with hb | hb
  · exact low a b (ha.trans_lt (by norm_num)) (hb.trans_lt (by norm_num)) e
  · exact (mixed a b ha hb e).elim
  · exact (mixed b a hb ha e.symm).elim
  · exact high a b ha hb e

lemma isOpenEmbedding_cellMap : IsOpenEmbedding (cellMap h) := by
  have hlow : (lowCells q (m + 1)).domRestrict (cellMap h) =
      h.disc ∘ lowHomeomorph q (m + 1) := funext (cellMap_low h)
  have hhigh : (highCells q (m + 1)).domRestrict (cellMap h) =
      h.rim ∘ highHomeomorph q (m + 1) := funext (cellMap_high h)
  have olow : IsOpenEmbedding ((lowCells q (m + 1)).domRestrict (cellMap h)) :=
    hlow ▸ h.disc_isSmoothOpenEmbedding.isOpenEmbedding.comp
      (lowHomeomorph q (m + 1)).isOpenEmbedding
  have ohigh : IsOpenEmbedding ((highCells q (m + 1)).domRestrict (cellMap h)) :=
    hhigh ▸ h.rim_isSmoothOpenEmbedding.isOpenEmbedding.comp
      (highHomeomorph q (m + 1)).isOpenEmbedding
  have hcov (p : HandleCell q (m + 1)) : p ∈ lowCells q (m + 1) ∨ p ∈ highCells q (m + 1) := by
    by_cases hp : ‖p.2.1‖ < 1
    · exact Or.inl hp
    · exact Or.inr (lt_of_lt_of_le (by norm_num) (not_lt.1 hp))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (injective_cellMap h) fun O hO => ?_
  · refine continuous_iff_continuousAt.2 fun p => ?_
    rcases hcov p with hp | hp
    · exact (continuousOn_iff_continuous_domRestrict.2 olow.continuous).continuousAt
        ((isOpen_lowCells q (m + 1)).mem_nhds hp)
    · exact (continuousOn_iff_continuous_domRestrict.2 ohigh.continuous).continuousAt
        ((isOpen_highCells q (m + 1)).mem_nhds hp)
  · have e : cellMap h '' O = (lowCells q (m + 1)).domRestrict (cellMap h) ''
        (Subtype.val ⁻¹' O) ∪ (highCells q (m + 1)).domRestrict (cellMap h) ''
        (Subtype.val ⁻¹' O) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases hcov p with hc | hc
        · exact Or.inl ⟨⟨p, hc⟩, hp, rfl⟩
        · exact Or.inr ⟨⟨p, hc⟩, hp, rfl⟩
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> exact ⟨p.1, hp, rfl⟩
    rw [e]
    exact (olow.isOpenMap _ (hO.preimage continuous_subtype_val)).union
      (ohigh.isOpenMap _ (hO.preimage continuous_subtype_val))

lemma range_disc_subset : range h.disc ⊆ range (cellMap h) := by
  rintro _ ⟨d, rfl⟩
  refine ⟨((lowHomeomorph q (m + 1)).symm d).1, ?_⟩
  rw [cellMap_low h, Homeomorph.apply_symm_apply]

lemma range_rim_subset : range h.rim ⊆ range (cellMap h) := by
  rintro _ ⟨d, rfl⟩
  refine ⟨((highHomeomorph q (m + 1)).symm d).1, ?_⟩
  rw [cellMap_high h, Homeomorph.apply_symm_apply]

lemma range_old_union_range_cellMap : range h.old ∪ range (cellMap h) = univ := by
  refine eq_univ_of_forall fun y => ?_
  have hy : y ∈ range h.old ∪ range h.disc ∪ range h.rim := h.covers ▸ mem_univ y
  rcases hy with (hy | hy) | hy
  · exact Or.inl hy
  · exact Or.inr (range_disc_subset h hy)
  · exact Or.inr (range_rim_subset h hy)

lemma handlePoint_congr {j : ℕ} (r : ℝ) (hr : 0 ≤ r) {z w : EuclideanSpace ℝ (Fin j)}
    (e : z = w) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    handlePoint r hr z hz = handlePoint r hr w hw := by
  subst e
  rfl

lemma handlePoint_notMem_core (s : HandleSphere q) (r : ℝ) (hr : 0 ≤ r) (hr0 : r ≠ 0)
    (z : EuclideanSpace ℝ (Fin (m + 1))) (hz : ‖z‖ ≤ 1) :
    T.toFun (s, handlePoint r hr z hz) ∈ T.complement := by
  rintro ⟨a, ha⟩
  have e := congrArg Prod.snd (T.isSmoothOpenEmbedding.isOpenEmbedding.injective ha)
  have h0 : radius (halfSpaceOrigin (m + 1 + 1)) = 0 := by
    change ‖(0 : EuclideanSpace ℝ (Fin (m + 2)))‖ = 0
    exact norm_zero
  have h1 := congrArg radius e
  rw [h0, radius_handlePoint] at h1
  exact hr0 h1.symm

lemma cellMap_mem_range_old (p : HandleCell q (m + 1)) :
    cellMap h p ∈ range h.old ↔ (p.1 : EuclideanSpace ℝ (Fin q)) ≠ 0 := by
  constructor
  · rintro ⟨a, ha⟩
    by_cases hp : ‖p.2.1‖ < 1
    · rw [cellMap_low h ⟨p, hp⟩] at ha
      exact ((h.old_eq_disc _ _ _).1 ha).1
    · rw [cellMap_high h ⟨p, lt_of_lt_of_le (by norm_num) (not_lt.1 hp)⟩] at ha
      exact ((h.old_eq_rim _ _ _).1 ha).1
  · intro hx
    set x : EuclideanSpace ℝ (Fin q) := (p.1 : EuclideanSpace ℝ (Fin q)) with hxdef
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    let s : HandleSphere q := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
    have hs : x = ‖x‖ • (s : EuclideanSpace ℝ (Fin q)) := (smul_inv_smul₀ hn x).symm
    have hz : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    let a : T.complement := ⟨_, handlePoint_notMem_core (T := T) s ‖x‖ (norm_nonneg _) hn p.2.1 hz⟩
    refine ⟨a, ?_⟩
    by_cases hp : ‖p.2.1‖ < 1
    · rw [cellMap_low h ⟨p, hp⟩]
      exact (h.old_eq_disc _ _ _).2 ⟨hx, s, hs, rfl⟩
    · have hp' : 1 / 2 < ‖p.2.1‖ := lt_of_lt_of_le (by norm_num) (not_lt.1 hp)
      rw [cellMap_high h ⟨p, hp'⟩]
      have e := (highHomeomorph q (m + 1)).symm_apply_apply ⟨p, hp'⟩
      have hr : rimPoint (highHomeomorph q (m + 1) ⟨p, hp'⟩).2 = p.2.1 :=
        congrArg (fun c : highCells q (m + 1) => c.1.2.1) e
      refine (h.old_eq_rim _ _ _).2 ⟨hx, s, hs, ?_⟩
      exact congrArg (fun w => T.toFun (s, w)) (handlePoint_congr ‖x‖ (norm_nonneg _) hr.symm _ _)

end Cell

section Punctured

variable (q m : ℕ)

def puncturedCells : Set (HandleCell q m) := {p | (p.1 : EuclideanSpace ℝ (Fin q)) ≠ 0}

lemma contractibleSpace_handleCell : ContractibleSpace (HandleCell q m) := by
  have : ContractibleSpace (openUnitBall q) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin q)) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  infer_instance

def puncturedCellsEquiv :
    ContinuousMap.HomotopyEquiv (puncturedCells q m) (puncturedSpace (Fin q → ℝ)) := by
  let x : puncturedCells q m → EuclideanSpace ℝ (Fin q) := fun p => p.1.1
  have hx : Continuous x :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  let w : puncturedSpace (Fin q → ℝ) → EuclideanSpace ℝ (Fin q) := fun v => WithLp.toLp 2 v.1
  have hw : Continuous w := (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
  have hw0 (v) : w v ≠ 0 := fun h => v.2 (congrArg WithLp.ofLp h)
  have hpos (a : EuclideanSpace ℝ (Fin q)) : (0 : ℝ) < 1 + ‖a‖ :=
    add_pos_of_pos_of_nonneg one_pos (norm_nonneg a)
  have hball (a : EuclideanSpace ℝ (Fin q)) : (1 + ‖a‖)⁻¹ • a ∈ openUnitBall q := by
    refine mem_ball_zero_iff.2 ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hpos a).le, inv_mul_lt_one₀ (hpos a)]
    linarith
  have hsc (t : I) (a : EuclideanSpace ℝ (Fin q)) :
      0 < (t : ℝ) + (1 - (t : ℝ)) * (1 + ‖a‖)⁻¹ ∧
        (t : ℝ) + (1 - (t : ℝ)) * (1 + ‖a‖)⁻¹ ≤ 1 := by
    have h0 := t.2.1
    have h1 := t.2.2
    have hi : 0 < (1 + ‖a‖)⁻¹ := inv_pos.2 (hpos a)
    have hi1 : (1 + ‖a‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg a))
    constructor
    · rcases eq_or_lt_of_le h0 with h | h
      · rw [← h, sub_zero, one_mul, zero_add]
        exact hi
      · exact add_pos_of_pos_of_nonneg h (mul_nonneg (by linarith) hi.le)
    · have := mul_le_mul_of_nonneg_left hi1 (show 0 ≤ 1 - (t : ℝ) by linarith)
      linarith
  let f : C(puncturedCells q m, puncturedSpace (Fin q → ℝ)) :=
    ⟨fun p => ⟨WithLp.ofLp (x p), fun h => p.2 (WithLp.ofLp_injective 2 h)⟩,
      ((PiLp.continuous_ofLp 2 _).comp hx).subtype_mk _⟩
  let g : C(puncturedSpace (Fin q → ℝ), puncturedCells q m) :=
    ⟨fun v => ⟨(⟨_, hball (w v)⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        smul_ne_zero (inv_ne_zero (hpos (w v)).ne') (hw0 v)⟩,
      (((((continuous_const.add hw.norm).inv₀ fun v => (hpos (w v)).ne').smul hw).subtype_mk
        _).prodMk continuous_const).subtype_mk _⟩
  have hmem (t : I) (p : puncturedCells q m) :
      ((t : ℝ) + (1 - (t : ℝ)) * (1 + ‖x p‖)⁻¹) • x p ∈ openUnitBall q := by
    refine mem_ball_zero_iff.2 ?_
    rw [norm_smul, Real.norm_of_nonneg (hsc t (x p)).1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hsc t (x p)).2).trans_lt
      (mem_ball_zero_iff.1 p.1.1.2)
  have hmem' (t : I) (p : puncturedCells q m) :
      (t : ℝ) • p.1.2.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    refine mem_closedBall_zero_iff.2 ?_
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (mem_closedBall_zero_iff.1 p.1.2.2)
  have left : (g.comp f).Homotopic (ContinuousMap.id _) := by
    refine ⟨{ toFun := fun z => ⟨(⟨_, hmem z.1 z.2⟩, ⟨_, hmem' z.1 z.2⟩),
                smul_ne_zero (hsc z.1 (x z.2)).1.ne' z.2.2⟩
              continuous_toFun := ?_
              map_zero_left := fun p => ?_
              map_one_left := fun p => ?_ }⟩
    · have ht : Continuous fun z : I × puncturedCells q m => (z.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have hx' : Continuous fun z : I × puncturedCells q m => x z.2 := hx.comp continuous_snd
      have hi : Continuous fun z : I × puncturedCells q m => (1 + ‖x z.2‖)⁻¹ :=
        (continuous_const.add hx'.norm).inv₀ fun z => (hpos (x z.2)).ne'
      have hz : Continuous fun z : I × puncturedCells q m => z.2.1.2.1 :=
        continuous_subtype_val.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_snd))
      exact Continuous.subtype_mk (Continuous.prodMk
        (((ht.add ((continuous_const.sub ht).mul hi)).smul hx').subtype_mk _)
        ((ht.smul hz).subtype_mk _)) _
    · refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · change (((0 : I) : ℝ) + (1 - ((0 : I) : ℝ)) * (1 + ‖x p‖)⁻¹) • x p =
          (1 + ‖x p‖)⁻¹ • x p
        rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_add]
      · change ((0 : I) : ℝ) • p.1.2.1 = 0
        rw [Set.Icc.coe_zero, zero_smul]
    · refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · change (((1 : I) : ℝ) + (1 - ((1 : I) : ℝ)) * (1 + ‖x p‖)⁻¹) • x p = x p
        rw [Set.Icc.coe_one, sub_self, zero_mul, add_zero, one_smul]
      · change ((1 : I) : ℝ) • p.1.2.1 = p.1.2.1
        rw [Set.Icc.coe_one, one_smul]
  have right : (f.comp g).Homotopic (ContinuousMap.id _) := by
    refine ⟨{ toFun := fun z => ⟨((z.1 : ℝ) + (1 - (z.1 : ℝ)) * (1 + ‖w z.2‖)⁻¹) • z.2.1,
                smul_ne_zero (hsc z.1 (w z.2)).1.ne' z.2.2⟩
              continuous_toFun := ?_
              map_zero_left := fun v => ?_
              map_one_left := fun v => ?_ }⟩
    · have ht : Continuous fun z : I × puncturedSpace (Fin q → ℝ) => (z.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have hi : Continuous fun z : I × puncturedSpace (Fin q → ℝ) => (1 + ‖w z.2‖)⁻¹ :=
        (continuous_const.add (hw.comp continuous_snd).norm).inv₀ fun z => (hpos (w z.2)).ne'
      exact ((ht.add ((continuous_const.sub ht).mul hi)).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    · refine Subtype.ext ?_
      change (((0 : I) : ℝ) + (1 - ((0 : I) : ℝ)) * (1 + ‖w v‖)⁻¹) • v.1 = (1 + ‖w v‖)⁻¹ • v.1
      rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_add]
    · refine Subtype.ext ?_
      change (((1 : I) : ℝ) + (1 - ((1 : I) : ℝ)) * (1 + ‖w v‖)⁻¹) • v.1 = v.1
      rw [Set.Icc.coe_one, sub_self, zero_mul, add_zero, one_smul]
  exact { toFun := f, invFun := g, left_inv := left, right_inv := right }

lemma pathConnectedSpace_puncturedCells : PathConnectedSpace (puncturedCells (q + 2) m) := by
  have : PathConnectedSpace (puncturedSpace (Fin (q + 2) → ℝ)) := by
    refine isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_singleton_of_one_lt_rank ?_ (0 : Fin (q + 2) → ℝ))
    rw [← Module.finrank_eq_rank, Module.finrank_fin_fun]
    exact_mod_cast (by omega : 1 < q + 2)
  exact pathConnectedSpace_of_homotopyEquiv (puncturedCellsEquiv (q + 2) m)

end Punctured

section Trace

variable {k q m : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {T : SurgeryTube V q m} {s : Surgery T V'}
  {c : RelativeCobordism V V' B} (τ : SurgeryTrace T s c)

def complementEquiv (τ : SurgeryTrace T s c) :
    ContinuousMap.HomotopyEquiv τ.tube.complement V := by
  have h0 (x : V) : ((x, 0) : V × unitInterval) ∈ τ.tube.complement :=
    τ.mem_complement x 0 (by norm_num)
  let f : C(τ.tube.complement, V) :=
    ⟨fun a => (show V × unitInterval from a.1).1, continuous_fst.comp continuous_subtype_val⟩
  let g : C(V, τ.tube.complement) :=
    ⟨fun x => ⟨(x, 0), h0 x⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩
  have hmem (l : I) (a : τ.tube.complement) :
      (((show V × unitInterval from a.1).1, unitInterval.symm (unitInterval.symm l) *
        (show V × unitInterval from a.1).2) : V × unitInterval) ∈ τ.tube.complement := by
    rw [unitInterval.symm_symm]
    by_cases hl : (l : ℝ) = 1
    · have : l = 1 := Subtype.ext hl
      rw [this, one_mul]
      exact a.2
    · refine τ.mem_complement _ _ ?_
      change (l : ℝ) * ((show V × unitInterval from a.1).2 : ℝ) < 1
      exact (mul_le_of_le_one_right l.2.1 (show V × unitInterval from a.1).2.2.2).trans_lt
        (lt_of_le_of_ne l.2.2 hl)
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }
  · refine ⟨{ toFun := fun z => ⟨_, hmem z.1 z.2⟩
              continuous_toFun := ?_
              map_zero_left := fun a => ?_
              map_one_left := fun a => ?_ }⟩
    · have ha : Continuous fun z : I × τ.tube.complement =>
          (show V × unitInterval from z.2.1) :=
        (show Continuous fun a : τ.tube.complement => (show V × unitInterval from a.1) from
          continuous_subtype_val).comp continuous_snd
      have h : Continuous fun z : I × τ.tube.complement =>
          (((show V × unitInterval from z.2.1).1, unitInterval.symm (unitInterval.symm z.1) *
            (show V × unitInterval from z.2.1).2) : V × unitInterval) :=
        (continuous_fst.comp ha).prodMk
          ((unitInterval.continuous_symm.comp (unitInterval.continuous_symm.comp
            continuous_fst)).mul (continuous_snd.comp ha))
      exact IsInducing.subtypeVal.continuous_iff.2 h
    · refine Subtype.ext (Prod.ext rfl ?_)
      change unitInterval.symm (unitInterval.symm 0) * _ = 0
      rw [unitInterval.symm_symm, zero_mul]
    · refine Subtype.ext (Prod.ext rfl ?_)
      change unitInterval.symm (unitInterval.symm 1) * _ = _
      rw [unitInterval.symm_symm, one_mul]
      rfl
  · have e : f.comp g = ContinuousMap.id V := ContinuousMap.ext fun _ => rfl
    rw [e]

def oldEquiv {n q m : ℕ} {X Y : CompactManifold.{u} (cobordismModel n)}
    {T : AttachingTube X q m} (h : HandleAttachment T Y) : T.complement ≃ₜ range h.old :=
  h.old_isSmoothOpenEmbedding.isOpenEmbedding.isEmbedding.toHomeomorph

end Trace

section Conclusions

variable {m : ℕ} {V V' : CompactManifold.{u} (manifoldModel (2 * (m + 2) + 1))}
  {B : CompactManifold.{u} (closedModel (2 * (m + 2)))}
  {T : SurgeryTube V (m + 2 + 1) (m + 2)} {s : Surgery T V'}
  {c : RelativeCobordism V V' B} (τ : SurgeryTrace T s c)

include τ

theorem simplyConnectedSpace_trace [SimplyConnectedSpace V] : SimplyConnectedSpace c.total := by
  have : Nonempty c.total := (PathConnectedSpace.nonempty (X := V)).map c.lower
  have : Small.{0} c.total := EvenSurgery.small_of_secondCountable c.total
  let Z := Shrink.{0} c.total
  let : TopologicalSpace Z := TopologicalSpace.induced (equivShrink c.total).symm inferInstance
  let g : Z ≃ₜ c.total := (equivShrink c.total).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have hf := isOpenEmbedding_cellMap τ.handle
  let U : Set Z := g ⁻¹' range τ.handle.old
  let H : Set Z := g ⁻¹' range (cellMap τ.handle)
  have hU : IsOpen U :=
    τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range.preimage g.continuous
  have hH : IsOpen H := hf.isOpen_range.preimage g.continuous
  have hUH : U ∪ H = univ := by
    change g ⁻¹' _ ∪ g ⁻¹' _ = univ
    rw [← preimage_union, range_old_union_range_cellMap, preimage_univ]
  have : SimplyConnectedSpace (range τ.handle.old) :=
    ((oldEquiv τ.handle).symm.toHomotopyEquiv.trans (complementEquiv τ)).simplyConnectedSpace
  have : SimplyConnectedSpace U :=
    (g.sets (s := U) (t := range τ.handle.old) rfl).toHomotopyEquiv.simplyConnectedSpace
  have := contractibleSpace_handleCell (m + 2 + 1) (m + 2 + 1)
  have : SimplyConnectedSpace (range (cellMap τ.handle)) :=
    have : ContractibleSpace (range (cellMap τ.handle)) :=
      hf.isEmbedding.toHomeomorph.symm.contractibleSpace
    inferInstance
  have : SimplyConnectedSpace H :=
    (g.sets (s := H) (t := range (cellMap τ.handle)) rfl).toHomotopyEquiv.simplyConnectedSpace
  have : PathConnectedSpace (U ∩ H : Set Z) := by
    have := pathConnectedSpace_puncturedCells (m + 1) (m + 2 + 1)
    let φ : puncturedCells (m + 2 + 1) (m + 2 + 1) → (U ∩ H : Set Z) := fun p =>
      ⟨g.symm (cellMap τ.handle p.1), by
        change g (g.symm _) ∈ range τ.handle.old
        rw [g.apply_symm_apply]
        exact (cellMap_mem_range_old τ.handle p.1).2 p.2, by
        change g (g.symm _) ∈ range (cellMap τ.handle)
        rw [g.apply_symm_apply]
        exact mem_range_self _⟩
    have hφ : Continuous φ :=
      (g.symm.continuous.comp (hf.continuous.comp continuous_subtype_val)).subtype_mk _
    refine Surjective.pathConnectedSpace (f := φ) (fun z => ?_) hφ
    obtain ⟨p, hp⟩ := z.2.2
    have hp' : cellMap τ.handle p ∈ range τ.handle.old := by
      rw [hp]
      exact z.2.1
    refine ⟨⟨p, (cellMap_mem_range_old τ.handle p).1 hp'⟩, Subtype.ext ?_⟩
    change g.symm (cellMap τ.handle p) = z.1
    rw [hp, g.symm_apply_apply]
  have := OAI.Topology.HomologySphere.simplyConnected_union hU hH hUH
  exact g.symm.toHomotopyEquiv.simplyConnectedSpace

theorem exists_generator_homology_trace [Subsingleton (Homology ℚ V (m + 2))]
    [Subsingleton (Homology ℚ V (m + 2 + 1))] :
    ∃ x : Homology ℚ c.total (m + 2 + 1), x ≠ 0 ∧
      ∀ y : Homology ℚ c.total (m + 2 + 1), ∃ a : ℚ, y = a • x := by
  let U : Set c.total := range τ.handle.old
  have hU : IsOpen U := τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  let e : ContinuousMap.HomotopyEquiv U V :=
    (oldEquiv τ.handle).symm.toHomotopyEquiv.trans (complementEquiv τ)
  have : Subsingleton (Homology ℚ U (m + 2)) :=
    (homologyEquivOfHomotopy e (m + 2)).injective.subsingleton
  have : Subsingleton (Homology ℚ U (m + 2 + 1)) :=
    (homologyEquivOfHomotopy e (m + 2 + 1)).injective.subsingleton
  have hf := isOpenEmbedding_cellMap τ.handle
  let f : C(HandleCell (m + 2 + 1) (m + 2 + 1), c.total) := ⟨cellMap τ.handle, hf.continuous⟩
  have hcover : range f ∪ U = univ := by
    rw [union_comm]
    exact range_old_union_range_cellMap τ.handle
  have hpre : f ⁻¹' U = puncturedCells (m + 2 + 1) (m + 2 + 1) := by
    ext p
    exact cellMap_mem_range_old τ.handle p
  have := contractibleSpace_handleCell (m + 2 + 1) (m + 2 + 1)
  let e₁ := LinearEquiv.ofBijective _
    (bijective_projection U (m + 2))
  let e₂ := (Relative.inducedMap ℚ (f ⁻¹' U) U f fun _ h => h).homologyEquiv
    (Relative.excision ℚ f hU hf hcover) (m + 2 + 1)
  let e₃ := Relative.connectingEquiv ℚ (f ⁻¹' U) (m + 1)
  let e₄ := homologyEquivOfHomotopy
    ((Homeomorph.setCongr hpre).toHomotopyEquiv.trans
      (puncturedCellsEquiv (m + 2 + 1) (m + 2 + 1))) (m + 2)
  let e₅ := oaiPuncturedEuclideanTopEquiv ℚ (m + 1)
  let E : Homology ℚ c.total (m + 2 + 1) ≃ₗ[ℚ] ℚ :=
    e₁.trans (e₂.symm.trans (e₃.trans (e₄.trans e₅)))
  refine ⟨E.symm 1, fun h => ?_, fun y => ⟨E y, ?_⟩⟩
  · have := congrArg E h
    rw [E.apply_symm_apply, map_zero] at this
    exact one_ne_zero this
  · apply E.injective
    rw [map_smul, E.apply_symm_apply, smul_eq_mul, mul_one]

end Conclusions

section Boundary

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B)

abbrev cobordismBoundary : Set c.total := (cobordismModel (k + 1)).boundary c.total

lemma side_mem_boundary (p : B × unitInterval) : c.side p ∈ cobordismBoundary c := by
  rw [cobordismBoundary, c.boundary_total]
  exact Or.inl (Or.inr (mem_range_self p))

lemma isClosedEmbedding_side : IsClosedEmbedding c.side :=
  c.side_isSmoothEmbedding.isEmbedding.continuous.isClosedEmbedding
    c.side_isSmoothEmbedding.isEmbedding.injective

def endSet {X : Type u} (lo : X → c.total) (φ : I ≃ₜ I) : Set (cobordismBoundary c) :=
  {y | y.1 ∈ range lo ∨ ∃ b, ∃ t : I, (t : ℝ) < 2 / 3 ∧ c.side (b, φ t) = y.1}

def endSetEquiv {X : Type u} [TopologicalSpace X]
    (lo : X → c.total) (hlo : IsClosedEmbedding lo)
    (β : B → X) (hβ : Continuous β) (φ : I ≃ₜ I)
    (hside : ∀ b, c.side (b, φ 0) = lo (β b))
    (hmeet : ∀ p x, c.side p = lo x → p.2 = φ 0)
    (hrange : range lo ⊆ cobordismBoundary c) :
    ContinuousMap.HomotopyEquiv (endSet c lo φ) X := by
  set P := endSet c lo φ
  have hsidec := isClosedEmbedding_side c
  let J : Set I := {t | (t : ℝ) ≤ 2 / 3}
  have hJ : IsClosed J := isClosed_le continuous_subtype_val continuous_const
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ.isCompact
  let sg : B × J → c.total := fun p => c.side (p.1, φ p.2.1)
  have hsg : IsClosedEmbedding sg := by
    refine (hsidec.continuous.comp (continuous_fst.prodMk (φ.continuous.comp
      (continuous_subtype_val.comp continuous_snd)))).isClosedEmbedding fun a b h => ?_
    have e := hsidec.injective h
    exact Prod.ext (congrArg Prod.fst e :)
      (Subtype.ext (φ.injective (congrArg Prod.snd e)))
  let ι : P → c.total := fun y => y.1.1
  have hι : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  let F₁ : Set P := ι ⁻¹' range lo
  let F₂ : Set P := ι ⁻¹' range sg
  have hF₁ : IsClosed F₁ := hlo.isClosed_range.preimage hι
  have hF₂ : IsClosed F₂ := hsg.isClosed_range.preimage hι
  have hcov : F₁ ∪ F₂ = univ := by
    refine eq_univ_of_forall fun y => ?_
    rcases y.2 with h | ⟨b, t, ht, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨(b, ⟨t, ht.le⟩), h⟩
  have hφ0 : ((0 : I) : ℝ) < 2 / 3 := by norm_num
  let i : C(X, P) := ⟨fun x => ⟨⟨lo x, hrange (mem_range_self x)⟩, Or.inl (mem_range_self x)⟩,
    (hlo.continuous.subtype_mk _).subtype_mk _⟩
  have hstrict (y : P) (b : B) (t : J) (h : sg (b, t) = y.1.1) : (t.1 : ℝ) < 2 / 3 := by
    rcases y.2 with ⟨x, hx⟩ | ⟨b', t', ht', h'⟩
    · have h0 := hmeet (b, φ t.1) x (h.trans hx.symm)
      have : t.1 = 0 := φ.injective h0
      rw [this]
      exact hφ0
    · have e := hsidec.injective (h.trans h'.symm)
      have : t.1 = t' := φ.injective (congrArg Prod.snd e)
      rw [this]
      exact ht'
  let e₁ := hlo.isEmbedding.toHomeomorph
  let e₂ := hsg.isEmbedding.toHomeomorph
  let r₁ : F₁ → X := fun y => e₁.symm ⟨ι y.1, y.2⟩
  let r₂ : F₂ → B × J := fun y => e₂.symm ⟨ι y.1, y.2⟩
  have hr₁ (y : F₁) : lo (r₁ y) = ι y.1 :=
    congrArg Subtype.val (e₁.apply_symm_apply ⟨ι y.1, y.2⟩)
  have hr₂ (y : F₂) : sg (r₂ y) = ι y.1 :=
    congrArg Subtype.val (e₂.apply_symm_apply ⟨ι y.1, y.2⟩)
  have hr₁c : Continuous r₁ :=
    e₁.symm.continuous.comp ((hι.comp continuous_subtype_val).subtype_mk _)
  have hr₂c : Continuous r₂ :=
    e₂.symm.continuous.comp ((hι.comp continuous_subtype_val).subtype_mk _)
  have hagree (y : P) (h₁ : y ∈ F₁) (h₂ : y ∈ F₂) :
      (r₂ ⟨y, h₂⟩).2.1 = 0 ∧ β (r₂ ⟨y, h₂⟩).1 = r₁ ⟨y, h₁⟩ := by
    have h : c.side ((r₂ ⟨y, h₂⟩).1, φ (r₂ ⟨y, h₂⟩).2.1) = lo (r₁ ⟨y, h₁⟩) :=
      (hr₂ ⟨y, h₂⟩).trans (hr₁ ⟨y, h₁⟩).symm
    have h0 : (r₂ ⟨y, h₂⟩).2.1 = 0 := φ.injective (hmeet _ _ h)
    refine ⟨h0, hlo.injective ?_⟩
    rw [← hside, ← h0]
    exact h
  classical
  have hmem₂ (y : P) (h : y ∉ F₁) : y ∈ F₂ :=
    ((hcov ▸ mem_univ y : y ∈ F₁ ∪ F₂)).resolve_left h
  let ρ : P → X := fun y => if h : y ∈ F₁ then r₁ ⟨y, h⟩ else β (r₂ ⟨y, hmem₂ y h⟩).1
  have hρ₁ (y : P) (h : y ∈ F₁) : ρ y = r₁ ⟨y, h⟩ := dite_eq_left h
  have hρ₂ (y : P) (h : y ∈ F₂) : ρ y = β (r₂ ⟨y, h⟩).1 := by
    by_cases h₁ : y ∈ F₁
    · rw [hρ₁ y h₁]
      exact (hagree y h₁ h).2.symm
    · exact dite_eq_right h₁
  have hρc : Continuous ρ := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hF₁ hF₂
    · rw [continuousOn_iff_continuous_domRestrict]
      exact hr₁c.congr fun y => (hρ₁ y.1 y.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hβ.comp (continuous_fst.comp hr₂c)).congr fun y => (hρ₂ y.1 y.2).symm
  let r : C(P, X) := ⟨ρ, hρc⟩
  have hri (x : X) : ρ (i x) = x := by
    have h : i x ∈ F₁ := mem_range_self x
    rw [hρ₁ _ h]
    exact hlo.injective (hr₁ _)
  have hdef (l : I) (y : P) (h : y ∈ F₂) :
      (⟨c.side ((r₂ ⟨y, h⟩).1, φ (l * (r₂ ⟨y, h⟩).2.1)), side_mem_boundary c _⟩ :
        cobordismBoundary c) ∈ P := by
    refine Or.inr ⟨(r₂ ⟨y, h⟩).1, l * (r₂ ⟨y, h⟩).2.1, ?_, rfl⟩
    have ht := hstrict y _ _ (hr₂ ⟨y, h⟩)
    change (l : ℝ) * ((r₂ ⟨y, h⟩).2.1 : ℝ) < 2 / 3
    exact (mul_le_of_le_one_left (r₂ ⟨y, h⟩).2.1.2.1 l.2.2).trans_lt ht
  let κ : I × P → P := fun z => if h : z.2 ∈ F₁ then z.2
    else ⟨⟨c.side ((r₂ ⟨z.2, hmem₂ z.2 h⟩).1, φ (z.1 * (r₂ ⟨z.2, hmem₂ z.2 h⟩).2.1)),
      side_mem_boundary c _⟩, hdef z.1 z.2 (hmem₂ z.2 h)⟩
  have hκ₂ (z : I × P) (h : z.2 ∈ F₂) :
      (κ z).1.1 = c.side ((r₂ ⟨z.2, h⟩).1, φ (z.1 * (r₂ ⟨z.2, h⟩).2.1)) := by
    by_cases h₁ : z.2 ∈ F₁
    · rw [show κ z = z.2 from dite_eq_left h₁, (hagree z.2 h₁ h).1, mul_zero,
        ← (hagree z.2 h₁ h).1]
      exact (hr₂ ⟨z.2, h⟩).symm
    · rw [show κ z = _ from dite_eq_right h₁]
  have hκc : Continuous κ := by
    have hcov' : (Prod.snd ⁻¹' F₁ ∪ Prod.snd ⁻¹' F₂ : Set (I × P)) = univ := by
      rw [← preimage_union, hcov, preimage_univ]
    rw [← continuousOn_univ, ← hcov']
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hF₁.preimage continuous_snd)
      (hF₂.preimage continuous_snd)
    · exact continuous_snd.continuousOn.congr fun z hz => dite_eq_left hz
    · rw [continuousOn_iff_continuous_domRestrict]
      have hr : Continuous fun z : (Prod.snd ⁻¹' F₂ : Set (I × P)) => r₂ ⟨z.1.2, z.2⟩ :=
        hr₂c.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      have h : Continuous fun z : (Prod.snd ⁻¹' F₂ : Set (I × P)) =>
          c.side ((r₂ ⟨z.1.2, z.2⟩).1, φ (z.1.1 * (r₂ ⟨z.1.2, z.2⟩).2.1)) :=
        hsidec.continuous.comp ((continuous_fst.comp hr).prodMk (φ.continuous.comp
          ((continuous_fst.comp continuous_subtype_val).mul
            (continuous_subtype_val.comp (continuous_snd.comp hr)))))
      refine IsInducing.subtypeVal.continuous_iff.2 (IsInducing.subtypeVal.continuous_iff.2 ?_)
      exact h.congr fun z => (hκ₂ z.1 z.2).symm
  refine { toFun := r, invFun := i, left_inv := ?_, right_inv := ?_ }
  · refine ⟨{ toFun := κ, continuous_toFun := hκc, map_zero_left := fun y => ?_,
              map_one_left := fun y => ?_ }⟩
    · refine Subtype.ext (Subtype.ext ?_)
      change (κ (0, y)).1.1 = lo (ρ y)
      by_cases h₁ : y ∈ F₁
      · rw [show κ (0, y) = y from dite_eq_left h₁, hρ₁ y h₁]
        exact (hr₁ ⟨y, h₁⟩).symm
      · have h₂ := hmem₂ y h₁
        rw [hκ₂ (0, y) h₂, hρ₂ y h₂, zero_mul]
        exact hside _
    · refine Subtype.ext (Subtype.ext ?_)
      change (κ (1, y)).1.1 = y.1.1
      by_cases h₁ : y ∈ F₁
      · rw [show κ (1, y) = y from dite_eq_left h₁]
      · have h₂ := hmem₂ y h₁
        rw [hκ₂ (1, y) h₂, one_mul]
        exact hr₂ ⟨y, h₂⟩
  · have e : r.comp i = ContinuousMap.id X := ContinuousMap.ext hri
    rw [e]

theorem exists_cover_cobordismBoundary :
    ∃ P Q : Set (cobordismBoundary c), IsOpen P ∧ IsOpen Q ∧ P ∪ Q = univ ∧
      Nonempty (ContinuousMap.HomotopyEquiv P V) ∧ Nonempty (ContinuousMap.HomotopyEquiv Q V') ∧
      Nonempty (ContinuousMap.HomotopyEquiv (P ∩ Q : Set (cobordismBoundary c)) B) := by
  have hsidec := isClosedEmbedding_side c
  have hlower : IsClosedEmbedding c.lower :=
    c.lower_isSmoothEmbedding.isEmbedding.continuous.isClosedEmbedding
      c.lower_isSmoothEmbedding.isEmbedding.injective
  have hupper : IsClosedEmbedding c.upper :=
    c.upper_isSmoothEmbedding.isEmbedding.continuous.isClosedEmbedding
      c.upper_isSmoothEmbedding.isEmbedding.injective
  have rl : range c.lower ⊆ cobordismBoundary c := fun x hx => by
    rw [cobordismBoundary, c.boundary_total]
    exact Or.inl (Or.inl hx)
  have ru : range c.upper ⊆ cobordismBoundary c := fun x hx => by
    rw [cobordismBoundary, c.boundary_total]
    exact Or.inr hx
  let P := endSet c c.lower (Homeomorph.refl I)
  let Q := endSet c c.upper unitInterval.symmHomeomorph
  have hβ₀ : Continuous fun b => c.boundary₀ b :=
    c.boundary₀.isSmoothEmbedding.isEmbedding.continuous
  have hβ₁ : Continuous fun b => c.boundary₁ b :=
    c.boundary₁.isSmoothEmbedding.isEmbedding.continuous
  have eP : ContinuousMap.HomotopyEquiv P V :=
    endSetEquiv c c.lower hlower _ hβ₀ (Homeomorph.refl I) c.side_zero
      (fun p x h => c.eq_zero_of_side_mem_lower p ⟨x, h.symm⟩) rl
  have eQ : ContinuousMap.HomotopyEquiv Q V' := by
    have h0 : unitInterval.symmHomeomorph 0 = 1 := unitInterval.symm_zero
    exact endSetEquiv c c.upper hupper _ hβ₁ unitInterval.symmHomeomorph
      (fun b => by rw [h0]; exact c.side_one b)
      (fun p x h => by rw [h0]; exact c.eq_one_of_side_mem_upper p ⟨x, h.symm⟩) ru
  have hlu (x y) : c.lower x ≠ c.upper y := fun h =>
    disjoint_left.1 c.disjoint_lower_upper (mem_range_self x) ⟨y, h.symm⟩
  have hsl (b t x) (h : c.side (b, t) = c.lower x) : (t : ℝ) = 0 :=
    congrArg Subtype.val (c.eq_zero_of_side_mem_lower (b, t) ⟨x, h.symm⟩)
  have hsu (b t x) (h : c.side (b, t) = c.upper x) : (t : ℝ) = 1 :=
    congrArg Subtype.val (c.eq_one_of_side_mem_upper (b, t) ⟨x, h.symm⟩)
  have htotal (y : cobordismBoundary c) :
      (y.1 ∈ range c.lower ∨ y.1 ∈ range c.side) ∨ y.1 ∈ range c.upper := by
    have h : y.1 ∈ range c.lower ∪ range c.side ∪ range c.upper := c.boundary_total ▸ y.2
    exact h
  have hsymm (t : I) : ((unitInterval.symmHomeomorph t : I) : ℝ) = 1 - t := rfl
  have hPo : IsOpen P := by
    have e : Pᶜ = Subtype.val ⁻¹' (range c.upper ∪
        c.side '' {p | 2 / 3 ≤ (p.2 : ℝ)}) := by
      ext y
      constructor
      · intro hy
        rcases htotal y with (h | ⟨⟨b, t⟩, h⟩) | h
        · exact absurd (Or.inl h) hy
        · refine Or.inr ⟨(b, t), not_lt.1 fun ht => hy (Or.inr ⟨b, t, ht, h⟩), h⟩
        · exact Or.inl h
      · rintro (⟨x, hx⟩ | ⟨⟨b, t⟩, ht, h⟩) (⟨z, hz⟩ | ⟨b', t', ht', h'⟩)
        · exact hlu z x (hz.trans hx.symm)
        · have := hsu b' t' x (h'.trans hx.symm)
          linarith
        · have h0 := hsl b t z (h.trans hz.symm)
          change 2 / 3 ≤ (t : ℝ) at ht
          linarith
        · have e := congrArg (fun p : B × I => (p.2 : ℝ)) (hsidec.injective (h.trans h'.symm))
          change (t : ℝ) = t' at e
          change 2 / 3 ≤ (t : ℝ) at ht
          linarith
    refine isClosed_compl_iff.1 (e ▸ IsClosed.preimage continuous_subtype_val ?_)
    exact hupper.isClosed_range.union (hsidec.isClosedMap _
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)))
  have hQo : IsOpen Q := by
    have e : Qᶜ = Subtype.val ⁻¹' (range c.lower ∪
        c.side '' {p | (p.2 : ℝ) ≤ 1 / 3}) := by
      ext y
      constructor
      · intro hy
        rcases htotal y with (h | ⟨⟨b, t⟩, h⟩) | h
        · exact Or.inl h
        · refine Or.inr ⟨(b, t), show (t : ℝ) ≤ 1 / 3 from not_lt.1 fun ht => hy (Or.inr ⟨b,
            unitInterval.symmHomeomorph t, ?_, ?_⟩), h⟩
          · rw [hsymm]
            change 1 / 3 < (t : ℝ) at ht
            linarith
          · change c.side (b, unitInterval.symm (unitInterval.symm t)) = y.1
            rw [unitInterval.symm_symm]
            exact h
        · exact absurd (Or.inl h) hy
      · rintro (⟨x, hx⟩ | ⟨⟨b, t⟩, ht, h⟩) (⟨z, hz⟩ | ⟨b', t', ht', h'⟩)
        · exact hlu x z (hx.trans hz.symm)
        · have := hsl b' _ x (h'.trans hx.symm)
          rw [hsymm] at this
          linarith
        · have h1 := hsu b t z (h.trans hz.symm)
          change (t : ℝ) ≤ 1 / 3 at ht
          linarith
        · have e := congrArg (fun p : B × I => (p.2 : ℝ)) (hsidec.injective (h.trans h'.symm))
          change (t : ℝ) = 1 - t' at e
          change (t : ℝ) ≤ 1 / 3 at ht
          linarith
    refine isClosed_compl_iff.1 (e ▸ IsClosed.preimage continuous_subtype_val ?_)
    exact hlower.isClosed_range.union (hsidec.isClosedMap _
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const))
  have hPQ : P ∪ Q = univ := by
    refine eq_univ_of_forall fun y => ?_
    rcases htotal y with (h | ⟨⟨b, t⟩, h⟩) | h
    · exact Or.inl (Or.inl h)
    · by_cases ht : (t : ℝ) < 2 / 3
      · exact Or.inl (Or.inr ⟨b, t, ht, h⟩)
      · refine Or.inr (Or.inr ⟨b, unitInterval.symmHomeomorph t, ?_, ?_⟩)
        · rw [hsymm]
          linarith [not_lt.1 ht]
        · change c.side (b, unitInterval.symm (unitInterval.symm t)) = y.1
          rw [unitInterval.symm_symm]
          exact h
    · exact Or.inr (Or.inl h)
  have eI : ContinuousMap.HomotopyEquiv (P ∩ Q : Set (cobordismBoundary c)) B := by
    let J : Set I := {t | 1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3}
    have : ContractibleSpace J := by
      have : ContractibleSpace (Ioo (1 / 3 : ℝ) (2 / 3)) :=
        (convex_Ioo _ _).contractibleSpace ⟨1 / 2, by norm_num, by norm_num⟩
      let eJ : J ≃ₜ Ioo (1 / 3 : ℝ) (2 / 3) :=
        { toFun := fun t => ⟨t.1.1, t.2⟩
          invFun := fun t => ⟨⟨t.1, le_of_lt (lt_trans (by norm_num) t.2.1),
            le_of_lt (lt_trans t.2.2 (by norm_num))⟩, t.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun :=
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
      exact eJ.contractibleSpace
    let Θ : B × J → cobordismBoundary c := fun p =>
      ⟨c.side (p.1, p.2.1), side_mem_boundary c _⟩
    have hΘ : IsEmbedding Θ :=
      (hsidec.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)).codRestrict _ _
    have hr : range Θ = P ∩ Q := by
      ext y
      constructor
      · rintro ⟨⟨b, t⟩, rfl⟩
        refine ⟨Or.inr ⟨b, t.1, t.2.2, rfl⟩,
          Or.inr ⟨b, unitInterval.symmHomeomorph t.1, ?_, ?_⟩⟩
        · rw [hsymm]
          linarith [t.2.1]
        · change c.side (b, unitInterval.symm (unitInterval.symm t.1)) = c.side (b, t.1)
          rw [unitInterval.symm_symm]
      · rintro ⟨⟨x, hx⟩ | ⟨b, t, ht, h⟩, ⟨z, hz⟩ | ⟨b', t', ht', h'⟩⟩
        · exact absurd (hx.trans hz.symm) (hlu x z)
        · have := hsl b' _ x (h'.trans hx.symm)
          rw [hsymm] at this
          linarith
        · have := hsu b _ z (h.trans hz.symm)
          change (t : ℝ) = 1 at this
          linarith
        · have e := congrArg (fun p : B × I => (p.2 : ℝ)) (hsidec.injective (h.trans h'.symm))
          change (t : ℝ) = 1 - t' at e
          refine ⟨(b, ⟨t, ?_, ht⟩), Subtype.ext h⟩
          linarith
    let eΘ : (P ∩ Q : Set (cobordismBoundary c)) ≃ₜ B × J :=
      (Homeomorph.setCongr hr.symm).trans hΘ.toHomeomorph.symm
    have eB : ContinuousMap.HomotopyEquiv (B × J) B :=
      ((ContinuousMap.HomotopyEquiv.refl B).prodCongr
        (ContractibleSpace.hequiv_unit J).some).trans
        (Homeomorph.prodUnique B Unit).toHomotopyEquiv
    exact eΘ.toHomotopyEquiv.trans eB
  exact ⟨P, Q, hPo, hQo, hPQ, ⟨eP⟩, ⟨eQ⟩, ⟨eI⟩⟩

theorem subsingleton_homology_cobordismBoundary (m : ℕ) [Subsingleton (Homology ℚ V (m + 1))]
    [Subsingleton (Homology ℚ V' (m + 1))] [Subsingleton (Homology ℚ B m)] :
    Subsingleton (Homology ℚ (cobordismBoundary c) (m + 1)) := by
  obtain ⟨P, Q, hPo, hQo, hPQ, ⟨eP⟩, ⟨eQ⟩, ⟨eI⟩⟩ := exists_cover_cobordismBoundary c
  have : Subsingleton (Homology ℚ P (m + 1)) :=
    (homologyEquivOfHomotopy eP (m + 1)).injective.subsingleton
  have : Subsingleton (Homology ℚ Q (m + 1)) :=
    (homologyEquivOfHomotopy eQ (m + 1)).injective.subsingleton
  have : Subsingleton (Homology ℚ (P ∩ Q : Set (cobordismBoundary c)) m) :=
    (homologyEquivOfHomotopy eI m).injective.subsingleton
  exact subsingleton_homology_of_cover hPo hQo hPQ m

end Boundary

end Novikov.HomotopySphere.OddSurgery.Parity
