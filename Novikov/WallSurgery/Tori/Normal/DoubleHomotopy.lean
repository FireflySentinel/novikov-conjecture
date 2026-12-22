module

public import Novikov.WallSurgery.Tori.Normal.DoubleEquiv

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped unitInterval NNReal

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n : ℕ} (y : StructureRep k n)

def edgeRadius (r : ℝ≥0) : ℝ := 1 - (r : ℝ) / (4 + 4 * r)

theorem continuous_edgeRadius : Continuous edgeRadius := by
  unfold edgeRadius
  refine continuous_const.sub (NNReal.continuous_coe.div
    (continuous_const.add (continuous_const.mul NNReal.continuous_coe)) fun r => ?_)
  have := r.2
  exact (by positivity : (0 : ℝ) < 4 + 4 * r).ne'

theorem edgeRadius_mem (r : ℝ≥0) : edgeRadius r ∈ Ioc (3 / 4 : ℝ) 1 := by
  have h : (0 : ℝ) ≤ r := r.2
  have d : (0 : ℝ) < 4 + 4 * r := by positivity
  unfold edgeRadius
  constructor
  · have : (r : ℝ) / (4 + 4 * r) < 1 / 4 := by
      rw [div_lt_iff₀ d]
      linarith
    linarith
  · have : 0 ≤ (r : ℝ) / (4 + 4 * r) := div_nonneg h d.le
    linarith

def edgeInverse (l : ℝ) : ℝ≥0 := Real.toNNReal (4 * (1 - l) / (4 * l - 3))

theorem edgeInverse_edgeRadius (r : ℝ≥0) : edgeInverse (edgeRadius r) = r := by
  have h : (0 : ℝ) ≤ r := r.2
  have d : (0 : ℝ) < 4 + 4 * r := by positivity
  have e : 4 * (1 - edgeRadius r) / (4 * edgeRadius r - 3) = r := by
    have m := (edgeRadius_mem r).1
    have ne : 4 * edgeRadius r - 3 ≠ 0 := (by linarith : (0 : ℝ) < 4 * edgeRadius r - 3).ne'
    rw [div_eq_iff ne]
    unfold edgeRadius
    field_simp
    ring
  unfold edgeInverse
  rw [e, Real.toNNReal_coe]

theorem edgeRadius_edgeInverse {l : ℝ} (hl : l ∈ Ioc (3 / 4 : ℝ) 1) :
    edgeRadius (edgeInverse l) = l := by
  have d : 0 < 4 * l - 3 := by linarith [hl.1]
  have p : 0 ≤ 4 * (1 - l) / (4 * l - 3) := div_nonneg (by linarith [hl.2]) d.le
  unfold edgeRadius edgeInverse
  rw [Real.coe_toNNReal _ p]
  have ne : 4 * l - 3 ≠ 0 := d.ne'
  field_simp
  ring

def edgeTarget (k n : ℕ) : C((HandleSphere k × Torus n) × ℝ≥0, Target k n) :=
  ⟨fun p => (⟨edgeRadius p.2 • (p.1.1 : EuclideanSpace ℝ (Fin k)), mem_closedBall_zero_iff.2 (by
    have m := edgeRadius_mem p.2
    rw [norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg (by linarith [m.1])]
    exact m.2)⟩, p.1.2), by
    refine (Continuous.subtype_mk ?_ _).prodMk (continuous_snd.comp continuous_fst)
    exact (continuous_edgeRadius.comp continuous_snd).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))⟩

theorem norm_edgeTarget (p : (HandleSphere k × Torus n) × ℝ≥0) :
    ‖((edgeTarget k n p).1 : EuclideanSpace ℝ (Fin k))‖ = edgeRadius p.2 := by
  have m := edgeRadius_mem p.2
  change ‖edgeRadius p.2 • (p.1.1 : EuclideanSpace ℝ (Fin k))‖ = _
  rw [norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg (by linarith [m.1])]

theorem isOpenEmbedding_edgeTarget : IsOpenEmbedding (edgeTarget k n) := by
  set W : Set (Target k n) := {p | 3 / 4 < ‖(p.1 : EuclideanSpace ℝ (Fin k))‖} with hW
  have Wo : IsOpen W := isOpen_lt continuous_const
    (continuous_subtype_val.comp continuous_fst).norm
  have into : ∀ p, edgeTarget k n p ∈ W := fun p => by
    change 3 / 4 < ‖((edgeTarget k n p).1 : EuclideanSpace ℝ (Fin k))‖
    rw [norm_edgeTarget]
    exact (edgeRadius_mem p.2).1
  have ne : ∀ p : W, ‖(p.1.1 : EuclideanSpace ℝ (Fin k))‖ ≠ 0 := fun p => by
    have h : 3 / 4 < ‖(p.1.1 : EuclideanSpace ℝ (Fin k))‖ := p.2
    exact (lt_trans (by norm_num) h).ne'
  set back : W → (HandleSphere k × Torus n) × ℝ≥0 := fun p =>
    ((⟨‖(p.1.1 : EuclideanSpace ℝ (Fin k))‖⁻¹ • (p.1.1 : EuclideanSpace ℝ (Fin k)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne p)]⟩,
      p.1.2), edgeInverse ‖(p.1.1 : EuclideanSpace ℝ (Fin k))‖) with hback
  have v : Continuous fun p : W => (p.1.1 : EuclideanSpace ℝ (Fin k)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have bc : Continuous back := by
    refine (Continuous.prodMk (Continuous.subtype_mk ((v.norm.inv₀ ne).smul v) _)
      (continuous_snd.comp continuous_subtype_val)).prodMk ?_
    refine continuous_real_toNNReal.comp ((continuous_const.mul (continuous_const.sub v.norm)).div
      ((continuous_const.mul v.norm).sub continuous_const) fun p => ?_)
    have h : 3 / 4 < ‖(p.1.1 : EuclideanSpace ℝ (Fin k))‖ := p.2
    exact (by linarith : (0 : ℝ) < 4 * ‖(p.1.1 : EuclideanSpace ℝ (Fin k))‖ - 3).ne'
  set e : (HandleSphere k × Torus n) × ℝ≥0 ≃ₜ W :=
    { toFun := fun p => ⟨edgeTarget k n p, into p⟩
      invFun := back
      left_inv := fun p => by
        have m := edgeRadius_mem p.2
        have nm : ‖edgeRadius p.2 • (p.1.1 : EuclideanSpace ℝ (Fin k))‖ = edgeRadius p.2 :=
          norm_edgeTarget p
        refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) ?_
        · change ‖edgeRadius p.2 • (p.1.1 : EuclideanSpace ℝ (Fin k))‖⁻¹ •
            (edgeRadius p.2 • (p.1.1 : EuclideanSpace ℝ (Fin k))) = p.1.1
          rw [nm, inv_smul_smul₀ (by linarith [m.1] : (0 : ℝ) < edgeRadius p.2).ne']
        · change edgeInverse ‖edgeRadius p.2 • (p.1.1 : EuclideanSpace ℝ (Fin k))‖ = p.2
          rw [nm, edgeInverse_edgeRadius]
      right_inv := fun p => by
        have h : ‖(p.1.1 : EuclideanSpace ℝ (Fin k))‖ ∈ Ioc (3 / 4 : ℝ) 1 :=
          ⟨p.2, mem_closedBall_zero_iff.1 p.1.1.2⟩
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        change edgeRadius (edgeInverse ‖(p.1.1 : EuclideanSpace ℝ (Fin k))‖) •
          (‖(p.1.1 : EuclideanSpace ℝ (Fin k))‖⁻¹ • (p.1.1 : EuclideanSpace ℝ (Fin k))) = p.1.1
        rw [edgeRadius_edgeInverse h, smul_inv_smul₀ (ne p)]
      continuous_toFun := (edgeTarget k n).continuous.subtype_mk _
      continuous_invFun := bc }
  exact Wo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

theorem exists_edgeSource : ∃ κ : (HandleSphere k × Torus n) × ℝ≥0 → y.manifold,
    IsOpenEmbedding κ ∧ ∀ p, y.map (κ p) = edgeTarget k n p := by
  set C : Set y.manifold := {x | 3 / 4 ≤ ‖discVec y x‖} with hC
  set D : Set (Target k n) := {p | 3 / 4 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖} with hD
  have Cc : IsCompact C := (isClosed_le continuous_const (continuous_discVec y).norm).isCompact
  have : CompactSpace C := isCompact_iff_compactSpace.1 Cc
  set f : C → D := fun x => ⟨y.map x.1, x.2⟩ with hf
  have fc : Continuous f := (y.map.continuous.comp continuous_subtype_val).subtype_mk _
  have inj : Injective f := by
    intro a b h
    have e : y.map a.1 = y.map b.1 := congrArg Subtype.val h
    obtain ⟨c, hc⟩ := exists_collar_eq y (q := a.1) (lt_of_lt_of_le (by norm_num)
      (show 3 / 4 ≤ ‖discVec y a.1‖ from a.2))
    obtain ⟨c', hc'⟩ := exists_collar_eq y (q := b.1) (lt_of_lt_of_le (by norm_num)
      (show 3 / 4 ≤ ‖discVec y b.1‖ from b.2))
    have q : (collarPoint c.1 : Target k n) = collarPoint c'.1 := by
      rw [← y.collar.map_toFun, ← y.collar.map_toFun, hc, hc', e]
    exact Subtype.ext (hc.symm.trans ((collar_eq_of_collarPoint_eq y q).trans hc'))
  have surj : Surjective f := by
    intro p
    have h : 1 / 2 < ‖(p.1.1 : EuclideanSpace ℝ (Fin k))‖ :=
      lt_of_lt_of_le (by norm_num) (show 3 / 4 ≤ ‖(p.1.1 : EuclideanSpace ℝ (Fin k))‖ from p.2)
    obtain ⟨c, hc⟩ := exists_collarPoint_eq h
    have hx : y.map (y.collar.toFun c) = p.1 := (y.collar.map_toFun c).trans hc
    have m : y.collar.toFun c ∈ C := by
      change 3 / 4 ≤ ‖((y.map (y.collar.toFun c)).1 : EuclideanSpace ℝ (Fin k))‖
      rw [hx]
      exact p.2
    exact ⟨⟨_, m⟩, Subtype.ext hx⟩
  set h : C ≃ₜ D := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj, surj⟩) fc
    with hh
  have into : ∀ p, edgeTarget k n p ∈ D := fun p => by
    change 3 / 4 ≤ ‖((edgeTarget k n p).1 : EuclideanSpace ℝ (Fin k))‖
    rw [norm_edgeTarget]
    exact (edgeRadius_mem p.2).1.le
  set κ : (HandleSphere k × Torus n) × ℝ≥0 → y.manifold :=
    fun p => (h.symm ⟨edgeTarget k n p, into p⟩).1 with hκ
  have value : ∀ p, y.map (κ p) = edgeTarget k n p := fun p =>
    congrArg Subtype.val (h.apply_symm_apply ⟨edgeTarget k n p, into p⟩)
  refine ⟨κ, ?_, value⟩
  have emb : IsEmbedding κ := IsEmbedding.subtypeVal.comp (h.symm.isEmbedding.comp
    ((isOpenEmbedding_edgeTarget (k := k) (n := n)).isEmbedding.codRestrict D into))
  refine ⟨emb, ?_⟩
  have img : range κ = y.map ⁻¹' range (edgeTarget k n) ∩ {x | 3 / 4 < ‖discVec y x‖} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨⟨p, (value p).symm⟩, ?_⟩
      change 3 / 4 < ‖((y.map (κ p)).1 : EuclideanSpace ℝ (Fin k))‖
      rw [value, norm_edgeTarget]
      exact (edgeRadius_mem p.2).1
    · rintro ⟨⟨p, hp⟩, hx⟩
      have m : x ∈ C := le_of_lt (show 3 / 4 < ‖discVec y x‖ from hx)
      refine ⟨p, ?_⟩
      have e : (⟨edgeTarget k n p, into p⟩ : D) = h ⟨x, m⟩ := Subtype.ext hp
      change (h.symm ⟨edgeTarget k n p, into p⟩).1 = x
      rw [e, h.symm_apply_apply]
  rw [img]
  exact ((isOpenEmbedding_edgeTarget (k := k) (n := n)).isOpen_range.preimage y.map.continuous).inter
    (isOpen_lt continuous_const (continuous_discVec y).norm)

def upperSide (k n : ℕ) : Set (SphereProduct k n) :=
  {z | 0 ≤ (z.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k)}

def lowerSide (k n : ℕ) : Set (SphereProduct k n) :=
  {z | (z.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≤ 0}

theorem continuous_lastCoord (k n : ℕ) : Continuous fun z : SphereProduct k n =>
    (z.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) :=
  (PiLp.continuous_apply 2 _ (Fin.last k)).comp (continuous_subtype_val.comp continuous_snd)

theorem upperPole {z : SphereProduct k n} (hz : z ∈ upperSide k n) :
    1 + poleSign false * (z.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≠ 0 := by
  change 1 + 1 * _ ≠ 0
  rw [one_mul]
  exact (by linarith [show 0 ≤ (z.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) from hz] :
    (0 : ℝ) < 1 + _).ne'

theorem stereoUp_upper {z : SphereProduct k n} (hz : z ∈ upperSide k n) :
    stereoUp (stereoCoord false (z.2 : EuclideanSpace ℝ (Fin (k+1)))) =
      (z.2 : EuclideanSpace ℝ (Fin (k+1))) :=
  stereoSphere_stereoCoord false (mem_sphere_zero_iff_norm.1 z.2.2) (upperPole hz)

theorem norm_stereoCoord_le {z : SphereProduct k n} (hz : z ∈ upperSide k n) :
    ‖stereoCoord false (z.2 : EuclideanSpace ℝ (Fin (k+1)))‖ ≤ 1 := by
  set v := stereoCoord false (z.2 : EuclideanSpace ℝ (Fin (k+1))) with hv
  have e := stereoUp_last v
  rw [stereoUp_upper hz] at e
  have d : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  have p : 0 ≤ (1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) := e ▸ hz
  have := (div_nonneg_iff.1 p).resolve_right (fun h => absurd h.2 (not_le.mpr d))
  nlinarith [norm_nonneg v, this.1]

def upperDisc (z : upperSide k n) : Target k n :=
  (⟨stereoCoord false (z.1.2 : EuclideanSpace ℝ (Fin (k+1))),
    mem_closedBall_zero_iff.2 (norm_stereoCoord_le z.2)⟩, z.1.1)

theorem continuous_upperDisc : Continuous (upperDisc (k := k) (n := n)) := by
  refine (Continuous.subtype_mk ?_ _).prodMk (continuous_fst.comp continuous_subtype_val)
  refine continuous_iff_continuousAt.2 fun z => ?_
  exact ContinuousAt.comp (g := stereoCoord false)
    (f := fun w : upperSide k n => (w.1.2 : EuclideanSpace ℝ (Fin (k+1))))
    (contDiffAt_stereoCoord false (upperPole z.2)).continuousAt
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousAt

theorem doubleMap_upperDisc (z : upperSide k n) : doubleMap (upperDisc z) = z.1 :=
  Prod.ext rfl (Subtype.ext (stereoUp_upper z.2))

theorem doubleMap_mem_upper (p : Target k n) : doubleMap p ∈ upperSide k n := by
  change 0 ≤ ((doubleMap p).2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k)
  rw [doubleMap_last]
  have h : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 p.1.2)
  exact div_nonneg (by linarith) (by positivity)

theorem upperDisc_doubleMap (p : Target k n) :
    upperDisc ⟨doubleMap p, doubleMap_mem_upper p⟩ = p :=
  doubleMap_injective (doubleMap_upperDisc _)

theorem lowerSide_subset_outer : lowerSide k n ⊆ outerSet k n := fun z hz =>
  lt_of_le_of_lt (show (z.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≤ 0 from hz)
    (by norm_num)

theorem exists_homotopyEquiv_double :
    ∃ e : ContinuousMap.HomotopyEquiv (Double y) (SphereProduct k n),
      e.toFun = Double.map y := by
  obtain ⟨κ, κo, κv⟩ := exists_edgeSource y
  obtain ⟨E, hE⟩ := y.isHomotopyEquiv
  set i : C(HandleSphere k × Torus n, y.manifold) := ⟨fun a => κ (a, 0),
    κo.continuous.comp (continuous_id.prodMk continuous_const)⟩ with hi
  set j : C(HandleSphere k × Torus n, Target k n) := ⟨fun a => edgeTarget k n (a, 0),
    (edgeTarget k n).continuous.comp (continuous_id.prodMk continuous_const)⟩ with hj
  have ei : ∀ a, E (i a) = j a := fun a => by
    change E.toFun (κ (a, 0)) = edgeTarget k n (a, 0)
    rw [hE]
    exact κv _
  obtain ⟨g, gj, ⟨H, H0, H1, Ha⟩, K, K0, K1, Ka⟩ :=
    exists_homotopyEquivRel_of_collar i j κ κo (fun _ => rfl) (edgeTarget k n)
      isOpenEmbedding_edgeTarget (fun _ => rfl) E ei
  have Ef : ∀ x, E x = y.map x := fun x => DFunLike.congr_fun hE x
  simp only [Ef] at H0 K0
  have boundary : ∀ x : y.manifold, ‖discVec y x‖ = 1 → ∃ a, i a = x := by
    intro x hx
    have h : 1 / 2 < ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ := by
      change 1 / 2 < ‖discVec y x‖
      rw [hx]
      norm_num
    set u : HandleSphere k := ⟨discVec y x, mem_sphere_zero_iff_norm.2 hx⟩ with hu
    have e : edgeTarget k n ((u, (y.map x).2), 0) = y.map x := by
      refine Prod.ext (Subtype.ext ?_) rfl
      change edgeRadius 0 • discVec y x = discVec y x
      simp [edgeRadius]
    refine ⟨(u, (y.map x).2), ?_⟩
    obtain ⟨c, hc⟩ := exists_collar_eq y (q := x) h
    obtain ⟨c', hc'⟩ := exists_collar_eq y (q := i (u, (y.map x).2)) (by
      change 1 / 2 < ‖((y.map (κ ((u, (y.map x).2), 0))).1 : EuclideanSpace ℝ (Fin k))‖
      rw [κv, e]
      exact h)
    have q : (collarPoint c'.1 : Target k n) = collarPoint c.1 := by
      rw [← y.collar.map_toFun, ← y.collar.map_toFun, hc, hc']
      change y.map (κ ((u, (y.map x).2), 0)) = y.map x
      rw [κv, e]
    exact hc'.symm.trans ((collar_eq_of_collarPoint_eq y q).trans hc)
  have edge : ∀ z : SphereProduct k n, ∀ hu : z ∈ upperSide k n, z ∈ lowerSide k n →
      ∃ a, j a = upperDisc ⟨z, hu⟩ := by
    intro z hu hl
    have z0 : (z.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) = 0 := le_antisymm hl hu
    have n1 : ‖stereoCoord false (z.2 : EuclideanSpace ℝ (Fin (k+1)))‖ = 1 := by
      have e := stereoUp_last (stereoCoord false (z.2 : EuclideanSpace ℝ (Fin (k+1))))
      rw [stereoUp_upper hu, z0, eq_comm, div_eq_zero_iff] at e
      have d : (0 : ℝ) < 1 + ‖stereoCoord false (z.2 : EuclideanSpace ℝ (Fin (k+1)))‖ ^ 2 := by
        positivity
      have h := e.resolve_right d.ne'
      nlinarith [norm_nonneg (stereoCoord false (z.2 : EuclideanSpace ℝ (Fin (k+1))))]
    refine ⟨(⟨_, mem_sphere_zero_iff_norm.2 n1⟩, z.1), Prod.ext (Subtype.ext ?_) rfl⟩
    change edgeRadius 0 • stereoCoord false (z.2 : EuclideanSpace ℝ (Fin (k+1))) =
      stereoCoord false (z.2 : EuclideanSpace ℝ (Fin (k+1)))
    simp [edgeRadius]
  have onEdge : ∀ a, Double.point y (i a) = Double.outer y
      ⟨doubleMap (j a), (doubleMap_mem_outer (j a)).2 (by
        change 7 / 8 < ‖((edgeTarget k n (a, 0)).1 : EuclideanSpace ℝ (Fin k))‖
        rw [norm_edgeTarget]
        norm_num [edgeRadius])⟩ := by
    intro a
    have e : y.map (i a) = j a := κv _
    have h : 7 / 8 < ‖discVec y (i a)‖ := by
      change 7 / 8 < ‖((y.map (i a)).1 : EuclideanSpace ℝ (Fin k))‖
      rw [e]
      change 7 / 8 < ‖((edgeTarget k n (a, 0)).1 : EuclideanSpace ℝ (Fin k))‖
      rw [norm_edgeTarget]
      norm_num [edgeRadius]
    rw [Double.point_of_lt y _ h]
    exact congrArg (Double.outer y) (Subtype.ext (congrArg doubleMap e))
  have upc : IsClosed (upperSide k n) := isClosed_le continuous_const (continuous_lastCoord k n)
  have loc : IsClosed (lowerSide k n) := isClosed_le (continuous_lastCoord k n) continuous_const
  have : CompactSpace (upperSide k n) := isCompact_iff_compactSpace.1 upc.isCompact
  have : CompactSpace (lowerSide k n) := isCompact_iff_compactSpace.1 loc.isCompact
  set low : lowerSide k n → Double y := fun z =>
    Double.outer y ⟨z.1, lowerSide_subset_outer z.2⟩ with hlow
  have lowc : Continuous low :=
    (_root_.Novikov.WallSurgery.Normal.continuous_glueInr _).comp
      (continuous_subtype_val.subtype_mk _)
  set up : upperSide k n → Double y := fun z => Double.point y (g (upperDisc z)) with hup
  have upco : Continuous up :=
    (Double.continuous_point y).comp (g.continuous.comp continuous_upperDisc)
  set pX : upperSide k n ⊕ lowerSide k n → SphereProduct k n :=
    Sum.elim Subtype.val Subtype.val with hpX
  have pXc : Continuous pX := continuous_subtype_val.sumElim continuous_subtype_val
  have pXs : Surjective pX := fun z => by
    rcases le_total 0 ((z.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k)) with h | h
    · exact ⟨Sum.inl ⟨z, h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨z, h⟩, rfl⟩
  have glueX : ∀ (z : upperSide k n) (w : lowerSide k n), z.1 = w.1 → up z = low w := by
    intro z w e
    obtain ⟨a, ha⟩ := edge z.1 z.2 (e ▸ w.2)
    change Double.point y (g (upperDisc ⟨z.1, z.2⟩)) = _
    rw [← ha, gj, onEdge]
    refine congrArg (Double.outer y) (Subtype.ext ?_)
    change doubleMap (j a) = w.1
    rw [ha, doubleMap_upperDisc]
    exact e
  have hq : IsQuotientMap (⟨pX, pXc⟩ : C(upperSide k n ⊕ lowerSide k n, SphereProduct k n)) :=
    pXc.isClosedMap.isQuotientMap pXc pXs
  have wellG : FactorsThrough (⟨Sum.elim up low, upco.sumElim lowc⟩ :
      C(upperSide k n ⊕ lowerSide k n, Double y))
      (⟨pX, pXc⟩ : C(upperSide k n ⊕ lowerSide k n, SphereProduct k n)) := by
    rintro (z | w) (z' | w') h
    · exact congrArg up (Subtype.ext h)
    · exact glueX z w' h
    · exact (glueX z' w h.symm).symm
    · exact congrArg low (Subtype.ext h)
  set G : C(SphereProduct k n, Double y) := hq.lift _ wellG with hG
  have Gv : ∀ p, G (pX p) = Sum.elim up low p := fun p =>
    DFunLike.congr_fun (hq.lift_comp _ wellG) p
  set p₁ : y.manifold ⊕ lowerSide k n → Double y := Sum.elim (Double.point y) low with hp₁
  have p₁c : Continuous p₁ := (Double.continuous_point y).sumElim lowc
  have p₁s : Surjective p₁ := by
    intro z
    obtain ⟨p, rfl⟩ : ∃ p : CoreInterior y ⊕ outerSet k n, Quotient.mk _ p = z :=
      Quotient.exists_rep z
    rcases p with a | b
    · refine ⟨Sum.inl a.val, ?_⟩
      exact Double.point_of_interior y _ (SmoothCobordism.Slide.ManifoldInterior.val_mem a)
    by_cases h : (b.1.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≤ 0
    · exact ⟨Sum.inr ⟨b.1, h⟩, rfl⟩
    obtain ⟨x, hx⟩ := exists_core_eq y b.2 (not_le.mp h)
    have big : 7 / 8 < ‖discVec y x‖ :=
      (doubleMap_mem_outer (y.map x)).1 (hx.symm ▸ b.2)
    refine ⟨Sum.inl x, ?_⟩
    change Double.point y x = Double.outer y b
    rw [Double.point_of_lt y x big]
    exact congrArg (Double.outer y) (Subtype.ext hx)
  have glueN : ∀ (x : y.manifold) (w : lowerSide k n), Double.point y x = low w →
      ∃ a, i a = x := by
    intro x w h
    have m := congrArg (Double.map y) h
    rw [Double.map_point] at m
    change doubleMap (y.map x) = w.1 at m
    have l : ((doubleMap (y.map x)).2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≤ 0 := by
      rw [m]
      exact w.2
    rw [doubleMap_last] at l
    refine boundary x (le_antisymm (norm_discVec_le y x) ?_)
    change 1 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖
    have d : (0 : ℝ) < 1 + ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by positivity
    have h' := (div_nonpos_iff.1 l).resolve_left (fun c => absurd c.2 (not_le.mpr d))
    nlinarith [norm_nonneg ((y.map x).1 : EuclideanSpace ℝ (Fin k)), h'.1]
  have left : (G.comp (Double.map y)).Homotopic (ContinuousMap.id (Double y)) := by
    set q : (y.manifold × I) ⊕ (lowerSide k n × I) → Double y × I :=
      Sum.elim (Prod.map (Double.point y) id) (Prod.map low id) with hqd
    have qc : Continuous q := ((Double.continuous_point y).prodMap continuous_id).sumElim
      (lowc.prodMap continuous_id)
    have qs : Surjective q := fun z => by
      obtain ⟨a | b, h⟩ := p₁s z.1
      · exact ⟨Sum.inl (a, z.2), Prod.ext h rfl⟩
      · exact ⟨Sum.inr (b, z.2), Prod.ext h rfl⟩
    have qq : IsQuotientMap (⟨q, qc⟩ : C((y.manifold × I) ⊕ (lowerSide k n × I),
        Double y × I)) := qc.isClosedMap.isQuotientMap qc qs
    set h₀ : (y.manifold × I) ⊕ (lowerSide k n × I) → Double y :=
      Sum.elim (fun z => Double.point y (H z)) (fun z => low z.1) with hh₀
    have h₀c : Continuous h₀ := ((Double.continuous_point y).comp H.continuous).sumElim
      (lowc.comp continuous_fst)
    have mix : ∀ (a : y.manifold) (b : lowerSide k n) (t : I), Double.point y a = low b →
        Double.point y (H (a, t)) = low b := by
      intro a b t h
      obtain ⟨c, rfl⟩ := glueN a b h
      rw [Ha, h]
    have well : FactorsThrough (⟨h₀, h₀c⟩ : C((y.manifold × I) ⊕ (lowerSide k n × I), Double y))
        (⟨q, qc⟩ : C((y.manifold × I) ⊕ (lowerSide k n × I), Double y × I)) := by
      rintro (⟨a, t⟩ | ⟨b, t⟩) (⟨a', t'⟩ | ⟨b', t'⟩) h <;>
        obtain ⟨h1, h2 : t = t'⟩ := Prod.ext_iff.1 h <;> subst h2
      · change Double.point y a = Double.point y a' at h1
        change Double.point y (H (a, t)) = Double.point y (H (a', t))
        have m := congrArg (Double.map y) h1
        rw [Double.map_point, Double.map_point] at m
        have e : y.map a = y.map a' := doubleMap_injective m
        by_cases hb : ‖discVec y a‖ < 1
        · have hb' : ‖discVec y a'‖ < 1 := by
            unfold discVec
            rw [← e]
            exact hb
          rw [Double.point_of_interior y a (mem_interior_of_norm_lt y hb),
            Double.point_of_interior y a' (mem_interior_of_norm_lt y hb')] at h1
          have c := _root_.Novikov.WallSurgery.Normal.glueInl_injective _ h1
          have aa : a = a' := congrArg SmoothCobordism.Slide.ManifoldInterior.val c
          rw [aa]
        · have e1 : ‖discVec y a‖ = 1 := le_antisymm (norm_discVec_le y a) (not_lt.mp hb)
          have e2 : ‖discVec y a'‖ = 1 := by
            unfold discVec
            rw [← e]
            exact e1
          obtain ⟨c, hc⟩ := boundary a e1
          obtain ⟨c', hc'⟩ := boundary a' e2
          rw [← hc, ← hc', Ha, Ha, hc, hc']
          exact h1
      · exact mix a b' t h1
      · exact (mix a' b t h1.symm).symm
      · change low b = low b'
        exact h1
    set HH : C(Double y × I, Double y) := qq.lift _ well with hHH
    have HHv : ∀ z, HH (q z) = h₀ z := fun z => DFunLike.congr_fun (qq.lift_comp _ well) z
    refine ⟨⟨⟨fun p => HH (p.2, p.1), by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩
    · obtain ⟨a | b, rfl⟩ := p₁s z
      · change HH (q (Sum.inl (a, 0))) = G (Double.map y (Double.point y a))
        rw [HHv, Double.map_point]
        change Double.point y (H (a, 0)) = _
        rw [H0]
        have v := Gv (Sum.inl ⟨doubleMap (y.map a), doubleMap_mem_upper (y.map a)⟩)
        change G (doubleMap (y.map a)) = Double.point y (g (upperDisc _)) at v
        rw [v, upperDisc_doubleMap]
      · change HH (q (Sum.inr (b, 0))) = G (Double.map y (low b))
        rw [HHv]
        change low b = G b.1
        exact (Gv (Sum.inr b)).symm
    · obtain ⟨a | b, rfl⟩ := p₁s z
      · change HH (q (Sum.inl (a, 1))) = Double.point y a
        rw [HHv]
        change Double.point y (H (a, 1)) = _
        rw [H1]
      · change HH (q (Sum.inr (b, 1))) = low b
        rw [HHv]
        rfl
  have right : ((Double.map y).comp G).Homotopic (ContinuousMap.id (SphereProduct k n)) := by
    set q : (upperSide k n × I) ⊕ (lowerSide k n × I) → SphereProduct k n × I :=
      Sum.elim (Prod.map Subtype.val id) (Prod.map Subtype.val id) with hqd
    have qc : Continuous q := (continuous_subtype_val.prodMap continuous_id).sumElim
      (continuous_subtype_val.prodMap continuous_id)
    have qs : Surjective q := fun z => by
      obtain ⟨a | b, h⟩ := pXs z.1
      · exact ⟨Sum.inl (a, z.2), Prod.ext h rfl⟩
      · exact ⟨Sum.inr (b, z.2), Prod.ext h rfl⟩
    have qq : IsQuotientMap (⟨q, qc⟩ : C((upperSide k n × I) ⊕ (lowerSide k n × I),
        SphereProduct k n × I)) := qc.isClosedMap.isQuotientMap qc qs
    set h₀ : (upperSide k n × I) ⊕ (lowerSide k n × I) → SphereProduct k n :=
      Sum.elim (fun z => doubleMap (K (upperDisc z.1, z.2))) (fun z => z.1.1) with hh₀
    have h₀c : Continuous h₀ := (continuous_doubleMap.comp (K.continuous.comp
      ((continuous_upperDisc.comp continuous_fst).prodMk continuous_snd))).sumElim
        (continuous_subtype_val.comp continuous_fst)
    have mix : ∀ (a : upperSide k n) (b : lowerSide k n) (t : I), a.1 = b.1 →
        doubleMap (K (upperDisc a, t)) = b.1 := by
      intro a b t h
      obtain ⟨c, hc⟩ := edge a.1 a.2 (h ▸ b.2)
      have hc' : j c = upperDisc a := hc
      rw [← hc', Ka, hc', doubleMap_upperDisc]
      exact h
    have well : FactorsThrough (⟨h₀, h₀c⟩ :
        C((upperSide k n × I) ⊕ (lowerSide k n × I), SphereProduct k n))
        (⟨q, qc⟩ : C((upperSide k n × I) ⊕ (lowerSide k n × I), SphereProduct k n × I)) := by
      rintro (⟨a, t⟩ | ⟨b, t⟩) (⟨a', t'⟩ | ⟨b', t'⟩) h <;>
        obtain ⟨h1, h2 : t = t'⟩ := Prod.ext_iff.1 h <;> subst h2
      · have e : a = a' := Subtype.ext h1
        rw [e]
      · exact mix a b' t h1
      · exact (mix a' b t h1.symm).symm
      · exact h1
    set HH : C(SphereProduct k n × I, SphereProduct k n) := qq.lift _ well with hHH
    have HHv : ∀ z, HH (q z) = h₀ z := fun z => DFunLike.congr_fun (qq.lift_comp _ well) z
    refine ⟨⟨⟨fun p => HH (p.2, p.1), by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩
    · obtain ⟨a | b, rfl⟩ := pXs z
      · change HH (q (Sum.inl (a, 0))) = Double.map y (G a.1)
        rw [HHv]
        have v := Gv (Sum.inl a)
        change G a.1 = Double.point y (g (upperDisc a)) at v
        rw [v, Double.map_point]
        change doubleMap (K (upperDisc a, 0)) = _
        rw [K0]
      · change HH (q (Sum.inr (b, 0))) = Double.map y (G b.1)
        rw [HHv]
        have v := Gv (Sum.inr b)
        change G b.1 = low b at v
        rw [v]
        rfl
    · obtain ⟨a | b, rfl⟩ := pXs z
      · change HH (q (Sum.inl (a, 1))) = a.1
        rw [HHv]
        change doubleMap (K (upperDisc a, 1)) = a.1
        rw [K1, doubleMap_upperDisc]
      · change HH (q (Sum.inr (b, 1))) = b.1
        rw [HHv]
        rfl
  exact ⟨⟨Double.map y, G, left, right⟩, rfl⟩

end Novikov.WallSurgery.Tori
