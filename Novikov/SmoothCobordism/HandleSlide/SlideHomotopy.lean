module

public import Novikov.SmoothCobordism.HandleSlide.SlideCollar
public import Novikov.WallSurgery.Odd.LocalClass

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Slide HandleHomology

universe u

variable {q : ℕ} {X : Type u} [TopologicalSpace X]

def discClamp (x : EuclideanSpace ℝ (Fin (q + 3))) : Disc (q + 3) :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have h : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le]
    exact (inv_mul_le_one₀ h).2 (le_max_right _ _)⟩

theorem continuous_discClamp : Continuous (discClamp (q := q)) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.max continuous_norm).inv₀ fun x =>
    (zero_lt_one.trans_le (le_max_left (1 : ℝ) ‖x‖)).ne').smul continuous_id

theorem discClamp_of_le {x : EuclideanSpace ℝ (Fin (q + 3))} (h : ‖x‖ ≤ 1) :
    (discClamp x).1 = x := by
  change (max 1 ‖x‖)⁻¹ • x = x
  rw [max_eq_left h, inv_one, one_smul]

theorem norm_sphere_point (θ : HandleSphere (q + 3)) :
    ‖(θ : EuclideanSpace ℝ (Fin (q + 3)))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 θ.2

def collarDirection (θ₀ : HandleSphere (q + 3)) (z : Disc (q + 3)) : HandleSphere (q + 3) := by
  classical
  exact if h : z.1 = 0 then θ₀ else
    ⟨‖z.1‖⁻¹ • z.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])⟩

theorem collarDirection_smul (θ₀ θ : HandleSphere (q + 3)) (z : Disc (q + 3)) {a : ℝ}
    (ha : 0 < a) (h : z.1 = a • (θ : EuclideanSpace ℝ (Fin (q + 3)))) :
    collarDirection θ₀ z = θ := by
  have hz : z.1 ≠ 0 := by
    rw [h]
    refine smul_ne_zero ha.ne' fun h' => ?_
    have := norm_sphere_point θ
    rw [h', norm_zero] at this
    exact zero_ne_one this
  unfold collarDirection
  rw [dite_eq_right hz]
  refine Subtype.ext ?_
  change ‖z.1‖⁻¹ • z.1 = θ.1
  rw [h, norm_smul, Real.norm_of_nonneg ha.le, norm_sphere_point, mul_one, inv_smul_smul₀ ha.ne']

theorem smul_collarDirection (θ₀ : HandleSphere (q + 3)) (z : Disc (q + 3)) (hz : z.1 ≠ 0) :
    ‖z.1‖ • (collarDirection θ₀ z : EuclideanSpace ℝ (Fin (q + 3))) = z.1 := by
  unfold collarDirection
  rw [dite_eq_right hz]
  exact smul_inv_smul₀ (norm_ne_zero_iff.2 hz) _

theorem continuousOn_collarDirection (θ₀ : HandleSphere (q + 3)) :
    ContinuousOn (collarDirection θ₀) {z : Disc (q + 3) | z.1 ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Continuous fun z : {z : Disc (q + 3) | z.1 ≠ 0} => ‖z.1.1‖⁻¹ • z.1.1 := by
    have hc : Continuous fun z : {z : Disc (q + 3) | z.1 ≠ 0} => z.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (hc.norm.inv₀ fun z => norm_ne_zero_iff.2 z.2).smul hc
  refine (h.subtype_mk fun z => mem_sphere_zero_iff_norm.2 ?_).congr fun z => ?_
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)]
  · change _ = collarDirection θ₀ z.1
    unfold collarDirection
    rw [dite_eq_right z.2]

theorem continuous_radial_glue {Y : Type*} [TopologicalSpace Y] (θ₀ : HandleSphere (q + 3))
    (ρ : Y → ℝ) (z : Y → Disc (q + 3)) (hρ : Continuous ρ) (hz : Continuous z)
    (hρ0 : ∀ y, 0 < ρ y) (A : Y → X) (hA : ContinuousOn A {y | ‖(z y).1‖ ≤ ρ y})
    (B : Y × HandleSphere (q + 3) → X) (hB : Continuous B)
    (heq : ∀ y (θ : HandleSphere (q + 3)),
      (z y).1 = ρ y • (θ : EuclideanSpace ℝ (Fin (q + 3))) → A y = B (y, θ)) :
    ∃ N : C(Y, X), (∀ y, ‖(z y).1‖ ≤ ρ y → N y = A y) ∧
      ∀ y (θ : HandleSphere (q + 3)) a, ρ y ≤ a →
        (z y).1 = a • (θ : EuclideanSpace ℝ (Fin (q + 3))) →
        N y = B (y, θ) := by
  classical
  have hn : Continuous fun y => ‖(z y).1‖ := (continuous_subtype_val.comp hz).norm
  have hfr : ∀ y, ‖(z y).1‖ = ρ y → A y = B (y, collarDirection θ₀ (z y)) := by
    intro y hy
    have h0 : (z y).1 ≠ 0 := by
      rw [← norm_pos_iff, hy]
      exact hρ0 y
    refine heq y _ ?_
    rw [← hy, smul_collarDirection θ₀ _ h0]
  have hcont : Continuous fun y =>
      if ‖(z y).1‖ ≤ ρ y then A y else B (y, collarDirection θ₀ (z y)) := by
    refine continuous_if_le hn hρ hA ?_ hfr
    refine hB.comp_continuousOn (continuousOn_id.prodMk ?_)
    refine (continuousOn_collarDirection θ₀).comp hz.continuousOn fun y hy => ?_
    change (z y).1 ≠ 0
    rw [← norm_pos_iff]
    exact (hρ0 y).trans_le hy
  refine ⟨⟨_, hcont⟩, fun y hy => ite_eq_left hy, fun y θ a ha h => ?_⟩
  have hθ := collarDirection_smul θ₀ θ (z y) ((hρ0 y).trans_le ha) h
  change (if _ then _ else _) = _
  split_ifs with h'
  · have e : ‖(z y).1‖ = a := by
      rw [h, norm_smul, Real.norm_of_nonneg ((hρ0 y).le.trans ha), norm_sphere_point, mul_one]
    have : a = ρ y := le_antisymm (e ▸ h') ha
    exact heq y θ (this ▸ h)
  · rw [hθ]

theorem exists_collar_glue (W : C(Disc (q + 3), X))
    (M : C(unitInterval × HandleSphere (q + 3), X))
    (h : ∀ θ, M (0, θ) = W (sphereIncl _ θ)) :
    ∃ N : C(Disc (q + 3), X),
      (∀ z w : Disc (q + 3), (w : EuclideanSpace ℝ (Fin (q + 3))) =
        (2 : ℝ) • (z : EuclideanSpace ℝ (Fin (q + 3))) → N z = W w) ∧
      ∀ (z : Disc (q + 3)) (t : unitInterval) (θ : HandleSphere (q + 3)),
        (z : EuclideanSpace ℝ (Fin (q + 3))) =
          ((1 + (t : ℝ)) / 2) • (θ : EuclideanSpace ℝ (Fin (q + 3))) → N z = M (t, θ) := by
  have θ₀ : HandleSphere (q + 3) := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by
    rw [PiLp.norm_single, norm_one])⟩
  have h2 : ∀ z : Disc (q + 3), ‖z.1‖ ≤ 1 / 2 → ‖(2 : ℝ) • z.1‖ ≤ 1 := fun z hz => by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith
  let t : Disc (q + 3) → unitInterval := fun z => projIcc 0 1 zero_le_one (2 * ‖z.1‖ - 1)
  have ht : Continuous t :=
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val.norm).sub
      continuous_const)
  obtain ⟨N, hN1, hN2⟩ := continuous_radial_glue (X := X) θ₀ (fun _ : Disc (q + 3) => 1 / 2)
    (fun z => z) continuous_const continuous_id (fun _ => by norm_num)
    (fun z => W (discClamp ((2 : ℝ) • z.1)))
    (W.continuous.comp (continuous_discClamp.comp
      (continuous_subtype_val.const_smul (2 : ℝ)))).continuousOn
    (fun p => M (t p.1, p.2))
    (M.continuous.comp ((ht.comp continuous_fst).prodMk continuous_snd))
    (fun z θ hz => by
      have hn : ‖z.1‖ = 1 / 2 := by
        rw [hz, norm_smul, norm_sphere_point, mul_one, Real.norm_of_nonneg (by norm_num)]
      have e0 : t z = 0 := by
        change projIcc 0 1 zero_le_one (2 * ‖z.1‖ - 1) = 0
        rw [hn]
        norm_num
      have e1 : discClamp ((2 : ℝ) • z.1) = sphereIncl _ θ := by
        refine Subtype.ext ?_
        rw [discClamp_of_le (h2 z hn.le), hz, smul_smul]
        change (2 * (1 / 2) : ℝ) • θ.1 = θ.1
        rw [show (2 * (1 / 2) : ℝ) = 1 by norm_num, one_smul]
      rw [e1, e0, h])
  refine ⟨N, fun z w hw => ?_, fun z s θ hz => ?_⟩
  · have hz : ‖z.1‖ ≤ 1 / 2 := by
      have h1 : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
      rw [hw, norm_smul, Real.norm_of_nonneg zero_le_two] at h1
      linarith
    rw [hN1 z hz]
    refine congrArg W (Subtype.ext ?_)
    rw [discClamp_of_le (h2 z hz), hw]
  · have ha : (1 / 2 : ℝ) ≤ (1 + (s : ℝ)) / 2 := by linarith [s.2.1]
    have hn : ‖z.1‖ = (1 + (s : ℝ)) / 2 := by
      rw [hz, norm_smul, norm_sphere_point, mul_one, Real.norm_of_nonneg (by linarith)]
    rw [hN2 z θ _ ha hz]
    have e : t z = s := by
      change projIcc 0 1 zero_le_one (2 * ‖z.1‖ - 1) = s
      rw [hn, show 2 * ((1 + (s : ℝ)) / 2) - 1 = (s : ℝ) by ring]
      exact projIcc_val zero_le_one s
    change M (t z, θ) = M (s, θ)
    rw [e]

theorem mapsTo_discSphere {A : Set X} {F : C(Disc (q + 3), X)}
    (h : ∀ θ, F (sphereIncl _ θ) ∈ A) : MapsTo F (discSphere (q + 3)) A := fun z hz =>
  h ⟨z.1, mem_sphere_zero_iff_norm.2 hz⟩

theorem disc_class_homotopy {A : Set X} (F G : C(Disc (q + 3), X))
    (H : C(unitInterval × Disc (q + 3), X)) (h0 : ∀ z, H (0, z) = F z) (h1 : ∀ z, H (1, z) = G z)
    (hA : ∀ t θ, H (t, sphereIncl _ θ) ∈ A) (hF : MapsTo F (discSphere (q + 3)) A)
    (hG : MapsTo G (discSphere (q + 3)) A) (n : ℕ) :
    (Relative.inducedMap ℤ (discSphere (q + 3)) A F hF).homologyMap n =
      (Relative.inducedMap ℤ (discSphere (q + 3)) A G hG).homologyMap n :=
  relative_eq_of_homotopy (A := discSphere (q + 3)) (B := A)
    { toContinuousMap := H
      map_zero_left := h0
      map_one_left := h1 }
    (fun t z hz => hA t ⟨z.1, mem_sphere_zero_iff_norm.2 hz⟩) hF hG n

theorem disc_class_shrink {A : Set X} (W N : C(Disc (q + 3), X))
    (M : C(unitInterval × HandleSphere (q + 3), X))
    (hNW : ∀ z w : Disc (q + 3), (w : EuclideanSpace ℝ (Fin (q + 3))) =
      (2 : ℝ) • (z : EuclideanSpace ℝ (Fin (q + 3))) → N z = W w)
    (hNM : ∀ (z : Disc (q + 3)) (t : unitInterval) (θ : HandleSphere (q + 3)),
      (z : EuclideanSpace ℝ (Fin (q + 3))) =
        ((1 + (t : ℝ)) / 2) • (θ : EuclideanSpace ℝ (Fin (q + 3))) → N z = M (t, θ))
    (hM : ∀ t θ, M (t, θ) ∈ A) (hN : MapsTo N (discSphere (q + 3)) A)
    (hW : MapsTo W (discSphere (q + 3)) A) (n : ℕ) :
    (Relative.inducedMap ℤ (discSphere (q + 3)) A N hN).homologyMap n =
      (Relative.inducedMap ℤ (discSphere (q + 3)) A W hW).homologyMap n := by
  have hmem : ∀ (t : unitInterval) (z : Disc (q + 3)),
      ((1 + (t : ℝ)) / 2) • z.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (q + 3))) 1 := by
    intro t z
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [t.2.1])]
    exact (mul_le_mul (by linarith [t.2.2]) (mem_closedBall_zero_iff.1 z.2) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hc : Continuous fun p : unitInterval × Disc (q + 3) =>
      (⟨_, hmem p.1 p.2⟩ : Disc (q + 3)) := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const _).smul
      (continuous_subtype_val.comp continuous_snd)
  refine (disc_class_homotopy W N (N.comp ⟨_, hc⟩) (fun z => ?_) (fun z => ?_) (fun t θ => ?_)
    hW hN n).symm
  · refine hNW _ _ ?_
    change z.1 = (2 : ℝ) • (((1 + ((0 : unitInterval) : ℝ)) / 2) • z.1)
    rw [smul_smul, Set.Icc.coe_zero]
    norm_num
  · refine congrArg N (Subtype.ext ?_)
    change ((1 + ((1 : unitInterval) : ℝ)) / 2) • z.1 = z.1
    rw [Set.Icc.coe_one]
    norm_num
  · have h := hNM ⟨_, hmem t (sphereIncl _ θ)⟩ t θ rfl
    change N ⟨_, hmem t (sphereIncl _ θ)⟩ ∈ A
    rw [h]
    exact hM t θ

theorem disc_class_moving {A : Set X} (L : C(unitInterval × Disc (q + 3), X))
    (N F : C(Disc (q + 3), X)) (M : C(unitInterval × HandleSphere (q + 3), X))
    (hLM : ∀ t θ, L (t, sphereIncl _ θ) = M (t, θ))
    (hNW : ∀ z w : Disc (q + 3), (w : EuclideanSpace ℝ (Fin (q + 3))) =
      (2 : ℝ) • (z : EuclideanSpace ℝ (Fin (q + 3))) → N z = L (0, w))
    (hNM : ∀ (z : Disc (q + 3)) (t : unitInterval) (θ : HandleSphere (q + 3)),
      (z : EuclideanSpace ℝ (Fin (q + 3))) =
        ((1 + (t : ℝ)) / 2) • (θ : EuclideanSpace ℝ (Fin (q + 3))) → N z = M (t, θ))
    (hF : ∀ z, F z = L (1, z)) (hM : ∀ θ, M (1, θ) ∈ A)
    (hNA : MapsTo N (discSphere (q + 3)) A) (hFA : MapsTo F (discSphere (q + 3)) A) (n : ℕ) :
    (Relative.inducedMap ℤ (discSphere (q + 3)) A N hNA).homologyMap n =
      (Relative.inducedMap ℤ (discSphere (q + 3)) A F hFA).homologyMap n := by
  have θ₀ : HandleSphere (q + 3) := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by
    rw [PiLp.norm_single, norm_one])⟩
  let ρ : unitInterval × Disc (q + 3) → ℝ := fun p => (1 + (p.1 : ℝ)) / 2
  have hρ : Continuous ρ :=
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const _
  have hρ0 : ∀ p, 0 < ρ p := fun p => by
    change 0 < (1 + (p.1 : ℝ)) / 2
    linarith [p.1.2.1]
  let t : Disc (q + 3) → unitInterval := fun z => projIcc 0 1 zero_le_one (2 * ‖z.1‖ - 1)
  have ht : Continuous t :=
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val.norm).sub
      continuous_const)
  have hle : ∀ p : unitInterval × Disc (q + 3), ‖p.2.1‖ ≤ ρ p → ‖(ρ p)⁻¹ • p.2.1‖ ≤ 1 := by
    intro p hp
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hρ0 p).le]
    exact (inv_mul_le_one₀ (hρ0 p)).2 hp
  obtain ⟨K, hK1, hK2⟩ := continuous_radial_glue (X := X) θ₀ ρ
    (fun p : unitInterval × Disc (q + 3) => p.2) hρ continuous_snd hρ0
    (fun p => L (p.1, discClamp ((ρ p)⁻¹ • p.2.1)))
    (L.continuous.comp (continuous_fst.prodMk (continuous_discClamp.comp
      ((hρ.inv₀ fun p => (hρ0 p).ne').smul
        (continuous_subtype_val.comp continuous_snd))))).continuousOn
    (fun p => M (t p.1.2, p.2))
    (M.continuous.comp ((ht.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
    (fun p θ hp => by
      have hn : ‖p.2.1‖ = ρ p := by
        rw [hp, norm_smul, norm_sphere_point, mul_one, Real.norm_of_nonneg (hρ0 p).le]
      have e0 : t p.2 = p.1 := by
        change projIcc 0 1 zero_le_one (2 * ‖p.2.1‖ - 1) = p.1
        rw [hn, show 2 * ρ p - 1 = (p.1 : ℝ) by
          change 2 * ((1 + (p.1 : ℝ)) / 2) - 1 = _
          ring]
        exact projIcc_val zero_le_one p.1
      have e1 : discClamp ((ρ p)⁻¹ • p.2.1) = sphereIncl _ θ := by
        refine Subtype.ext ?_
        rw [discClamp_of_le (hle p hn.le), hp, inv_smul_smul₀ (hρ0 p).ne']
        rfl
      change L (p.1, _) = M (t p.2, θ)
      rw [e1, e0, hLM])
  have ht1 : ∀ (z : Disc (q + 3)) (θ : HandleSphere (q + 3)) (a : ℝ), 0 ≤ a →
      z.1 = a • θ.1 → ‖z.1‖ = a := fun z θ a ha h => by
    rw [h, norm_smul, Real.norm_of_nonneg ha, norm_sphere_point, mul_one]
  refine disc_class_homotopy N F K (fun z => ?_) (fun z => ?_) (fun s θ => ?_) hNA hFA n
  · by_cases hz : ‖z.1‖ ≤ 1 / 2
    · have h2 : ‖(2 : ℝ) • z.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        linarith
      have e : ρ (0, z) = 1 / 2 := by
        change (1 + ((0 : unitInterval) : ℝ)) / 2 = 1 / 2
        rw [Set.Icc.coe_zero, add_zero]
      rw [hK1 (0, z) (hz.trans_eq e.symm), hNW z (discClamp ((2 : ℝ) • z.1))
        (discClamp_of_le h2)]
      change L (0, discClamp ((ρ (0, z))⁻¹ • z.1)) = _
      rw [e, show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]
    · have h0 : z.1 ≠ 0 := by
        rw [← norm_pos_iff]
        linarith [not_le.1 hz]
      have hz1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
      set s : unitInterval := ⟨2 * ‖z.1‖ - 1, by linarith [not_le.1 hz], by linarith⟩ with hs
      have hsθ : z.1 = ((1 + (s : ℝ)) / 2) • (collarDirection θ₀ z).1 := by
        rw [show (1 + (s : ℝ)) / 2 = ‖z.1‖ by
          change (1 + (2 * ‖z.1‖ - 1)) / 2 = _
          ring]
        exact (smul_collarDirection θ₀ z h0).symm
      have e : ρ (0, z) = 1 / 2 := by
        change (1 + ((0 : unitInterval) : ℝ)) / 2 = 1 / 2
        rw [Set.Icc.coe_zero, add_zero]
      rw [hNM z s _ hsθ, hK2 (0, z) (collarDirection θ₀ z) ‖z.1‖
        (e.trans_le (not_le.1 hz).le) (smul_collarDirection θ₀ z h0).symm]
      change M (t z, _) = _
      rw [show t z = s from projIcc_of_mem zero_le_one s.2]
  · have e : ρ (1, z) = 1 := by
      change (1 + ((1 : unitInterval) : ℝ)) / 2 = 1
      rw [Set.Icc.coe_one]
      norm_num
    rw [hK1 (1, z) ((mem_closedBall_zero_iff.1 z.2).trans_eq e.symm), hF]
    refine congrArg L (Prod.ext rfl (Subtype.ext ?_))
    change (discClamp ((ρ (1, z))⁻¹ • z.1)).1 = z.1
    rw [e, inv_one, one_smul, discClamp_of_le (mem_closedBall_zero_iff.1 z.2)]
  · have hθ : ‖(sphereIncl (q + 3) θ).1‖ = 1 := norm_sphere_point θ
    by_cases hs : (s : ℝ) = 1
    · have e : ρ (s, sphereIncl _ θ) = 1 := by
        change (1 + (s : ℝ)) / 2 = 1
        rw [hs]
        norm_num
      have hs1 : s = 1 := Subtype.ext hs
      rw [hK1 (s, sphereIncl _ θ) (hθ.trans_le e.symm.le)]
      have e' : discClamp ((ρ (s, sphereIncl _ θ))⁻¹ • (sphereIncl (q + 3) θ).1) =
          sphereIncl _ θ := Subtype.ext (by
        rw [e, inv_one, one_smul, discClamp_of_le hθ.le])
      change L (s, _) ∈ A
      rw [e', hLM, hs1]
      exact hM θ
    · have hlt : ρ (s, sphereIncl _ θ) ≤ 1 := by
        change (1 + (s : ℝ)) / 2 ≤ 1
        linarith [s.2.2]
      rw [hK2 (s, sphereIncl _ θ) θ 1 hlt (one_smul ℝ _).symm]
      have e : t (sphereIncl _ θ) = 1 := by
        change projIcc 0 1 zero_le_one (2 * ‖(sphereIncl (q + 3) θ).1‖ - 1) = 1
        rw [hθ, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
        exact projIcc_right zero_le_one
      change M (t (sphereIncl _ θ), θ) ∈ A
      rw [e]
      exact hM θ

theorem injective_relative_inclusion {A B : Set X} (hAB : A ⊆ B)
    (H : C(unitInterval × X, X)) (h0 : ∀ x, H (0, x) = x) (hA : ∀ t, ∀ x ∈ A, H (t, x) ∈ A)
    (h1 : ∀ x ∈ B, H (1, x) ∈ A) (n : ℕ) :
    Injective ((Relative.inducedMap ℤ A B (ContinuousMap.id X) fun _ h => hAB h).homologyMap
      n) := by
  let r : C(X, X) := H.comp ⟨fun x => ((1 : unitInterval), x), by fun_prop⟩
  have hr : MapsTo r B A := h1
  have hrA : MapsTo r A A := fun x hx => h1 x (hAB hx)
  have hid : MapsTo (ContinuousMap.id X) A A := mapsTo_id A
  have key : ∀ a, (Relative.inducedMap ℤ B A r hr).homologyMap n
      ((Relative.inducedMap ℤ A B (ContinuousMap.id X) fun _ h => hAB h).homologyMap n a) = a := by
    intro a
    refine (WallSurgery.Odd.relativeMap_comp A B A (ContinuousMap.id X) r (fun _ h => hAB h) hr n
      a).trans ?_
    have e : (Relative.inducedMap ℤ A A (r.comp (ContinuousMap.id X))
          (hr.comp fun _ h => hAB h)).homologyMap n =
        (Relative.inducedMap ℤ A A (ContinuousMap.id X) hid).homologyMap n :=
      (relative_eq_of_homotopy (A := A) (B := A)
        ({ toContinuousMap := H
           map_zero_left := h0
           map_one_left := fun _ => rfl } : ContinuousMap.Homotopy (ContinuousMap.id X) r)
        hA hid hrA n).symm
    rw [e]
    exact WallSurgery.Odd.relativeMap_id A hid n a
  intro a b h
  rw [← key a, ← key b, h]

theorem continuousOn_levelTime_joint {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
    (ξ : f.GradientLikeField) (J : Set ℝ) (hJ : ∀ a ∈ J, ∀ p ∈ f.criticalPoints, f p ≠ a) :
    ContinuousOn (fun p : ℝ × c.total => levelTime ξ p.1 p.2)
      {p | p.1 ∈ J ∧ p.2 ∈ levelDomain ξ p.1} := by
  rintro ⟨a, x⟩ ⟨ha, hx⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  set t₀ := levelTime ξ a x with ht₀
  have hmono := strictMono_value_flow ξ hx.1
    (notMem_criticalPoints_of_mem_levelDomain (hJ a ha) hx)
  have h₀ : f (flow ξ t₀ x) = a := apply_levelPush hx
  have h₁ : f (flow ξ (t₀ - ε / 2) x) < a :=
    lt_of_lt_of_eq (hmono (by linarith : t₀ - ε / 2 < t₀)) h₀
  have h₂ : a < f (flow ξ (t₀ + ε / 2) x) :=
    lt_of_eq_of_lt h₀.symm (hmono (by linarith : t₀ < t₀ + ε / 2))
  have hc : ∀ s, Continuous fun p : ℝ × c.total => f (flow ξ s p.2) - p.1 := fun s =>
    (f.contMDiff.continuous.comp ((continuous_flow_point ξ s).comp continuous_snd)).sub
      continuous_fst
  have hI : ∀ᶠ p : ℝ × c.total in 𝓝 (a, x), f p.2 ∈ Ioo (0 : ℝ) 1 :=
    (f.contMDiff.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hx.1)
  have e₁ := (hc (t₀ - ε / 2)).continuousAt.eventually
    (gt_mem_nhds (show f (flow ξ (t₀ - ε / 2) (a, x).2) - (a, x).1 < 0 by
      exact sub_neg.2 h₁))
  have e₂ := (hc (t₀ + ε / 2)).continuousAt.eventually
    (lt_mem_nhds (show 0 < f (flow ξ (t₀ + ε / 2) (a, x).2) - (a, x).1 by
      exact sub_pos.2 h₂))
  have hW : ∀ᶠ p in 𝓝[{p : ℝ × c.total | p.1 ∈ J ∧ p.2 ∈ levelDomain ξ p.1}] (a, x),
      p.1 ∈ J ∧ p.2 ∈ levelDomain ξ p.1 := self_mem_nhdsWithin
  filter_upwards [hW, nhdsWithin_le_nhds e₁, nhdsWithin_le_nhds e₂, nhdsWithin_le_nhds hI]
    with p hp hp₁ hp₂ hpI
  obtain ⟨t, ht, hta⟩ := intermediate_value_Ioo (by linarith : t₀ - ε / 2 ≤ t₀ + ε / 2)
    (f.contMDiff.continuous.comp (continuous_flow_time ξ p.2)).continuousOn
    (show p.1 ∈ Ioo (f (flow ξ (t₀ - ε / 2) p.2)) (f (flow ξ (t₀ + ε / 2) p.2)) from
      ⟨sub_neg.1 hp₁, sub_pos.1 hp₂⟩)
  rw [Real.dist_eq, levelTime_eq (hJ _ hp.1) hpI hta, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

end Novikov.SmoothCobordism.HandleSlide
