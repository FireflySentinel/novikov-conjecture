module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology MeasureTheory
open scoped Pointwise

namespace Novikov.Engulfing

variable {d : ℕ}

def gridPoint (z : Fin d → ℤ) : Fin d → ℝ := fun i => z i

def gridExt (y : Fin d → ℝ) : Option (Fin d) → ℝ := fun a => a.elim 0 y

def gridHigh (y : Fin d → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (gridExt y)

def gridLow (y : Fin d → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (gridExt y)

def gridGauge (y : Fin d → ℝ) : ℝ := gridHigh y - gridLow y

def hat (y : Fin d → ℝ) : ℝ := max 0 (1 - gridGauge y)

theorem gridGauge_lt_iff {y : Fin d → ℝ} {c : ℝ} :
    gridGauge y < c ↔ ∀ a b, gridExt y a - gridExt y b < c := by
  constructor
  · intro h a b
    have h1 : gridExt y a ≤ gridHigh y := Finset.le_sup' _ (Finset.mem_univ a)
    have h2 : gridLow y ≤ gridExt y b := Finset.inf'_le _ (Finset.mem_univ b)
    unfold gridGauge at h
    linarith
  · intro h
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (gridExt y)
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (gridExt y)
    unfold gridGauge gridHigh gridLow
    rw [ha, hb]
    exact h a b

theorem abs_le_gridGauge (y : Fin d → ℝ) (i : Fin d) : |y i| ≤ gridGauge y := by
  have h1 : gridExt y (some i) ≤ gridHigh y := Finset.le_sup' _ (Finset.mem_univ _)
  have h2 : gridLow y ≤ gridExt y (some i) := Finset.inf'_le _ (Finset.mem_univ _)
  have h3 : gridExt y none ≤ gridHigh y := Finset.le_sup' _ (Finset.mem_univ _)
  have h4 : gridLow y ≤ gridExt y none := Finset.inf'_le _ (Finset.mem_univ _)
  change y i ≤ gridHigh y at h1
  change gridLow y ≤ y i at h2
  change (0 : ℝ) ≤ gridHigh y at h3
  change gridLow y ≤ (0 : ℝ) at h4
  unfold gridGauge
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem norm_le_gridGauge (y : Fin d → ℝ) : ‖y‖ ≤ gridGauge y := by
  have h0 : 0 ≤ gridGauge y := by
    have h3 : gridExt y none ≤ gridHigh y := Finset.le_sup' _ (Finset.mem_univ _)
    have h4 : gridLow y ≤ gridExt y none := Finset.inf'_le _ (Finset.mem_univ _)
    unfold gridGauge
    linarith
  exact (pi_norm_le_iff_of_nonneg h0).2 fun i => abs_le_gridGauge y i

theorem continuous_hat : Continuous (hat (d := d)) := by
  have h : ∀ a : Option (Fin d), Continuous fun y : Fin d → ℝ => gridExt y a := by
    intro a
    cases a with
    | none => exact continuous_const
    | some i => exact continuous_apply i
  exact continuous_const.max (continuous_const.sub
    ((Continuous.finset_sup'_apply _ fun a _ => h a).sub
      (Continuous.finset_inf'_apply _ fun a _ => h a)))

theorem hat_nonneg (y : Fin d → ℝ) : 0 ≤ hat y := le_max_left _ _

theorem hat_pos_iff {y : Fin d → ℝ} : 0 < hat y ↔ gridGauge y < 1 := by
  unfold hat
  rw [lt_max_iff]
  simp

def floorCell (x : Fin d → ℝ) (z : Fin d → ℤ) : Set ℝ :=
  Ico (-gridLow (x - gridPoint z)) (1 - gridHigh (x - gridPoint z))

theorem mem_floorCell {x : Fin d → ℝ} {z : Fin d → ℤ} {θ : ℝ} :
    θ ∈ floorCell x z ↔ θ ∈ Ico (0 : ℝ) 1 ∧ ∀ i, ⌊x i + θ⌋ = z i := by
  have hlow : -gridLow (x - gridPoint z) ≤ θ ↔ ∀ a, -θ ≤ gridExt (x - gridPoint z) a := by
    rw [neg_le]
    unfold gridLow
    rw [Finset.le_inf'_iff]
    simp
  have hhigh : θ < 1 - gridHigh (x - gridPoint z) ↔
      ∀ a, gridExt (x - gridPoint z) a < 1 - θ := by
    rw [lt_sub_comm]
    unfold gridHigh
    rw [Finset.sup'_lt_iff]
    simp
  unfold floorCell
  rw [mem_Ico, hlow, hhigh, Option.forall, Option.forall]
  simp only [gridExt, Option.elim_none, Option.elim_some, Pi.sub_apply, gridPoint, mem_Ico]
  constructor
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
    refine ⟨⟨by linarith, by linarith⟩, fun i => Int.floor_eq_iff.2 ⟨?_, ?_⟩⟩
    · have := h1 i
      linarith
    · have := h3 i
      linarith
  · rintro ⟨⟨h0, h1⟩, h⟩
    refine ⟨⟨by linarith, fun i => ?_⟩, ⟨by linarith, fun i => ?_⟩⟩
    · have := (Int.floor_eq_iff.1 (h i)).1
      linarith
    · have := (Int.floor_eq_iff.1 (h i)).2
      linarith

theorem floorCell_subset (x : Fin d → ℝ) (z : Fin d → ℤ) : floorCell x z ⊆ Ico (0 : ℝ) 1 :=
  fun _ h => (mem_floorCell.1 h).1

theorem volume_floorCell (x : Fin d → ℝ) (z : Fin d → ℤ) :
    volume.real (floorCell x z) = hat (x - gridPoint z) := by
  have h : 1 - gridHigh (x - gridPoint z) - -gridLow (x - gridPoint z) =
      1 - gridGauge (x - gridPoint z) := by
    unfold gridGauge
    ring
  rw [floorCell, Real.volume_real_Ico, h, max_comm]
  rfl

def gridBox (x : Fin d → ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (⌊x i⌋ - 1) (⌊x i⌋ + 2)

theorem floor_add_mem_gridBox (x : Fin d → ℝ) {θ : ℝ} (h : θ ∈ Ico (0 : ℝ) 1) :
    (fun i => ⌊x i + θ⌋) ∈ gridBox x := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩
  · have : ⌊x i⌋ ≤ ⌊x i + θ⌋ := Int.floor_le_floor (by linarith [h.1])
    omega
  · have : ⌊x i + θ⌋ ≤ ⌊x i + 1⌋ := Int.floor_le_floor (by linarith [h.2])
    rw [Int.floor_add_one] at this
    omega

theorem mem_gridBox_of_hat_pos {x : Fin d → ℝ} {z : Fin d → ℤ} (h : 0 < hat (x - gridPoint z)) :
    z ∈ gridBox x := by
  have hne : (floorCell x z).Nonempty := by
    refine nonempty_of_measureReal_ne_zero (μ := volume) ?_
    rw [volume_floorCell]
    exact h.ne'
  obtain ⟨θ, hθ⟩ := hne
  obtain ⟨h1, h2⟩ := mem_floorCell.1 hθ
  have : z = fun i => ⌊x i + θ⌋ := funext fun i => (h2 i).symm
  exact this ▸ floor_add_mem_gridBox x h1

theorem integrableOn_indicator_floorCell (x : Fin d → ℝ) (z : Fin d → ℤ) (c : ℝ) :
    IntegrableOn ((floorCell x z).indicator fun _ => c) (Ico (0 : ℝ) 1) volume :=
  (integrableOn_const (by simp)).indicator measurableSet_Ico

theorem integral_indicator_floorCell (x : Fin d → ℝ) (z : Fin d → ℤ) (c : ℝ) :
    ∫ θ in Ico (0 : ℝ) 1, (floorCell x z).indicator (fun _ => c) θ =
      hat (x - gridPoint z) * c := by
  have hm : MeasurableSet (floorCell x z) := measurableSet_Ico
  rw [setIntegral_indicator hm, inter_eq_right.2 (floorCell_subset x z), setIntegral_const,
    volume_floorCell, smul_eq_mul]

theorem integral_sum_floorCell (x : Fin d → ℝ) (s : Finset (Fin d → ℤ)) (hs : gridBox x ⊆ s)
    (c : (Fin d → ℤ) → ℝ) :
    ∑ z ∈ s, hat (x - gridPoint z) * c z =
      ∫ θ in Ico (0 : ℝ) 1, c fun i => ⌊x i + θ⌋ := by
  simp_rw [← integral_indicator_floorCell]
  rw [← integral_finsetSum _ fun z _ => integrableOn_indicator_floorCell x z (c z)]
  refine setIntegral_congr_fun measurableSet_Ico fun θ hθ => ?_
  have hmem : (fun i => ⌊x i + θ⌋) ∈ s := hs (floor_add_mem_gridBox x hθ)
  change ∑ z ∈ s, (floorCell x z).indicator (fun _ => c z) θ = c fun i => ⌊x i + θ⌋
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · exact indicator_of_mem (mem_floorCell.2 ⟨hθ, fun _ => rfl⟩) _
  · intro z _ hz
    exact indicator_of_notMem (fun h => hz (funext fun i => ((mem_floorCell.1 h).2 i).symm)) _

theorem sum_hat (x : Fin d → ℝ) (s : Finset (Fin d → ℤ)) (hs : gridBox x ⊆ s) :
    ∑ z ∈ s, hat (x - gridPoint z) = 1 := by
  have h := integral_sum_floorCell x s hs fun _ => 1
  simp only [mul_one] at h
  rw [h, setIntegral_const]
  simp

theorem integral_floor_add (a : ℝ) : ∫ θ in Ico (0 : ℝ) 1, (⌊a + θ⌋ : ℝ) = a := by
  have h : EqOn (fun θ => (⌊a + θ⌋ : ℝ))
      (fun θ => (⌊a⌋ : ℝ) + (Ico (1 - Int.fract a) 1).indicator (fun _ => (1 : ℝ)) θ)
      (Ico (0 : ℝ) 1) := by
    intro θ hθ
    have ha : a = ⌊a⌋ + Int.fract a := (Int.floor_add_fract a).symm
    have f0 := Int.fract_nonneg a
    have f1 := Int.fract_lt_one a
    by_cases hc : 1 - Int.fract a ≤ θ
    · have : ⌊a + θ⌋ = ⌊a⌋ + 1 := by
        refine Int.floor_eq_iff.2 ⟨?_, ?_⟩ <;> push_cast <;> linarith [hθ.2]
      dsimp only
      rw [indicator_of_mem (show θ ∈ Ico (1 - Int.fract a) 1 from ⟨hc, hθ.2⟩), this]
      push_cast
      ring
    · have : ⌊a + θ⌋ = ⌊a⌋ := by
        refine Int.floor_eq_iff.2 ⟨?_, ?_⟩ <;> linarith [hθ.1, not_le.1 hc]
      dsimp only
      rw [indicator_of_notMem (fun h => hc h.1), this, add_zero]
  have hsub : Ico (1 - Int.fract a) 1 ⊆ Ico (0 : ℝ) 1 :=
    Ico_subset_Ico_left (by linarith [Int.fract_lt_one a])
  rw [setIntegral_congr_fun measurableSet_Ico h, integral_add (integrableOn_const (by simp))
    ((integrableOn_const (by simp)).indicator measurableSet_Ico),
    setIntegral_indicator measurableSet_Ico, inter_eq_right.2 hsub, setIntegral_const,
    setIntegral_const, Real.volume_real_Ico, Real.volume_real_Ico]
  rw [max_eq_left (by norm_num), max_eq_left (by linarith [Int.fract_nonneg a])]
  simp only [smul_eq_mul]
  linear_combination Int.floor_add_fract a

theorem sum_hat_mul (x : Fin d → ℝ) (s : Finset (Fin d → ℤ)) (hs : gridBox x ⊆ s) (i : Fin d) :
    ∑ z ∈ s, hat (x - gridPoint z) * (z i : ℝ) = x i := by
  rw [integral_sum_floorCell x s hs fun z => (z i : ℝ)]
  exact integral_floor_add (x i)

theorem sum_hat_smul_gridPoint (x : Fin d → ℝ) (s : Finset (Fin d → ℤ)) (hs : gridBox x ⊆ s) :
    ∑ z ∈ s, hat (x - gridPoint z) • gridPoint z = x := by
  funext i
  rw [Finset.sum_apply]
  exact sum_hat_mul x s hs i

def gridSupport (x : Fin d → ℝ) : Finset (Fin d → ℤ) :=
  (gridBox x).filter fun z => 0 < hat (x - gridPoint z)

theorem mem_gridSupport {x : Fin d → ℝ} {z : Fin d → ℤ} :
    z ∈ gridSupport x ↔ 0 < hat (x - gridPoint z) := by
  unfold gridSupport
  rw [Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨mem_gridBox_of_hat_pos h, h⟩⟩

theorem hat_eq_zero_of_notMem_gridSupport {x : Fin d → ℝ} {z : Fin d → ℤ}
    (h : z ∉ gridSupport x) : hat (x - gridPoint z) = 0 :=
  le_antisymm (not_lt.1 fun h' => h (mem_gridSupport.2 h')) (hat_nonneg _)

theorem sum_gridSupport {V : Type*} [AddCommGroup V] [Module ℝ V] (x : Fin d → ℝ)
    (a : (Fin d → ℤ) → V) (s : Finset (Fin d → ℤ)) (hs : gridSupport x ⊆ s) :
    ∑ z ∈ gridSupport x, hat (x - gridPoint z) • a z =
      ∑ z ∈ s, hat (x - gridPoint z) • a z :=
  Finset.sum_subset hs fun z _ hz => by rw [hat_eq_zero_of_notMem_gridSupport hz, zero_smul]

def gridInterp {V : Type*} [AddCommGroup V] [Module ℝ V] (a : (Fin d → ℤ) → V)
    (x : Fin d → ℝ) : V :=
  ∑ z ∈ gridSupport x, hat (x - gridPoint z) • a z

section Interp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem sum_hat_gridSupport (x : Fin d → ℝ) : ∑ z ∈ gridSupport x, hat (x - gridPoint z) = 1 := by
  have h := sum_gridSupport x (fun _ => (1 : ℝ)) (gridBox x) (Finset.filter_subset _ _)
  simp only [smul_eq_mul, mul_one] at h
  rw [h, sum_hat x _ Subset.rfl]

theorem gridInterp_eq_sum (x : Fin d → ℝ) (a : (Fin d → ℤ) → V) (s : Finset (Fin d → ℤ))
    (hs : gridSupport x ⊆ s) : gridInterp a x = ∑ z ∈ s, hat (x - gridPoint z) • a z :=
  sum_gridSupport x a s hs

theorem gridInterp_affine (A : (Fin d → ℝ) →ᵃ[ℝ] V) (x : Fin d → ℝ) :
    gridInterp (fun z => A (gridPoint z)) x = A x := by
  have h1 := sum_hat_gridSupport x
  have h2 : ∑ z ∈ gridSupport x, hat (x - gridPoint z) • gridPoint z = x := by
    rw [sum_gridSupport x gridPoint (gridBox x) (Finset.filter_subset _ _),
      sum_hat_smul_gridPoint x _ Subset.rfl]
  have h3 := (gridSupport x).map_affineCombination gridPoint
    (fun z => hat (x - gridPoint z)) h1 A
  rw [(gridSupport x).affineCombination_eq_linear_combination _ _ h1,
    (gridSupport x).affineCombination_eq_linear_combination _ _ h1, h2] at h3
  exact h3.symm

theorem continuous_gridInterp (a : (Fin d → ℤ) → V) : Continuous (gridInterp a) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hsub : ∀ y ∈ ball x 1, gridSupport y ⊆
      Fintype.piFinset fun i => Finset.Icc (⌊x i⌋ - 3) (⌊x i⌋ + 4) := by
    intro y hy z hz
    have h := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hz).1
    refine Fintype.mem_piFinset.2 fun i => ?_
    have hi := Finset.mem_Icc.1 (h i)
    have hd : |y i - x i| < 1 := by
      have := (dist_le_pi_dist y x i).trans_lt (mem_ball.1 hy)
      rwa [Real.dist_eq] at this
    have h1 : ⌊x i⌋ - 1 ≤ ⌊y i⌋ := by
      rw [← Int.floor_sub_one]
      exact Int.floor_le_floor (by linarith [(abs_lt.1 hd).1])
    have h2 : ⌊y i⌋ ≤ ⌊x i⌋ + 1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_le_floor (by linarith [(abs_lt.1 hd).2])
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hc : Continuous fun y => ∑ z ∈ (Fintype.piFinset fun i =>
      Finset.Icc (⌊x i⌋ - 3) (⌊x i⌋ + 4)), hat (y - gridPoint z) • a z :=
    continuous_finsetSum _ fun z _ =>
      (continuous_hat.comp (continuous_id.sub continuous_const)).smul continuous_const
  refine hc.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x one_pos] with y hy
  exact gridInterp_eq_sum y a _ (hsub y hy)

theorem gridInterp_mem_convexHull (a : (Fin d → ℤ) → V) (x : Fin d → ℝ)
    (s : Finset (Fin d → ℤ)) (hs : gridSupport x ⊆ s) : gridInterp a x ∈ convexHull ℝ (a '' s) := by
  refine (convex_convexHull ℝ _).sum_mem (fun z _ => hat_nonneg _) (sum_hat_gridSupport x)
    fun z hz => subset_convexHull ℝ _ ⟨z, hs hz, rfl⟩

theorem dist_gridInterp_le (a : (Fin d → ℤ) → V) (x : Fin d → ℝ) {v : V} {r : ℝ}
    (h : ∀ z ∈ gridSupport x, dist (a z) v ≤ r) : dist (gridInterp a x) v ≤ r := by
  refine convexHull_min (s := a '' gridSupport x) (t := closedBall v r) ?_ (convex_closedBall v r)
    (gridInterp_mem_convexHull a x _ Subset.rfl)
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

theorem gridInterp_congr (a b : (Fin d → ℤ) → V) (x : Fin d → ℝ)
    (h : ∀ z ∈ gridSupport x, a z = b z) : gridInterp a x = gridInterp b x :=
  Finset.sum_congr rfl fun z hz => by rw [h z hz]

theorem gridInterp_update [DecidableEq (Fin d → ℤ)] (a : (Fin d → ℤ) → V) (u : Fin d → ℤ) (p : V)
    (x : Fin d → ℝ) : gridInterp (Function.update a u p) x =
      gridInterp a x + hat (x - gridPoint u) • (p - a u) := by
  set s := insert u (gridSupport x) with hs
  have hsub : gridSupport x ⊆ s := Finset.subset_insert _ _
  have hu : u ∈ s := Finset.mem_insert_self _ _
  rw [gridInterp_eq_sum x _ s hsub, gridInterp_eq_sum x a s hsub,
    ← Finset.add_sum_erase s _ hu, ← Finset.add_sum_erase s _ hu, Function.update_self]
  have : ∑ z ∈ s.erase u, hat (x - gridPoint z) • Function.update a u p z =
      ∑ z ∈ s.erase u, hat (x - gridPoint z) • a z :=
    Finset.sum_congr rfl fun z hz => by rw [Function.update_of_ne (Finset.mem_erase.1 hz).1]
  rw [this, smul_sub]
  abel

end Interp

def IsGridChain (S : Finset (Fin d → ℤ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, (∀ i, a i ≤ b i ∧ b i ≤ a i + 1) ∨ (∀ i, b i ≤ a i ∧ a i ≤ b i + 1)

theorem IsGridChain.mono {S T : Finset (Fin d → ℤ)} (h : IsGridChain S) (hT : T ⊆ S) :
    IsGridChain T := fun a ha b hb => h a (hT ha) b (hT hb)

theorem isGridChain_gridSupport (x : Fin d → ℝ) : IsGridChain (gridSupport x) := by
  have key : ∀ z ∈ gridSupport x, ∃ θ ∈ Ico (0 : ℝ) 1, ∀ i, ⌊x i + θ⌋ = z i := by
    intro z hz
    have hne : (floorCell x z).Nonempty := by
      refine nonempty_of_measureReal_ne_zero (μ := volume) ?_
      rw [volume_floorCell]
      exact (mem_gridSupport.1 hz).ne'
    obtain ⟨θ, hθ⟩ := hne
    exact ⟨θ, (mem_floorCell.1 hθ).1, (mem_floorCell.1 hθ).2⟩
  have le : ∀ (a b : Fin d → ℤ) (s t : ℝ), s ≤ t → s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 →
      (∀ i, ⌊x i + s⌋ = a i) → (∀ i, ⌊x i + t⌋ = b i) → ∀ i, a i ≤ b i ∧ b i ≤ a i + 1 := by
    intro a b s t hst hs ht ha hb i
    refine ⟨?_, ?_⟩
    · rw [← ha, ← hb]
      exact Int.floor_le_floor (by linarith)
    · rw [← ha, ← hb, ← Int.floor_add_one]
      exact Int.floor_le_floor (by linarith [hs.1, ht.2])
  intro a ha b hb
  obtain ⟨s, hs, has⟩ := key a ha
  obtain ⟨t, ht, hbt⟩ := key b hb
  rcases le_total s t with h | h
  · exact Or.inl (le a b s t h hs ht has hbt)
  · exact Or.inr (le b a t s h ht hs hbt has)

theorem le_hat_of_chain {S : Finset (Fin d → ℤ)} (hS : IsGridChain S) (w : (Fin d → ℤ) → ℝ)
    (hw : ∀ z ∈ S, 0 ≤ w z) (hw1 : ∑ z ∈ S, w z = 1) {z : Fin d → ℤ} (hz : z ∈ S) :
    w z ≤ hat ((∑ u ∈ S, w u • gridPoint u) - gridPoint z) := by
  classical
  set x := ∑ u ∈ S, w u • gridPoint u with hx
  set U := (S.erase z).filter fun u => ∀ i, z i ≤ u i with hU
  set A := ∑ u ∈ U, w u with hA
  set L := (S.erase z).filter fun u => ¬ ∀ i, z i ≤ u i with hL
  set B := ∑ u ∈ L, w u with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun u hu =>
    hw u (Finset.mem_of_mem_erase (Finset.mem_filter.1 hu).1)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun u hu =>
    hw u (Finset.mem_of_mem_erase (Finset.mem_filter.1 hu).1)
  have htot : w z + A + B = 1 := by
    rw [hA, hB, hU, hL, add_assoc, Finset.sum_filter_add_sum_filter_not,
      Finset.add_sum_erase S w hz, hw1]
  have hsub : ∀ θ ∈ Ico B (B + w z), ∀ i, ⌊x i + θ⌋ = z i := by
    intro θ hθ i
    have hxi : x i - z i = ∑ u ∈ S.erase z, w u * ((u i : ℝ) - z i) := by
      have : x i - z i = ∑ u ∈ S, w u * ((u i : ℝ) - z i) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hx, Finset.sum_apply]
        rfl
      rw [this, ← Finset.add_sum_erase S _ hz, sub_self, mul_zero, zero_add]
    rw [← Finset.sum_filter_add_sum_filter_not (S.erase z) (fun u => ∀ i, z i ≤ u i), ← hU,
      ← hL] at hxi
    have hup : ∀ u ∈ U, 0 ≤ w u * ((u i : ℝ) - z i) ∧ w u * ((u i : ℝ) - z i) ≤ w u := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      have h0 := hw u (Finset.mem_of_mem_erase hu1)
      have h1 : z i ≤ u i := hu2 i
      have h2 : u i ≤ z i + 1 := by
        rcases hS z hz u (Finset.mem_of_mem_erase hu1) with h | h
        · exact (h i).2
        · exact (h i).1.trans (by omega)
      have c1 : (0 : ℝ) ≤ (u i : ℝ) - z i := sub_nonneg.2 (by exact_mod_cast h1)
      have c2 : (u i : ℝ) - z i ≤ 1 := by
        rw [sub_le_iff_le_add']
        exact_mod_cast h2
      exact ⟨mul_nonneg h0 c1, mul_le_of_le_one_right h0 c2⟩
    have hlow : ∀ u ∈ L, -w u ≤ w u * ((u i : ℝ) - z i) ∧ w u * ((u i : ℝ) - z i) ≤ 0 := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      have h0 := hw u (Finset.mem_of_mem_erase hu1)
      have h : ∀ i, u i ≤ z i ∧ z i ≤ u i + 1 := by
        rcases hS z hz u (Finset.mem_of_mem_erase hu1) with h | h
        · exact absurd (fun i => (h i).1) hu2
        · exact h
      have c1 : (u i : ℝ) - z i ≤ 0 := sub_nonpos.2 (by exact_mod_cast (h i).1)
      have c2 : -1 ≤ (u i : ℝ) - z i := by
        have : (z i : ℝ) ≤ u i + 1 := by exact_mod_cast (h i).2
        linarith
      refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos h0 c1⟩
      have := mul_le_mul_of_nonneg_left c2 h0
      linarith
    have s1 : 0 ≤ ∑ u ∈ U, w u * ((u i : ℝ) - z i) := Finset.sum_nonneg fun u hu => (hup u hu).1
    have s2 : ∑ u ∈ U, w u * ((u i : ℝ) - z i) ≤ A := Finset.sum_le_sum fun u hu => (hup u hu).2
    have s3 : -B ≤ ∑ u ∈ L, w u * ((u i : ℝ) - z i) := by
      rw [hB, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun u hu => (hlow u hu).1
    have s4 : ∑ u ∈ L, w u * ((u i : ℝ) - z i) ≤ 0 := Finset.sum_nonpos fun u hu => (hlow u hu).2
    refine Int.floor_eq_iff.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcell : Ico B (B + w z) ⊆ floorCell x z := by
    intro θ hθ
    exact mem_floorCell.2 ⟨⟨hB0.trans hθ.1, by linarith [hθ.2]⟩, hsub θ hθ⟩
  have := measureReal_mono (μ := volume) hcell
    (show volume (floorCell x z) ≠ ⊤ by simp [floorCell])
  rwa [volume_floorCell, Real.volume_real_Ico, add_sub_cancel_left,
    max_eq_left (hw z hz)] at this

theorem gridSupport_subset_of_mem_convexHull {S : Finset (Fin d → ℤ)} (hS : IsGridChain S)
    {x : Fin d → ℝ} (hx : x ∈ convexHull ℝ (gridPoint '' (S : Set (Fin d → ℤ)))) :
    gridSupport x ⊆ S := by
  classical
  have inj : Injective (gridPoint (d := d)) := fun a b h =>
    funext fun i => Int.cast_injective (α := ℝ) (congrFun h i)
  rw [← Finset.coe_image, Finset.mem_convexHull'] at hx
  obtain ⟨w, hw, hw1, hwx⟩ := hx
  rw [Finset.sum_image inj.injOn] at hw1 hwx
  have hle : ∀ z ∈ S, w (gridPoint z) ≤ hat (x - gridPoint z) := fun z hz => by
    rw [← hwx]
    exact le_hat_of_chain hS (fun u => w (gridPoint u))
      (fun u hu => hw _ (Finset.mem_image_of_mem _ hu)) hw1 hz
  intro z hz
  by_contra hzS
  have h2 := sum_hat x (insert z (S ∪ gridBox x))
    (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  have h3 : ∑ u ∈ insert z S, hat (x - gridPoint u) ≤ 1 := by
    rw [← h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset_insert _ Finset.subset_union_left) fun _ _ _ => hat_nonneg _
  rw [Finset.sum_insert hzS] at h3
  have h4 : 1 ≤ ∑ u ∈ S, hat (x - gridPoint u) := hw1 ▸ Finset.sum_le_sum hle
  have h5 := mem_gridSupport.1 hz
  linarith

theorem mem_convexHull_gridSupport (x : Fin d → ℝ) :
    x ∈ convexHull ℝ (gridPoint '' (gridSupport x : Set (Fin d → ℤ))) := by
  have h := gridInterp_mem_convexHull gridPoint x _ Subset.rfl
  have e : gridInterp gridPoint x = x := gridInterp_affine (AffineMap.id ℝ (Fin d → ℝ)) x
  rwa [e] at h

def gridSimplex (m : ℕ) (S : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  convexHull ℝ ((fun z => (m : ℝ)⁻¹ • gridPoint z) '' (S : Set (Fin d → ℤ)))

def orderedSimplex (d : ℕ) : Set (Fin d → ℝ) := {x | Monotone x ∧ ∀ i, x i ∈ Icc (0 : ℝ) 1}

theorem isCompact_orderedSimplex : IsCompact (orderedSimplex d) := by
  have h : orderedSimplex d = {x | Monotone x} ∩ univ.pi fun _ => Icc (0 : ℝ) 1 := by
    ext x
    simp only [orderedSimplex, mem_ofPred_eq, mem_inter_iff, mem_univ_pi]
  rw [h]
  refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_left ?_
  have : {x : Fin d → ℝ | Monotone x} = ⋂ i, ⋂ j, ⋂ _ : i ≤ j, {x | x i ≤ x j} := by
    ext x
    simp [Monotone]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply i) (continuous_apply j)

theorem convex_orderedSimplex : Convex ℝ (orderedSimplex d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i j hij => ?_, fun i => convex_Icc (0 : ℝ) 1 (hx.2 i) (hy.2 i) ha hb hab⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 hij) ha)
    (mul_le_mul_of_nonneg_left (hy.1 hij) hb)

def IsMeshSimplex (m : ℕ) (S : Finset (Fin d → ℤ)) : Prop :=
  IsGridChain S ∧ ∀ z ∈ S, (m : ℝ)⁻¹ • gridPoint z ∈ orderedSimplex d

theorem IsMeshSimplex.subset {m : ℕ} {S : Finset (Fin d → ℤ)} (h : IsMeshSimplex m S) :
    gridSimplex m S ⊆ orderedSimplex d :=
  convexHull_min (image_subset_iff.2 h.2) convex_orderedSimplex

theorem gridSimplex_eq_smul (m : ℕ) (S : Finset (Fin d → ℤ)) :
    gridSimplex m S = (m : ℝ)⁻¹ • convexHull ℝ (gridPoint '' (S : Set (Fin d → ℤ))) := by
  unfold gridSimplex
  rw [← convexHull_smul]
  congr 1
  rw [← image_smul, image_image]

theorem smul_mem_of_mem_gridSimplex {m : ℕ} (hm : 0 < m) {S : Finset (Fin d → ℤ)}
    {y : Fin d → ℝ} (hy : y ∈ gridSimplex m S) :
    (m : ℝ) • y ∈ convexHull ℝ (gridPoint '' (S : Set (Fin d → ℤ))) := by
  rw [gridSimplex_eq_smul] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  change (m : ℝ) • (m : ℝ)⁻¹ • v ∈ _
  rwa [smul_inv_smul₀ (by exact_mod_cast hm.ne')]

theorem gridSupport_subset_of_mem_gridSimplex {m : ℕ} (hm : 0 < m) {S : Finset (Fin d → ℤ)}
    (hS : IsGridChain S) {y : Fin d → ℝ} (hy : y ∈ gridSimplex m S) :
    gridSupport ((m : ℝ) • y) ⊆ S :=
  gridSupport_subset_of_mem_convexHull hS (smul_mem_of_mem_gridSimplex hm hy)

theorem mem_gridSimplex_gridSupport {m : ℕ} (hm : 0 < m) (y : Fin d → ℝ) :
    y ∈ gridSimplex m (gridSupport ((m : ℝ) • y)) := by
  rw [gridSimplex_eq_smul]
  refine ⟨(m : ℝ) • y, mem_convexHull_gridSupport _, ?_⟩
  change (m : ℝ)⁻¹ • (m : ℝ) • y = y
  rw [inv_smul_smul₀ (by exact_mod_cast hm.ne')]

theorem isMeshSimplex_gridSupport {m : ℕ} (hm : 0 < m) {y : Fin d → ℝ}
    (hy : y ∈ orderedSimplex d) : IsMeshSimplex m (gridSupport ((m : ℝ) • y)) := by
  refine ⟨isGridChain_gridSupport _, fun z hz => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hne : (floorCell ((m : ℝ) • y) z).Nonempty := by
    refine nonempty_of_measureReal_ne_zero (μ := volume) ?_
    rw [volume_floorCell]
    exact (mem_gridSupport.1 hz).ne'
  obtain ⟨θ, hθ⟩ := hne
  obtain ⟨h1, h2⟩ := mem_floorCell.1 hθ
  have hz' : ∀ i, z i = ⌊(m : ℝ) * y i + θ⌋ := fun i => (h2 i).symm
  have h0 : ∀ i, 0 ≤ z i := fun i => by
    rw [hz', Int.le_floor]
    have := mul_nonneg hm'.le (hy.2 i).1
    push_cast
    linarith [h1.1]
  have hle : ∀ i, z i ≤ m := fun i => by
    have : ⌊(m : ℝ) * y i + θ⌋ < (m : ℤ) + 1 := by
      rw [Int.floor_lt]
      have := mul_le_mul_of_nonneg_left (hy.2 i).2 hm'.le
      push_cast
      linarith [h1.2]
    rw [hz']
    omega
  refine ⟨fun i j hij => ?_, fun i => ⟨?_, ?_⟩⟩
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hm'.le)
    change (z i : ℝ) ≤ z j
    rw [hz', hz']
    exact_mod_cast Int.floor_le_floor
      (add_le_add (mul_le_mul_of_nonneg_left (hy.1 hij) hm'.le) le_rfl)
  · exact mul_nonneg (inv_nonneg.2 hm'.le) (show (0 : ℝ) ≤ (z i : ℝ) by exact_mod_cast h0 i)
  · change (m : ℝ)⁻¹ * (z i : ℝ) ≤ 1
    rw [inv_mul_le_one₀ hm']
    exact_mod_cast hle i

theorem dist_le_of_hat_pos {m : ℕ} (hm : 0 < m) {y : Fin d → ℝ} {z : Fin d → ℤ}
    (h : 0 < hat ((m : ℝ) • y - gridPoint z)) : dist y ((m : ℝ)⁻¹ • gridPoint z) ≤ (m : ℝ)⁻¹ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := (norm_le_gridGauge _).trans (hat_pos_iff.1 h).le
  have e : y - (m : ℝ)⁻¹ • gridPoint z = (m : ℝ)⁻¹ • ((m : ℝ) • y - gridPoint z) := by
    rw [smul_sub, inv_smul_smul₀ hm'.ne']
  rw [dist_eq_norm, e, norm_smul, norm_inv, Real.norm_natCast]
  exact mul_le_of_le_one_right (inv_nonneg.2 hm'.le) h1

theorem dist_le_of_mem_gridSimplex {m : ℕ} (hm : 0 < m) {S : Finset (Fin d → ℤ)}
    (hS : IsGridChain S) {y : Fin d → ℝ} (hy : y ∈ gridSimplex m S) {z : Fin d → ℤ}
    (hz : z ∈ S) : dist y ((m : ℝ)⁻¹ • gridPoint z) ≤ (m : ℝ)⁻¹ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine convexHull_min (s := (fun w => (m : ℝ)⁻¹ • gridPoint w) '' (S : Set (Fin d → ℤ)))
    (t := closedBall ((m : ℝ)⁻¹ • gridPoint z) (m : ℝ)⁻¹) ?_ (convex_closedBall _ _) hy
  rintro _ ⟨w, hw, rfl⟩
  have hb : ‖gridPoint w - gridPoint z‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h : |w i - z i| ≤ 1 := by
      rw [abs_le]
      rcases hS z hz w hw with h | h <;> have := h i <;> omega
    rw [Real.norm_eq_abs]
    change |(w i : ℝ) - (z i : ℝ)| ≤ 1
    exact_mod_cast h
  rw [mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, norm_inv, Real.norm_natCast]
  exact mul_le_of_le_one_right (inv_nonneg.2 hm'.le) hb

theorem gridGauge_smul {c : ℝ} (hc : 0 < c) {y : Fin d → ℝ} {b : ℝ} :
    gridGauge (c • y) < c * b ↔ gridGauge y < b := by
  have e : ∀ a, gridExt (c • y) a = c * gridExt y a := by
    intro a
    cases a <;> simp [gridExt]
  simp only [gridGauge_lt_iff, e, ← mul_sub, mul_lt_mul_iff_right₀ hc]

theorem hat_pos_of_fine {r : ℕ} (hr : 0 < r) {x : Fin d → ℝ} {w z : Fin d → ℤ}
    (hw : 0 < hat ((r : ℝ) • x - gridPoint w))
    (hz : 0 < hat ((r : ℝ)⁻¹ • gridPoint w - gridPoint z)) :
    0 < hat (x - gridPoint z) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [hat_pos_iff] at *
  have h1 : gridGauge (gridPoint w - (r : ℝ) • gridPoint z) < r := by
    have e : gridPoint w - (r : ℝ) • gridPoint z =
        (r : ℝ) • ((r : ℝ)⁻¹ • gridPoint w - gridPoint z) := by
      rw [smul_sub, smul_inv_smul₀ hr'.ne']
    rw [e]
    have := (gridGauge_smul hr' (b := 1)).2 hz
    rwa [mul_one] at this
  have hint : ∀ a b, gridExt (gridPoint w - (r : ℝ) • gridPoint z) a -
      gridExt (gridPoint w - (r : ℝ) • gridPoint z) b ≤ (r : ℝ) - 1 := by
    have he : ∀ a, ∃ k : ℤ, gridExt (gridPoint w - (r : ℝ) • gridPoint z) a = k := by
      intro a
      cases a with
      | none => exact ⟨0, by simp [gridExt]⟩
      | some i => exact ⟨w i - r * z i, by simp [gridExt, gridPoint]⟩
    intro a b
    obtain ⟨k, hk⟩ := he a
    obtain ⟨l, hl⟩ := he b
    have := gridGauge_lt_iff.1 h1 a b
    rw [hk, hl] at this ⊢
    have h2 : k - l < (r : ℤ) := by exact_mod_cast this
    have h3 : k - l ≤ (r : ℤ) - 1 := by omega
    exact_mod_cast h3
  have h2 : gridGauge ((r : ℝ) • x - (r : ℝ) • gridPoint z) < r * 1 := by
    rw [mul_one, gridGauge_lt_iff]
    intro a b
    have e : ∀ c, gridExt ((r : ℝ) • x - (r : ℝ) • gridPoint z) c =
        gridExt ((r : ℝ) • x - gridPoint w) c +
          gridExt (gridPoint w - (r : ℝ) • gridPoint z) c := by
      intro c
      cases c <;> simp [gridExt]
    rw [e, e]
    have := gridGauge_lt_iff.1 hw a b
    have := hint a b
    linarith
  rw [← smul_sub] at h2
  exact (gridGauge_smul hr').1 h2

theorem gridSupport_fine {m r : ℕ} (hm : 0 < m) (hr : 0 < r) {S : Finset (Fin d → ℤ)}
    (hS : IsGridChain S) {y : Fin d → ℝ} (hy : y ∈ gridSimplex m S) {w : Fin d → ℤ}
    (hw : w ∈ gridSupport (((m * r : ℕ) : ℝ) • y)) :
    ((m * r : ℕ) : ℝ)⁻¹ • gridPoint w ∈ gridSimplex m S := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set x := (m : ℝ) • y with hx
  have hxS := gridSupport_subset_of_mem_gridSimplex hm hS hy
  have hwx : 0 < hat ((r : ℝ) • x - gridPoint w) := by
    have := mem_gridSupport.1 hw
    rwa [show ((m * r : ℕ) : ℝ) • y = (r : ℝ) • x by
      rw [hx, smul_smul, Nat.cast_mul, mul_comm]] at this
  have hsub : gridSupport ((r : ℝ)⁻¹ • gridPoint w) ⊆ S := fun z hz =>
    hxS (mem_gridSupport.2 (hat_pos_of_fine hr hwx (mem_gridSupport.1 hz)))
  rw [gridSimplex_eq_smul]
  refine ⟨(r : ℝ)⁻¹ • gridPoint w, convexHull_mono (image_mono (Finset.coe_subset.2 hsub))
    (mem_convexHull_gridSupport _), ?_⟩
  change (m : ℝ)⁻¹ • (r : ℝ)⁻¹ • gridPoint w = _
  rw [smul_smul, Nat.cast_mul, mul_inv]

theorem IsGridChain.card_le {S : Finset (Fin d → ℤ)} (hS : IsGridChain S) : S.card ≤ d + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have mono : ∀ a ∈ S, ∀ b ∈ S, (∑ i, a i) ≤ ∑ i, b i → ∀ i, a i ≤ b i := by
    intro a ha b hb hab i
    rcases hS a ha b hb with h | h
    · exact (h i).1
    · have he : ∑ i, b i = ∑ i, a i :=
        le_antisymm (Finset.sum_le_sum fun j _ => (h j).1) hab
      have := (Finset.sum_eq_sum_iff_of_le fun j _ => (h j).1).1 he i (Finset.mem_univ i)
      omega
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image (fun z => ∑ i, z i) hne
  have hinj : Set.InjOn (fun z : Fin d → ℤ => ∑ i, z i) S := by
    intro b hb c hc hbc
    exact funext fun i => le_antisymm (mono b hb c hc hbc.le i) (mono c hc b hb hbc.ge i)
  have himg : S.image (fun z : Fin d → ℤ => ∑ i, z i) ⊆
      Finset.Icc (∑ i, a i) ((∑ i, a i) + d) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
    have hab := mono a ha b hb (hmin b hb)
    refine Finset.mem_Icc.2 ⟨hmin b hb, ?_⟩
    have h1 : ∀ i, b i ≤ a i + 1 := by
      intro i
      rcases hS a ha b hb with h | h
      · exact (h i).2
      · have := (h i).1
        omega
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
  have := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn hinj, Int.card_Icc] at this
  omega

theorem gridGauge_le_two_mul_norm (y : Fin d → ℝ) : gridGauge y ≤ 2 * ‖y‖ := by
  have h : ∀ a, |gridExt y a| ≤ ‖y‖ := by
    intro a
    cases a with
    | none => simp [gridExt]
    | some i =>
      change |y i| ≤ ‖y‖
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm y i
  have h1 : gridHigh y ≤ ‖y‖ :=
    Finset.sup'_le _ _ fun a _ => (le_abs_self _).trans (h a)
  have h2 : -‖y‖ ≤ gridLow y :=
    Finset.le_inf' _ _ fun a _ => neg_le.1 ((neg_le_abs _).trans (h a))
  unfold gridGauge
  linarith

theorem hat_eq_of_chain {S : Finset (Fin d → ℤ)} (hS : IsGridChain S) (w : (Fin d → ℤ) → ℝ)
    (hw : ∀ z ∈ S, 0 ≤ w z) (hw1 : ∑ z ∈ S, w z = 1) {z : Fin d → ℤ} (hz : z ∈ S) :
    hat ((∑ u ∈ S, w u • gridPoint u) - gridPoint z) = w z := by
  classical
  set x := ∑ u ∈ S, w u • gridPoint u with hx
  have hle : ∀ u ∈ S, w u ≤ hat (x - gridPoint u) := fun u hu => le_hat_of_chain hS w hw hw1 hu
  have h1 := sum_hat x (S ∪ gridBox x) Finset.subset_union_right
  have h2 : ∑ u ∈ S, hat (x - gridPoint u) ≤ 1 := by
    rw [← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => hat_nonneg _
  have h3 : ∑ u ∈ S, w u = ∑ u ∈ S, hat (x - gridPoint u) :=
    le_antisymm (Finset.sum_le_sum hle) (hw1 ▸ h2)
  exact ((Finset.sum_eq_sum_iff_of_le hle).1 h3 z hz).symm

theorem affineIndependent_gridPoint {S : Finset (Fin d → ℤ)} (hS : IsGridChain S) :
    AffineIndependent ℝ fun z : S => gridPoint (z : Fin d → ℤ) := by
  classical
  rw [affineIndependent_iff]
  intro s w hw0 hwP i hi
  set u : (Fin d → ℤ) → ℝ := fun z =>
    if hz : z ∈ S then (if (⟨z, hz⟩ : S) ∈ s then w ⟨z, hz⟩ else 0) else 0 with hu
  have huval : ∀ a : S, u a = if a ∈ s then w a else 0 := fun a => by
    rw [hu]
    exact dite_eq_left a.2
  have conv : ∀ {V : Type} [AddCommMonoid V] (g : (Fin d → ℤ) → V) (f : S → V),
      (∀ a : S, g a = if a ∈ s then f a else 0) → ∑ z ∈ S, g z = ∑ a ∈ s, f a := by
    intro V _ g f h
    rw [← Finset.sum_coe_sort S g]
    simp_rw [h]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have u0 : ∑ z ∈ S, u z = 0 := by rw [conv u w huval, hw0]
  have uP : ∑ z ∈ S, u z • gridPoint z = 0 := by
    rw [← Finset.sum_coe_sort S fun z => u z • gridPoint z]
    have : ∀ a : S, u a • gridPoint (a : Fin d → ℤ) =
        if a ∈ s then w a • gridPoint (a : Fin d → ℤ) else 0 := fun a => by
      rw [huval]
      split
      · rfl
      · exact zero_smul _ _
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, hwP]
  have hSne : S.Nonempty := ⟨i, i.2⟩
  set n : ℝ := (S.card : ℝ) with hn
  have n0 : 0 < n := by
    rw [hn]
    exact_mod_cast hSne.card_pos
  set M := ∑ z ∈ S, |u z| with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set t : ℝ := (n * (M + 1))⁻¹ with ht
  have t0 : 0 < t := inv_pos.2 (mul_pos n0 (by linarith))
  set v : (Fin d → ℤ) → ℝ := fun z => n⁻¹ + t * u z with hv
  have vpos : ∀ z ∈ S, 0 ≤ v z := by
    intro z hz
    have h1 : |u z| ≤ M := Finset.single_le_sum (fun y _ => abs_nonneg (u y)) hz
    have h2 : t * |u z| ≤ n⁻¹ := by
      rw [ht, mul_inv, mul_assoc]
      refine mul_le_of_le_one_right (inv_nonneg.2 n0.le) ?_
      rw [inv_mul_le_one₀ (by linarith)]
      linarith
    have h3 := mul_le_mul_of_nonneg_left (neg_abs_le (u z)) t0.le
    rw [mul_neg] at h3
    change 0 ≤ n⁻¹ + t * u z
    linarith
  have sconst : ∑ _z ∈ S, n⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← hn, mul_inv_cancel₀ n0.ne']
  have v1 : ∑ z ∈ S, v z = 1 := by
    simp only [hv]
    rw [Finset.sum_add_distrib, sconst, ← Finset.mul_sum, u0, mul_zero, add_zero]
  have c1 : ∑ _z ∈ S, n⁻¹ = 1 := sconst
  have pts : ∑ z ∈ S, v z • gridPoint z = ∑ z ∈ S, n⁻¹ • gridPoint z := by
    simp only [hv, add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum (r := t), uP, smul_zero, add_zero]
  have a := hat_eq_of_chain hS v vpos v1 i.2
  have b := hat_eq_of_chain hS (fun _ => n⁻¹) (fun _ _ => inv_nonneg.2 n0.le) c1 i.2
  rw [pts, b] at a
  have : t * u i = 0 := by
    change n⁻¹ = n⁻¹ + t * u i at a
    linarith
  have hui := (mul_eq_zero.1 this).resolve_left t0.ne'
  rwa [huval, ite_eq_left hi] at hui

theorem gridInterp_centerMass {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Finset (Fin d → ℤ)} (hS : IsGridChain S) (a : (Fin d → ℤ) → V) (t : Finset κ)
    (β : κ → ℝ) (y : κ → Fin d → ℝ) (hβ : ∀ j ∈ t, 0 ≤ β j) (hβ1 : ∑ j ∈ t, β j = 1)
    (hy : ∀ j ∈ t, y j ∈ convexHull ℝ (gridPoint '' (S : Set (Fin d → ℤ)))) :
    gridInterp a (∑ j ∈ t, β j • y j) = ∑ j ∈ t, β j • gridInterp a (y j) := by
  have sub : ∀ j ∈ t, gridSupport (y j) ⊆ S := fun j hj =>
    gridSupport_subset_of_mem_convexHull hS (hy j hj)
  have hx : ∑ j ∈ t, β j • y j ∈ convexHull ℝ (gridPoint '' (S : Set (Fin d → ℤ))) :=
    (convex_convexHull ℝ _).sum_mem hβ hβ1 hy
  set w : (Fin d → ℤ) → ℝ := fun z => ∑ j ∈ t, β j * hat (y j - gridPoint z) with hw
  have w0 : ∀ z ∈ S, 0 ≤ w z := fun z _ =>
    Finset.sum_nonneg fun j hj => mul_nonneg (hβ j hj) (hat_nonneg _)
  have one : ∀ j ∈ t, ∑ z ∈ S, hat (y j - gridPoint z) = 1 := fun j hj => by
    have h := sum_gridSupport (y j) (fun _ => (1 : ℝ)) S (sub j hj)
    simp only [smul_eq_mul, mul_one] at h
    rw [← h, sum_hat_gridSupport]
  have w1 : ∑ z ∈ S, w z = 1 := by
    simp only [hw]
    rw [Finset.sum_comm, ← hβ1]
    exact Finset.sum_congr rfl fun j hj => by rw [← Finset.mul_sum, one j hj, mul_one]
  have pt : ∑ z ∈ S, w z • gridPoint z = ∑ j ∈ t, β j • y j := by
    simp only [hw, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.smul_sum]
    have h : ∑ z ∈ S, hat (y j - gridPoint z) • gridPoint z = y j := by
      rw [← sum_gridSupport (y j) gridPoint S (sub j hj)]
      exact gridInterp_affine (AffineMap.id ℝ (Fin d → ℝ)) (y j)
    rw [h]
  have key : ∀ z ∈ S, hat ((∑ j ∈ t, β j • y j) - gridPoint z) = w z := fun z hz => by
    rw [← pt]
    exact hat_eq_of_chain hS w w0 w1 hz
  rw [gridInterp_eq_sum _ a S (gridSupport_subset_of_mem_convexHull hS hx)]
  calc ∑ z ∈ S, hat ((∑ j ∈ t, β j • y j) - gridPoint z) • a z
      = ∑ z ∈ S, ∑ j ∈ t, (β j * hat (y j - gridPoint z)) • a z := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [key z hz]
        exact Finset.sum_smul
    _ = ∑ j ∈ t, β j • gridInterp a (y j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [gridInterp_eq_sum _ a S (sub j hj), Finset.smul_sum]
        exact Finset.sum_congr rfl fun z _ => mul_smul _ _ _

end Novikov.Engulfing
