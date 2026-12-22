module

public import Novikov.SmoothStructure.Handle.CollarChart
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov.Collaring

variable {p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace p) M]
  [IsManifold (manifoldModel p) ∞ M]

def CollarEmbedding.trans (κ : CollarEmbedding p M)
    (D : (M × Time) ≃ₘ^∞⟮collarModel p, collarModel p⟯ (M × Time))
    (hD : ∀ x, D (x, atTime 0) = (x, atTime 0)) : CollarEmbedding p M where
  toFun z := κ.toFun (D z)
  invFun w := D.symm (κ.invFun w)
  source := D ⁻¹' κ.source
  target := κ.target
  map_source' _ h := κ.map_source h
  map_target' w h := by
    change D (D.symm (κ.invFun w)) ∈ κ.source
    rw [D.apply_symm_apply]
    exact κ.map_target h
  left_inv' z h := by
    rw [show κ.invFun (κ.toFun (D z)) = D z from κ.left_inv h, D.symm_apply_apply]
  right_inv' w h := by
    rw [D.apply_symm_apply]
    exact κ.right_inv h
  open_source := κ.open_source.preimage D.continuous
  open_target := κ.open_target
  contMDiffOn_toFun := κ.contMDiffOn_toFun.comp D.contMDiff.contMDiffOn fun _ h => h
  contMDiffOn_invFun := D.symm.contMDiff.comp_contMDiffOn κ.contMDiffOn_invFun
  zero_mem x := by
    change D (x, atTime 0) ∈ κ.source
    rw [hD]
    exact κ.zero_mem x
  map_zero x := by
    rw [hD]
    exact κ.map_zero x

namespace CollarIsotopy

variable (H : CollarIsotopy p M)

omit [IsManifold (manifoldModel p) ∞ M] in
theorem apply_eq (l : ℝ) (z : M × Time) :
    H.toDiffeomorph (l, z) = (l, (H.toDiffeomorph (l, z)).2) :=
  Prod.ext (H.fst_apply (l, z)) rfl

omit [IsManifold (manifoldModel p) ∞ M] in
theorem symm_apply_eq (l : ℝ) (z : M × Time) :
    H.toDiffeomorph.symm (l, z) = (l, (H.toDiffeomorph.symm (l, z)).2) := by
  refine Prod.ext ?_ rfl
  have h := H.fst_apply (H.toDiffeomorph.symm (l, z))
  change (H.toDiffeomorph (H.toDiffeomorph.symm (l, z))).1 = _ at h
  rw [H.toDiffeomorph.apply_symm_apply] at h
  exact h.symm

def slice (l : ℝ) : (M × Time) ≃ₘ^∞⟮collarModel p, collarModel p⟯ (M × Time) where
  toFun z := (H.toDiffeomorph (l, z)).2
  invFun w := (H.toDiffeomorph.symm (l, w)).2
  left_inv z := by
    change (H.toDiffeomorph.symm (l, (H.toDiffeomorph (l, z)).2)).2 = z
    rw [← H.apply_eq, H.toDiffeomorph.symm_apply_apply]
  right_inv w := by
    change (H.toDiffeomorph (l, (H.toDiffeomorph.symm (l, w)).2)).2 = w
    rw [← H.symm_apply_eq, H.toDiffeomorph.apply_symm_apply]
  contMDiff_toFun :=
    contMDiff_snd.comp (H.toDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  contMDiff_invFun :=
    contMDiff_snd.comp (H.toDiffeomorph.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))

def refl (p : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace p) M] :
    CollarIsotopy p M where
  toDiffeomorph := Diffeomorph.refl _ _ _
  fst_apply _ := rfl
  zero_apply _ := rfl

def trans (H K : CollarIsotopy p M) : CollarIsotopy p M where
  toDiffeomorph := H.toDiffeomorph.trans K.toDiffeomorph
  fst_apply z := by
    change (K.toDiffeomorph (H.toDiffeomorph z)).1 = z.1
    exact (K.fst_apply _).trans (H.fst_apply z)
  zero_apply z := by
    change K.toDiffeomorph (H.toDiffeomorph (0, z)) = (0, z)
    rw [show H.toDiffeomorph (0, z) = (0, z) from H.zero_apply z]
    exact K.zero_apply z

def symm : CollarIsotopy p M where
  toDiffeomorph := H.toDiffeomorph.symm
  fst_apply z := by
    change (H.toDiffeomorph.symm z).1 = z.1
    exact (congrArg Prod.fst (H.symm_apply_eq z.1 z.2) :)
  zero_apply z := by
    change H.toDiffeomorph.symm (0, z) = (0, z)
    conv_lhs => rw [show ((0 : ℝ), z) = H.toDiffeomorph (0, z) from (H.zero_apply z).symm]
    exact H.toDiffeomorph.symm_apply_apply _

end CollarIsotopy

theorem exists_interpolation (Q : FibreChange p M) :
    ∃ H : CollarIsotopy p M, ∀ l z, H.toDiffeomorph (l, z)
      = (l, z.1, atTime ((1 - step l) * time z.2 + step l * Q.toFun z)) := by
  let y : ℝ → M × Time → ℝ := fun l z => (1 - step l) * time z.2 + step l * Q.toFun z
  have y0 : ∀ l z, 0 ≤ y l z := fun l z =>
    add_nonneg (mul_nonneg (sub_nonneg.2 (step_le_one l)) (time_nonneg _))
      (mul_nonneg (step_nonneg l) (Q.nonneg z))
  have ys : ContMDiff (parameterModel p) 𝓘(ℝ, ℝ) ∞ fun w : ℝ × M × Time => y w.1 w.2 := by
    have sl : ContMDiff (parameterModel p) 𝓘(ℝ, ℝ) ∞ fun w : ℝ × M × Time => step w.1 :=
      contDiff_step.contMDiff.comp contMDiff_fst
    exact ((contMDiff_const.sub sl).mul
      (contMDiff_time.comp (contMDiff_snd.comp contMDiff_snd))).add
      (sl.mul (Q.smooth.comp contMDiff_snd))
  have yl : ∀ l, ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ (y l) := fun l =>
    ys.comp (contMDiff_const.prodMk contMDiff_id)
  have dy : ∀ l x r, 0 ≤ r → HasDerivWithinAt (fun s => y l (x, atTime s))
      ((1 - step l) + step l * timeDeriv Q.toFun (x, atTime r)) (Ici 0) r := by
    intro l x r hr
    have h := ((hasDerivWithinAt_id r (Ici (0 : ℝ))).const_mul (1 - step l)).add
      ((hasDerivWithinAt_curve Q.smooth x hr).const_mul (step l))
    rw [mul_one] at h
    refine h.congr (fun s hs => ?_) ?_
    · simp only [y, time_atTime_of_nonneg hs, Pi.add_apply, id_eq]
    · simp only [y, time_atTime_of_nonneg hr, Pi.add_apply, id_eq]
  have dpos : ∀ l z, 0 < timeDeriv (y l) z := by
    intro l z
    have h := timeDeriv_eq_of_hasDerivWithinAt (time_nonneg z.2) (dy l z.1 _ (time_nonneg z.2))
    rw [atTime_time] at h
    rw [h]
    have a := step_nonneg l
    have b := step_le_one l
    have c := Q.pos z
    rcases a.lt_or_eq' with h | h
    · have := mul_pos h c
      linarith
    · rw [h, zero_mul, sub_zero, add_zero]
      exact one_pos
  let Y : ℝ → FibreChange p M := fun l =>
    { toFun := y l
      smooth := yl l
      zero := fun x => by
        simp only [y, Q.zero, time_atTime_of_nonneg le_rfl, mul_zero, add_zero]
      pos := dpos l
      bound := fun x => max (Q.bound x) 0
      continuous_bound := Q.continuous_bound.max continuous_const
      eq_time := fun z hz => by
        simp only [y, Q.eq_time z ((le_max_left _ _).trans hz)]
        ring }
  let A : ℝ × M × Time → ℝ × M × Time := fun w => (w.1, (Y w.1).apply w.2)
  let B : ℝ × M × Time → ℝ × M × Time := fun w => (w.1, (Y w.1).inverse w.2)
  have As : ContMDiff (parameterModel p) (parameterModel p) ∞ A := by
    have : ContMDiff (parameterModel p) (𝓡∂ 1) ∞ fun w : ℝ × M × Time => atTime (y w.1 w.2) :=
      contMDiffOn_univ.1 (contMDiffOn_atTime.comp ys.contMDiffOn fun w _ => y0 _ _)
    exact contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk this)
  have AB : ∀ w, A (B w) = w := fun w => Prod.ext rfl ((Y w.1).apply_inverse w.2)
  have BA : ∀ w, B (A w) = w := fun w => Prod.ext rfl ((Y w.1).inverse_apply w.2)
  have Bc : Continuous B := by
    refine continuous_iff_continuousAt.2 fun w₀ => ?_
    refine continuousAt_fst.prodMk ((continuousAt_fst.comp continuousAt_snd).prodMk ?_)
    set v₀ := ((Y w₀.1).inverse w₀.2).2 with hv₀
    have inv : ∀ w : ℝ × M × Time,
        y w.1 (w.2.1, ((Y w.1).inverse w.2).2) = time w.2.2 := fun w =>
      (Y w.1).toFun_inverse w.2
    have lt : ∀ l x (v v' : Time), y l (x, v) < y l (x, v') ↔ time v < time v' := fun l x v v' =>
      (Y l).lt_iff
    have yc : ∀ v : Time, Continuous fun w : ℝ × M × Time => y w.1 (w.2.1, v) := fun v =>
      ys.continuous.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk continuous_const))
    have tc : Continuous fun w : ℝ × M × Time => time w.2.2 :=
      continuous_time.comp (continuous_snd.comp continuous_snd)
    have key : Tendsto (fun w => time ((Y w.1).inverse w.2).2) (𝓝 w₀) (𝓝 (time v₀)) := by
      refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
      · rcases lt_or_ge a 0 with h | h
        · exact Eventually.of_forall fun w => h.trans_le (time_nonneg _)
        have h1 : y w₀.1 (w₀.2.1, atTime a) < time w₀.2.2 := by
          rw [← inv w₀]
          exact (lt _ _ _ _).2 (by rwa [time_atTime_of_nonneg h])
        filter_upwards [(tc.sub (yc (atTime a))).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (sub_pos.2 h1))] with w hw
        have h3 : y w.1 (w.2.1, atTime a) < y w.1 (w.2.1, ((Y w.1).inverse w.2).2) := by
          rw [inv w]
          exact sub_pos.1 hw
        have h4 := (lt _ _ _ _).1 h3
        rwa [time_atTime_of_nonneg h] at h4
      · have h : 0 ≤ b := (time_nonneg v₀).trans hb.le
        have h1 : time w₀.2.2 < y w₀.1 (w₀.2.1, atTime b) := by
          rw [← inv w₀]
          exact (lt _ _ _ _).2 (by rwa [time_atTime_of_nonneg h])
        filter_upwards [((yc (atTime b)).sub tc).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (sub_pos.2 h1))] with w hw
        have h3 : y w.1 (w.2.1, ((Y w.1).inverse w.2).2) < y w.1 (w.2.1, atTime b) := by
          rw [inv w]
          exact sub_pos.1 hw
        have h4 := (lt _ _ _ _).1 h3
        rwa [time_atTime_of_nonneg h] at h4
    have := (continuous_atTime.tendsto (time v₀)).comp key
    simp only [comp_def, atTime_time] at this
    exact this
  have inj : ∀ w, Injective (mfderiv (parameterModel p) (parameterModel p) A w) := by
    intro w
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have hA : MDifferentiableAt (parameterModel p) (parameterModel p) A w :=
      As.mdifferentiableAt (by simp)
    have h1 : a.1 = 0 := by
      have e : (Prod.fst ∘ A : ℝ × M × Time → ℝ) = Prod.fst := rfl
      have c := mfderiv_comp w
        (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ)) (I' := collarModel p)) hA
      rw [e] at c
      have k := DFunLike.congr_fun c a
      rw [mfderiv_fst] at k
      change a.1 = (mfderiv (parameterModel p) 𝓘(ℝ, ℝ) Prod.fst (A w))
        ((mfderiv (parameterModel p) (parameterModel p) A w) a) at k
      rw [ha, map_zero] at k
      exact k
    have h2 : a.2 = 0 := by
      set ι : M × Time → ℝ × M × Time := fun z => (w.1, z) with hι
      have ιd : MDifferentiableAt (collarModel p) (parameterModel p) ι w.2 :=
        (contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp)
      have e : A ∘ ι = ι ∘ (Y w.1).apply := rfl
      have yd : MDifferentiableAt (collarModel p) (collarModel p) (Y w.1).apply w.2 :=
        (Y w.1).contMDiff_apply.mdifferentiableAt (by simp)
      have ιd' : MDifferentiableAt (collarModel p) (parameterModel p) ι ((Y w.1).apply w.2) :=
        (contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp)
      have c1 := mfderiv_comp w.2 (show MDifferentiableAt (parameterModel p) (parameterModel p) A
        (ι w.2) from hA) ιd
      have c2 := mfderiv_comp w.2 ιd' yd
      rw [e, c2] at c1
      have d1 : ∀ (z : M × Time) (v : TangentSpace (collarModel p) z),
          mfderiv (collarModel p) (parameterModel p) ι z v = (0, v) := by
        intro z v
        rw [show ι = fun y => (w.1, y) from rfl, mfderiv_prod_right]
        rfl
      have k := DFunLike.congr_fun c1 a.2
      have e1 := d1 ((Y w.1).apply w.2)
        ((mfderiv (collarModel p) (collarModel p) (Y w.1).apply w.2) a.2)
      have k' := e1.symm.trans (k.trans (congrArg
        (mfderiv (parameterModel p) (parameterModel p) A (ι w.2)) (d1 w.2 a.2)))
      have az : (show TangentSpace (parameterModel p) (ι w.2) from
          (show ℝ × ((Fin p → ℝ) × EuclideanSpace ℝ (Fin 1)) from (0, a.2))) = a :=
        Prod.ext h1.symm rfl
      have k2 := congrArg Prod.snd (k'.trans ((congrArg
        (mfderiv (parameterModel p) (parameterModel p) A (ι w.2)) az).trans ha))
      exact (Y w.1).injective_mfderiv_apply w.2
        (k2.trans (map_zero (mfderiv (collarModel p) (collarModel p) (Y w.1).apply w.2)).symm)
    exact Prod.ext h1 h2
  have Bs : ContMDiff (parameterModel p) (parameterModel p) ∞ B :=
    contMDiffOn_univ.1 (contMDiffOn_of_rightInverse
      (E := ℝ × ((Fin p → ℝ) × EuclideanSpace ℝ (Fin 1))) isOpen_univ isOpen_univ
      As.contMDiffOn Bc.continuousOn (mapsTo_univ _ _) (fun w _ => AB w) (fun w _ => inj _)
      fun w _ => surjective_of_injective_endomorphism
        (E := ℝ × ((Fin p → ℝ) × EuclideanSpace ℝ (Fin 1)))
        (mfderiv (parameterModel p) (parameterModel p) A (B w)) (inj _))
  refine ⟨{
    toFun := A
    invFun := B
    left_inv := BA
    right_inv := AB
    contMDiff_toFun := As
    contMDiff_invFun := Bs
    fst_apply := fun _ => rfl
    zero_apply := fun z => ?_ }, fun _ _ => rfl⟩
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change atTime (y 0 z) = z.2
  have s0 : step 0 = 0 := step_of_le (by norm_num)
  have : y 0 z = time z.2 := by
    simp only [y, s0]
    ring
  rw [this, atTime_time]

include p in
theorem exists_small_positive [T2Space M] [SigmaCompactSpace M] {P : M → ℝ → Prop}
    (hP : ∀ x d d', 0 < d' → d' ≤ d → P x d → P x d')
    (hl : ∀ x₀, ∃ d > (0 : ℝ), ∀ᶠ x in 𝓝 x₀, P x d) :
    ∃ f : M → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧ ∀ x, P x (f x) := by
  have : LocallyCompactSpace (ManifoldHalfSpace p) := (manifoldModel p).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace p) M
  have c : ∀ x, Convex ℝ {d | 0 < d ∧ P x d} := fun x => Set.OrdConnected.convex
    ⟨fun a ha b hb d hd => ⟨ha.1.trans_le hd.1,
      hP x b d (ha.1.trans_le hd.1) hd.2 hb.2⟩⟩
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤)
    (manifoldModel p) c fun x₀ => by
      obtain ⟨d, hd, h⟩ := hl x₀
      exact ⟨d, h.mono fun x hx => ⟨hd, hx⟩⟩
  exact ⟨f, f.contMDiff.continuous, fun x => (hf x).1, fun x => (hf x).2⟩

include p in
omit [IsManifold (manifoldModel p) ∞ M] in
theorem exists_proper_function [T2Space M] [SigmaCompactSpace M] :
    ∃ ρ : M → ℝ, Continuous ρ ∧ ∀ R : ℝ, ∃ K : Set M, IsCompact K ∧ ∀ x, ρ x ≤ R → x ∈ K := by
  have : LocallyCompactSpace (ManifoldHalfSpace p) := (manifoldModel p).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace p) M
  have E := CompactExhaustion.choice M
  have u : ∀ n, ∃ u : C(M, ℝ), EqOn u 0 (E n) ∧ EqOn u 1 (interior (E (n + 1)))ᶜ ∧
      ∀ x, u x ∈ Icc (0 : ℝ) 1 := fun n =>
    exists_continuous_zero_one_of_isCompact (E.isCompact n) isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.2 (E.subset_interior_succ n))
  choose u u0 u1 u01 using u
  have lf : LocallyFinite fun n => support (u n) := by
    intro x
    obtain ⟨m, hm⟩ := E.exists_mem_nhds x
    refine ⟨E m, hm, (finite_Iio m).subset fun n hn => ?_⟩
    obtain ⟨y, hy, hym⟩ := hn
    refine show n < m from not_le.1 fun hmn => hy ?_
    exact u0 n (E.subset hmn hym)
  refine ⟨fun x => ∑ᶠ n, u n x, continuous_finsum (fun n => (u n).continuous) lf, fun R => ?_⟩
  set m := ⌈R⌉₊ with hm
  refine ⟨E (m + 1), E.isCompact _, fun x hx => ?_⟩
  by_contra h
  have one : ∀ n ∈ Finset.range (m + 1), u n x = 1 := by
    intro n hn
    refine u1 n fun hi => h ?_
    exact E.subset (by simp only [Finset.mem_range] at hn; omega) (interior_subset hi)
  have fin : (support fun n => u n x).Finite := lf.point_finite x
  have le : ∑ n ∈ Finset.range (m + 1), u n x ≤ ∑ᶠ n, u n x := by
    rw [finsum_eq_sum_of_support_subset (fun n => u n x)
      (s := fin.toFinset ∪ Finset.range (m + 1))]
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        fun n _ _ => (u01 n x).1
    · intro n hn
      exact Finset.mem_union_left _ (fin.mem_toFinset.2 hn)
  rw [Finset.sum_congr rfl one] at le
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one] at le
  have := Nat.le_ceil R
  linarith

theorem exists_chart_sequence [T2Space M] [SigmaCompactSpace M] :
    ∃ (V K : ℕ → Set M) (φ : ℕ → M → ℝ), (∀ n, IsOpen (V n)) ∧ (∀ n, IsCompact (K n)) ∧
      (∀ n, V n ⊆ K n) ∧ (∀ n x, x ∈ V n → φ n x = 1) ∧ (∀ n x, 0 ≤ φ n x ∧ φ n x ≤ 1) ∧
      (∀ x, ∃ n, x ∈ V n) ∧ (LocallyFinite K) ∧
      ∀ n (κ : CollarEmbedding p M) (W : Set (M × Time)), κ.IsTimePreserving W →
      ∀ N : Set ((M × Time) × (M × Time)), IsOpen N → (∀ z, (z, z) ∈ N) → ∀ cmax > (0 : ℝ),
        ∃ c > (0 : ℝ), c ≤ cmax ∧ ∃ Q : CollarIsotopy p M,
          (∀ l z, z.1 ∉ K n ∨ c ≤ time z.2 → Q.toDiffeomorph (l, z) = (l, z)) ∧
          (∀ l z, ((Q.toDiffeomorph (l, z)).2, z) ∈ N) ∧
          (∀ l z, z ∉ W → Q.toDiffeomorph (l, z) = (l, z)) ∧
          ∀ l z, z ∈ W → (Q.toDiffeomorph (l, z)).2 ∈ κ.source ∧
            κ.toFun (Q.toDiffeomorph (l, z)).2 = ((κ.toFun (z.1,
              atTime (time z.2 * (1 - step l * (1 - step (time z.2 / c)) * φ n z.1)))).1, z.2) := by
  have : LocallyCompactSpace (ManifoldHalfSpace p) := (manifoldModel p).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace p) M
  have : SecondCountableTopology (ManifoldHalfSpace p) := (manifoldModel p).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace p) M
  have basis : ∀ x : M, (𝓝 x).HasBasis (fun U : Set M => x ∈ U ∧ IsOpen U ∧
      IsCompact (closure U)) id := by
    intro x
    refine ⟨fun t => ⟨fun ht => ?_, fun ⟨U, hU, h⟩ => mem_of_superset (hU.2.1.mem_nhds hU.1) h⟩⟩
    obtain ⟨L, hL, hxL⟩ := exists_compact_mem_nhds x
    refine ⟨interior (t ∩ L), ⟨mem_interior_iff_mem_nhds.2 (inter_mem ht hxL), isOpen_interior,
      hL.of_isClosed_subset isClosed_closure
        (closure_minimal (interior_subset.trans inter_subset_right) hL.isClosed)⟩,
      interior_subset.trans inter_subset_left⟩
  obtain ⟨α, c, r, hr, hcov, hlf⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis basis
  simp only [id_eq] at hcov hlf
  have : Countable α := countable_univ_iff.1
    (hlf.countable_univ fun a => ⟨c a, (hr a).1⟩)
  obtain ⟨F, hFc, hFcl, hFsub⟩ := exists_subset_iUnion_closed_subset isClosed_univ
    (fun a => (hr a).2.1) (fun x _ => hlf.point_finite x) hcov.ge
  have Fc : ∀ a, IsCompact (F a) := fun a =>
    (hr a).2.2.of_isClosed_subset (hFcl a) ((hFsub a).trans subset_closure)
  have data := fun (a : α) (x : F a) =>
    exists_chart_step (p := p) (x : M) (hr a).2.1 (hFsub a x.2)
  choose V K φ hVo hxV hKc hVK hKU hφ1 hφ01 hφc hstep using data
  have fin : ∀ a, ∃ t : Finset (F a), F a ⊆ ⋃ x ∈ t, V a x := fun a =>
    (Fc a).elim_finite_subcover (V a) (hVo a) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxV a _⟩
  choose t ht using fin
  let ι := Σ a, {x : F a // x ∈ t a}
  have ιc : Countable ι := inferInstance
  have ιlf : LocallyFinite fun i : ι => K i.1 i.2.1 := by
    intro x
    obtain ⟨O, hO, hfin⟩ := hlf x
    refine ⟨O, hO, ?_⟩
    have : {i : ι | (K i.1 i.2.1 ∩ O).Nonempty} ⊆
        ⋃ a ∈ {a | (r a ∩ O).Nonempty}, range (Sigma.mk a) := by
      rintro ⟨a, x'⟩ ⟨y, hy, hyO⟩
      exact mem_biUnion (x := a) ⟨y, hKU a _ hy, hyO⟩ ⟨x', rfl⟩
    exact (hfin.biUnion fun a _ => finite_range _).subset this
  obtain ⟨f, hf⟩ := ιc.exists_injective_nat
  classical
  let g : ℕ → Option ι := fun n => if h : ∃ i, f i = n then some h.choose else none
  have gs : ∀ n i, g n = some i → f i = n := by
    intro n i h
    simp only [g] at h
    split_ifs at h with h'
    obtain rfl := Option.some.inj h
    exact h'.choose_spec
  have gf : ∀ i, g (f i) = some i := by
    intro i
    have h : ∃ j, f j = f i := ⟨i, rfl⟩
    simp only [g, dite_eq_left h]
    exact congrArg some (hf h.choose_spec)
  let V' : ℕ → Set M := fun n => (g n).elim ∅ fun i => V i.1 i.2.1
  let K' : ℕ → Set M := fun n => (g n).elim ∅ fun i => K i.1 i.2.1
  let φ' : ℕ → M → ℝ := fun n => (g n).elim (fun _ => 0) fun i => φ i.1 i.2.1
  have cases : ∀ n, (g n = none ∧ V' n = ∅ ∧ K' n = ∅ ∧ φ' n = fun _ => 0) ∨
      ∃ i : ι, V' n = V i.1 i.2.1 ∧ K' n = K i.1 i.2.1 ∧ φ' n = φ i.1 i.2.1 := by
    intro n
    cases h : g n with
    | none => exact Or.inl ⟨rfl, by simp [V', h], by simp [K', h], by simp [φ', h]⟩
    | some i => exact Or.inr ⟨i, by simp [V', h], by simp [K', h], by simp [φ', h]⟩
  refine ⟨V', K', φ', fun n => ?_, fun n => ?_, fun n => ?_, fun n x hx => ?_, fun n x => ?_,
    fun x => ?_, ?_, fun n κ W hκ N hN hNd cmax hcmax => ?_⟩
  · rcases cases n with ⟨-, h, -⟩ | ⟨i, h, -⟩
    · rw [h]
      exact isOpen_empty
    · rw [h]
      exact hVo _ _
  · rcases cases n with ⟨-, -, h, -⟩ | ⟨i, -, h, -⟩
    · rw [h]
      exact isCompact_empty
    · rw [h]
      exact hKc _ _
  · rcases cases n with ⟨-, h, -⟩ | ⟨i, h, h', -⟩
    · rw [h]
      exact empty_subset _
    · rw [h, h']
      exact hVK _ _
  · rcases cases n with ⟨-, h, -⟩ | ⟨i, h, -, h'⟩
    · rw [h] at hx
      exact hx.elim
    · rw [h] at hx
      rw [h']
      exact hφ1 _ _ x hx
  · rcases cases n with ⟨-, -, -, h⟩ | ⟨i, -, -, h⟩
    · rw [h]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [h]
      exact hφ01 _ _ x
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hFc (mem_univ x))
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht a ha)
    refine ⟨f ⟨a, y, hy⟩, ?_⟩
    have : V' (f ⟨a, y, hy⟩) = V a y := by
      simp only [V', gf, Option.elim_some]
    rw [this]
    exact hxy
  · intro x
    obtain ⟨O, hO, hfin⟩ := ιlf x
    refine ⟨O, hO, (hfin.image f).subset fun n hn => ?_⟩
    obtain ⟨y, hy, hyO⟩ := hn
    cases h : g n with
    | none =>
      simp only [K', h, Option.elim_none] at hy
      exact hy.elim
    | some i =>
      simp only [K', h, Option.elim_some] at hy
      exact ⟨i, ⟨y, hy, hyO⟩, gs n i h⟩
  · rcases cases n with ⟨hg, -, hK, hφ⟩ | ⟨i, -, hK, hφ⟩
    · refine ⟨cmax, hcmax, le_rfl, CollarIsotopy.refl p M, fun _ _ _ => rfl, fun _ z => hNd z,
        fun _ _ _ => rfl, fun l z hz => ?_⟩
      have zs : z ∈ κ.source := hκ.2.2.1 hz
      have e : time z.2 * (1 - step l * (1 - step (time z.2 / cmax)) * φ' n z.1) = time z.2 := by
        rw [hφ]
        ring
      refine ⟨zs, ?_⟩
      change κ.toFun z = _
      rw [e, atTime_time]
      exact Prod.ext rfl (hκ.2.2.2 z hz)
    · rw [hK, hφ]
      exact hstep i.1 i.2.1 κ W hκ N hN hNd cmax hcmax

theorem exists_modulus {X : Type*} [MetricSpace X] {N : Set (X × X)} (hN : IsOpen N)
    (hNd : ∀ z, (z, z) ∈ N) :
    ∃ ε : X → ℝ, (∀ a, 0 < ε a) ∧ LipschitzWith 1 ε ∧ ∀ a b, dist a b < ε a → (a, b) ∈ N := by
  classical
  set ε : X → ℝ := fun a =>
    if (Nᶜ).Nonempty then min 1 (infDist (a, a) Nᶜ) else 1 with hε
  have ε0 : ∀ a, 0 < ε a := by
    intro a
    simp only [hε]
    split_ifs with h
    · exact lt_min one_pos ((hN.isClosed_compl.notMem_iff_infDist_pos h).1 (not_not.2 (hNd a)))
    · exact one_pos
  have εlip : LipschitzWith 1 ε := by
    refine LipschitzWith.of_le_add fun a b => ?_
    simp only [hε]
    split_ifs with h
    · have h1 := infDist_le_infDist_add_dist (s := Nᶜ) (x := (a, a)) (y := (b, b))
      have h2 : dist (a, a) (b, b) = dist a b := by rw [Prod.dist_eq, max_self]
      rw [h2] at h1
      rcases le_total (infDist (b, b) Nᶜ) 1 with hb | hb
      · rw [min_eq_right hb]
        exact (min_le_right _ _).trans h1
      · rw [min_eq_left hb]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg)
    · exact le_add_of_nonneg_right dist_nonneg
  have εN : ∀ a b, dist a b < ε a → (a, b) ∈ N := by
    intro a b h
    by_contra hn
    have ne : (Nᶜ).Nonempty := ⟨_, hn⟩
    simp only [hε, ite_eq_left ne] at h
    have h1 := infDist_le_dist_of_mem (x := (a, a)) (show (a, b) ∈ Nᶜ from hn)
    have h2 : dist (a, a) (a, b) = dist a b := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    rw [h2] at h1
    exact absurd (h.trans_le ((min_le_right _ _).trans h1)) (lt_irrefl _)
  exact ⟨ε, ε0, εlip, εN⟩

include p in
theorem exists_small_time [T2Space M] [SigmaCompactSpace M]
    {dd : M × Time → M × Time → ℝ} (ddc : Continuous fun q : (M × Time) × (M × Time) => dd q.1 q.2)
    (dd0 : ∀ a, dd a a = 0) {ε : M × Time → ℝ} (ε0 : ∀ a, 0 < ε a) (εc : Continuous ε) {δ : M → ℝ} (hδ : Continuous δ)
    (hδ0 : ∀ x, 0 < δ x) :
    ∃ δ' : M → ℝ, Continuous δ' ∧ (∀ x, 0 < δ' x) ∧ ∀ x, δ' x ≤ δ x ∧
      ∀ r ∈ Icc (0 : ℝ) (δ' x), ∀ r' ∈ Icc (0 : ℝ) (δ' x),
        dd (x, atTime r) (x, atTime r') < ε (x, atTime r) / 4 := by
  have cat : Continuous fun q : M × ℝ => ((q.1, atTime q.2) : M × Time) :=
    continuous_fst.prodMk (continuous_atTime.comp continuous_snd)
  exact exists_small_positive (p := p) (M := M)
    (P := fun x d => d ≤ δ x ∧ ∀ r ∈ Icc (0 : ℝ) d, ∀ r' ∈ Icc (0 : ℝ) d,
      dd (x, atTime r) (x, atTime r') < ε (x, atTime r) / 4)
    (fun x d d' _ h hx => ⟨h.trans hx.1, fun r hr r' hr' =>
      hx.2 r (Icc_subset_Icc_right h hr) r' (Icc_subset_Icc_right h hr')⟩)
    (fun x₀ => by
      have f : Continuous fun q : M × ℝ × ℝ =>
          ε (q.1, atTime q.2.1) / 4 - dd (q.1, atTime q.2.1) (q.1, atTime q.2.2) := by
        have a : Continuous fun q : M × ℝ × ℝ => ((q.1, atTime q.2.1) : M × Time) :=
          continuous_fst.prodMk (continuous_atTime.comp (continuous_fst.comp continuous_snd))
        have b : Continuous fun q : M × ℝ × ℝ => ((q.1, atTime q.2.2) : M × Time) :=
          continuous_fst.prodMk (continuous_atTime.comp (continuous_snd.comp continuous_snd))
        exact ((εc.comp a).div_const 4).sub (ddc.comp (a.prodMk b))
      have pos : (x₀, (0 : ℝ), (0 : ℝ)) ∈ (fun q : M × ℝ × ℝ =>
          ε (q.1, atTime q.2.1) / 4 - dd (q.1, atTime q.2.1) (q.1, atTime q.2.2)) ⁻¹' Ioi 0 := by
        have := ε0 (x₀, atTime 0)
        change 0 < ε (x₀, atTime 0) / 4 - dd (x₀, atTime 0) (x₀, atTime 0)
        rw [dd0]
        linarith
      obtain ⟨u, hu, v, hv, huv⟩ :=
        mem_nhds_prod_iff.1 ((isOpen_Ioi.preimage f).mem_nhds pos)
      obtain ⟨η, hη, hηv⟩ := Metric.mem_nhds_iff.1 hv
      have hδ2 : ∀ᶠ y in 𝓝 x₀, δ x₀ / 2 ≤ δ y :=
        hδ.continuousAt.eventually_const_le (half_lt_self (hδ0 x₀))
      refine ⟨min (η / 2) (δ x₀ / 2), lt_min (half_pos hη) (half_pos (hδ0 x₀)), ?_⟩
      filter_upwards [hu, hδ2] with y hy hyδ
      refine ⟨(min_le_right _ _).trans hyδ, fun r hr r' hr' => ?_⟩
      have mem : (r, r') ∈ v := by
        refine hηv ?_
        rw [Metric.mem_ball, Prod.dist_eq]
        have h1 : dist r 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
          exact (hr.2.trans (min_le_left _ _)).trans_lt (half_lt_self hη)
        have h2 : dist r' 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hr'.1]
          exact (hr'.2.trans (min_le_left _ _)).trans_lt (half_lt_self hη)
        exact max_lt h1 h2
      have hq : (y, r, r') ∈ u ×ˢ v := ⟨hy, mem⟩
      exact sub_pos.1 (huv hq))

omit [IsManifold (manifoldModel p) ∞ M] in
theorem exists_limit_isotopy [T2Space M] [SigmaCompactSpace M]
    (R : ℕ → CollarIsotopy p M) {K : ℕ → Set M} (Klf : LocallyFinite K) {ρ : M → ℝ}
    (ρc : Continuous ρ) (ρp : ∀ R' : ℝ, ∃ L : Set M, IsCompact L ∧ ∀ x, ρ x ≤ R' → x ∈ L)
    (hR : ∀ n l z, z.1 ∉ K n → (R n).toDiffeomorph (l, z) = (l, z))
    (Rρ : ∀ n z, dist (ρ ((R n).toDiffeomorph.symm z).2.1) (ρ z.2.1) < (1 / 2) ^ (n + 1))
    (P : ℕ → CollarIsotopy p M) (P0 : ∀ z, (P 0).toDiffeomorph z = z)
    (Ps : ∀ n z, (P (n + 1)).toDiffeomorph z = (P n).toDiffeomorph ((R n).toDiffeomorph z)) :
    ∃ PI : CollarIsotopy p M, ∀ z : ℝ × M × Time, ∃ n₀, ∀ m, n₀ ≤ m →
      (P m).toDiffeomorph z = PI.toDiffeomorph z := by
  have Psymm : ∀ n z, (P (n + 1)).toDiffeomorph.symm z
      = (R n).toDiffeomorph.symm ((P n).toDiffeomorph.symm z) := by
    intro n z
    refine (P (n + 1)).toDiffeomorph.toEquiv.injective ?_
    refine ((P (n + 1)).toDiffeomorph.apply_symm_apply z).trans ?_
    refine ((congrArg (P n).toDiffeomorph ((R n).toDiffeomorph.apply_symm_apply _)).trans
      ((P n).toDiffeomorph.apply_symm_apply z)).symm.trans ?_
    exact (Ps n _).symm
  have far : ∀ x : M, ∃ O' ∈ 𝓝 x, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ y ∈ O', y ∉ K n := by
    intro x
    obtain ⟨O', hO', hfin⟩ := Klf x
    obtain ⟨m, hm⟩ := hfin.bddAbove
    refine ⟨O', hO', m + 1, fun n hn y hy hyK => ?_⟩
    have := hm (show n ∈ {i | (K i ∩ O').Nonempty} from ⟨y, hyK, hy⟩)
    omega
  have farρ : ∀ R' : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ y, ρ y ≤ R' → y ∉ K n := by
    intro R'
    obtain ⟨L, hL, hLρ⟩ := ρp R'
    have fin := Klf.finite_nonempty_inter_compact hL
    obtain ⟨m, hm⟩ := fin.bddAbove
    refine ⟨m + 1, fun n hn y hy hyK => ?_⟩
    have := hm (show n ∈ {i | (K i ∩ L).Nonempty} from ⟨y, hyK, hLρ y hy⟩)
    omega
  choose O₁ hO₁ N₁ hN₁ using far
  choose N₂ hN₂ using farρ
  have stab : ∀ z : ℝ × M × Time, ∀ n₀, (∀ n, n₀ ≤ n → z.2.1 ∉ K n) → ∀ m, n₀ ≤ m →
      (P m).toDiffeomorph z = (P n₀).toDiffeomorph z := by
    intro z n₀ h m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [Ps, show z = (z.1, z.2) from rfl, hR m z.1 z.2 (h m hm)]
      exact ih
  have Pρ : ∀ n z, dist (ρ ((P n).toDiffeomorph.symm z).2.1) (ρ z.2.1) ≤ 1 - (1 / 2) ^ n := by
    intro n z
    induction n with
    | zero =>
      have : (P 0).toDiffeomorph.symm z = z := by
        refine (P 0).toDiffeomorph.toEquiv.injective ?_
        exact ((P 0).toDiffeomorph.apply_symm_apply z).trans (P0 z).symm
      rw [this]
      simp
    | succ n ih =>
      rw [Psymm]
      have h1 := Rρ n ((P n).toDiffeomorph.symm z)
      have h2 := dist_triangle
        (ρ ((R n).toDiffeomorph.symm ((P n).toDiffeomorph.symm z)).2.1)
        (ρ ((P n).toDiffeomorph.symm z).2.1) (ρ z.2.1)
      have e : (1 : ℝ) - (1 / 2) ^ (n + 1) = (1 / 2) ^ (n + 1) + (1 - (1 / 2) ^ n) := by
        ring
      rw [e]
      exact h2.trans (add_le_add h1.le ih)
  have stabi : ∀ z : ℝ × M × Time, ∀ R' : ℝ, ρ z.2.1 + 1 ≤ R' → ∀ m, N₂ R' ≤ m →
      (P m).toDiffeomorph.symm z = (P (N₂ R')).toDiffeomorph.symm z := by
    intro z R' hR' m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [Psymm]
      set w := (P m).toDiffeomorph.symm z with hw
      have h1 := Pρ m z
      rw [← hw, Real.dist_eq] at h1
      have h2 : ρ w.2.1 ≤ R' := by
        have := (abs_le.1 h1).2
        have : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
        linarith
      have h3 := hR m w.1 w.2 (hN₂ R' m hm _ h2)
      have h4 : (R m).toDiffeomorph.symm w = w := by
        conv_lhs => rw [show w = (R m).toDiffeomorph w from h3.symm]
        exact (R m).toDiffeomorph.symm_apply_apply _
      rw [h4]
      exact ih
  let A : ℝ × M × Time → ℝ × M × Time := fun z => (P (N₁ z.2.1)).toDiffeomorph z
  let B : ℝ × M × Time → ℝ × M × Time := fun z => (P (N₂ (ρ z.2.1 + 1))).toDiffeomorph.symm z
  have Aeq : ∀ z : ℝ × M × Time, ∀ m, N₁ z.2.1 ≤ m → (P m).toDiffeomorph z = A z :=
    fun z m hm => stab z _ (fun n hn => hN₁ _ n hn _ (mem_of_mem_nhds (hO₁ _))) m hm
  have Beq : ∀ z : ℝ × M × Time, ∀ m, N₂ (ρ z.2.1 + 1) ≤ m → (P m).toDiffeomorph.symm z = B z :=
    fun z m hm => stabi z _ le_rfl m hm
  have BA : ∀ z, B (A z) = z := by
    intro z
    set m := max (N₁ z.2.1) (N₂ (ρ (A z).2.1 + 1)) with hm
    rw [← Beq (A z) m (le_max_right _ _), ← Aeq z m (le_max_left _ _)]
    exact (P m).toDiffeomorph.symm_apply_apply z
  have AB : ∀ z, A (B z) = z := by
    intro z
    set m := max (N₂ (ρ z.2.1 + 1)) (N₁ (B z).2.1) with hm
    rw [← Aeq (B z) m (le_max_right _ _), ← Beq z m (le_max_left _ _)]
    exact (P m).toDiffeomorph.apply_symm_apply z
  have As : ContMDiff (parameterModel p) (parameterModel p) ∞ A := by
    intro z₀
    refine ((P (N₁ z₀.2.1)).toDiffeomorph.contMDiff z₀).congr_of_eventuallyEq ?_
    have h : {z : ℝ × M × Time | z.2.1 ∈ O₁ z₀.2.1} ∈ 𝓝 z₀ :=
      (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds (hO₁ _)
    filter_upwards [h] with z hz
    exact (stab z (N₁ z₀.2.1) (fun n hn => hN₁ _ n hn _ hz) (max (N₁ z.2.1) (N₁ z₀.2.1))
      (le_max_right _ _)).symm.trans (Aeq z _ (le_max_left _ _)) |>.symm
  have Bs : ContMDiff (parameterModel p) (parameterModel p) ∞ B := by
    intro z₀
    refine ((P (N₂ (ρ z₀.2.1 + 2))).toDiffeomorph.symm.contMDiff z₀).congr_of_eventuallyEq ?_
    have h : {z : ℝ × M × Time | ρ z.2.1 < ρ z₀.2.1 + 1} ∈ 𝓝 z₀ :=
      (isOpen_lt (ρc.comp (continuous_fst.comp continuous_snd)) continuous_const).mem_nhds
        (lt_add_one (ρ z₀.2.1))
    filter_upwards [h] with z hz
    have h1 := stabi z (ρ z₀.2.1 + 2) (by
      have : ρ z.2.1 < ρ z₀.2.1 + 1 := hz
      linarith)
    exact (h1 (max (N₂ (ρ z.2.1 + 1)) (N₂ (ρ z₀.2.1 + 2))) (le_max_right _ _)).symm.trans
      (Beq z _ (le_max_left _ _)) |>.symm
  have Afst : ∀ z, (A z).1 = z.1 := fun z => (P _).fst_apply z
  have A0 : ∀ z : M × Time, A (0, z) = (0, z) := fun z => (P _).zero_apply z
  let PI : CollarIsotopy p M :=
    { toFun := A
      invFun := B
      left_inv := BA
      right_inv := AB
      contMDiff_toFun := As
      contMDiff_invFun := Bs
      fst_apply := Afst
      zero_apply := A0 }
  exact ⟨PI, fun z => ⟨N₁ z.2.1, fun m hm => Aeq z m hm⟩⟩

omit [IsManifold (manifoldModel p) ∞ M] in
theorem exists_collar_sequence (κ₀ : CollarEmbedding p M) {W : Set (M × Time)}
    (κ₀p : κ₀.IsTimePreserving W) {φ : ℕ → M → ℝ}
    {K : ℕ → Set M} {Nn : ℕ → Set ((M × Time) × (M × Time))} {cmax : ℕ → ℝ}
    (step_data : ∀ n (κ : CollarEmbedding p M), κ.IsTimePreserving W →
      ∃ c > (0 : ℝ), c ≤ cmax n ∧ ∃ Q : CollarIsotopy p M,
        (∀ l z, z.1 ∉ K n ∨ c ≤ time z.2 → Q.toDiffeomorph (l, z) = (l, z)) ∧
        (∀ l z, ((Q.toDiffeomorph (l, z)).2, z) ∈ Nn n) ∧
        (∀ l z, z ∉ W → Q.toDiffeomorph (l, z) = (l, z)) ∧
        ∀ l z, z ∈ W → (Q.toDiffeomorph (l, z)).2 ∈ κ.source ∧
          κ.toFun (Q.toDiffeomorph (l, z)).2 = ((κ.toFun (z.1,
            atTime (time z.2 * (1 - step l * (1 - step (time z.2 / c)) * φ n z.1)))).1, z.2)) :
    ∃ (κ : ℕ → CollarEmbedding p M) (R : ℕ → CollarIsotopy p M) (c : ℕ → ℝ), κ 0 = κ₀ ∧
      (∀ n, (κ n).IsTimePreserving W) ∧
      (∀ n z, (κ (n + 1)).toFun z = (κ n).toFun ((R n).toDiffeomorph (1, z)).2) ∧
      (∀ n z, z ∈ (κ (n + 1)).source ↔ ((R n).toDiffeomorph (1, z)).2 ∈ (κ n).source) ∧
      (∀ n, 0 < c n ∧ c n ≤ cmax n) ∧
      (∀ n l z, z.1 ∉ K n ∨ c n ≤ time z.2 → (R n).toDiffeomorph (l, z) = (l, z)) ∧
      (∀ n l z, (((R n).toDiffeomorph (l, z)).2, z) ∈ Nn n) ∧
      (∀ n l z, z ∉ W → (R n).toDiffeomorph (l, z) = (l, z)) ∧
      ∀ n l z, z ∈ W → ((R n).toDiffeomorph (l, z)).2 ∈ (κ n).source ∧
        (κ n).toFun ((R n).toDiffeomorph (l, z)).2 = (((κ n).toFun (z.1,
          atTime (time z.2 * (1 - step l * (1 - step (time z.2 / c n)) * φ n z.1)))).1, z.2) := by
  have Wo := κ₀p.1
  have W0 := κ₀p.2.1
  let S := {κ : CollarEmbedding p M // κ.IsTimePreserving W}
  let Good (n : ℕ) (σ : S) (c : ℝ) (R : CollarIsotopy p M) : Prop :=
    0 < c ∧ c ≤ cmax n ∧
      (∀ l z, z.1 ∉ K n ∨ c ≤ time z.2 → R.toDiffeomorph (l, z) = (l, z)) ∧
      (∀ l z, ((R.toDiffeomorph (l, z)).2, z) ∈ Nn n) ∧
      (∀ l z, z ∉ W → R.toDiffeomorph (l, z) = (l, z)) ∧
      ∀ l z, z ∈ W → (R.toDiffeomorph (l, z)).2 ∈ σ.1.source ∧
        σ.1.toFun (R.toDiffeomorph (l, z)).2 = ((σ.1.toFun (z.1,
          atTime (time z.2 * (1 - step l * (1 - step (time z.2 / c)) * φ n z.1)))).1, z.2)
  have ex : ∀ n (σ : S), ∃ c R, Good n σ c R := by
    intro n σ
    obtain ⟨c, c0', cc, R, h1, h2, h4, h3⟩ := step_data n σ.1 σ.2
    exact ⟨c, R, c0', cc, h1, h2, h4, h3⟩
  choose cc RR good using ex
  have D0 : ∀ n σ x, (RR n σ).slice 1 (x, atTime 0) = (x, atTime 0) := by
    intro n σ x
    have h := ((good n σ).2.2.2.2.2 1 (x, atTime 0) (W0 x))
    have e : time (atTime 0) * (1 - step 1 * (1 - step (time (atTime 0) / cc n σ)) * φ n x)
        = 0 := by
      rw [time_atTime_of_nonneg le_rfl, zero_mul]
    have h2 := h.2
    rw [e, σ.1.map_zero] at h2
    exact σ.1.injOn h.1 (σ.1.zero_mem x) (h2.trans (σ.1.map_zero x).symm)
  have next : ∀ n (σ : S), (σ.1.trans ((RR n σ).slice 1) (D0 n σ)).IsTimePreserving W := by
    intro n σ
    refine ⟨Wo, W0, fun z hz => ((good n σ).2.2.2.2.2 1 z hz).1, fun z hz => ?_⟩
    change (σ.1.toFun ((RR n σ).toDiffeomorph (1, z)).2).2 = z.2
    rw [((good n σ).2.2.2.2.2 1 z hz).2]
  obtain ⟨st, st0, sts⟩ : ∃ st : ℕ → S, st 0 = ⟨κ₀, κ₀p⟩ ∧
      ∀ n, st (n + 1) = ⟨(st n).1.trans ((RR n (st n)).slice 1) (D0 n (st n)), next n (st n)⟩ :=
    ⟨fun n => Nat.rec ⟨κ₀, κ₀p⟩
      (fun n σ => ⟨σ.1.trans ((RR n σ).slice 1) (D0 n σ), next n σ⟩) n, rfl, fun _ => rfl⟩
  refine ⟨fun n => (st n).1, fun n => RR n (st n), fun n => cc n (st n),
    congrArg Subtype.val st0, fun n => (st n).2, fun n z => ?_, fun n z => ?_,
    fun n => ⟨(good n (st n)).1, (good n (st n)).2.1⟩, fun n => (good n (st n)).2.2.1,
    fun n => (good n (st n)).2.2.2.1, fun n => (good n (st n)).2.2.2.2.1,
    fun n => (good n (st n)).2.2.2.2.2⟩
  · change (st (n + 1)).1.toFun z = _
    rw [sts n]
    rfl
  · change z ∈ (st (n + 1)).1.source ↔ _
    rw [sts n]
    rfl

theorem exists_collar_isotopy [T2Space M] [SigmaCompactSpace M] (k : CollarEmbedding p M)
    {C : Set M} (hC : IsClosed C) {O : Set (M × Time)} (hO : IsOpen O)
    (hCO : ∀ x ∈ C, (x, atTime 0) ∈ O) (hkO : ∀ z ∈ O, z ∈ k.source → k.toFun z = z)
    {N : Set ((M × Time) × (M × Time))} (hN : IsOpen N) (hNd : ∀ z, (z, z) ∈ N)
    {δ : M → ℝ} (hδ : Continuous δ) (hδ0 : ∀ x, 0 < δ x)
    {B : Set M} (hkB : ∀ x ∈ B, ∀ v, (x, v) ∈ k.source ∧ k.toFun (x, v) = (x, v)) :
    ∃ (H : CollarIsotopy p M) (W : Set (M × Time)), IsOpen W ∧ (∀ x, (x, atTime 0) ∈ W) ∧
      (∀ z ∈ W, z ∈ k.source ∧ (H.toDiffeomorph (1, z)).2 = k.toFun z) ∧
      (∀ l z, δ z.1 ≤ time z.2 → H.toDiffeomorph (l, z) = (l, z)) ∧
      (∀ l z, ((H.toDiffeomorph (l, z)).2, z) ∈ N) ∧
      (∀ x ∈ C, ∀ᶠ z in 𝓝 (x, atTime 0), ∀ l, H.toDiffeomorph (l, z) = (l, z)) ∧
      (∀ x ∈ B, ∀ l v, H.toDiffeomorph (l, (x, v)) = (l, (x, v))) ∧
      ∀ l x, H.toDiffeomorph (l, (x, atTime 0)) = (l, (x, atTime 0)) := by
  have : LocallyCompactSpace (ManifoldHalfSpace p) := (manifoldModel p).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace p) M
  have : SecondCountableTopology (ManifoldHalfSpace p) := (manifoldModel p).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace p) M
  have : T2Space Time :=
    inferInstanceAs (T2Space {v : EuclideanSpace ℝ (Fin 1) // 0 ≤ v 0})
  have : SecondCountableTopology Time :=
    inferInstanceAs (SecondCountableTopology {v : EuclideanSpace ℝ (Fin 1) // 0 ≤ v 0})
  have : LocallyCompactSpace Time := (𝓡∂ 1).locallyCompactSpace
  have : MetrizableSpace (M × Time) := TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let : MetricSpace (M × Time) := TopologicalSpace.metrizableSpaceMetric (M × Time)
  classical
  have c0 : Continuous fun x : M => ((x, atTime 0) : M × Time) :=
    continuous_id.prodMk continuous_const
  have cat : Continuous fun q : M × ℝ => ((q.1, atTime q.2) : M × Time) :=
    continuous_fst.prodMk (continuous_atTime.comp continuous_snd)
  obtain ⟨ε, ε0, εlip, εN⟩ := exists_modulus hN hNd
  have εc : Continuous ε := εlip.continuous
  obtain ⟨δ', δ'c, δ'0, δ'p⟩ := exists_small_time (p := p) (M := M) (dd := dist) continuous_dist
    dist_self ε0 εc hδ hδ0
  obtain ⟨β, Q, W₁, βc, β0, βs, βQ, W₁o, W₁0, W₁p, Qid, QB⟩ :=
    exists_fibreChange_time k δ'c δ'0 hC hO hCO hkO hkB
  have Q0 : ∀ x, Q.diffeomorph (x, atTime 0) = (x, atTime 0) := fun x => by
    change (x, atTime (Q.toFun (x, atTime 0))) = (x, atTime 0)
    rw [Q.zero]
  set κ₀ := k.trans Q.diffeomorph Q0 with hκ₀
  obtain ⟨η, ηc, η0, ηp⟩ := exists_small_positive (p := p) (M := M)
    (P := fun x d => ∀ r ∈ Icc (0 : ℝ) d, (x, atTime r) ∈ W₁)
    (fun x d d' _ h hx r hr => hx r (Icc_subset_Icc_right h hr))
    (fun x₀ => by
      obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1
        ((W₁o.preimage cat).mem_nhds (show (x₀, (0 : ℝ)) ∈ _ from W₁0 x₀))
      obtain ⟨e, he, hev⟩ := Metric.mem_nhds_iff.1 hv
      refine ⟨e / 2, half_pos he, eventually_of_mem hu fun y hy r hr => ?_⟩
      have hr' : r ∈ v := by
        refine hev ?_
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
        exact hr.2.trans_lt (half_lt_self he)
      have hm : (y, r) ∈ u ×ˢ v := ⟨hy, hr'⟩
      exact huv hm)
  set W : Set (M × Time) := {z | time z.2 < η z.1} with hW
  have Wo : IsOpen W :=
    isOpen_lt (continuous_time.comp continuous_snd) (ηc.comp continuous_fst)
  have W0 : ∀ x, (x, atTime 0) ∈ W := fun x => by
    change time (atTime 0) < η x
    rw [time_atTime_of_nonneg le_rfl]
    exact η0 x
  have WW₁ : W ⊆ W₁ := fun z hz => by
    have := ηp z.1 (time z.2) ⟨time_nonneg _, le_of_lt hz⟩
    rwa [atTime_time] at this
  have Wdown : ∀ z ∈ W, ∀ r, 0 ≤ r → r ≤ time z.2 → (z.1, atTime r) ∈ W := by
    intro z hz r r0 hr
    change time (atTime r) < η z.1
    rw [time_atTime_of_nonneg r0]
    exact hr.trans_lt hz
  have κ₀p : κ₀.IsTimePreserving W := by
    refine ⟨Wo, W0, fun z hz => ?_, fun z hz => ?_⟩
    · have h := W₁p z (WW₁ hz)
      exact βs _ h.2.1
    · have h := (W₁p z (WW₁ hz)).2.2
      change (k.toFun (Q.apply z)).2 = z.2
      rw [← atTime_time (k.toFun (Q.apply z)).2, h, atTime_time]
  obtain ⟨V, K, φ, Vo, Kc, VK, φ1, φ01, Vc, Klf, step_data⟩ :=
    exists_chart_sequence (p := p) (M := M)
  obtain ⟨ρ, ρc, ρp⟩ := exists_proper_function (p := p) (M := M)
  let Nn : ℕ → Set ((M × Time) × (M × Time)) := fun n =>
    {q | dist q.1 q.2 < ε q.2 / 2 ^ (n + 3) ∧ dist (ρ q.1.1) (ρ q.2.1) < (1 / 2) ^ (n + 1)}
  have Nno : ∀ n, IsOpen (Nn n) := fun n =>
    (isOpen_lt continuous_dist ((εc.comp continuous_snd).div_const _)).inter
      (isOpen_lt ((ρc.comp (continuous_fst.comp continuous_fst)).dist
        (ρc.comp (continuous_fst.comp continuous_snd))) continuous_const)
  have Nnd : ∀ n z, (z, z) ∈ Nn n := fun n z => by
    refine ⟨?_, ?_⟩
    · rw [dist_self]
      exact div_pos (ε0 z) (by positivity)
    · rw [dist_self]
      positivity
  have cm : ∀ n, ∃ m > (0 : ℝ), ∀ x ∈ K n, m ≤ δ' x := by
    intro n
    rcases (K n).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by
        rw [h] at hx
        exact hx.elim⟩
    · obtain ⟨x, hx, hmin⟩ := (Kc n).exists_isMinOn h δ'c.continuousOn
      exact ⟨δ' x, δ'0 x, fun y hy => hmin hy⟩
  choose cmax cmax0 cmaxp using cm
  obtain ⟨st, R, c, st0, stp, stf, sts, cb, Rfix, Rclose, Rout, Rform⟩ :=
    exists_collar_sequence κ₀ κ₀p (φ := φ) (K := K) (Nn := Nn) (cmax := cmax)
      (fun n κ hκ => step_data n κ W hκ (Nn n) (Nno n) (Nnd n) (cmax n) (cmax0 n))
  obtain ⟨P, P0, Ps⟩ : ∃ P : ℕ → CollarIsotopy p M, P 0 = CollarIsotopy.refl p M ∧
      ∀ n, P (n + 1) = (R n).trans (P n) :=
    ⟨fun n => Nat.rec (CollarIsotopy.refl p M) (fun n H => (R n).trans H) n, rfl, fun _ => rfl⟩
  have Pa : ∀ n z, (P (n + 1)).toDiffeomorph z = (P n).toDiffeomorph ((R n).toDiffeomorph z) :=
    fun n z => by
      rw [Ps]
      rfl
  have P0a : ∀ z, (P 0).toDiffeomorph z = z := fun z => by
    rw [P0]
    rfl
  have κP : ∀ n z, (st n).toFun z = κ₀.toFun ((P n).toDiffeomorph (1, z)).2 ∧
      (z ∈ (st n).source ↔ ((P n).toDiffeomorph (1, z)).2 ∈ κ₀.source) := by
    intro n
    induction n with
    | zero =>
      intro z
      rw [P0a, st0]
      exact ⟨rfl, Iff.rfl⟩
    | succ n ih =>
      intro z
      have e : (P (n + 1)).toDiffeomorph (1, z)
          = (P n).toDiffeomorph (1, ((R n).toDiffeomorph (1, z)).2) := by
        rw [Pa, ← (R n).apply_eq]
      have h := ih ((R n).toDiffeomorph (1, z)).2
      rw [e]
      exact ⟨(stf n z).trans h.1, (sts n z).trans h.2⟩
  have formula : ∀ n, ∃ s : M × Time → ℝ, ∀ z ∈ W, 0 ≤ s z ∧ s z ≤ time z.2 ∧
      (st n).toFun z = ((κ₀.toFun (z.1, atTime (s z))).1, z.2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun z => time z.2, fun z hz => ⟨time_nonneg _, le_rfl, ?_⟩⟩
      rw [st0, atTime_time]
      exact Prod.ext rfl (κ₀p.2.2.2 z hz)
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      let σ : M × Time → ℝ := fun z =>
        time z.2 * (1 - step 1 * (1 - step (time z.2 / c n)) * φ n z.1)
      refine ⟨fun z => s (z.1, atTime (σ z)), fun z hz => ?_⟩
      have s1 : step 1 = 1 := step_of_ge (by norm_num)
      have w : 0 ≤ (1 - step (time z.2 / c n)) * φ n z.1 ∧
          (1 - step (time z.2 / c n)) * φ n z.1 ≤ 1 := by
        have a := step_nonneg (time z.2 / c n)
        have b := step_le_one (time z.2 / c n)
        have d := φ01 n z.1
        exact ⟨mul_nonneg (by linarith) d.1,
          (mul_le_of_le_one_left d.1 (by linarith)).trans d.2⟩
      have σ0 : 0 ≤ σ z := by
        refine mul_nonneg (time_nonneg _) ?_
        rw [s1, one_mul]
        linarith [w.2]
      have σ1 : σ z ≤ time z.2 := by
        refine mul_le_of_le_one_right (time_nonneg _) ?_
        rw [s1, one_mul]
        linarith [w.1]
      have wz := Wdown z hz (σ z) σ0 σ1
      have h := hs _ wz
      have h2 : s (z.1, atTime (σ z)) ≤ σ z := by
        have := h.2.1
        rwa [time_atTime_of_nonneg σ0] at this
      refine ⟨h.1, h2.trans σ1, ?_⟩
      rw [stf n z, (Rform n 1 z hz).2]
      change (((st n).toFun (z.1, atTime (σ z))).1, z.2) = _
      rw [h.2.2]
  have idnear : ∀ (n : ℕ) (U : Set M) (b : ℝ), b ≤ 0 ∨ 0 < b →
      (∀ y ∈ U, ∀ r ∈ Icc (0 : ℝ) b, (y, atTime r) ∈ W ∧
        (st n).toFun (y, atTime r) = (y, atTime r)) →
      ∀ m, n ≤ m → ∀ y ∈ U, ∀ r ∈ Icc (0 : ℝ) b,
        (st m).toFun (y, atTime r) = (y, atTime r) ∧
        ∀ l, (R m).toDiffeomorph (l, (y, atTime r)) = (l, (y, atTime r)) := by
    intro n U b _ hb m hm
    have key : ∀ m, (∀ y ∈ U, ∀ r ∈ Icc (0 : ℝ) b,
          (st m).toFun (y, atTime r) = (y, atTime r)) →
        ∀ y ∈ U, ∀ r ∈ Icc (0 : ℝ) b, ∀ l,
          (R m).toDiffeomorph (l, (y, atTime r)) = (l, (y, atTime r)) ∧
          (st (m + 1)).toFun (y, atTime r) = (y, atTime r) := by
      intro m ih y hy r hr l
      have wz := (hb y hy r hr).1
      have fixl : ∀ l, ((R m).toDiffeomorph (l, (y, atTime r))).2 = (y, atTime r) := by
        intro l
        have h := Rform m l _ wz
        set σ := time (atTime r) * (1 - step l * (1 - step (time (atTime r) / c m)) * φ m y)
          with hσ
        have rr : time (atTime r) = r := time_atTime_of_nonneg hr.1
        have w : 0 ≤ step l * (1 - step (time (atTime r) / c m)) * φ m y ∧
            step l * (1 - step (time (atTime r) / c m)) * φ m y ≤ 1 := by
          have a := step_nonneg (time (atTime r) / c m)
          have b' := step_le_one (time (atTime r) / c m)
          have a2 := step_nonneg l
          have b2 := step_le_one l
          have d := φ01 m y
          exact ⟨mul_nonneg (mul_nonneg a2 (by linarith)) d.1,
            (mul_le_of_le_one_left d.1 ((mul_le_of_le_one_left (by linarith) b2).trans
              (by linarith))).trans d.2⟩
        have σm : σ ∈ Icc (0 : ℝ) b := by
          refine ⟨?_, ?_⟩
          · rw [hσ, rr] at *
            exact mul_nonneg hr.1 (by linarith [w.2])
          · have : σ ≤ r := by
              rw [hσ]
              rw [rr] at w ⊢
              exact mul_le_of_le_one_right hr.1 (by linarith [w.1])
            exact this.trans hr.2
        have h2 := h.2
        rw [ih y hy σ σm] at h2
        have h3 : (st m).toFun ((R m).toDiffeomorph (l, (y, atTime r))).2
            = (st m).toFun (y, atTime r) := by
          rw [h2, ih y hy r hr]
        exact (st m).injOn h.1 ((stp m).2.2.1 wz) h3
      refine ⟨?_, ?_⟩
      · rw [(R m).apply_eq, fixl l]
      · rw [stf m, fixl 1]
        exact ih y hy r hr
    have all : ∀ m, n ≤ m → ∀ y ∈ U, ∀ r ∈ Icc (0 : ℝ) b,
        (st m).toFun (y, atTime r) = (y, atTime r) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact fun y hy r hr => (hb y hy r hr).2
      | succ m _ ih => exact fun y hy r hr => (key m ih y hy r hr 0).2
    exact fun y hy r hr => ⟨all m hm y hy r hr, fun l => (key m (all m hm) y hy r hr l).1⟩
  have Rρ : ∀ n z, dist (ρ ((R n).toDiffeomorph.symm z).2.1) (ρ z.2.1) < (1 / 2) ^ (n + 1) := by
    intro n z
    have h := (Rclose n z.1 ((R n).toDiffeomorph.symm z).2).2
    rw [← (R n).symm_apply_eq, show ((z.1, z.2) : ℝ × M × Time) = z from rfl,
      (R n).toDiffeomorph.apply_symm_apply] at h
    rwa [dist_comm]
  obtain ⟨PI, hPI⟩ := exists_limit_isotopy R Klf ρc ρp
    (fun n l z h => Rfix n l z (Or.inl h)) Rρ P P0a Pa
  obtain ⟨QI, hQI⟩ := exists_interpolation Q
  obtain ⟨q, qa⟩ : ∃ q : CollarIsotopy p M,
      ∀ z, q.toDiffeomorph z = QI.toDiffeomorph (PI.toDiffeomorph z) :=
    ⟨PI.trans QI, fun _ => rfl⟩
  have Qstay : ∀ l (y : M × Time), dist y (QI.toDiffeomorph (l, y)).2 ≤ ε y / 4 := by
    intro l y
    rw [hQI]
    change dist y (y.1, atTime ((1 - step l) * time y.2 + step l * Q.toFun y)) ≤ _
    set r' := (1 - step l) * time y.2 + step l * Q.toFun y with hr'
    by_cases h : β y.1 ≤ time y.2
    · have : r' = time y.2 := by
        rw [hr', βQ y h]
        ring
      rw [this, atTime_time, dist_self]
      exact (div_pos (ε0 y) (by norm_num)).le
    · have h' : time y.2 ≤ β y.1 := le_of_lt (not_le.1 h)
      have Qle : Q.toFun y ≤ β y.1 := by
        have m := (Q.strictMonoOn y.1).monotoneOn (time_nonneg y.2) (β0 y.1).1.le h'
        simp only [atTime_time] at m
        refine m.trans (le_of_eq ?_)
        rw [βQ (y.1, atTime (β y.1)) (by
          change β y.1 ≤ time (atTime (β y.1))
          rw [time_atTime_of_nonneg (β0 y.1).1.le]), time_atTime_of_nonneg (β0 y.1).1.le]
      have a := step_nonneg l
      have b := step_le_one l
      have m1 : time y.2 ∈ Icc (0 : ℝ) (δ' y.1) := ⟨time_nonneg _, h'.trans (β0 y.1).2⟩
      have m2 : r' ∈ Icc (0 : ℝ) (δ' y.1) := by
        have q0 := Q.nonneg y
        have t0 := time_nonneg y.2
        refine ⟨add_nonneg (mul_nonneg (by linarith) t0) (mul_nonneg a q0), ?_⟩
        refine le_trans ?_ (β0 y.1).2
        have e1 := mul_le_mul_of_nonneg_left h' (show 0 ≤ 1 - step l by linarith)
        have e2 := mul_le_mul_of_nonneg_left Qle a
        rw [hr']
        linarith
      have := (δ'p y.1).2 _ m1 _ m2
      rw [atTime_time] at this
      exact this.le
  have Pdist : ∀ n l z, dist ((P n).toDiffeomorph (l, z)).2 z
      ≤ 1 / 2 * (1 - (1 / 2) ^ n) * ε z := by
    intro n
    induction n with
    | zero =>
      intro l z
      rw [P0a]
      simp
    | succ n ih =>
      intro l z
      rw [Pa, (R n).apply_eq]
      set y := ((R n).toDiffeomorph (l, z)).2 with hy
      have h1 := (Rclose n l z).1
      rw [← hy] at h1
      have h2 := ih l y
      have h3 := εlip.le_add_mul y z
      simp only [NNReal.coe_one, one_mul] at h3
      have h4 := dist_triangle ((P n).toDiffeomorph (l, y)).2 y z
      set t : ℝ := (1 / 2) ^ n with ht
      have t0 : 0 < t := by positivity
      have t1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have e3 : ε z / 2 ^ (n + 3) = t / 8 * ε z := by
        rw [ht, div_pow, one_pow, pow_add]
        ring
      have e4 : ((1 : ℝ) / 2) ^ (n + 1) = t / 2 := by
        rw [ht, pow_succ]
        ring
      rw [e3] at h1
      rw [e4]
      have ez := ε0 z
      have h5 : ε y ≤ (1 + t / 8) * ε z := by
        have e5 : (1 + t / 8) * ε z = ε z + t / 8 * ε z := by ring
        linarith
      have h6 : 1 / 2 * (1 - t) * ε y ≤ 1 / 2 * (1 - t) * ((1 + t / 8) * ε z) :=
        mul_le_mul_of_nonneg_left h5 (by linarith)
      have h7 : 1 / 2 * (1 - t) * ((1 + t / 8) * ε z) + t / 8 * ε z
          ≤ 1 / 2 * (1 - t / 2) * ε z := by
        have e6 : 1 / 2 * (1 - t / 2) * ε z
            - (1 / 2 * (1 - t) * ((1 + t / 8) * ε z) + t / 8 * ε z)
            = (t / 16 * (1 + t)) * ε z := by ring
        have : 0 ≤ (t / 16 * (1 + t)) * ε z :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) ez.le
        linarith
      linarith
  have qclose : ∀ l w, dist w (q.toDiffeomorph (l, w)).2 < ε w := by
    intro l w
    rw [qa, PI.apply_eq]
    set y := (PI.toDiffeomorph (l, w)).2 with hy
    have h1 : dist y w ≤ 1 / 2 * ε w := by
      obtain ⟨n₀, hn₀⟩ := hPI (l, w)
      have h := Pdist n₀ l w
      rw [hn₀ n₀ le_rfl, ← hy] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (ε0 w).le)
      have : (0 : ℝ) ≤ (1 / 2) ^ n₀ := by positivity
      linarith
    have h2 := Qstay l y
    have h3 := εlip.le_add_mul y w
    simp only [NNReal.coe_one, one_mul] at h3
    have h4 := dist_triangle w y (QI.toDiffeomorph (l, y)).2
    rw [dist_comm w y] at h4
    have := ε0 w
    linarith
  have qfix : ∀ l z, (∀ n, (R n).toDiffeomorph (l, z) = (l, z)) → QI.toDiffeomorph (l, z) = (l, z) →
      q.toDiffeomorph (l, z) = (l, z) := by
    intro l z h1 h2
    have : ∀ n, (P n).toDiffeomorph (l, z) = (l, z) := by
      intro n
      induction n with
      | zero => exact P0a _
      | succ n ih =>
        rw [Pa, h1 n]
        exact ih
    obtain ⟨n₀, hn₀⟩ := hPI (l, z)
    rw [qa, ← hn₀ n₀ le_rfl, this]
    exact h2
  have inv_fix : ∀ z, q.toDiffeomorph z = z → q.symm.toDiffeomorph z = z := by
    intro z h
    change q.toDiffeomorph.symm z = z
    conv_lhs => rw [← h]
    exact q.toDiffeomorph.symm_apply_apply z
  have QIfix : ∀ l (z : M × Time), Q.toFun z = time z.2 → QI.toDiffeomorph (l, z) = (l, z) := by
    intro l z h
    rw [hQI, h]
    have : (1 - step l) * time z.2 + step l * time z.2 = time z.2 := by ring
    rw [this, atTime_time]
  set E : Set (M × Time) := {w | ∃ n i, i < n ∧ w.1 ∈ V i ∧ time w.2 < min (c i / 3) (η w.1)}
    with hE
  have Eo : IsOpen E := by
    have e : E = ⋃ i, {w : M × Time | w.1 ∈ V i} ∩ {w | time w.2 < min (c i / 3) (η w.1)} := by
      ext w
      simp only [hE, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨n, i, _, h1, h2⟩
        exact ⟨i, h1, h2⟩
      · rintro ⟨i, h1, h2⟩
        exact ⟨i + 1, i, lt_add_one i, h1, h2⟩
    rw [e]
    exact isOpen_iUnion fun i => ((Vo i).preimage continuous_fst).inter
      (isOpen_lt (continuous_time.comp continuous_snd)
        (continuous_const.min (ηc.comp continuous_fst)))
  have processed : ∀ i, ∀ y ∈ V i, ∀ r ∈ Icc (0 : ℝ) (min (c i / 3) (η y / 2)),
      (y, atTime r) ∈ W ∧ (st (i + 1)).toFun (y, atTime r) = (y, atTime r) := by
    intro i y hy r hr
    have wz : (y, atTime r) ∈ W := by
      change time (atTime r) < η y
      rw [time_atTime_of_nonneg hr.1]
      exact (hr.2.trans (min_le_right _ _)).trans_lt (half_lt_self (η0 y))
    refine ⟨wz, ?_⟩
    rw [stf i, (Rform i 1 _ wz).2]
    have s1 : step 1 = 1 := step_of_ge (by norm_num)
    have s0 : step (r / c i) = 0 := by
      refine step_of_le ?_
      rw [div_le_iff₀ (cb i).1]
      have := hr.2.trans (min_le_left _ _)
      linarith
    have e : time (atTime r) * (1 - step 1 * (1 - step (time (atTime r) / c i)) * φ i y) = 0 := by
      rw [time_atTime_of_nonneg hr.1, s1, s0, φ1 i y hy]
      ring
    change (((st i).toFun (y, atTime _)).1, atTime r) = _
    rw [e, (st i).map_zero]
  have procall : ∀ i m, i + 1 ≤ m → ∀ w : M × Time, w.1 ∈ V i → time w.2 < min (c i / 3) (η w.1) →
      (st m).toFun w = w := by
    intro i m hm w hw ht
    set b := time w.2 with hb
    have bη : b < η w.1 := ht.trans_le (min_le_right _ _)
    have bc : b ≤ c i / 3 := (ht.trans_le (min_le_left _ _)).le
    have at_i : ∀ y ∈ V i ∩ {y | b < η y}, ∀ r ∈ Icc (0 : ℝ) b, (y, atTime r) ∈ W ∧
        (st (i + 1)).toFun (y, atTime r) = (y, atTime r) := by
      intro y hy r hr
      have wz : (y, atTime r) ∈ W := by
        change time (atTime r) < η y
        rw [time_atTime_of_nonneg hr.1]
        exact hr.2.trans_lt hy.2
      refine ⟨wz, ?_⟩
      rw [stf i, (Rform i 1 _ wz).2]
      have s1 : step 1 = 1 := step_of_ge (by norm_num)
      have s0 : step (r / c i) = 0 := by
        refine step_of_le ?_
        rw [div_le_iff₀ (cb i).1]
        have := hr.2.trans bc
        linarith
      have e : time (atTime r) * (1 - step 1 * (1 - step (time (atTime r) / c i)) * φ i y)
          = 0 := by
        rw [time_atTime_of_nonneg hr.1, s1, s0, φ1 i y hy.1]
        ring
      change (((st i).toFun (y, atTime _)).1, atTime r) = _
      rw [e, (st i).map_zero]
    have h := (idnear (i + 1) (V i ∩ {y | b < η y}) b (le_or_gt b 0) at_i m hm w.1 ⟨hw, bη⟩ b
      ⟨time_nonneg _, le_rfl⟩).1
    rwa [show atTime b = w.2 from atTime_time _] at h
  refine ⟨q.symm, k.source ∩ k.toFun ⁻¹' E,
    k.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage k.open_source Eo, fun x => ?_,
    fun z hz => ?_, fun l z hz => ?_, fun l z => ?_, fun x hx => ?_, fun x hx l v => ?_, fun l x => ?_⟩
  · refine ⟨k.zero_mem x, ?_⟩
    obtain ⟨i, hi⟩ := Vc x
    change k.toFun (x, atTime 0) ∈ E
    rw [k.map_zero]
    refine ⟨i + 1, i, lt_add_one i, hi, ?_⟩
    change time (atTime 0) < min (c i / 3) (η x)
    rw [time_atTime_of_nonneg le_rfl]
    exact lt_min (div_pos (cb i).1 (by norm_num)) (η0 x)
  · refine ⟨hz.1, ?_⟩
    set w := k.toFun z with hw
    obtain ⟨n, i, hin, hi, ht⟩ : w ∈ E := hz.2
    obtain ⟨n₀, hn₀⟩ := hPI (1, w)
    set m := max n₀ (i + 1) with hm
    have h1 : (st m).toFun w = w := procall i m (le_max_right _ _) w hi ht
    have wW : w ∈ W := ht.trans_le (min_le_right _ _)
    have am : PI.toDiffeomorph (1, w) = (P m).toDiffeomorph (1, w) :=
      (hn₀ m (le_max_left _ _)).symm
    have s1 : step 1 = 1 := step_of_ge (by norm_num)
    have qw : (q.toDiffeomorph (1, w)).2 = Q.apply ((P m).toDiffeomorph (1, w)).2 := by
      rw [qa, am, (P m).apply_eq, hQI]
      refine Prod.ext rfl (congrArg atTime ?_)
      rw [s1]
      ring
    have kq : k.toFun (q.toDiffeomorph (1, w)).2 = w := by
      rw [qw]
      change κ₀.toFun ((P m).toDiffeomorph (1, w)).2 = w
      rw [← (κP m w).1, h1]
    have qs : (q.toDiffeomorph (1, w)).2 ∈ k.source := by
      rw [qw]
      exact (κP m w).2.1 ((stp m).2.2.1 wW)
    have qz : (q.toDiffeomorph (1, w)).2 = z := k.injOn qs hz.1 (kq.trans hw)
    have e : q.toDiffeomorph (1, w) = (1, z) := Prod.ext (q.fst_apply _) qz
    change (q.toDiffeomorph.symm (1, z)).2 = w
    rw [← e, q.toDiffeomorph.symm_apply_apply]
  · refine inv_fix _ (qfix l z (fun n => ?_) (QIfix l z ?_))
    · refine Rfix n l z ?_
      by_cases h : z.1 ∈ K n
      · exact Or.inr ((cb n).2.trans ((cmaxp n z.1 h).trans ((δ'p z.1).1.trans hz)))
      · exact Or.inl h
    · exact βQ z ((β0 z.1).2.trans ((δ'p z.1).1.trans hz))
  · set w := (q.symm.toDiffeomorph (l, z)).2 with hw
    have e : q.toDiffeomorph (l, w) = (l, z) := by
      change q.toDiffeomorph (l, (q.toDiffeomorph.symm (l, z)).2) = (l, z)
      rw [← q.symm_apply_eq, q.toDiffeomorph.apply_symm_apply]
    have h := qclose l w
    rw [e] at h
    exact εN w z h
  · have h0 := Qid x hx
    have zx : ∀ᶠ y in 𝓝 x, k.toFun (y, atTime 0) = (y, atTime 0) := Eventually.of_forall k.map_zero
    obtain ⟨U₀, hU₀, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 h0
    have tube : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ b > (0 : ℝ), ∀ y ∈ U, ∀ r ∈ Icc (0 : ℝ) b,
        (y, atTime r) ∈ W ∧ (y, atTime r) ∈ O ∧ y ∈ U₀ := by
      have : ((W ∩ O) ∩ {z : M × Time | z.1 ∈ U₀}) ∈ 𝓝 (x, atTime 0) :=
        ((Wo.inter hO).inter (hUo.preimage continuous_fst)).mem_nhds
          ⟨⟨W0 x, hCO x hx⟩, hxU⟩
      have := cat.continuousAt.preimage_mem_nhds (x := (x, (0 : ℝ))) this
      obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 this
      obtain ⟨u', hu'u, hu'o, hxu'⟩ := mem_nhds_iff.1 hu
      obtain ⟨e, he, hev⟩ := Metric.mem_nhds_iff.1 hv
      refine ⟨u', hu'o, hxu', e / 2, half_pos he, fun y hy r hr => ?_⟩
      have hr' : r ∈ v := by
        refine hev ?_
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
        exact hr.2.trans_lt (half_lt_self he)
      have hm : (y, r) ∈ u ×ˢ v := ⟨hu'u hy, hr'⟩
      have := huv hm
      exact ⟨this.1.1, this.1.2, this.2⟩
    obtain ⟨U, hUop, hxU', b, b0, hUb⟩ := tube
    have at0 : ∀ y ∈ U, ∀ r ∈ Icc (0 : ℝ) b, (y, atTime r) ∈ W ∧
        (st 0).toFun (y, atTime r) = (y, atTime r) := by
      intro y hy r hr
      have h := hUb y hy r hr
      refine ⟨h.1, ?_⟩
      have Qy : Q.apply (y, atTime r) = (y, atTime r) := by
        refine Prod.ext rfl ?_
        change atTime (Q.toFun (y, atTime r)) = atTime r
        rw [hU₀ y h.2.2, atTime_time]
      rw [st0]
      change k.toFun (Q.apply (y, atTime r)) = _
      rw [Qy]
      refine hkO _ h.2.1 ?_
      have := κ₀p.2.2.1 h.1
      change Q.apply (y, atTime r) ∈ k.source at this
      rwa [Qy] at this
    have nb : ∀ᶠ z : M × Time in 𝓝 (x, atTime 0), z.1 ∈ U ∧ time z.2 < b := by
      refine (continuous_fst.continuousAt.eventually_mem (hUop.mem_nhds hxU')).and ?_
      have : ContinuousAt (fun z : M × Time => time z.2) (x, atTime 0) :=
        (continuous_time.comp continuous_snd).continuousAt
      refine this.eventually_lt_const ?_
      change time (atTime 0) < b
      rw [time_atTime_of_nonneg le_rfl]
      exact b0
    filter_upwards [nb] with z hz l
    have zm : time z.2 ∈ Icc (0 : ℝ) b := ⟨time_nonneg _, hz.2.le⟩
    refine inv_fix _ (qfix l z (fun n => ?_) (QIfix l z ?_))
    · have h := (idnear 0 U b (le_or_gt b 0) at0 n (Nat.zero_le _) z.1 hz.1 _ zm).2 l
      rwa [atTime_time] at h
    · have h := (hUb z.1 hz.1 _ zm).2.2
      exact hU₀ z.1 h z.2
  · have stB : ∀ n, ∀ v, (x, v) ∈ (st n).source ∧ (st n).toFun (x, v) = (x, v) := by
      intro n
      have fixR : ∀ n, (∀ v, (x, v) ∈ (st n).source ∧ (st n).toFun (x, v) = (x, v)) →
          ∀ l v, (R n).toDiffeomorph (l, (x, v)) = (l, (x, v)) := by
        intro n ih l v
        by_cases wz : (x, v) ∈ W
        · have h := Rform n l _ wz
          have e : (st n).toFun ((R n).toDiffeomorph (l, (x, v))).2 = (st n).toFun (x, v) := by
            rw [h.2, (ih _).2, (ih v).2]
          rw [(R n).apply_eq, (st n).injOn h.1 (ih v).1 e]
        · exact Rout n l _ wz
      induction n with
      | zero =>
        intro v
        have e : Q.diffeomorph (x, v) = (x, v) := by
          change (x, atTime (Q.toFun (x, v))) = (x, v)
          rw [QB x hx, atTime_time]
        rw [st0]
        refine ⟨?_, ?_⟩
        · change Q.diffeomorph (x, v) ∈ k.source
          rw [e]
          exact (hkB x hx v).1
        · change k.toFun (Q.diffeomorph (x, v)) = (x, v)
          rw [e]
          exact (hkB x hx v).2
      | succ n ih =>
        intro v
        have e := fixR n ih 1 v
        refine ⟨(sts n _).2 ?_, ?_⟩
        · rw [e]
          exact (ih v).1
        · rw [stf n, e]
          exact (ih v).2
    have fixR : ∀ n l v, (R n).toDiffeomorph (l, (x, v)) = (l, (x, v)) := by
      intro n l v
      by_cases wz : (x, v) ∈ W
      · have h := Rform n l _ wz
        have e : (st n).toFun ((R n).toDiffeomorph (l, (x, v))).2 = (st n).toFun (x, v) := by
          rw [h.2, (stB n _).2, (stB n v).2]
        rw [(R n).apply_eq, (st n).injOn h.1 (stB n v).1 e]
      · exact Rout n l _ wz
    have fixP : ∀ n l v, (P n).toDiffeomorph (l, (x, v)) = (l, (x, v)) := by
      intro n
      induction n with
      | zero => exact fun l v => P0a _
      | succ n ih =>
        intro l v
        rw [Pa, fixR, ih]
    have fixq : q.toDiffeomorph (l, (x, v)) = (l, (x, v)) := by
      obtain ⟨n₀, hn₀⟩ := hPI (l, (x, v))
      rw [qa, ← hn₀ n₀ le_rfl, fixP, hQI, QB x hx]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change atTime ((1 - step l) * time v + step l * time v) = v
      rw [show (1 - step l) * time v + step l * time v = time v by ring, atTime_time]
    change q.toDiffeomorph.symm (l, (x, v)) = (l, (x, v))
    conv_lhs => rw [← fixq]
    exact q.toDiffeomorph.symm_apply_apply _
  · have fixR : ∀ n, (R n).toDiffeomorph (l, (x, atTime 0)) = (l, (x, atTime 0)) := by
      intro n
      have h := Rform n l _ (W0 x)
      have e : (st n).toFun ((R n).toDiffeomorph (l, (x, atTime 0))).2
          = (st n).toFun (x, atTime 0) := by
        rw [h.2]
        change (((st n).toFun (x, atTime (time (atTime 0) * _))).1, atTime 0) = _
        rw [time_atTime_of_nonneg le_rfl, zero_mul, (st n).map_zero]
      rw [(R n).apply_eq, (st n).injOn h.1 ((st n).zero_mem x) e]
    refine inv_fix _ (qfix l _ fixR (QIfix l _ ?_))
    change Q.toFun (x, atTime 0) = time (atTime 0)
    rw [Q.zero, time_atTime_of_nonneg le_rfl]

end Novikov.Collaring
