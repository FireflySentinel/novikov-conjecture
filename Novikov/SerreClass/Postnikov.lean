module

public import Novikov.SerreClass.CellAttach

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Topology.Homotopy unitInterval

namespace Novikov.Serre

universe u

variable {W : Type u} [TopologicalSpace W] (F : CellFamily W)

def cellCentre (N : ℕ) : Fin N → ℝ := fun _ => 1 / 2

theorem exists_missing_homotopy {m : ℕ} (α : F.Index) (hm : m < F.dim α)
    (g : C(Fin m → I, Attach F)) :
    ∃ (g' : C(Fin m → I, Attach F)) (p : interiorCells (F.dim α)),
      g.HomotopicRel g' (g ⁻¹' range (Attach.base : W → Attach F)) ∧
      (∀ x, g' x ≠ Attach.cell F α p.1) ∧
      ∀ x, g' x = g x ∨ ∃ t : interiorCells (F.dim α), g' x = Attach.cell F α t.1 := by
  classical
  set N := F.dim α with hN
  let e := Attach.isOpenEmbedding_cell F α
  let O : Set (Attach F) := range fun t : interiorCells N => Attach.cell F α t.1
  have Oo : IsOpen O := e.isOpen_range
  let U : Set (Fin m → I) := g ⁻¹' O
  have Uo : IsOpen U := Oo.preimage g.continuous
  let coord : U → interiorCells N := fun x => x.2.choose
  have coord_spec : ∀ x : U, Attach.cell F α (coord x).1 = g x.1 := fun x => x.2.choose_spec
  have coordc : Continuous coord := by
    refine e.isEmbedding.isInducing.continuous_iff.mpr ?_
    have h : (fun t : interiorCells N => Attach.cell F α t.1) ∘ coord = fun x : U => g x.1 :=
      funext coord_spec
    rw [h]
    exact g.continuous.comp continuous_subtype_val
  let real : (Fin N → I) → (Fin N → ℝ) := fun t i => t i
  have realc : Continuous real := continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i)
  let c : Fin N → ℝ := cellCentre N
  let f : (Fin m → I) → (Fin N → ℝ) := fun x => if h : x ∈ U then real (coord ⟨x, h⟩).1 else 0
  have fU : ∀ x (h : x ∈ U), f x = real (coord ⟨x, h⟩).1 := fun x h => dite_eq_left h
  have fc : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : U.domRestrict f = fun x : U => real (coord x).1 := funext fun x => fU x.1 x.2
    rw [h]
    exact realc.comp (continuous_subtype_val.comp coordc)
  let ball : ℝ → Set (Fin N → I) := fun r => {t | ‖real t - c‖ ≤ r}
  have ballc : ∀ r, IsClosed (ball r) := fun r =>
    isClosed_le (realc.sub continuous_const).norm continuous_const
  have balli : ∀ r, r < 1 / 2 → ball r ⊆ interiorCells N := by
    intro r hr t ht ⟨i, hi⟩
    have h1 : ‖(real t - c) i‖ ≤ r := (norm_le_pi_norm (real t - c) i).trans ht
    have h2 : ‖(real t - c) i‖ = 1 / 2 := by
      change ‖((t i : I) : ℝ) - 1 / 2‖ = 1 / 2
      rcases hi with h | h <;> rw [h] <;> norm_num
    linarith
  let C : ℝ → Set (Fin m → I) := fun r => g ⁻¹' (Attach.cell F α '' ball r)
  have Cc : ∀ r, r < 1 / 2 → IsClosed (C r) := fun r hr =>
    (Attach.isClosed_cell_image F α (ballc r) (balli r hr)).preimage g.continuous
  have CU : ∀ r, r < 1 / 2 → C r ⊆ U := by
    rintro r hr x ⟨t, ht, et⟩
    exact ⟨⟨t, balli r hr ht⟩, et⟩
  have memC : ∀ r, r < 1 / 2 → ∀ x (h : x ∈ U), x ∈ C r ↔ ‖f x - c‖ ≤ r := by
    intro r hr x h
    rw [fU x h]
    constructor
    · rintro ⟨t, ht, et⟩
      have : (⟨t, balli r hr ht⟩ : interiorCells N) = coord ⟨x, h⟩ :=
        e.injective (et.trans (coord_spec ⟨x, h⟩).symm)
      rw [← this]
      exact ht
    · intro hn
      exact ⟨_, hn, coord_spec ⟨x, h⟩⟩
  have K1c : IsCompact (C (3 / 8)) := (Cc _ (by norm_num)).isCompact
  let K : Set (Fin m → ℝ) := (fun x (i : Fin m) => (x i : ℝ)) '' C (3 / 8)
  have toRc : Continuous fun x : Fin m → I => fun i : Fin m => (x i : ℝ) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have Kc : IsCompact K := K1c.image toRc
  let back : (Fin m → ℝ) → (Fin m → I) := fun y i => projIcc 0 1 (zero_le_one' ℝ) (y i)
  have backc : Continuous back := continuous_pi fun i =>
    continuous_projIcc.comp (continuous_apply i)
  have back_to : ∀ x : Fin m → I, back (fun i => (x i : ℝ)) = x := fun x =>
    funext fun i => projIcc_val _ (x i)
  have Kback : ∀ y ∈ K, back y ∈ C (3 / 8) := by
    rintro y ⟨x, hx, rfl⟩
    rwa [back_to]
  have approx : ∀ i : Fin N, ∃ P : (Fin m → ℝ) → ℝ, ContDiff ℝ 1 P ∧
      ∀ y : K, |f (back y.1) i - P y.1| < 1 / 32 := by
    intro i
    let fi : C(K, ℝ) := ⟨fun y => f (back y.1) i, by
      have h : ContinuousOn (fun y => f (back y)) K :=
        fc.comp backc.continuousOn fun y hy => CU _ (by norm_num) (Kback y hy)
      exact (continuous_apply i).comp h.domRestrict⟩
    exact exists_contDiff_approx Kc fi (by norm_num)
  choose P Pd Pa using approx
  let Pv : (Fin m → ℝ) → (Fin N → ℝ) := fun y i => P i y
  have Pvd : ContDiff ℝ 1 Pv := contDiff_pi.mpr Pd
  let Px : (Fin m → I) → (Fin N → ℝ) := fun x => Pv fun i => (x i : ℝ)
  have Pxc : Continuous Px := Pvd.continuous.comp toRc
  have close : ∀ x ∈ C (3 / 8), ‖Px x - f x‖ ≤ 1 / 32 := by
    intro x hx
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    have h := Pa i ⟨_, x, hx, rfl⟩
    change |f (back fun i => (x i : ℝ)) i - P i (fun i => (x i : ℝ))| < 1 / 32 at h
    rw [back_to, abs_sub_comm] at h
    exact h.le
  let lam : (Fin m → I) → ℝ := fun x => if x ∈ U then
    max 0 (min 1 ((1 / 4 - ‖f x - c‖) * 8)) else 0
  have lam0 : ∀ x, 0 ≤ lam x := fun x => by
    simp only [lam]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have lam1 : ∀ x, lam x ≤ 1 := fun x => by
    simp only [lam]
    split_ifs
    · exact max_le zero_le_one (min_le_left _ _)
    · exact zero_le_one
  have lamout : ∀ x, x ∉ C (1 / 4) → lam x = 0 := by
    intro x hx
    simp only [lam]
    split_ifs with h
    swap
    · rfl
    have : 1 / 4 < ‖f x - c‖ := by
      by_contra hc
      exact hx ((memC _ (by norm_num) x h).mpr (not_lt.mp hc))
    exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
  have lamne : ∀ x, lam x ≠ 0 → x ∈ C (1 / 4) := fun x h => by
    by_contra hc
    exact h (lamout x hc)
  have C38 : C (1 / 4) ⊆ C (3 / 8) := by
    rintro x ⟨t, ht, et⟩
    exact ⟨t, le_trans (show ‖real t - c‖ ≤ 1 / 4 from ht) (show (1 : ℝ) / 4 ≤ 3 / 8 by norm_num),
      et⟩
  have lamc : ContinuousOn lam U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e' : U.domRestrict lam = fun x : U => max 0 (min 1 ((1 / 4 - ‖f x.1 - c‖) * 8)) :=
      funext fun x => ite_eq_left x.2
    rw [e']
    have fr : Continuous fun x : U => f x.1 := fc.domRestrict
    exact continuous_const.max (continuous_const.min
      ((continuous_const.sub (fr.sub continuous_const).norm).mul continuous_const))
  let h : I × (Fin m → I) → (Fin N → ℝ) := fun w =>
    f w.2 + ((w.1 : ℝ) * lam w.2) • (Px w.2 - f w.2)
  have hI : ∀ (s : I) x, x ∈ U → ∀ i, h (s, x) i ∈ Ioo (0 : ℝ) 1 := by
    intro s x hx i
    have fi : f x i ∈ Ioo (0 : ℝ) 1 := by
      rw [fU x hx]
      have p := (coord ⟨x, hx⟩).2
      have h0 : (coord ⟨x, hx⟩).1 i ≠ 0 := fun e => p ⟨i, Or.inl e⟩
      have h1 : (coord ⟨x, hx⟩).1 i ≠ 1 := fun e => p ⟨i, Or.inr e⟩
      exact ⟨lt_of_le_of_ne ((coord ⟨x, hx⟩).1 i).2.1 fun e => h0 (Subtype.ext e.symm),
        lt_of_le_of_ne ((coord ⟨x, hx⟩).1 i).2.2 fun e => h1 (Subtype.ext e)⟩
    change f x i + ((s : ℝ) * lam x) * (Px x i - f x i) ∈ Ioo (0 : ℝ) 1
    by_cases hl : lam x = 0
    · rwa [hl, mul_zero, zero_mul, add_zero]
    have m4 := lamne x hl
    have d : |Px x i - f x i| ≤ 1 / 32 :=
      (norm_le_pi_norm (Px x - f x) i).trans (close x (C38 m4))
    have q : |f x i - 1 / 2| ≤ 1 / 4 :=
      (norm_le_pi_norm (f x - c) i).trans ((memC _ (by norm_num) x hx).mp m4)
    have sl0 : 0 ≤ (s : ℝ) * lam x := mul_nonneg s.2.1 (lam0 x)
    have sl1 : (s : ℝ) * lam x ≤ 1 :=
      (mul_le_mul s.2.2 (lam1 x) (lam0 x) zero_le_one).trans (one_mul 1).le
    have small : |((s : ℝ) * lam x) * (Px x i - f x i)| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_nonneg sl0]
      exact (mul_le_of_le_one_left (abs_nonneg _) sl1).trans d
    have a := abs_le.mp small
    have b := abs_le.mp q
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  let lift : (s : I) → (x : Fin m → I) → x ∈ U → interiorCells N := fun s x hx =>
    ⟨fun i => ⟨h (s, x) i, (hI s x hx i).1.le, (hI s x hx i).2.le⟩, by
      rintro ⟨i, hi | hi⟩
      · have := (hI s x hx i).1
        have e : h (s, x) i = 0 := congrArg Subtype.val hi
        linarith
      · have := (hI s x hx i).2
        have e : h (s, x) i = 1 := congrArg Subtype.val hi
        linarith⟩
  let G : I × (Fin m → I) → Attach F := fun w =>
    if hx : w.2 ∈ U then Attach.cell F α (lift w.1 w.2 hx).1 else g w.2
  have Gin : ∀ w (hx : w.2 ∈ U), G w = Attach.cell F α (lift w.1 w.2 hx).1 := fun w hx =>
    dite_eq_left hx
  have Gout : ∀ w, w.2 ∉ U → G w = g w.2 := fun w hx => dite_eq_right hx
  have stay : ∀ w, lam w.2 = 0 → G w = g w.2 := by
    rintro ⟨s, x⟩ hl
    change lam x = 0 at hl
    by_cases hx : x ∈ U
    swap
    · exact Gout _ hx
    rw [Gin (s, x) hx]
    refine Eq.trans ?_ (coord_spec ⟨x, hx⟩)
    refine congrArg _ (funext fun i => Subtype.ext ?_)
    change h (s, x) i = ((coord ⟨x, hx⟩).1 i : ℝ)
    change f x i + ((s : ℝ) * lam x) * (Px x i - f x i) = _
    rw [hl, mul_zero, zero_mul, add_zero, fU x hx]
  have Gc : Continuous G := by
    rw [← continuousOn_univ]
    let A : Set (I × (Fin m → I)) := Prod.snd ⁻¹' U
    let B : Set (I × (Fin m → I)) := Prod.snd ⁻¹' (C (1 / 4))ᶜ
    have Ao : IsOpen A := Uo.preimage continuous_snd
    have Bo : IsOpen B := (Cc _ (by norm_num)).isOpen_compl.preimage continuous_snd
    have kA : ContinuousOn G A := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun w : A => h (w.1.1, w.1.2) := by
        have s : Continuous fun w : A => ((w.1.1 : I) : ℝ) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
        have x : Continuous fun w : A => (⟨w.1.2, w.2⟩ : U) :=
          (continuous_snd.comp continuous_subtype_val).subtype_mk _
        have f' : Continuous fun w : A => f w.1.2 := fc.domRestrict.comp x
        have l' : Continuous fun w : A => lam w.1.2 := lamc.domRestrict.comp x
        exact f'.add ((s.mul l').smul ((Pxc.comp (continuous_snd.comp
          continuous_subtype_val)).sub f'))
      have e' : A.domRestrict G = fun w : A => Attach.cell F α (lift w.1.1 w.1.2 w.2).1 :=
        funext fun w => Gin w.1 w.2
      rw [e']
      refine (Attach.continuous_cell F α).comp (continuous_pi fun i => ?_)
      exact ((continuous_apply i).comp hc).subtype_mk _
    have kB : ContinuousOn G B :=
      (g.continuous.comp continuous_snd).continuousOn.congr fun w hw => stay w (lamout _ hw)
    refine (kA.union_of_isOpen kB Ao Bo).mono fun w _ => ?_
    by_cases hx : w.2 ∈ C (1 / 4)
    · exact Or.inl (CU _ (by norm_num) hx)
    · exact Or.inr hx
  let g1 : C(Fin m → I, Attach F) := ⟨fun x => G (1, x), Gc.comp (continuous_const.prodMk continuous_id)⟩
  have h1 : g.HomotopicRel g1 (g ⁻¹' range (Attach.base : W → Attach F)) := by
    refine ⟨{ toFun := G, continuous_toFun := Gc, map_zero_left := fun x => ?_
              map_one_left := fun x => rfl, prop' := fun s x hx => ?_ }⟩
    · by_cases hx : x ∈ U
      swap
      · exact Gout _ hx
      rw [Gin (0, x) hx]
      refine Eq.trans ?_ (coord_spec ⟨x, hx⟩)
      refine congrArg _ (funext fun i => Subtype.ext ?_)
      change f x i + ((0 : ℝ) * lam x) * (Px x i - f x i) = ((coord ⟨x, hx⟩).1 i : ℝ)
      rw [zero_mul, zero_mul, add_zero, fU x hx]
    · change G (s, x) = g x
      refine Gout _ fun hu => ?_
      obtain ⟨w, hw⟩ := hx
      obtain ⟨t, ht⟩ := hu
      change Attach.cell F α t.1 = g x at ht
      rw [← hw, Attach.cell_interior F α t] at ht
      cases ht
  have miss : ∃ p : interiorCells N, ∀ x, g1 x ≠ Attach.cell F α p.1 := by
    have bo : IsOpen (Metric.ball c (1 / 16)) := Metric.isOpen_ball
    obtain ⟨p, hp, hnp⟩ := exists_missed_point hm Pv Pvd bo
      ⟨c, Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have pI : ∀ i, p i ∈ Icc (0 : ℝ) 1 := by
      intro i
      have a : |p i - 1 / 2| ≤ 1 / 16 := (norm_le_pi_norm (p - c) i).trans hp.le
      have b := abs_le.mp a
      constructor <;> linarith [b.1, b.2]
    let q : Fin N → I := fun i => ⟨p i, pI i⟩
    have qball : q ∈ ball (1 / 16) := hp.le
    have qi : q ∈ interiorCells N := balli _ (by norm_num) qball
    refine ⟨⟨q, qi⟩, fun x hx => ?_⟩
    change G (1, x) = Attach.cell F α q at hx
    by_cases hu : x ∈ U
    swap
    · rw [Gout _ hu] at hx
      exact hu ⟨⟨q, qi⟩, hx.symm⟩
    rw [Gin (1, x) hu] at hx
    have eq : lift 1 x hu = ⟨q, qi⟩ := e.injective hx
    have hp' : h (1, x) = p := funext fun i =>
      congrArg Subtype.val (congrFun (congrArg Subtype.val eq) i)
    change f x + ((1 : ℝ) * lam x) • (Px x - f x) = p at hp'
    rw [one_mul] at hp'
    by_cases h8 : ‖f x - c‖ ≤ 1 / 8
    · have l1 : lam x = 1 := by
        simp only [lam, ite_eq_left hu]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [l1, one_smul, add_sub_cancel] at hp'
      exact hnp ⟨_, hp'⟩
    · have h8' := not_le.mp h8
      have d : ‖lam x • (Px x - f x)‖ ≤ 1 / 32 := by
        by_cases hl : lam x = 0
        · rw [hl, zero_smul, norm_zero]
          norm_num
        rw [norm_smul, Real.norm_of_nonneg (lam0 x)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (lam1 x)).trans
          (close x (C38 (lamne x hl)))
      have tri : ‖f x - c‖ ≤ ‖p - c‖ + ‖lam x • (Px x - f x)‖ := by
        have e' : f x - c = (p - c) - lam x • (Px x - f x) := by
          rw [← hp']
          abel
        rw [e']
        exact norm_sub_le _ _
      linarith
  obtain ⟨p, hp⟩ := miss
  refine ⟨g1, p, h1, hp, fun x => ?_⟩
  by_cases hx : x ∈ U
  · exact Or.inr ⟨lift 1 x hx, Gin (1, x) hx⟩
  · exact Or.inl (Gout (1, x) hx)

theorem exists_cell_removal {m : ℕ} (α : F.Index) (hm : m < F.dim α)
    (g : C(Fin m → I, Attach F)) :
    ∃ g' : C(Fin m → I, Attach F),
      g.HomotopicRel g' (g ⁻¹' range (Attach.base : W → Attach F)) ∧
      (∀ x (t : interiorCells (F.dim α)), g' x ≠ Attach.cell F α t.1) ∧
      ∀ x, g' x = g x ∨ ∃ t : Fin (F.dim α) → I, g' x = Attach.cell F α t := by
  classical
  obtain ⟨g1, p, h1, miss, moved⟩ := exists_missing_homotopy F α hm g
  obtain ⟨D, D0, D1, Dfix, Dstay⟩ := Attach.exists_cellPush F α p (by omega)
  let g1' : C(Fin m → I, {y : Attach F // y ≠ Attach.cell F α p.1}) :=
    ⟨fun x => ⟨g1 x, miss x⟩, g1.continuous.subtype_mk _⟩
  let g2 : C(Fin m → I, Attach F) :=
    D.comp ⟨fun x => (1, g1' x), continuous_const.prodMk g1'.continuous⟩
  have base_not : ∀ y ∈ range (Attach.base : W → Attach F),
      ∀ t : interiorCells (F.dim α), y ≠ Attach.cell F α t.1 := by
    rintro y ⟨w, rfl⟩ t h
    rw [Attach.cell_interior F α t] at h
    cases h
  have g1S : ∀ x ∈ g ⁻¹' range (Attach.base : W → Attach F), g1 x = g x := by
    intro x hx
    obtain ⟨H⟩ := h1
    exact (H.apply_one x).symm.trans (H.eq_fst 1 hx)
  have h2 : g1.HomotopicRel g2 (g ⁻¹' range (Attach.base : W → Attach F)) := by
    refine ⟨{ toFun := fun w => D (w.1, g1' w.2)
              continuous_toFun := D.continuous.comp (continuous_fst.prodMk
                (g1'.continuous.comp continuous_snd))
              map_zero_left := fun x => D0 _
              map_one_left := fun x => rfl
              prop' := fun s x hx => ?_ }⟩
    refine Dfix s _ fun t => ?_
    change g1 x ≠ _
    rw [g1S x hx]
    exact base_not _ hx t
  refine ⟨g2, h1.trans h2, fun x t => D1 _ t, fun x => ?_⟩
  change D (1, g1' x) = g x ∨ ∃ t : Fin (F.dim α) → I, D (1, g1' x) = Attach.cell F α t
  rcases Dstay 1 (g1' x) with h | h
  swap
  · exact Or.inr h
  rw [h]
  change g1 x = g x ∨ ∃ t : Fin (F.dim α) → I, g1 x = Attach.cell F α t
  rcases moved x with h' | ⟨t, ht⟩
  · exact Or.inl h'
  · exact Or.inr ⟨t.1, ht⟩

theorem Attach.mem_range_base_or (y : Attach F) :
    y ∈ range (Attach.base : W → Attach F) ∨
      ∃ (α : F.Index) (t : interiorCells (F.dim α)), y = Attach.cell F α t.1 := by
  cases y with
  | base w => exact Or.inl ⟨w, rfl⟩
  | inner α t => exact Or.inr ⟨α, t, (Attach.cell_interior F α t).symm⟩

theorem exists_base_homotopy {m : ℕ} (hm : ∀ α : F.Index, m < F.dim α)
    (g : C(Fin m → I, Attach F)) :
    ∃ g' : C(Fin m → I, Attach F),
      g.HomotopicRel g' (g ⁻¹' range (Attach.base : W → Attach F)) ∧
      ∀ x, g' x ∈ range (Attach.base : W → Attach F) := by
  classical
  have key : ∀ (S : Finset F.Index) (g1 : C(Fin m → I, Attach F)),
      (∀ x α (t : interiorCells (F.dim α)), g1 x = Attach.cell F α t.1 → α ∈ S) →
      ∃ g' : C(Fin m → I, Attach F),
        g1.HomotopicRel g' (g1 ⁻¹' range (Attach.base : W → Attach F)) ∧
        ∀ x, g' x ∈ range (Attach.base : W → Attach F) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro g1 h
      refine ⟨g1, ContinuousMap.HomotopicRel.refl g1, fun x => ?_⟩
      rcases Attach.mem_range_base_or F (g1 x) with hb | ⟨α, t, ht⟩
      · exact hb
      · exact absurd (h x α t ht) (Finset.notMem_empty α)
    | insert α S _ ih =>
      intro g1 h
      obtain ⟨g2, h12, miss, stay⟩ := exists_cell_removal F α (hm α) g1
      have met : ∀ x β (t : interiorCells (F.dim β)), g2 x = Attach.cell F β t.1 → β ∈ S := by
        intro x β t ht
        have ne : β ≠ α := by
          rintro rfl
          exact miss x t ht
        rcases stay x with e | ⟨s, hs⟩
        · exact Finset.mem_of_mem_insert_of_ne (h x β t (e.symm.trans ht)) ne
        · rw [Attach.cell_interior F β t] at ht
          obtain ⟨e, -⟩ := Attach.cell_eq_inner F (hs.symm.trans ht)
          exact absurd e.symm ne
      obtain ⟨g3, h23, b⟩ := ih g2 met
      have sub : g1 ⁻¹' range (Attach.base : W → Attach F) ⊆
          g2 ⁻¹' range (Attach.base : W → Attach F) := by
        intro x hx
        obtain ⟨H⟩ := h12
        have : g2 x = g1 x := (H.apply_one x).symm.trans (H.eq_fst 1 hx)
        change g2 x ∈ range (Attach.base : W → Attach F)
        rw [this]
        exact hx
      refine ⟨g3, ?_, b⟩
      obtain ⟨H12⟩ := h12
      obtain ⟨H23⟩ := h23
      refine ⟨H12.trans
        { toHomotopy := H23.toHomotopy
          prop' := fun s x hx => ?_ }⟩
      exact H23.eq_fst s (sub hx)
  have fin := Attach.exists_finite_cells F (isCompact_range g.continuous)
  refine key fin.toFinset g fun x α t ht => ?_
  rw [Set.Finite.mem_toFinset]
  exact ⟨t, x, ht⟩

end Novikov.Serre
