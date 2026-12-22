module

public import Novikov.WallSurgery.Tori.Signature.ClosureBandInverse

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n q : ℕ}

theorem contMDiffAt_seamBandPoint
    (y : (HandleSphere (q + 1) × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1)
    (hθ : |y.2.1| < 1 / 4) (hs : halfValue y.2.2 < 1 / 4) :
    ContMDiffAt (((𝓡 q).prod 𝓘(ℝ, Fin n → ℝ)).prod (𝓘(ℝ).prod (𝓡∂ 1)))
      (collarModel (q + 2) n) ∞
      (fun y : (HandleSphere (q + 1) × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1 =>
        seamBandPoint y.1.1 y.1.2 y.2.1 (halfValue y.2.2)) y := by
  refine contMDiffAt_intoOpens (I := collarModel (q + 2) n) _ ?_
  have s : ContMDiffAt (((𝓡 q).prod 𝓘(ℝ, Fin n → ℝ)).prod (𝓘(ℝ).prod (𝓡∂ 1)))
      (collarModel (q + 2) n) ∞
      (fun y : (HandleSphere (q + 1) × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1 =>
        (cornerPoint y.1.1 y.2.1, y.1.2, projIcc (0 : ℝ) 1 zero_le_one (halfValue y.2.2))) y := by
    refine ContMDiffAt.prodMk ?_ (ContMDiffAt.prodMk ?_ ?_)
    · exact (contMDiff_cornerPoint q).contMDiffAt.comp y
        (f := fun y : (HandleSphere (q + 1) × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1 =>
          (y.1.1, y.2.1))
        ((contMDiffAt_fst.comp y contMDiffAt_fst).prodMk
          (contMDiffAt_fst.comp y contMDiffAt_snd))
    · exact contMDiffAt_snd.comp y contMDiffAt_fst
    · have c : ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞
          (fun h => projIcc (0 : ℝ) 1 zero_le_one (halfValue h)) {h | halfValue h < 1} :=
        contMDiffOn_projIcc.comp contMDiff_halfValue.contMDiffOn fun h hh =>
          ⟨halfValue_nonneg h, le_of_lt hh⟩
      have o : IsOpen {h : EuclideanHalfSpace 1 | halfValue h < 1} :=
        isOpen_lt continuous_halfValue continuous_const
      have s2 : ContMDiff (((𝓡 q).prod 𝓘(ℝ, Fin n → ℝ)).prod (𝓘(ℝ).prod (𝓡∂ 1))) (𝓡∂ 1) ∞
          (fun y : (HandleSphere (q + 1) × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1 => y.2.2) :=
        contMDiff_snd.comp contMDiff_snd
      exact (c.contMDiffAt (o.mem_nhds (hs.trans (by norm_num)))).comp y s2.contMDiffAt
  refine s.congr_of_eventuallyEq ?_
  have o1 : ∀ᶠ z : (HandleSphere (q + 1) × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1 in 𝓝 y,
      |z.2.1| < 1 / 4 :=
    (continuous_fst.comp continuous_snd).abs.continuousAt.eventually_lt_const hθ
  have o2 : ∀ᶠ z : (HandleSphere (q + 1) × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1 in 𝓝 y,
      halfValue z.2.2 < 1 / 4 :=
    (continuous_halfValue.comp (continuous_snd.comp continuous_snd)).continuousAt.eventually_lt_const
      hs
  filter_upwards [o1, o2] with z h1 h2
  exact seamBandPoint_val h1.le h2.le

theorem contMDiffAt_seamBandInverse (v0 : HandleSphere (q + 1))
    (a : collarDomain (q + 2) n (equatorBand (q + 1))) (l1 : |bandLast a| < 1) :
    ContMDiffAt (collarModel (q + 2) n)
      (((𝓡 q).prod 𝓘(ℝ, Fin n → ℝ)).prod (𝓘(ℝ).prod (𝓡∂ 1))) ∞ (seamBandInverse v0) a := by
  have v : ContMDiffAt (collarModel (q + 2) n) (collarModel (q + 2) n) ∞
      (Subtype.val : collarDomain (q + 2) n (equatorBand (q + 1)) → _) a :=
    contMDiff_subtype_val.contMDiffAt
  have u : ContMDiffAt (collarModel (q + 2) n) (𝓡 (q + 1)) ∞
      (fun a : collarDomain (q + 2) n (equatorBand (q + 1)) => a.1.1) a :=
    contMDiffAt_fst.comp a v
  have r : ContMDiffAt (collarModel (q + 2) n) 𝓘(ℝ) ∞
      (fun a : collarDomain (q + 2) n (equatorBand (q + 1)) => (a.1.2.2 : ℝ)) a :=
    contMDiff_subtypeVal_Icc.contMDiffAt.comp a
      (contMDiffAt_snd.comp a (contMDiffAt_snd.comp a v))
  have lasts : ContMDiff (𝓡 (q + 1)) 𝓘(ℝ) ∞ (fun u : HandleSphere (q + 2) =>
      (u : EuclideanSpace ℝ (Fin (q + 2))) (Fin.last (q + 1))) :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := Fin.last (q + 1))).contMDiff.comp
      (contMDiff_sphereCoe (q + 1))
  refine ContMDiffAt.prodMk (ContMDiffAt.prodMk ?_ ?_) (ContMDiffAt.prodMk ?_ ?_)
  · exact (contMDiffAt_dropPoint v0 (headPart_ne_zero l1)).comp a u
  · exact contMDiffAt_fst.comp a (contMDiffAt_snd.comp a v)
  · have c : ContDiffAt ℝ ∞ Real.arcsin (bandLast a) :=
      Real.contDiffAt_arcsin (by linarith [(abs_lt.1 l1).1]) (abs_lt.1 l1).2.ne
    exact c.contMDiffAt.comp a (lasts.contMDiffAt.comp a u)
  · exact contMDiffAt_halfLine_comp
      (g := fun a : collarDomain (q + 2) n (equatorBand (q + 1)) => (a.1.2.2 : ℝ))
      (fun y => y.1.2.2.2.1) r

theorem isLocalDiffeomorphAt_seamBandPoint
    (z : (HandleSphere (q + 1) × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1)
    (hθ : |z.2.1| < 1 / 4) (hs : halfValue z.2.2 < 1 / 4) :
    IsLocalDiffeomorphAt (((𝓡 q).prod 𝓘(ℝ, Fin n → ℝ)).prod (𝓘(ℝ).prod (𝓡∂ 1)))
      (collarModel (q + 2) n) ∞
      (fun y : (HandleSphere (q + 1) × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1 =>
        seamBandPoint y.1.1 y.1.2 y.2.1 (halfValue y.2.2)) z := by
  have o1 : ∀ᶠ y : (HandleSphere (q + 1) × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1 in 𝓝 z,
      |y.2.1| < 1 / 4 :=
    (continuous_fst.comp continuous_snd).abs.continuousAt.eventually_lt_const hθ
  have o2 : ∀ᶠ y : (HandleSphere (q + 1) × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1 in 𝓝 z,
      halfValue y.2.2 < 1 / 4 :=
    (continuous_halfValue.comp (continuous_snd.comp continuous_snd)).continuousAt.eventually_lt_const
      hs
  have small : bandLast (seamBandPoint z.1.1 z.1.2 z.2.1 (halfValue z.2.2)) = Real.sin z.2.1 := by
    have e : (seamBandPoint z.1.1 z.1.2 z.2.1 (halfValue z.2.2)).1.1 = cornerPoint z.1.1 z.2.1 :=
      congrArg Prod.fst (seamBandPoint_val hθ.le hs.le)
    unfold bandLast
    rw [e]
    exact cornerPoint_last z.1.1 z.2.1
  have W1 : |bandLast (seamBandPoint z.1.1 z.1.2 z.2.1 (halfValue z.2.2))| < Real.sin (1 / 4) := by
    rw [small]
    obtain ⟨a, b⟩ := abs_lt.1 hθ
    have p := Real.pi_gt_three
    refine abs_lt.2 ⟨?_, ?_⟩
    · rw [← Real.sin_neg]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) a
    · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) b
  have W2 : ((seamBandPoint z.1.1 z.1.2 z.2.1 (halfValue z.2.2)).1.2.2 : ℝ) < 1 / 4 := by
    rw [seamBandPoint_time (halfValue_nonneg _) hs.le]
    exact hs
  have c1 : Continuous (bandLast (q := q) (n := n)) :=
    (PiLp.continuous_apply 2 _ (Fin.last (q + 1))).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have c2 : Continuous fun a : collarDomain (q + 2) n (equatorBand (q + 1)) => (a.1.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have w1 : ∀ᶠ a in 𝓝 (seamBandPoint z.1.1 z.1.2 z.2.1 (halfValue z.2.2)),
      |bandLast a| < Real.sin (1 / 4) := c1.abs.continuousAt.eventually_lt_const W1
  have w2 : ∀ᶠ a in 𝓝 (seamBandPoint z.1.1 z.1.2 z.2.1 (halfValue z.2.2)),
      (a.1.2.2 : ℝ) < 1 / 4 := c2.continuousAt.eventually_lt_const W2
  refine isLocalDiffeomorphAt_of_germ (g := seamBandInverse z.1.1) ?_ ?_ ?_ ?_
  · filter_upwards [o1, o2] with y h1 h2
    exact contMDiffAt_seamBandPoint y h1 h2
  · filter_upwards [w1] with a ha
    exact contMDiffAt_seamBandInverse z.1.1 a (ha.trans_le (Real.sin_le_one _))
  · filter_upwards [o1, o2] with y h1 h2
    exact seamBandInverse_seamBandPoint z.1.1 y h1 h2
  · filter_upwards [w1, w2] with a h1 h2
    exact seamBandPoint_seamBandInverse z.1.1 a h1 h2

end Novikov.WallSurgery.Tori
