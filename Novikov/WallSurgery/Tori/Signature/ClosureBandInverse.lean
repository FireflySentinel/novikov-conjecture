module

public import Novikov.WallSurgery.Tori.Signature.ClosureBand

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n q : ℕ}

def bandLast (a : collarDomain (q + 2) n (equatorBand (q + 1))) : ℝ :=
  (a.1.1 : EuclideanSpace ℝ (Fin (q + 2))) (Fin.last (q + 1))

def seamBandInverse (v0 : HandleSphere (q + 1)) (a : collarDomain (q + 2) n (equatorBand (q + 1))) :
    (HandleSphere (q + 1) × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1 :=
  ((dropPoint v0 a.1.1, a.1.2.1), Real.arcsin (bandLast a),
    HomotopySphere.halfLine (a.1.2.2 : ℝ) a.1.2.2.2.1)

theorem seamBandInverse_seamBandPoint (v0 : HandleSphere (q + 1))
    (y : (HandleSphere (q + 1) × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1)
    (hθ : |y.2.1| < 1 / 4) (hs : halfValue y.2.2 < 1 / 4) :
    seamBandInverse v0 (seamBandPoint y.1.1 y.1.2 y.2.1 (halfValue y.2.2)) = y := by
  have h0 := halfValue_nonneg y.2.2
  have e : (seamBandPoint y.1.1 y.1.2 y.2.1 (halfValue y.2.2)).1 =
      (cornerPoint y.1.1 y.2.1, y.1.2, projIcc 0 1 zero_le_one (halfValue y.2.2)) :=
    seamBandPoint_val hθ.le hs.le
  have t := seamBandPoint_time (v := y.1.1) (t := y.1.2) (θ := y.2.1) h0 hs.le
  have h2 : |y.2.1| < Real.pi / 2 := hθ.trans (by linarith [Real.pi_gt_three])
  unfold seamBandInverse bandLast
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change dropPoint v0 (seamBandPoint y.1.1 y.1.2 y.2.1 (halfValue y.2.2)).1.1 = y.1.1
    rw [e]
    exact dropPoint_cornerPoint v0 y.1.1 h2
  · exact congrArg (fun z => z.2.1) e
  · have l : ((seamBandPoint y.1.1 y.1.2 y.2.1 (halfValue y.2.2)).1.1 :
        EuclideanSpace ℝ (Fin (q + 2))) (Fin.last (q + 1)) = Real.sin y.2.1 := by
      rw [e]
      exact cornerPoint_last y.1.1 y.2.1
    change Real.arcsin (((seamBandPoint y.1.1 y.1.2 y.2.1 (halfValue y.2.2)).1.1 :
      EuclideanSpace ℝ (Fin (q + 2))) (Fin.last (q + 1))) = y.2.1
    rw [l]
    exact Real.arcsin_sin (abs_lt.1 h2).1.le (abs_lt.1 h2).2.le
  · refine Subtype.ext (PiLp.ext fun j => ?_)
    rw [Subsingleton.elim j 0]
    exact t

theorem abs_arcsin_bandLast {a : collarDomain (q + 2) n (equatorBand (q + 1))}
    (ha : |bandLast a| < Real.sin (1 / 4)) : |Real.arcsin (bandLast a)| < 1 / 4 := by
  obtain ⟨l, r⟩ := abs_lt.1 ha
  have p := Real.pi_gt_three
  have s1 : Real.sin (1 / 4) ≤ 1 := Real.sin_le_one _
  have e : Real.arcsin (Real.sin (1 / 4)) = 1 / 4 := Real.arcsin_sin (by linarith) (by linarith)
  have e' : Real.arcsin (-Real.sin (1 / 4)) = -(1 / 4) := by rw [Real.arcsin_neg, e]
  refine abs_lt.2 ⟨?_, ?_⟩
  · rw [← e']
    exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ l
  · rw [← e]
    exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ r

theorem seamBandPoint_seamBandInverse (v0 : HandleSphere (q + 1))
    (a : collarDomain (q + 2) n (equatorBand (q + 1)))
    (ha : |bandLast a| < Real.sin (1 / 4)) (hr : (a.1.2.2 : ℝ) < 1 / 4) :
    seamBandPoint (seamBandInverse v0 a).1.1 (seamBandInverse v0 a).1.2 (seamBandInverse v0 a).2.1
      (halfValue (seamBandInverse v0 a).2.2) = a := by
  have l1 : |bandLast a| < 1 := ha.trans_le (Real.sin_le_one _)
  refine Subtype.ext ?_
  have h1 : |(seamBandInverse v0 a).2.1| ≤ 1 / 4 := (abs_arcsin_bandLast ha).le
  have h2 : halfValue (seamBandInverse v0 a).2.2 ≤ 1 / 4 := hr.le
  rw [seamBandPoint_val h1 h2]
  refine Prod.ext (cornerPoint_dropPoint v0 a.1.1 l1) (Prod.ext rfl ?_)
  exact projIcc_val zero_le_one a.1.2.2

end Novikov.WallSurgery.Tori
