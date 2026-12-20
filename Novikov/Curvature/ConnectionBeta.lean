module

public import Novikov.Curvature.ConnectionExterior
public import Novikov.Curvature.MotionBeta
public import Novikov.ChartMonomials

@[expose] public section

open Novikov.PathCalculus Finset Set
open scoped BigOperators

namespace Novikov

noncomputable section

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]
  [MeasurableSpace G] [MeasurableSingletonClass G]

namespace CurvatureParameters

def curvaturePairEntry (p : CurvatureParameters G) {d : ℕ} (τ : ℝ) (b : Fin (d+1) → G)
    (w : ℤ → ℝ) (i l : Fin d) : ℝ :=
  ∑ j : Fin (p.J+1), (cutPairIntegral (chartCurvatureKernels p.L p.n p.ρ p.J 0 τ j) (chartCurvatureMatrices p.r p.J j)
    (chartCurvatureColumns (p.siteLabels b) (fun k => w (k.val:ℤ)) p.r p.L p.n p.CG p.ηstar p.J p.eta_pos p.lambda_pos j i)
    (chartCurvatureColumns (p.siteLabels b) (fun k => w (k.val:ℤ)) p.r p.L p.n p.CG p.ηstar p.J p.eta_pos p.lambda_pos j l) -
    cutPairIntegral (chartCurvatureKernels p.L p.n p.ρ p.J 0 τ j) (chartCurvatureMatrices p.r p.J j)
    (chartCurvatureColumns (p.siteLabels b) (fun k => w (k.val:ℤ)) p.r p.L p.n p.CG p.ηstar p.J p.eta_pos p.lambda_pos j l)
    (chartCurvatureColumns (p.siteLabels b) (fun k => w (k.val:ℤ)) p.r p.L p.n p.CG p.ηstar p.J p.eta_pos p.lambda_pos j i))

omit [Group G] [MeasurableSingletonClass G] in
theorem curvaturePairEntry_swap (p : CurvatureParameters G) {d : ℕ} (τ : ℝ) (b : Fin (d+1) → G)
    (w : ℤ → ℝ) (i l : Fin d) : p.curvaturePairEntry τ b w l i = -p.curvaturePairEntry τ b w i l := by
  unfold curvaturePairEntry
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem connection_curvature_ins (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) {d : ℕ}
    (b : Fin (d+1) → G) (w : ℤ → ℝ) (i l : Fin d) :
    Gr.ins (i.val:ℤ) (Gr.d ((p.connection τ).form d b) w) {(l.val:ℤ)} = p.curvaturePairEntry τ b w i l := by
  rw [Gr.ins_apply]
  rcases lt_trichotomy i l with h|h|h
  · have h' : (i.val:ℤ)<(l.val:ℤ) := by exact_mod_cast h
    rw [ite_eq_right (by simp [h'.ne])]
    have hf : (insert (i.val:ℤ) ({(l.val:ℤ)} : Finset ℤ)).filter (· < (i.val:ℤ)) = ∅ := by ext z; simp; omega
    rw [hf]
    simp only [Finset.card_empty,pow_zero,one_zsmul]
    exact p.connection_curvature_entry τ b w i l h
  · subst l
    rw [ite_eq_left (Finset.mem_singleton_self _)]
    unfold curvaturePairEntry
    simp
  · have h' : (l.val:ℤ)<(i.val:ℤ) := by exact_mod_cast h
    rw [ite_eq_right (by simp [h'.ne'])]
    have hf : (insert (i.val:ℤ) ({(l.val:ℤ)} : Finset ℤ)).filter (· < (i.val:ℤ)) = {(l.val:ℤ)} := by ext z; simp; omega
    rw [hf]
    simp only [Finset.card_singleton,pow_one,neg_zsmul,one_zsmul]
    rw [Finset.pair_comm,p.connection_curvature_entry τ b w l i h]
    exact (congrArg Neg.neg (p.curvaturePairEntry_swap τ b w i l)).trans (by simp)

theorem connection_curvature_beta (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) {d : ℕ}
    (b : Fin (d+1) → G) (w : ℤ → ℝ) (l : Fin d) :
    -(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) w)) {(l.val:ℤ)} =
    chartCurvatureBeta (p.siteLabels b) (fun k => w (k.val:ℤ)) p.r p.L p.n p.ρ p.CG p.ηstar p.J p.eta_pos p.lambda_pos 0 τ l := by
  have hτ : |(τ:ℝ)| ≤ 1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
  rw [Gr.interior_apply,Gr.sum_apply,axes_range,Finset.sum_image (fun _ _ _ _ h => Fin.ext (by exact_mod_cast h))]
  simp_rw [p.connection_curvature_ins τ b w]
  exact (chartCurvatureBeta_sum_entry (p.siteLabels b) (fun k => w (k.val:ℤ)) p.r p.L p.n p.ρ p.CG p.ηstar
    p.L_pos p.n_pos p.rho_pos p.rho_bound p.J p.last_bound p.eta_pos p.lambda_pos 0 τ hτ l).symm

end CurvatureParameters
end
end Novikov
