module

public import Novikov.Curvature.ConnectionTimeShift

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]
  [MeasurableSpace G] [MeasurableSingletonClass G]

namespace CurvatureParameters

def absoluteCurvatureEntry (p : CurvatureParameters G) {d : ℕ} (τ s : ℝ) (b : Fin (d+1)→G) (w : ℤ→ℝ) (idx : ℤ→Fin d) : ℤ→ℤ→ℝ :=
  cutCurvatureEntry (chartCurvatureKernels p.L p.n p.ρ p.J s τ) (chartCurvatureMatrices p.r p.J)
    (fun j i=>chartCurvatureColumns (p.siteLabels b) (fun k=>w (k.val:ℤ)) p.r p.L p.n p.CG p.ηstar p.J p.eta_pos p.lambda_pos j (idx i))

theorem connection_curvature_time_entry (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) {d : ℕ}
    (b : Fin (d+1)→G) (w : ℤ→ℝ) (s : ℝ) (i l : Fin d) (hil : i<l) (idx : ℤ→Fin d)
    (hi : idx (i.val:ℤ)=i) (hl : idx (l.val:ℤ)=l) :
    Gr.d ((p.connection τ).form d b) (fun i=>w i-s) {(i.val:ℤ),(l.val:ℤ)} =
      p.absoluteCurvatureEntry τ s b w idx (i.val:ℤ) (l.val:ℤ) := by
  have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
  rw [p.connection_curvature_entry τ b (fun i=>w i-s) i l hil]
  have he : (fun k : Fin d=>w (k.val:ℤ)-s) = (fun k : Fin d=>w (k.val:ℤ))+s•cutMotion := by
    funext k; simp [cutMotion]; ring
  rw [he]
  unfold absoluteCurvatureEntry cutCurvatureEntry
  simp only [hi,hl]
  refine Finset.sum_congr rfl fun j _=>?_ 
  exact congrArg₂ (·-·)
    (chartCurvatureCutPair_timeShift (p.siteLabels b) (fun k=>w (k.val:ℤ)) p.r p.L p.n p.ρ p.CG p.ηstar
      p.L_pos p.n_pos p.rho_pos p.rho_bound p.J p.last_bound p.eta_pos p.lambda_pos j i l s τ hτ).symm
    (chartCurvatureCutPair_timeShift (p.siteLabels b) (fun k=>w (k.val:ℤ)) p.r p.L p.n p.ρ p.CG p.ηstar
      p.L_pos p.n_pos p.rho_pos p.rho_bound p.J p.last_bound p.eta_pos p.lambda_pos j l i s τ hτ).symm

theorem connection_curvature_time_coefficient (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) {d : ℕ}
    (b : Fin (d+1)→G) (w : ℤ→ℝ) (s : ℝ) (I : Finset ℤ) (idx : ℤ→Fin d)
    (hidx : ∀ i∈I,((idx i).val:ℤ)=i) :
    Gr.d ((p.connection τ).form d b) (fun i=>w i-s) I = Gr.twoForm (p.absoluteCurvatureEntry τ s b w idx) I := by
  by_cases h : I.card=2
  · obtain ⟨i,l,hil,rfl⟩ := Finset.card_eq_two.mp h
    have hp (a b' : ℤ) (hab : a<b') (ha : ((idx a).val:ℤ)=a) (hb : ((idx b').val:ℤ)=b') :
        Gr.d ((p.connection τ).form d b) (fun i=>w i-s) {a,b'} = Gr.twoForm (p.absoluteCurvatureEntry τ s b w idx) {a,b'} := by
      have hlt : idx a < idx b' := by change (idx a).val < (idx b').val; exact_mod_cast (by rwa [ha,hb] : ((idx a).val:ℤ)<((idx b').val:ℤ))
      rw [← ha,← hb,Gr.twoForm_pair _ (by exact_mod_cast hlt)]
      exact p.connection_curvature_time_entry τ b w s (idx a) (idx b') hlt idx (congrArg idx ha) (congrArg idx hb)
    rcases lt_or_gt_of_ne hil with hlt|hlt
    · exact hp i l hlt (hidx i (by simp)) (hidx l (by simp))
    · rw [Finset.pair_comm]
      exact hp l i hlt (hidx l (by simp)) (hidx i (by simp))
  · have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
    change Gr.d (fun w=>Gr.oneForm (p.coeff τ d b w)) _ I = _
    rw [Gr.d_oneForm (fun i=>(p.coeff_smooth hτ d b i).of_le (by simp)),Gr.twoForm_of_card_ne _ h,Gr.twoForm_of_card_ne _ h]

end CurvatureParameters

theorem formProd_coeff_congr {k : ℕ} (f g : Fin k→Gr ℝ) (I : Finset ℤ)
    (h : ∀ a,∀ J⊆I,f a J=g a J) : (List.ofFn f).prod I=(List.ofFn g).prod I := by
  induction k generalizing I with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons]
    exact Gr.mul_congr (h 0) fun J hJ=>ih (f ∘ Fin.succ) (g ∘ Fin.succ) J fun a K hK => h a.succ K (hK.trans hJ)

theorem CurvatureParameters.connection_curvature_time_product (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) {d k : ℕ}
    (b : Fin (d+1)→G) (w : ℤ→ℝ) (s : Fin k→ℝ) (I : Finset ℤ) (idx : ℤ→Fin d)
    (hidx : ∀ i∈I,((idx i).val:ℤ)=i) :
    (List.ofFn fun a => Gr.d ((p.connection τ).form d b) (fun i=>w i-s a)).prod I =
    (List.ofFn fun a => Gr.twoForm (p.absoluteCurvatureEntry τ (s a) b w idx)).prod I := by
  exact formProd_coeff_congr _ _ I fun a J hJ=>p.connection_curvature_time_coefficient τ b w (s a) J idx (fun i hi=>hidx i (hJ hi))

end
end Novikov
