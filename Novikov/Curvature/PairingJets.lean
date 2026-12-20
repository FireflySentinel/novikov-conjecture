module

public import Novikov.Curvature.FieldJets
public import Novikov.Curvature.CoordinateJets

@[expose] public section

open Finset Set Filter
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def directionalDerivative (a : E) (f : E→F) (z : E) : F := fderiv ℝ f z a

def directionalJets (l : List E) (f : E→F) : E→F := match l with
  | [] => f
  | a::l => directionalJets l (directionalDerivative a f)

def jetDirections : (l : List E) → Fin l.length→E
  | [] => Fin.elim0
  | a::l => Fin.snoc (jetDirections l) a

theorem directionalDerivative_smooth (a : E) (f : E→F) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (directionalDerivative a f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem directionalJets_smooth (l : List E) (f : E→F) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (directionalJets l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons a l ih => exact ih _ (directionalDerivative_smooth a f hf)

theorem directionalJets_eq_iterated (l : List E) (f : E→F) (hf : ContDiff ℝ ∞ f) (z : E) :
    directionalJets l f z = iteratedFDeriv ℝ l.length f z (jetDirections l) := by
  induction l generalizing f with
  | nil => simp [directionalJets,iteratedFDeriv_zero_apply]
  | cons a l ih =>
    rw [directionalJets,ih _ (directionalDerivative_smooth a f hf)]
    simp only [jetDirections,List.length_cons]
    rw [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
    exact iteratedFDeriv_clm_apply_const_apply (hf.fderiv_right (m:=∞) (by simp)) (by simp)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem jetDirections_mem {l : List E} (i : Fin l.length) : jetDirections l i ∈ l := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    simp only [jetDirections]
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp
    · simpa only [Fin.snoc_castSucc,List.mem_cons] using Or.inr (ih j)

theorem directionalJets_add (l : List E) (f g : E→F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    directionalJets l (fun z=>f z+g z) = fun z=>directionalJets l f z+directionalJets l g z := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    have he : directionalDerivative a (fun z=>f z+g z) = fun z=>directionalDerivative a f z+directionalDerivative a g z := by
      funext z
      unfold directionalDerivative
      rw [fderiv_fun_add ((hf.differentiable (by simp)) z) ((hg.differentiable (by simp)) z)]
      rfl
    simp only [directionalJets,he]
    exact ih _ _ (directionalDerivative_smooth a f hf) (directionalDerivative_smooth a g hg)

variable {G : Type*} [Fintype G]

theorem curvaturePairing_smooth (M : G→G→ℝ) (f g : E→G→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z=>curvaturePairing M (f z) (g z)) := by
  unfold curvaturePairing
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact ((contDiff_pi.mp hf i).mul contDiff_const).mul (contDiff_pi.mp hg j)

theorem directionalDerivative_curvaturePairing (a : E) (M : G→G→ℝ) (f g : E→G→ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    directionalDerivative a (fun z=>curvaturePairing M (f z) (g z)) = fun z=>
      curvaturePairing M (directionalDerivative a f z) (g z)+curvaturePairing M (f z) (directionalDerivative a g z) := by
  funext z
  unfold directionalDerivative curvaturePairing
  have hdiff (i : G) (j : G) : DifferentiableAt ℝ (fun x=>f x i*M i j*g x j) z :=
    ((((contDiff_pi.mp hf i).mul contDiff_const).mul (contDiff_pi.mp hg j)).differentiable (by simp)) z
  have hD (h : E→G→ℝ) (hh : Differentiable ℝ h) (i : G) :
      fderiv ℝ (fun z=>h z i) z a = (fderiv ℝ h z a) i := by
    let P := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : G=>ℝ) i
    have hd := P.hasFDerivAt.comp z ((hh z).hasFDerivAt)
    exact congrArg (fun L : E→L[ℝ]ℝ=>L a) hd.fderiv
  rw [fderiv_fun_sum (fun i _ => DifferentiableAt.fun_sum fun j _ =>hdiff i j)]
  simp_rw [fderiv_fun_sum (fun j _ => hdiff _ j),_root_.sum_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _=>?_ 
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _=>?_
  have hi := (contDiff_pi.mp hf i).differentiable (by simp) z
  have hj := (contDiff_pi.mp hg j).differentiable (by simp) z
  have hmul : DifferentiableAt ℝ (fun x=>f x i*M i j) z := hi.mul (differentiableAt_const _)
  rw [fderiv_fun_mul hmul hj,fderiv_mul_const hi (M i j)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rw [hD f (hf.differentiable (by simp)) i,hD g (hg.differentiable (by simp)) j]
  ring

theorem directionalJets_curvaturePairing_bound (M : G→G→ℝ) (hM : ∀ i j,|M i j|≤1)
    (f g : E→G→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : E)
    (U : Set E) (l : List E) (hl : ∀ a∈l,a∈U) (C : ℝ) (hC : 0≤C)
    (hF : ∀ m : List E, m.length≤l.length → (∀ a∈m,a∈U) → scoreMass (directionalJets m f z)≤C)
    (hG : ∀ m : List E, m.length≤l.length → (∀ a∈m,a∈U) → scoreMass (directionalJets m g z)≤C) :
    |directionalJets l (fun z=>curvaturePairing M (f z) (g z)) z|≤2^l.length*C^2 := by
  induction l generalizing f g with
  | nil =>
    simp only [directionalJets,List.length_nil,pow_zero,one_mul]
    have h₁ := hF [] (by simp) (by simp)
    have h₂ := hG [] (by simp) (by simp)
    exact (curvaturePairing_bound M (f z) (g z) hM).trans (by
      simpa [pow_two,absMass,scoreMass,directionalJets] using mul_le_mul h₁ h₂ (Finset.sum_nonneg fun _ _=>abs_nonneg _) hC)
  | cons a l ih =>
    let f' := directionalDerivative a f
    let g' := directionalDerivative a g
    have hf' := directionalDerivative_smooth a f hf
    have hg' := directionalDerivative_smooth a g hg
    have ha : a∈U := hl a List.mem_cons_self
    have hl' : ∀ b∈l,b∈U := fun b hb=>hl b (List.mem_cons_of_mem _ hb)
    have hbF (m : List E) (hm : m.length≤l.length) (hU : ∀ b∈m,b∈U) : scoreMass (directionalJets m f' z)≤C :=
      hF (a::m) (by simp; omega) (fun b hb=>by
        rcases List.mem_cons.mp hb with h|h
        · subst b; exact ha
        · exact hU _ h)
    have hbG (m : List E) (hm : m.length≤l.length) (hU : ∀ b∈m,b∈U) : scoreMass (directionalJets m g' z)≤C :=
      hG (a::m) (by simp; omega) (fun b hb=>by
        rcases List.mem_cons.mp hb with h|h
        · subst b; exact ha
        · exact hU _ h)
    have hF' (m : List E) (hm : m.length≤l.length) (hU : ∀ b∈m,b∈U) := hF m (by simp; omega) hU
    have hG' (m : List E) (hm : m.length≤l.length) (hU : ∀ b∈m,b∈U) := hG m (by simp; omega) hU
    rw [directionalJets,directionalDerivative_curvaturePairing a M f g hf hg]
    rw [directionalJets_add l _ _ (curvaturePairing_smooth M f' g hf' hg) (curvaturePairing_smooth M f g' hf hg')]
    calc _ ≤ |directionalJets l (fun z=>curvaturePairing M (f' z) (g z)) z|+
        |directionalJets l (fun z=>curvaturePairing M (f z) (g' z)) z| := abs_add_le _ _
      _ ≤ 2^l.length*C^2+2^l.length*C^2 := add_le_add (ih f' g hf' hg hl' hbF hG') (ih f g' hf hg' hl' hF' hbG)
      _ = _ := by simp only [List.length_cons,pow_succ]; ring

end
end Novikov
