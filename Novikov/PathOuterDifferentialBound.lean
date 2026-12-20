module

public import Novikov.PathFiniteChartOperators
public import Novikov.ScalarWord

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

variable {G : Type*} [Group G]

theorem chartD_iterate_local (C : ChartConnection G) (t n : ℕ) (labels : Fin (n+1)→G) (f : ChartFamily G) :
    (C.D^[t] f) n labels = (covariant (C.form n labels))^[t] (f n labels) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    change covariant (C.form n labels) ((C.D^[t] f) n labels)=_
    rw [ih]

theorem outerGrowth_bound (B : ℝ) (hB : 0  ≤  B) (n s t : ℕ) (ht : t ≤ s) :
    ((n:ℝ)+(2:ℝ)^(n+s)*B)^t  ≤  ((2:ℝ)^(s+1)*(1+B))^(s*(n+1)) := by
  let E := (2:ℝ)^(s+1)*(1+B)
  have hE : 1  ≤  E := by
    unfold E
    have h₁ : 1  ≤  (2:ℝ)^(s+1) := one_le_pow₀ (by norm_num)
    have h₂ : 1  ≤  1+B := by linarith
    nlinarith
  have hn : (n:ℝ) ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      have h : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
      linarith
  have hEn : (n:ℝ)+(2:ℝ)^(n+s)*B  ≤  E^(n+1) := by
    calc
      _  ≤  (2:ℝ)^(n+s)*(1+B) := by
        have h' := hn.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : n ≤ n+s))
        nlinarith
      _  ≤  E^(n+1) := by
        unfold E
        rw [mul_pow,← pow_mul]
        have h' : 1  ≤  1+B := by linarith
        have hp : 1+B ≤ (1+B)^(n+1) := (pow_one (1+B)).symm.le.trans (pow_le_pow_right₀ h' (by omega))
        gcongr
        norm_num
        nlinarith
  refine (pow_le_pow_left₀ (by positivity) hEn t).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hE (by nlinarith)

theorem regular_singleWord_D_bound (R : RegularPathConnection G) (f : TestForm G) (T : ℝ) (hT : 0  ≤  T) (s : ℕ) :
    ∃ C D : ℝ, 1  ≤  C ∧ 1  ≤  D ∧ ∀ τ (p : TraceChart G) (l : List (SingleLetter G)),
      elapsed l  ≤  T → ∀ (v : Fin p.n→ℝ), validCutCoordinates v → ∀ I⊆chartAxes p.n,
      ∀ t : ℕ, t  ≤  s →
      |(((R.connection τ).D^[t] (applySingleWord (R.connection τ) l f.charts)) p.n p.labels (cutCoordinates v)) I|  ≤ 
        (2:ℝ)^(s+p.n+2*intervalNumber l) * (1+(l.length:ℝ))^s *
        (1+((p.n+intervalNumber l:ℕ):ℝ))^(3*s+1) *
        D^(l.length+traceFactorWeight l)*(1+(traceFactorWeight l:ℝ))^((3/4:ℝ)*traceFactorWeight l)*C^(p.n+intervalNumber l+1) := by
  obtain ⟨C,D,hC,hD,h⟩ := regular_singleWord_fixedDerivative_bound R f T hT s
  obtain ⟨B,hB,hΘ⟩ := regular_connectionDerivs_le R s
  let E := (2:ℝ)^(s+1)*(1+B)
  have hE : 1  ≤  E := by
    unfold E
    have h₁ : 1  ≤  (2:ℝ)^(s+1) := one_le_pow₀ (by norm_num)
    have h₂ : 1  ≤  1+B := by linarith
    nlinarith
  let C' := C*E^s
  have hC' : 1  ≤  C' := by
    unfold C'
    have h₁ : 1  ≤  E^s := one_le_pow₀ hE
    nlinarith
  refine ⟨C',D,hC',hD,?_⟩
  intro τ p l ht v hv I hI t ht'
  let n := p.n
  let m := intervalNumber l
  let a := (R.connection τ).form n p.labels
  let g := applySingleWord (R.connection τ) l f.charts
  let F := g n p.labels
  let M := (2:ℝ)^(s+n+2*m)*(1+(l.length:ℝ))^s*(1+((n+m:ℕ):ℝ))^(3*s+1)*
      D^(l.length+traceFactorWeight l)*(1+(traceFactorWeight l:ℝ))^((3/4:ℝ)*traceFactorWeight l)*C^(n+m+1)
  have hM : 0  ≤  M := by unfold M; positivity
  have ha : Gr.GCD ∞ a := Gr.GCD.oneForm ((R.connection τ).smooth n p.labels)
  have hSmooth : chartSmooth g := by
    let x : SmoothChart G := ⟨f.charts,f.smooth⟩
    have he := ScalarStep.runSingle_eq (R.connection τ) l x
    change chartSmooth (applySingleWord (R.connection τ) l f.charts)
    rw [← he]
    exact (ScalarStep.runSingle (R.connection τ) l x).property
  have hBound := covariant_iterate_derivative_bound a F ha (hSmooth n p.labels) (chartAxes n) s (cutCoordinates v) B M hB hM
    (fun r hr hrS J hJ=>hΘ τ n p.labels v hv J r hr)
    (fun r hr hrS J hJ=>h τ p l ht v hv J hJ r hr (fun i hi=>(Finset.mem_Ico.mp (hrS i hi)).2))
  have hb := hBound t [] (by simpa using ht') (by simp) I hI
  change |((covariant a)^[t] F) (cutCoordinates v) I|  ≤  _ at hb
  rw [chartAxes_card] at hb
  rw [chartD_iterate_local]
  change |((covariant a)^[t] F) (cutCoordinates v) I|  ≤  _
  have hEt := outerGrowth_bound B hB n s t ht'
  have hCpow : E^(s*(n+1))*C^(n+m+1)  ≤  C'^(n+m+1) := by
    have he : C'^(n+m+1)=C^(n+m+1)*E^(s*(n+m+1)) := by
      change (C*E^s)^(n+m+1)=_
      rw [mul_pow,pow_mul]
    rw [he]
    calc
      _ ≤ E^(s*(n+m+1))*C^(n+m+1) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE (by nlinarith)) (by positivity)
      _ = _ := by ring
  calc
    _  ≤  E^(s*(n+1))*M := hb.trans (mul_le_mul_of_nonneg_right hEt hM)
    _ = (2:ℝ)^(s+n+2*m)*(1+(l.length:ℝ))^s*(1+((n+m:ℕ):ℝ))^(3*s+1)*
        D^(l.length+traceFactorWeight l)*(1+(traceFactorWeight l:ℝ))^((3/4:ℝ)*traceFactorWeight l)*(E^(s*(n+1))*C^(n+m+1)) := by unfold M; ring
    _  ≤  _ := by gcongr

end Novikov.PathCalculus
