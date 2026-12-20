module

public import Novikov.PathPrefixAbsolute
public import Novikov.PathIntegralContraction

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Function Gr
open scoped BigOperators NNReal

def DependsOnAxes {A : Type*} (S : Finset ℤ) (f : (ℤ→ℝ)→A) : Prop :=
  ∀ v w, (∀ i∈S, v i=w i) → f v=f w

theorem DependsOnAxes.pd {S : Finset ℤ} {f : (ℤ→ℝ)→ℝ} (hf : DependsOnAxes S f) (i : ℤ) :
    DependsOnAxes S (Gr.pd i f) := by
  intro v w hv
  unfold Gr.pd
  by_cases hi : i∈S
  · rw [hv i hi]
    congr 1
    funext t
    apply hf
    intro j hj
    by_cases he : j=i
    · subst j; simp
    · rw [update_of_ne he,update_of_ne he,hv j hj]
  · have hz (u : ℤ→ℝ) : (fun t => f (update u i t)) = fun _ => f u := by
      funext t
      apply hf
      intro j hj
      rw [update_of_ne (show j ≠ i from fun he => hi (by simpa [he] using hj))]
    rw [hz v,hz w,deriv_const,deriv_const]

theorem DependsOnAxes.pd_zero {S : Finset ℤ} {f : (ℤ→ℝ)→ℝ} (hf : DependsOnAxes S f) {i : ℤ} (hi : i∉S) (v : ℤ→ℝ) :
    Gr.pd i f v = 0 := by
  unfold Gr.pd
  have hz : (fun t => f (update v i t)) = fun _ => f v := by
    funext t
    apply hf
    intro j hj
    rw [update_of_ne (show j ≠ i from fun he => hi (by simpa [he] using hj))]
  rw [hz,deriv_const]

theorem DependsOnAxes.timeIntegral {S : Finset ℤ} {f : (ℤ→ℝ)→ℝ} (hf : DependsOnAxes S f) {j : ℤ} (hj : j∈S) :
    DependsOnAxes S (timeIntegral j f) := by
  intro v w hv
  unfold Novikov.PathCalculus.timeIntegral
  rw [hv j hj]
  congr 1
  funext t
  apply hf
  intro i hi
  by_cases he : i=j
  · subst i; simp
  · rw [update_of_ne he,update_of_ne he,hv i hi]

theorem pulledConnectionCoeff_dependsOn {S : Finset ℤ} {j : ℤ}
    (c : (ℤ→ℝ)→ℤ→ℝ) (hc : ∀ i, DependsOnAxes (insert j S) (fun v=>c v i)) (i : ℤ) :
    DependsOnAxes (insert j S) (fun v => pulledConnectionCoeff S j c v i) := by
  intro v w hv
  have hmove : ∀ k∈insert j S, moveCuts S j v k=moveCuts S j w k := by
    intro k hk
    unfold moveCuts
    have hj := hv j (Finset.mem_insert_self _ _)
    split_ifs  <;> simp [hj,hv k hk]
  unfold pulledConnectionCoeff
  split_ifs
  · apply congrArg Neg.neg
    exact Finset.sum_congr rfl fun k _ => hc k _ _ hmove
  · exact hc i _ _ hmove

theorem weightedBody_dependsOn (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ)
    (hc : ∀ i, DependsOnAxes (insert j S) (fun v=>c v i)) (k : IntervalKind) :
    DependsOnAxes (insert j S) (weightedBody S j c k).coefficient := by
  let b := pulledConnectionCoeff S j c
  have hb (i : ℤ) : DependsOnAxes (insert j S) (fun v => b v i) := pulledConnectionCoeff_dependsOn c hc i
  have ht : DependsOnAxes (insert j S) (transportWeight j b) := by
    intro v w hv
    unfold transportWeight logarithmicTransport
    rw [((hb j).timeIntegral (Finset.mem_insert_self _ _)) v w hv]
  have hy : DependsOnAxes (insert j S) (curvatureIntegral j b) := by
    intro v w hv
    unfold curvatureIntegral
    congr 1
    funext i
    split_ifs
    · rfl
    · apply DependsOnAxes.timeIntegral _ (Finset.mem_insert_self _ _) v w hv
      intro z z' hz
      dsimp only
      rw [((hb i).pd j) z z' hz,((hb j).pd i) z z' hz]
  intro v w hv
  cases k  <;> simp [weightedBody,WordBody.coefficient,b,ht v w hv,hy v w hv]

theorem curvatureIntegral_supported (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ)
    (hc : ∀ i, DependsOnAxes (insert j S) (fun v=>c v i))
    (hz : ∀ v i, i∉insert j S → c v i=0) (v : ℤ→ℝ) :
    supportedOn S (curvatureIntegral j (pulledConnectionCoeff S j c) v) := by
  let b := pulledConnectionCoeff S j c
  intro I hI
  by_cases h : I.card=1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    have hi : i∉S := fun h => hI (by simp [h])
    unfold curvatureIntegral
    rw [Gr.oneForm_singleton]
    by_cases hij : i=j
    · simp [hij]
    · rw [ite_eq_right hij]
      have hn : i∉insert j S := by simp [hij,hi]
      have hz' : (fun w => pulledConnectionCoeff S j c w i) = fun _ => 0 := by
        funext w
        simp [pulledConnectionCoeff,hij,hz _ _ hn]
      have hp (w : ℤ→ℝ) : Gr.pd i (fun z => pulledConnectionCoeff S j c z j) w = 0 :=
        (pulledConnectionCoeff_dependsOn c hc j).pd_zero hn w
      simp_rw [hz',Gr.pd_const,hp,sub_zero]
      simp [timeIntegral]
  · exact Gr.oneForm_of_card_ne _ h

theorem weightedBody_supported (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ)
    (hc : ∀ i, DependsOnAxes (insert j S) (fun v=>c v i))
    (hz : ∀ v i, i∉insert j S → c v i=0) (k : IntervalKind) (v : ℤ→ℝ) :
    supportedOn S ((weightedBody S j c k).coefficient v) := by
  cases k
  · exact supportedOn.scalar _ _
  · exact supportedOn.mul (curvatureIntegral_supported S j c hc hz v) (supportedOn.scalar _ _)
  · exact supportedOn.scalar _ _
  · exact supportedOn.mul (curvatureIntegral_supported S j c hc hz v) (supportedOn.scalar _ _)

variable {G : Type*} [Group G]

theorem regular_weightedBody_support_depends (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (n : ℕ) (labels : Fin (n+1)→G) (k : IntervalKind) :
    let f := (weightedBody (chartAxes n) (n:ℤ) ((R.connection τ).coeff (n+1) (Fin.snoc labels 1)) k).coefficient
    (∀ v, supportedOn (chartAxes n) (f v))  ∧  DependsOnAxes (chartAxes (n+1)) f := by
  let c := (R.connection τ).coeff (n+1) (Fin.snoc labels 1)
  have hc (i : ℤ) : DependsOnAxes (insert (n:ℤ) (chartAxes n)) (fun v => c v i) := by
    rw [← chartAxes_succ]
    intro v w he
    have h := R.finiteDependence τ (n+1) (Fin.snoc labels 1) v w he
    simpa [c,ChartConnection.form] using congrArg (fun g : Gr ℝ => g {i}) h
  have hz (v : ℤ→ℝ) (i : ℤ) (hi : i∉insert (n:ℤ) (chartAxes n)) : c v i=0 := by
    rw [← chartAxes_succ] at hi
    have h := R.finiteAxes τ (n+1) (Fin.snoc labels 1) v {i} (by simpa using hi)
    simpa [c,ChartConnection.form] using h
  exact ⟨fun v => weightedBody_supported _ _ _ hc hz k v,
    by rw [chartAxes_succ]; exact weightedBody_dependsOn _ _ _ hc k⟩

theorem regular_weightedBody_coefficient_bounds (R : RegularPathConnection G) :
    ∃ B : ℝ, 0 ≤ B  ∧  ∀ τ n labels (v : Fin n→ℝ), validCutCoordinates v → ∀ (u : ℝ≥0) k I,
      let f := (weightedBody (chartAxes n) (n:ℤ) ((R.connection τ).coeff (n+1) (Fin.snoc labels 1)) k).coefficient
      let w := update (cutCoordinates v) (n:ℤ) (u:ℝ)
      |f w I|  ≤  (1+B*(u:ℝ))*Real.exp (B*(u:ℝ))  ∧ 
      |Gr.interior (chartAxes n) (f w) I|  ≤  B*(u:ℝ)*Real.exp (B*(u:ℝ)) := by
  obtain ⟨B₁,hB₁,h₁⟩ := regular_interval_bounds R
  obtain ⟨B₂,hB₂,h₂⟩ := regular_curvatureIntegral_fullContraction_bound R
  let B := max B₁ B₂
  refine ⟨B,(hB₁.trans (le_max_left _ _)),?_⟩
  intro τ n labels v hv u k I
  let c := pulledConnectionCoeff (chartAxes n) (n:ℤ) ((R.connection τ).coeff (n+1) (Fin.snoc labels 1))
  let w := update (cutCoordinates v) (n:ℤ) (u:ℝ)
  let ρ := transportWeight (n:ℤ) c w
  let y := curvatureIntegral (n:ℤ) c w
  have hρ : 0 ≤ ρ := Real.exp_nonneg _
  have hρ' : ρ ≤ Real.exp (B*(u:ℝ)) := (h₁ τ n labels v hv u).1.trans
    (Real.exp_monotone (mul_le_mul_of_nonneg_right (le_max_left _ _) (NNReal.coe_nonneg u)))
  have hy (J : Finset ℤ) : |y J| ≤ B*(u:ℝ) := (h₁ τ n labels v hv u).2 J |>.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (NNReal.coe_nonneg u))
  have hiy (J : Finset ℤ) : |Gr.interior (chartAxes n) y J| ≤ B*(u:ℝ) := (h₂ τ n labels v hv u J).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (NNReal.coe_nonneg u))
  have hB : 0 ≤ B := hB₁.trans (le_max_left _ _)
  have hs : |Gr.scalar ρ I|  ≤  (1+B*(u:ℝ))*Real.exp (B*(u:ℝ)) := by
    rw [Gr.scalar_apply]
    split_ifs
    · exact (abs_of_nonneg hρ ▸ hρ').trans (by nlinarith [mul_nonneg hB (NNReal.coe_nonneg u),Real.exp_nonneg (B*(u:ℝ))])
    · simpa using (show 0 ≤ (1+B*(u:ℝ))*Real.exp (B*(u:ℝ)) by positivity)
  have hscalar : |Gr.interior (chartAxes n) (Gr.scalar ρ) I|  ≤  B*(u:ℝ)*Real.exp (B*(u:ℝ)) := by
    rw [Gr.interior_scalar,Gr.zero_apply,abs_zero]; positivity
  have hmul : |(y*Gr.scalar ρ : Gr ℝ) I|  ≤  (1+B*(u:ℝ))*Real.exp (B*(u:ℝ)) := by
    rw [Gr.mul_scalar_apply,abs_mul,abs_of_nonneg hρ]
    exact (mul_le_mul (hy I) hρ' hρ (by positivity)).trans (by gcongr; linarith)
  have himul : |Gr.interior (chartAxes n) (y*Gr.scalar ρ) I|  ≤  B*(u:ℝ)*Real.exp (B*(u:ℝ)) := by
    rw [Gr.interior_mul,Gr.interior_scalar,mul_zero,add_zero,Gr.mul_scalar_apply,abs_mul,abs_of_nonneg hρ]
    exact mul_le_mul (hiy I) hρ' hρ (by positivity)
  cases k
  · exact ⟨hs,hscalar⟩
  · exact ⟨hmul,himul⟩
  · exact ⟨hs,hscalar⟩
  · exact ⟨hmul,himul⟩

end Novikov.PathCalculus
