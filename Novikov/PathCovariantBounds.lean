module

public import Novikov.PathMixedDerivativeBound
public import Novikov.PathLinear

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

theorem coordinateDerivatives_product_bound_onAxes (l : List ℤ) (f g : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f) (hg : Gr.CD ∞ g)
    (S : Finset ℤ) (hl : ∀ i∈l,i∈S) (v : ℤ→ℝ) (A B : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (h : ∀ r : List ℤ, r.length ≤ l.length → (∀ i∈r,i∈S) →
      |formCoordinateDerivs r f v| ≤ A ∧ |formCoordinateDerivs r g v| ≤ B) :
    |formCoordinateDerivs l (fun w=>f w*g w) v| ≤ (2:ℝ)^l.length*A*B := by
  induction l using List.reverseRecOn generalizing f g with
  | nil =>
    rw [formCoordinateDerivs,abs_mul,List.length_nil,pow_zero,one_mul]
    exact mul_le_mul (h [] le_rfl (by simp)).1 (h [] le_rfl (by simp)).2 (abs_nonneg _) hA
  | append_singleton l i ih =>
    rw [coordinateDerivatives_append]
    have he : formCoordinateDerivs [i] (fun w=>f w*g w) = fun w=>Gr.pd i f w*g w+f w*Gr.pd i g w := by
      funext w
      simpa [formCoordinateDerivs,add_comm] using Gr.pd_mul (hf.of_le (by simp)) (hg.of_le (by simp)) i w
    rw [he,coordinateDerivatives_add]
    · have hf' := hf.pd (m:=∞) (by simp) i
      have hg' := hg.pd (m:=∞) (by simp) i
      have hl' (j : ℤ) (hj : j∈l) := hl j (by simp [hj])
      have hi : i∈S := hl i (by simp)
      have H₁ := ih (Gr.pd i f) g hf' hg hl' (by
        intro r hr hs
        refine ⟨?_,(h r (by simp; omega) hs).2⟩
        have H := (h (r++[i]) (by simp; omega) (by intro j hj; simp at hj; rcases hj with hj|rfl; exact hs j hj; exact hi)).1
        simpa [coordinateDerivatives_append,formCoordinateDerivs] using H)
      have H₂ := ih f (Gr.pd i g) hf hg' hl' (by
        intro r hr hs
        refine ⟨(h r (by simp; omega) hs).1,?_⟩
        have H := (h (r++[i]) (by simp; omega) (by intro j hj; simp at hj; rcases hj with hj|rfl; exact hs j hj; exact hi)).2
        simpa [coordinateDerivatives_append,formCoordinateDerivs] using H)
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ (2:ℝ)^l.length*A*B+(2:ℝ)^l.length*A*B := add_le_add H₁ H₂
        _ = _ := by simp [List.length_append,pow_succ]; ring
    · exact (hf.pd (by simp) i).mul hg
    · exact hf.mul (hg.pd (by simp) i)

theorem localDerivs_mul_bound_subset (r : List ℤ) (f g : LocalForm) (hf : Gr.GCD ∞ f) (hg : Gr.GCD ∞ g)
    (S : Finset ℤ) (hr : ∀ i∈r,i∈S) (v : ℤ→ℝ) (I : Finset ℤ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ q : List ℤ, q.length ≤ r.length → (∀ i∈q,i∈S) → ∀ J⊆I, |localDerivs q f v J| ≤ A)
    (hb : ∀ q : List ℤ, q.length ≤ r.length → (∀ i∈q,i∈S) → ∀ J⊆I, |localDerivs q g v J| ≤ B) :
    |localDerivs r (f*g) v I| ≤ (2:ℝ)^I.card * (2:ℝ)^r.length*A*B := by
  rw [localDerivs_coeff]
  let sig (J : Finset ℤ) : ℝ := (↑((-1:ℤ)^Gr.inv J (I\J)):ℝ)
  have he : (fun w=>(f w*g w) I) = fun w=>∑ J∈I.powerset,sig J*(f w J*g w (I\J)) := by
    funext w; rw [Gr.mul_apply]; simp [sig,zsmul_eq_mul]
  change |formCoordinateDerivs r (fun w=>(f w*g w) I) v| ≤ _
  rw [he,coordinateDerivatives_sum]
  · simp_rw [coordinateDerivatives_const_mul]
    calc
      _ ≤ ∑ J∈I.powerset,|sig J*formCoordinateDerivs r (fun w=>f w J*g w (I\J)) v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ J∈I.powerset,(2:ℝ)^r.length*A*B := by
        apply Finset.sum_le_sum
        intro J hJ
        rw [abs_mul,show |sig J|=1 by simp [sig],one_mul]
        exact coordinateDerivatives_product_bound_onAxes r _ _ (hf J) (hg (I\J)) S hr v A B hA hB (by
          intro q hq hs
          rw [← localDerivs_coeff,← localDerivs_coeff]
          exact ⟨ha q hq hs J (Finset.mem_powerset.mp hJ),hb q hq hs _ Finset.sdiff_subset⟩)
      _ = _ := by simp [Finset.card_powerset,nsmul_eq_mul,mul_assoc]
  · intro J _
    exact (Gr.CD.const _).mul ((hf J).mul (hg _))

theorem localDerivs_d_bound (r : List ℤ) (f : LocalForm) (hf : Gr.GCD ∞ f) (v : ℤ→ℝ)
    (I : Finset ℤ) (M : ℝ) (_hM : 0 ≤ M)
    (h : ∀ i∈I, |localDerivs (r++[i]) f v (I.erase i)| ≤ M) :
    |localDerivs r (Gr.d f) v I| ≤ (I.card:ℝ)*M := by
  rw [localDerivs_coeff]
  let sig (i : ℤ) : ℝ := (↑((-1:ℤ)^(I.filter (· < i)).card):ℝ)
  have he : (fun w=>Gr.d f w I)=fun w=>∑ i∈I,sig i * Gr.pd i (fun z=>f z (I.erase i)) w := by
    funext w; rw [Gr.d_apply]; simp [sig,zsmul_eq_mul]
  rw [he,coordinateDerivatives_sum]
  · simp_rw [coordinateDerivatives_const_mul]
    calc
      _ ≤ ∑ i∈I,|sig i*formCoordinateDerivs r (Gr.pd i (fun z=>f z (I.erase i))) v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i∈I,M := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,show |sig i|=1 by simp [sig],one_mul]
        simpa [localDerivs_coeff,coordinateDerivatives_append,formCoordinateDerivs] using h i hi
      _ = _ := by simp [nsmul_eq_mul]
  · intro i hi
    exact (Gr.CD.const _).mul ((hf _).pd (by simp) i)

theorem regular_connectionDerivs_le {G : Type*} [Group G] (R : RegularPathConnection G) (s : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ n labels (v : Fin n→ℝ), validCutCoordinates v →
      ∀ I (l : List ℤ), l.length ≤ s → |localDerivs l ((R.connection τ).form n labels) (cutCoordinates v) I| ≤ B := by
  induction s with
  | zero =>
    obtain ⟨B,hB,h⟩ := R.uniformDerivs 0
    exact ⟨B,hB,fun τ n labels v hv I l hl=>by rw [localDerivs_coeff]; exact (h τ n labels v hv I l (by omega)).1⟩
  | succ s ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨C,hC,h'⟩ := R.uniformDerivs (s+1)
    refine ⟨max B C,hB.trans (le_max_left _ _),?_⟩
    intro τ n labels v hv I l hl
    by_cases hsmall : l.length ≤ s
    · exact (h τ n labels v hv I l hsmall).trans (le_max_left _ _)
    · rw [localDerivs_coeff]
      exact (h' τ n labels v hv I l (by omega)).1.trans (le_max_right _ _)

theorem covariant_iterate_smooth (a f : LocalForm) (ha : Gr.GCD ∞ a) (hf : Gr.GCD ∞ f) (t : ℕ) :
    Gr.GCD ∞ ((covariant a)^[t] f) := by
  induction t with
  | zero => exact hf
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.d (by simp)).add (ha.mul ih)

theorem covariant_iterate_derivative_bound (a f : LocalForm) (ha : Gr.GCD ∞ a) (hf : Gr.GCD ∞ f)
    (S : Finset ℤ) (s : ℕ) (v : ℤ→ℝ) (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hθ : ∀ r : List ℤ, r.length ≤ s → (∀ i∈r,i∈S) → ∀ I⊆S, |localDerivs r a v I| ≤ B)
    (hF : ∀ r : List ℤ, r.length ≤ s → (∀ i∈r,i∈S) → ∀ I⊆S, |localDerivs r f v I| ≤ M) :
    ∀ t : ℕ, ∀ r : List ℤ, r.length+t ≤ s → (∀ i∈r,i∈S) → ∀ I⊆S,
      |localDerivs r ((covariant a)^[t] f) v I| ≤ ((S.card:ℝ)+(2:ℝ)^(S.card+s)*B)^t*M := by
  let E := (S.card:ℝ)+(2:ℝ)^(S.card+s)*B
  have hE : 0 ≤ E := by unfold E; positivity
  intro t
  induction t with
  | zero =>
    intro r hr hrS I hI
    simpa using hF r (by omega) hrS I hI
  | succ t ih =>
    intro r hr hrS I hI
    let g := (covariant a)^[t] f
    let M' := E^t*M
    have hM' : 0 ≤ M' := by unfold M'; positivity
    have hg : Gr.GCD ∞ g := covariant_iterate_smooth a f ha hf t
    have hD := localDerivs_d_bound r g hg v I M' hM' (by
      intro i hi
      exact ih (r++[i]) (by simp; omega) (by
        intro j hj
        simp only [List.mem_append,List.mem_singleton] at hj
        rcases hj with hj|rfl
        · exact hrS j hj
        · exact hI hi) _ ((Finset.erase_subset _ _).trans hI))
    have hMul := localDerivs_mul_bound_subset r a g ha hg S hrS v I B M' hB hM' (by
      intro q hq hs J hJ
      exact hθ q (by omega) hs J (hJ.trans hI)) (by
      intro q hq hs J hJ
      exact ih q (by omega) hs J (hJ.trans hI))
    rw [Function.iterate_succ_apply',localDerivs_coeff]
    change |formCoordinateDerivs r (fun w=>Gr.d g w I+(a w*g w) I) v| ≤ E^(t+1)*M
    rw [coordinateDerivatives_add r _ _ ((hg.d (by simp)) I) ((ha.mul hg) I)]
    simp_rw [← localDerivs_coeff]
    have hcard : I.card ≤ S.card := Finset.card_le_card hI
    calc
      _ ≤ |localDerivs r (Gr.d g) v I|+|localDerivs r (a*g) v I| := abs_add_le _ _
      _ ≤ (I.card:ℝ)*M' + (2:ℝ)^I.card*(2:ℝ)^r.length*B*M' := add_le_add hD hMul
      _ ≤ (S.card:ℝ)*M'+(2:ℝ)^(S.card+s)*B*M' := by
        rw [← pow_add]
        gcongr
        norm_num
        omega
      _ = _ := by unfold M' E; rw [pow_succ]; ring

end Novikov.PathCalculus
