module

public import Novikov.PathTransportBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped BigOperators

theorem interior_coeff_bound (S : Finset ℤ) (f : Gr ℝ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ I, |f I| ≤ D) (J : Finset ℤ) :
    |Gr.interior S f J|  ≤  (S.card:ℝ)*D := by
  rw [Gr.interior_apply,Gr.sum_apply]
  calc
    _  ≤  ∑ i ∈ S, |Gr.ins i f J| := Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑ i ∈ S, D := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Gr.ins_apply]
      by_cases hj : i∈J
      · rw [ite_eq_left hj,abs_zero]; exact hD
      · rw [ite_eq_right hj,abs_zsmul]
        simpa only [abs_pow,abs_neg,abs_one,one_pow,one_smul] using h (insert i J)
    _ = _ := by simp [nsmul_eq_mul]

theorem chartAxes_card (n : ℕ) : (chartAxes n).card = n := by simp [chartAxes,Int.card_Ico]

variable {G : Type*} [Group G]

theorem testForm_terminal_coeff_bound (f : TestForm G) :
    ∃ C : ℝ, 1 ≤ C  ∧  ∀ (n m : ℕ), 0 < m → ∀ (labels : Fin (n+m+1) → G)
      (v : Fin (n+m) → ℝ), validCutCoordinates v → ∀ I,
      |absoluteMotionHom n m (f.charts (n+m) labels (cutCoordinates v)) I|  ≤ 
        (1+(n:ℝ)+m) * C^(n+m+1) := by
  obtain ⟨C,hC,h⟩ := f.coordinateBound 0
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro n m hm labels v hv I
  let g := f.charts (n+m) labels (cutCoordinates v)
  have hg : supportedOn (chartAxes (n+m)) g := fun I hi => f.finiteAxes _ _ _ _ hi
  let D := (max 1 C)^(n+m+1)
  have hD : 0 ≤ D := by unfold D; positivity
  have hb : ∀ J, |g J| ≤ D := by
    intro J
    have hp := h (n+m) labels v hv J [] rfl
    have hp' : |g J| ≤ C^(n+m+1) := hp
    exact hp'.trans (pow_le_pow_left₀ hC (le_max_right _ _) _)
  have hb' : ∀ J, |Gr.interior (chartAxes (n+m)) g J| ≤ ((n+m:ℕ):ℝ)*D := by
    intro J
    simpa [chartAxes_card] using interior_coeff_bound (chartAxes (n+m)) g D hD hb J
  calc
    _  ≤  D+((n+m:ℕ):ℝ)*D :=
      absoluteMotionHom_coeff_bound n m hm g hg D _ hD (by positivity) hb hb' I
    _ = _ := by unfold D; push_cast; ring

def absoluteChronological (n m : ℕ) (v : ℤ → ℝ) : Prop :=
  (∀ i j, 0 ≤ i → i ≤ j → j < (n:ℤ) → v i ≤ v j)  ∧ 
  (∀ i, 0 ≤ i → i < (n:ℤ) → v i ≤ 0)  ∧ 
  (∀ i, (n:ℤ) ≤ i → i < ((n+m:ℕ):ℤ) → 0 ≤ v i)  ∧ 
  (∀ i j, (n:ℤ) ≤ i → i ≤ j → j < ((n+m:ℕ):ℤ) → v i ≤ v j)

theorem absoluteMotionCuts_valid (n m : ℕ) (hm : 0 < m) (v : ℤ → ℝ) (hv : absoluteChronological n m v) :
    validCutCoordinates (fun i : Fin (n+m) =>
      concatMotionCuts n m (shearCoordinates (inverseShears (cumulativeShears n m)) v) i.val) := by
  let w := fun i : Fin (n+m) => if (i.val:ℤ) < (n:ℤ) then v i.val else if (i.val:ℤ)=(n:ℤ) then 0 else v ((i.val:ℤ)-1)
  have he (i : Fin (n+m)) : concatMotionCuts n m (shearCoordinates (inverseShears (cumulativeShears n m)) v) i.val =
      w i - v (((n+m:ℕ):ℤ)-1) := by
    exact absoluteMotionCuts_formula n m v _ hm (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  constructor
  · intro i j hij
    dsimp only
    rw [he,he]
    apply sub_le_sub_right
    unfold w
    by_cases hi : (i.val:ℤ) < (n:ℤ)
    · rw [ite_eq_left hi]
      by_cases hj : (j.val:ℤ) < (n:ℤ)
      · rw [ite_eq_left hj]
        exact hv.1 _ _ (by omega) (by exact_mod_cast hij) hj
      · rw [ite_eq_right hj]
        by_cases he : (j.val:ℤ)=(n:ℤ)
        · rw [ite_eq_left he]
          exact hv.2.1 _ (by omega) hi
        · rw [ite_eq_right he]
          exact (hv.2.1 _ (by omega) hi).trans (hv.2.2.1 _ (by omega) (by omega))
    · rw [ite_eq_right hi,ite_eq_right (show ¬(j.val:ℤ) < (n:ℤ) by omega)]
      by_cases h0 : (i.val:ℤ)=(n:ℤ)
      · rw [ite_eq_left h0]
        by_cases h1 : (j.val:ℤ)=(n:ℤ)
        · simp [h1]
        · rw [ite_eq_right h1]
          exact hv.2.2.1 _ (by omega) (by omega)
      · rw [ite_eq_right h0,ite_eq_right (show (j.val:ℤ) ≠ (n:ℤ) by omega)]
        exact hv.2.2.2 _ _ (by omega) (by omega) (by omega)
  · intro i
    dsimp only
    rw [he,sub_nonpos]
    unfold w
    by_cases hi : (i.val:ℤ) < (n:ℤ)
    · rw [ite_eq_left hi]
      exact (hv.2.1 _ (by omega) hi).trans (hv.2.2.1 _ (by omega) (by omega))
    · rw [ite_eq_right hi]
      by_cases h0 : (i.val:ℤ)=(n:ℤ)
      · rw [ite_eq_left h0]
        exact hv.2.2.1 _ (by omega) (by omega)
      · rw [ite_eq_right h0]
        exact hv.2.2.2 _ _ (by omega) (by omega) (by omega)

theorem testForm_absoluteTerminal_bound (f : TestForm G) :
    ∃ C : ℝ, 1 ≤ C  ∧  ∀ (n m : ℕ), 0 < m → ∀ (labels : Fin (n+m+1) → G) (v : ℤ→ℝ),
      absoluteChronological n m v → ∀ I,
        |absoluteTimeForm n m (concatMotionPullback n m (f.charts (n+m) labels)) v I|  ≤ 
          (1+(n:ℝ)+m)*C^(n+m+1) := by
  obtain ⟨C,hC,h⟩ := testForm_terminal_coeff_bound f
  refine ⟨C,hC,?_⟩
  intro n m hm labels v hv I
  rw [absoluteTimeForm_concatMotion]
  let w := concatMotionCuts n m (shearCoordinates (inverseShears (cumulativeShears n m)) v)
  let z : Fin (n+m) → ℝ := fun i => w i.val
  have hz : validCutCoordinates z := absoluteMotionCuts_valid n m hm v hv
  have he : f.charts (n+m) labels w = f.charts (n+m) labels (cutCoordinates z) := by
    apply f.finiteDependence
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    let j : Fin (n+m) := ⟨i.toNat,by omega⟩
    have hj : i=(j.val:ℤ) := by dsimp [j]; omega
    rw [hj,cutCoordinates_axis]
  change |absoluteMotionHom n m (f.charts (n+m) labels w) I|  ≤  _
  rw [he]
  exact h n m hm labels z hz I

theorem testForm_absoluteTerminal_bound_all (f : TestForm G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n m (labels : Fin (n+m+1) → G) (v : ℤ→ℝ),
      absoluteChronological n m v → ∀ I,
        |absoluteTimeForm n m (concatMotionPullback n m (f.charts (n+m) labels)) v I| ≤
          (1+(n:ℝ)+m)*C^(n+m+1) := by
  obtain ⟨C₁,hC₁,h₁⟩ := testForm_absoluteTerminal_bound f
  obtain ⟨C₀,hC₀,h₀⟩ := f.coordinateBound 0
  let C := max C₁ C₀
  have hC : 1≤C := hC₁.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro n m labels v hv I
  cases m with
  | zero =>
    let z : Fin n→ℝ := fun i=>v i.val
    have hz : validCutCoordinates z :=
      ⟨fun i j hij => hv.1 _ _ (by omega) (by omega) (by omega),
        fun i => hv.2.1 _ (by omega) (by omega)⟩
    have hcheck : f.charts n labels v = f.charts n labels (cutCoordinates z) := by
      apply f.finiteDependence
      intro i hi
      let t : Fin n := ⟨i.toNat,by have := Finset.mem_Ico.mp hi; omega⟩
      have ht : i=(t.val:ℤ) := by dsimp [t]; have := Finset.mem_Ico.mp hi; omega
      rw [ht,cutCoordinates_axis]
    simp only [Nat.add_zero,Nat.cast_zero,add_zero]
    change |f.charts n labels v I| ≤ (1+(n:ℝ))*C^(n+1)
    rw [hcheck]
    have hp := h₀ n labels z hz I [] rfl
    have hp' : |f.charts n labels (cutCoordinates z) I| ≤ C^(n+1) :=
      hp.trans (pow_le_pow_left₀ hC₀ (le_max_right _ _) _)
    exact hp'.trans (by have := pow_nonneg (by linarith : 0≤C) (n+1); nlinarith)
  | succ m => exact (h₁ n (m+1) (Nat.zero_lt_succ _) labels v hv I).trans (by gcongr; exact le_max_left _ _)

end Novikov.PathCalculus
