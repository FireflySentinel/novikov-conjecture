module

public import Novikov.HomotopySphere.Framed.Collapse
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Matrix
open scoped Manifold ContDiff unitInterval NNReal

namespace Novikov.HomotopySphere.Framed

variable {N : ℕ}

section Paths

variable {m : Type*} [Fintype m] [DecidableEq m]

def invertibleMatrices (m : Type*) [Fintype m] [DecidableEq m] : Set (Matrix m m ℝ) :=
  {A | A.det ≠ 0}

theorem joinedIn_mul {A B C D : Matrix m m ℝ} (h : JoinedIn (invertibleMatrices m) A B)
    (h' : JoinedIn (invertibleMatrices m) C D) :
    JoinedIn (invertibleMatrices m) (A * C) (B * D) := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨δ, hδ⟩ := h'
  refine ⟨⟨⟨fun t => γ t * δ t, γ.continuous.matrix_mul δ.continuous⟩, ?_, ?_⟩, fun t => ?_⟩
  · change γ 0 * δ 0 = A * C
    rw [γ.source, δ.source]
  · change γ 1 * δ 1 = B * D
    rw [γ.target, δ.target]
  · change (γ t * δ t).det ≠ 0
    rw [det_mul]
    exact mul_ne_zero (hγ t) (hδ t)

theorem joinedIn_of_continuous {γ : ℝ → Matrix m m ℝ} (hγ : Continuous γ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0) :
    JoinedIn (invertibleMatrices m) (γ 0) (γ 1) :=
  ⟨⟨⟨fun t => γ t, hγ.comp continuous_subtype_val⟩, rfl, rfl⟩, fun t => h t t.2⟩

theorem joinedIn_transvection {i j : m} (hij : i ≠ j) (c : ℝ) :
    JoinedIn (invertibleMatrices m) 1 (transvection i j c) := by
  have hc : Continuous fun t : ℝ => transvection i j (t * c) := by
    refine continuous_matrix fun a b => ?_
    have e : (fun t : ℝ => transvection i j (t * c) a b) =
        fun t => (1 : Matrix m m ℝ) a b + if i = a ∧ j = b then t * c else 0 := by
      funext t
      simp [transvection, Matrix.single_apply]
    rw [e]
    split_ifs <;> fun_prop
  have h := joinedIn_of_continuous hc fun t _ => by
    rw [det_transvection_of_ne i j hij]
    exact one_ne_zero
  simpa using h

theorem transvection_mulVec (i j : m) (c : ℝ) (v : m → ℝ) :
    transvection i j c *ᵥ v = update v i (v i + c * v j) := by
  funext x
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec]
  by_cases h : x = i
  · subst h
    simp
  · simp [h]

theorem joinedIn_negate_pair {i j : m} (hij : i ≠ j) :
    JoinedIn (invertibleMatrices m) 1 (diagonal (update (update (1 : m → ℝ) i (-1)) j (-1))) := by
  set W : Matrix m m ℝ := transvection i j (-1) * transvection j i 1 * transvection i j (-1)
    with hW
  have hWj : JoinedIn (invertibleMatrices m) 1 W := by
    have h := joinedIn_mul (joinedIn_mul (joinedIn_transvection hij (-1))
      (joinedIn_transvection hij.symm 1)) (joinedIn_transvection hij (-1))
    rwa [one_mul, one_mul] at h
  have hWv : ∀ v : m → ℝ, W *ᵥ v = update (update v i (-v j)) j (v i) := by
    intro v
    rw [hW, ← mulVec_mulVec, ← mulVec_mulVec, transvection_mulVec, transvection_mulVec,
      transvection_mulVec]
    funext x
    by_cases hxj : x = j
    · subst hxj
      simp [hij.symm]
    by_cases hxi : x = i
    · subst hxi
      simp [hij, hij.symm]
    simp [hxi, hxj]
  have e : W * W = diagonal (update (update (1 : m → ℝ) i (-1)) j (-1)) := by
    refine Matrix.ext_of_mulVec_single fun a => ?_
    set v : m → ℝ := Pi.single a 1
    rw [← mulVec_mulVec, hWv, hWv]
    funext x
    rw [mulVec_diagonal]
    by_cases hxj : x = j
    · subst hxj
      simp [hij]
    by_cases hxi : x = i
    · subst hxi
      simp [hij]
    simp [hxi, hxj]
  have h := joinedIn_mul hWj hWj
  rwa [one_mul, e] at h

theorem joinedIn_diagonal_signs (i₀ : m) (S : Finset m) (hS : i₀ ∉ S) (s : m → ℝ)
    (h1 : ∀ i ∉ S, i ≠ i₀ → s i = 1) (h2 : ∀ i ∈ S, s i = -1) (h0 : s i₀ ≠ 0) :
    JoinedIn (invertibleMatrices m) (diagonal (update (1 : m → ℝ) i₀ (∏ i, s i)))
      (diagonal s) := by
  have hdet : ∀ d : m → ℝ, (∀ i, d i ≠ 0) → (diagonal d) ∈ invertibleMatrices m := fun d hd => by
    change (diagonal d).det ≠ 0
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  induction S using Finset.induction generalizing s with
  | empty =>
    have hs : update (1 : m → ℝ) i₀ (s i₀) = s := by
      funext i
      by_cases h : i = i₀
      · subst h
        simp
      · simp [h, h1 i (Finset.notMem_empty i) h]
    have hp : ∏ i, s i = s i₀ :=
      Finset.prod_eq_single i₀ (fun i _ h => h1 i (Finset.notMem_empty i) h)
        fun h => absurd (Finset.mem_univ _) h
    rw [hp, hs]
    refine JoinedIn.refl (hdet s fun i => ?_)
    by_cases h : i = i₀
    · rwa [h]
    · rw [h1 i (Finset.notMem_empty i) h]
      exact one_ne_zero
  | insert j S hj ih =>
    have hij : i₀ ≠ j := fun h => hS (h ▸ Finset.mem_insert_self _ _)
    have hsj : s j = -1 := h2 j (Finset.mem_insert_self _ _)
    set s' : m → ℝ := update (update s j 1) i₀ (-s i₀) with hs'
    have hs'i : ∀ i, i ≠ i₀ → i ≠ j → s' i = s i := fun i h h' => by simp [hs', h, h']
    have hs'j : s' j = 1 := by simp [hs', hij.symm]
    have hs'0 : s' i₀ = -s i₀ := by simp [hs']
    have hprod : ∏ i, s' i = ∏ i, s i := by
      have hj' : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ s' (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase _ s (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase _ s' hj', ← Finset.mul_prod_erase _ s hj', hs'0, hs'j, hsj]
      have e : ∏ i ∈ (Finset.univ.erase i₀).erase j, s' i =
          ∏ i ∈ (Finset.univ.erase i₀).erase j, s i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        exact hs'i i hi.2.1 hi.1
      rw [e]
      ring
    have h := ih (fun h => hS (Finset.mem_insert_of_mem h)) s'
      (fun i hi h => by
        by_cases hij' : i = j
        · rw [hij', hs'j]
        · rw [hs'i i h hij']
          exact h1 i (fun c => (Finset.mem_insert.mp c).elim hij' hi) h)
      (fun i hi => by
        have h' : i ≠ i₀ := fun c => hS (c ▸ Finset.mem_insert_of_mem hi)
        have h'' : i ≠ j := fun c => hj (c ▸ hi)
        rw [hs'i i h' h'']
        exact h2 i (Finset.mem_insert_of_mem hi))
      (by rw [hs'0]; exact neg_ne_zero.mpr h0)
    rw [hprod] at h
    refine h.trans ?_
    have hr := joinedIn_mul (joinedIn_negate_pair hij) (JoinedIn.refl (F := invertibleMatrices m)
      (x := diagonal s') (hdet s' fun i => by
        by_cases hi0 : i = i₀
        · rw [hi0, hs'0]
          exact neg_ne_zero.mpr h0
        by_cases hij' : i = j
        · rw [hij', hs'j]
          exact one_ne_zero
        rw [hs'i i hi0 hij']
        by_cases hiS : i ∈ S
        · rw [h2 i (Finset.mem_insert_of_mem hiS)]
          norm_num
        · rw [h1 i (fun c => (Finset.mem_insert.mp c).elim hij' hiS) hi0]
          exact one_ne_zero))
    rw [one_mul, diagonal_mul_diagonal] at hr
    have e : (fun i => update (update (1 : m → ℝ) i₀ (-1)) j (-1) i * s' i) = s := by
      funext i
      by_cases hi0 : i = i₀
      · subst hi0
        simp [hij, hs'0]
      by_cases hij' : i = j
      · subst hij'
        simp [hs'j, hsj]
      simp [hi0, hij', hs'i i hi0 hij']
    rwa [e] at hr

theorem joinedIn_one_of_det_pos {A : Matrix m m ℝ} (hA : 0 < A.det) :
    JoinedIn (invertibleMatrices m) 1 A := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
  · rw [Subsingleton.elim A 1]
    exact JoinedIn.refl (by simp [invertibleMatrices])
  set sg : Matrix m m ℝ → Matrix m m ℝ := fun M => diagonal (update 1 i₀ (Real.sign M.det)) with hsg
  have hsg1 : ∀ M : Matrix m m ℝ, M.det = 1 ∨ 0 < M.det → sg M = 1 := fun M h => by
    have : Real.sign M.det = 1 := Real.sign_of_pos (by rcases h with h | h <;> simp [h])
    simp only [hsg, this]
    rw [show update (1 : m → ℝ) i₀ 1 = 1 from update_eq_self i₀ (1 : m → ℝ), diagonal_one']
  have key : JoinedIn (invertibleMatrices m) (sg A) A := by
    refine diagonal_transvection_induction_of_det_ne_zero
      (fun M => JoinedIn (invertibleMatrices m) (sg M) M) A hA.ne' ?_ ?_ ?_
    · intro d hd
      have hd0 : ∀ i, d i ≠ 0 := fun i => by
        rw [det_diagonal] at hd
        exact Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ i)
      set s : m → ℝ := fun i => Real.sign (d i) with hs
      have hsv : ∀ i, s i = -1 ∨ s i = 1 := fun i => (Real.sign_apply_eq_of_ne_zero _ (hd0 i))
      have h₁ := joinedIn_diagonal_signs i₀ (Finset.univ.filter fun i => i ≠ i₀ ∧ s i = -1)
        (by simp) s (fun i hi h => (hsv i).resolve_left fun c => hi (by simp [h, c]))
        (fun i hi => (Finset.mem_filter.mp hi).2.2) (by
          rcases hsv i₀ with h | h <;> rw [h] <;> norm_num)
      have hsprod : Real.sign (diagonal d).det = ∏ i, s i := by
        rw [det_diagonal]
        have hmul : ∀ a b : ℝ, Real.sign (a * b) = Real.sign a * Real.sign b := fun a b => by
          rcases lt_trichotomy a 0 with ha | ha | ha <;>
            rcases lt_trichotomy b 0 with hb | hb | hb
          all_goals
            simp [ha, hb, Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg,
              mul_neg_of_neg_of_pos, mul_neg_of_pos_of_neg]
        exact map_prod (⟨⟨Real.sign, Real.sign_one⟩, hmul⟩ : ℝ →* ℝ) d Finset.univ
      have h₂ : JoinedIn (invertibleMatrices m) (diagonal s) (diagonal d) := by
        have h := joinedIn_of_continuous (γ := fun t => diagonal fun i => (1 - t) * s i + t * d i)
          (Continuous.matrix_diagonal (by fun_prop)) fun t ht => by
            rw [det_diagonal]
            refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
            rcases lt_or_gt_of_ne (hd0 i) with hn | hp
            · have : s i = -1 := Real.sign_of_neg hn
              rw [this]
              refine ne_of_lt ?_
              rcases eq_or_lt_of_le ht.1 with h | h
              · subst h; norm_num
              · nlinarith [ht.2]
            · have : s i = 1 := Real.sign_of_pos hp
              rw [this]
              refine ne_of_gt ?_
              rcases eq_or_lt_of_le ht.1 with h | h
              · subst h; norm_num
              · nlinarith [ht.2]
        simpa using h
      change JoinedIn _ (diagonal (update 1 i₀ (Real.sign (diagonal d).det))) (diagonal d)
      rw [hsprod]
      exact h₁.trans h₂
    · intro t
      change JoinedIn _ (sg t.toMatrix) t.toMatrix
      rw [hsg1 _ (Or.inl t.det)]
      exact joinedIn_transvection t.hij t.c
    · intro B C hB hC ihB ihC
      have e : sg (B * C) = sg B * sg C := by
        simp only [hsg, diagonal_mul_diagonal, det_mul]
        congr 1
        funext i
        by_cases h : i = i₀
        · subst h
          rcases lt_or_gt_of_ne hB with hb | hb <;> rcases lt_or_gt_of_ne hC with hc | hc <;>
            simp [hb, hc, Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg,
              mul_neg_of_neg_of_pos, mul_neg_of_pos_of_neg]
        · simp [h]
      change JoinedIn _ (sg (B * C)) (B * C)
      rw [e]
      exact joinedIn_mul ihB ihC
  rwa [hsg1 A (Or.inr hA)] at key

end Paths

theorem exists_linearPath (A : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (hA : 0 < A.det) :
    ∃ γ : ℝ → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ), Continuous γ ∧ γ 0 = ContinuousLinearMap.id ℝ _ ∧
      γ 1 = A ∧ ∀ t, (γ t).det ≠ 0 := by
  set M := LinearMap.toMatrix' (A : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) with hM
  have hMdet : M.det = A.det := LinearMap.det_toMatrix' _
  obtain ⟨p, hp⟩ := joinedIn_one_of_det_pos (hMdet ▸ hA)
  set e : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Fin N → ℝ) (F' := Fin N → ℝ)).toLinearMap ∘ₗ
      (Matrix.toLin' (R := ℝ) (m := Fin N) (n := Fin N)).toLinearMap with he
  have hec : Continuous e := e.continuous_of_finiteDimensional
  have hedet : ∀ B, (e B).det = B.det := fun B => LinearMap.det_toLin' B
  refine ⟨fun t => e (p.extend t), hec.comp p.continuous_extend, ?_, ?_, fun t => ?_⟩
  · change e (p.extend 0) = _
    rw [p.extend_zero]
    refine ContinuousLinearMap.ext fun v => ?_
    change Matrix.toLin' (1 : Matrix (Fin N) (Fin N) ℝ) v = v
    rw [Matrix.toLin'_one]
    rfl
  · change e (p.extend 1) = _
    rw [p.extend_one]
    refine ContinuousLinearMap.ext fun v => ?_
    change Matrix.toLin' M v = A v
    rw [hM, Matrix.toLin'_toMatrix']
    rfl
  · rw [hedet]
    obtain ⟨s, hs⟩ : p.extend t ∈ range p := p.extend_range ▸ mem_range_self t
    rw [← hs]
    exact hp s

def clampUnit (t : ℝ) : ℝ := max 0 (min 1 t)

theorem continuous_clampUnit : Continuous clampUnit := by
  unfold clampUnit
  fun_prop

theorem clampUnit_zero : clampUnit 0 = 0 := by norm_num [clampUnit]

theorem clampUnit_one : clampUnit 1 = 1 := by norm_num [clampUnit]

theorem clampUnit_mem (t : ℝ) : clampUnit t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

abbrev Ambient (N : ℕ) :=
  (Fin N → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin N → ℝ), 𝓘(ℝ, Fin N → ℝ)⟯ (Fin N → ℝ)

def Isotopic (h : Ambient N) : Prop :=
  ∃ Φ : Datum.Motion N, (∀ y, Φ.toFun 0 y = y) ∧ ∀ y, Φ.toFun 1 y = h y

theorem Isotopic.trans {h h' : Ambient N} (H : Isotopic h) (H' : Isotopic h') :
    Isotopic (h.trans h') := by
  obtain ⟨Φ, h0, h1⟩ := H
  obtain ⟨Ψ, h0', h1'⟩ := H'
  refine ⟨⟨fun t y => Ψ.toFun t (Φ.toFun t y), fun t y => Φ.invFun t (Ψ.invFun t y),
    Ψ.continuous_toFun.comp (Φ.continuous_toFun.prodMk continuous_snd),
    Φ.continuous_invFun.comp (Ψ.continuous_invFun.prodMk continuous_snd),
    fun t y => by simp only [Ψ.left_inv, Φ.left_inv],
    fun t y => by simp only [Φ.right_inv, Ψ.right_inv]⟩, fun y => ?_, fun y => ?_⟩
  · change Ψ.toFun 0 (Φ.toFun 0 y) = y
    rw [h0, h0']
  · change Ψ.toFun 1 (Φ.toFun 1 y) = h' (h y)
    rw [h1, h1']

def translation (v : Fin N → ℝ) : Ambient N where
  toFun y := y + v
  invFun y := y - v
  left_inv y := add_sub_cancel_right y v
  right_inv y := sub_add_cancel y v
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

theorem isotopic_translation (v : Fin N → ℝ) : Isotopic (translation v) := by
  refine ⟨⟨fun t y => y + clampUnit t • v, fun t y => y - clampUnit t • v,
    continuous_fst.add ((continuous_clampUnit.comp continuous_snd).smul continuous_const),
    continuous_fst.sub ((continuous_clampUnit.comp continuous_snd).smul continuous_const),
    fun t y => add_sub_cancel_right _ _, fun t y => sub_add_cancel _ _⟩, fun y => ?_, fun y => ?_⟩
  · change y + clampUnit 0 • v = y
    rw [clampUnit_zero, zero_smul, add_zero]
  · change y + clampUnit 1 • v = y + v
    rw [clampUnit_one, one_smul]

def linearAmbient (A : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ)) : Ambient N :=
  A.toDiffeomorph

theorem isotopic_linearAmbient (A : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ))
    (hA : 0 < (A : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)).det) : Isotopic (linearAmbient A) := by
  obtain ⟨γ, hγ, h0, h1, hd⟩ := exists_linearPath _ hA
  have hu : ∀ t, IsUnit (γ t) := fun t => by
    have h : IsUnit (γ t : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hd t))
    obtain ⟨u, hu⟩ := h
    refine ⟨⟨γ t, LinearMap.toContinuousLinearMap (↑u⁻¹ : Module.End ℝ (Fin N → ℝ)), ?_, ?_⟩,
      rfl⟩
    · refine ContinuousLinearMap.ext fun v => ?_
      have h := DFunLike.congr_fun u.mul_inv v
      rw [hu] at h
      exact h
    · refine ContinuousLinearMap.ext fun v => ?_
      have h := DFunLike.congr_fun u.inv_mul v
      rw [hu] at h
      exact h
  have hinv : Continuous fun t => Ring.inverse (γ t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨u, hu'⟩ := hu t
    have h2 : ContinuousAt Ring.inverse (γ t) := hu' ▸ NormedRing.inverse_continuousAt u
    exact h2.comp hγ.continuousAt
  refine ⟨⟨fun t y => γ (clampUnit t) y, fun t y => Ring.inverse (γ (clampUnit t)) y,
    (hγ.comp (continuous_clampUnit.comp continuous_snd)).clm_apply continuous_fst,
    (hinv.comp (continuous_clampUnit.comp continuous_snd)).clm_apply continuous_fst,
    fun t y => ?_, fun t y => ?_⟩, fun y => ?_, fun y => ?_⟩
  · change (Ring.inverse (γ (clampUnit t)) * γ (clampUnit t)) y = y
    rw [Ring.inverse_mul_cancel _ (hu _)]
    rfl
  · change (γ (clampUnit t) * Ring.inverse (γ (clampUnit t))) y = y
    rw [Ring.mul_inverse_cancel _ (hu _)]
    rfl
  · change γ (clampUnit 0) y = y
    rw [clampUnit_zero, h0]
    rfl
  · change γ (clampUnit 1) y = A y
    rw [clampUnit_one, h1]
    rfl

theorem exists_bump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] :
    ∃ (χ : E → ℝ) (C : ℝ≥0), ContDiff ℝ ∞ χ ∧ LipschitzWith C χ ∧ (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, ‖y‖ ≤ 1 / 2 → χ y = 1) ∧ ∀ y, 1 ≤ ‖y‖ → χ y = 0 := by
  set χ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩ with hχ
  have hc : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hc.continuous_fderiv (by simp))
  refine ⟨χ, C.toNNReal, hc, ?_, fun y => ⟨χ.nonneg, χ.le_one⟩, fun y hy => ?_, fun y hy => ?_⟩
  · refine lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable (by simp)) fun y => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hC y).trans (Real.le_coe_toNNReal C)
  · exact χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hy)
  · refine χ.zero_of_le_dist ?_
    rwa [dist_zero_right]

theorem exists_isotopic_perturbation (f : (Fin N → ℝ) → (Fin N → ℝ)) (hf : ContDiff ℝ ∞ f)
    (hl : LipschitzWith (1 / 2) f) :
    ∃ h : Ambient N, Isotopic h ∧ ∀ y, h.symm y = y + f y := by
  have hdist : ∀ a b, ‖f a - f b‖ ≤ 1 / 2 * ‖a - b‖ := fun a b => by
    have h := hl.norm_sub_le a b
    simpa using h
  set ψ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) := fun t y => y + clampUnit t • f y with hψ
  have hcl : ∀ t, ‖clampUnit t‖ ≤ 1 := fun t => by
    rw [Real.norm_of_nonneg (clampUnit_mem t).1]
    exact (clampUnit_mem t).2
  have hsmall : ∀ t a b, ‖clampUnit t • f a - clampUnit t • f b‖ ≤ 1 / 2 * ‖a - b‖ :=
    fun t a b => by
    rw [← smul_sub, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hcl t)).trans (hdist a b)
  have hsurj : ∀ t w, ∃ y, ψ t y = w := by
    intro t w
    have hc : ContractingWith (1 / 2) fun y => w - clampUnit t • f y := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, show w - clampUnit t • f a - (w - clampUnit t • f b) =
        clampUnit t • f b - clampUnit t • f a by abel, norm_sub_rev]
      simpa using hsmall t a b
    refine ⟨hc.fixedPoint _, ?_⟩
    have h := hc.fixedPoint_isFixedPt
    change w - clampUnit t • f (hc.fixedPoint _) = hc.fixedPoint _ at h
    change hc.fixedPoint _ + clampUnit t • f (hc.fixedPoint _) = w
    exact (sub_eq_iff_eq_add.mp h).symm
  choose φ hφ using hsurj
  have hest : ∀ t a b, ‖a - b‖ ≤ 2 * ‖ψ t a - ψ t b‖ := by
    intro t a b
    have h : a - b = (ψ t a - ψ t b) - (clampUnit t • f a - clampUnit t • f b) := by
      simp only [hψ]
      abel
    have h' := norm_sub_le (ψ t a - ψ t b) (clampUnit t • f a - clampUnit t • f b)
    rw [← h] at h'
    linarith [hsmall t a b]
  have hinj : ∀ t, Injective (ψ t) := fun t a b h => by
    have := hest t a b
    rw [h, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hleft : ∀ t y, φ t (ψ t y) = y := fun t y => hinj t (hφ t _)
  have hcψ : Continuous fun p : (Fin N → ℝ) × ℝ => ψ p.2 p.1 :=
    continuous_fst.add ((continuous_clampUnit.comp continuous_snd).smul
      (hf.continuous.comp continuous_fst))
  have hcφ : Continuous fun p : (Fin N → ℝ) × ℝ => φ p.2 p.1 := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ q : (Fin N → ℝ) × ℝ, ‖φ q.2 q.1 - φ p.2 p.1‖ ≤
        2 * (‖q.1 - p.1‖ + |clampUnit p.2 - clampUnit q.2| * ‖f (φ p.2 p.1)‖) := by
      intro q
      refine (hest q.2 _ _).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
      have e : ψ q.2 (φ q.2 q.1) - ψ q.2 (φ p.2 p.1) =
          (q.1 - p.1) + (clampUnit p.2 - clampUnit q.2) • f (φ p.2 p.1) := by
        have h1 := hφ q.2 q.1
        have h2 := hφ p.2 p.1
        rw [h1]
        conv_rhs => arg 1; arg 2; rw [← h2]
        simp only [hψ, sub_smul]
        abel
      rw [e, ← Real.norm_eq_abs, ← norm_smul]
      exact norm_add_le _ _
    refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
    have h0 : Continuous fun q : (Fin N → ℝ) × ℝ =>
        2 * (‖q.1 - p.1‖ + |clampUnit p.2 - clampUnit q.2| * ‖f (φ p.2 p.1)‖) := by
      have := continuous_clampUnit
      fun_prop
    have h := h0.tendsto p
    simpa using h
  have hψ1 : ∀ y, ψ 1 y = y + f y := fun y => by simp only [hψ, clampUnit_one, one_smul]
  have hsm : ContDiff ℝ ∞ (ψ 1) := by
    rw [show ψ 1 = fun y => y + f y from funext hψ1]
    exact contDiff_id.add hf
  let H : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) :=
    { toFun := φ 1
      invFun := ψ 1
      left_inv := hφ 1
      right_inv := hleft 1
      continuous_toFun := hcφ.comp (continuous_id.prodMk continuous_const)
      continuous_invFun := hsm.continuous }
  have hder : ∀ y, ∃ e : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ),
      HasFDerivAt (ψ 1) (e : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) y := by
    intro y
    set D := fderiv ℝ (ψ 1) y with hD
    have hDf : ‖fderiv ℝ f y‖ ≤ 1 / 2 := by
      have h := norm_fderiv_le_of_lipschitz ℝ hl (x₀ := y)
      simpa using h
    have hDe : D = ContinuousLinearMap.id ℝ _ + fderiv ℝ f y := by
      rw [hD, show ψ 1 = fun y => y + f y from funext hψ1]
      exact ((hasFDerivAt_id y).add (hf.differentiable (by simp) y).hasFDerivAt).fderiv
    have hDi : Injective D := by
      refine (injective_iff_map_eq_zero D).mpr fun v hv => ?_
      rw [hDe] at hv
      have h : v = -(fderiv ℝ f y v) := eq_neg_of_add_eq_zero_left hv
      have h' : ‖v‖ ≤ 1 / 2 * ‖v‖ := by
        conv_lhs => rw [h, norm_neg]
        exact (fderiv ℝ f y).le_of_opNorm_le hDf v
      exact norm_le_zero_iff.mp (by linarith [norm_nonneg v])
    let l := LinearEquiv.ofInjectiveEndo D.toLinearMap hDi
    refine ⟨l.toContinuousLinearEquiv, ?_⟩
    have e : (l.toContinuousLinearEquiv : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) = D :=
      ContinuousLinearMap.ext fun v => rfl
    rw [e]
    exact (hsm.differentiable (by simp) y).hasFDerivAt
  have hsmi : ContDiff ℝ ∞ (φ 1) := by
    refine contDiff_iff_contDiffAt.mpr fun w => ?_
    choose e he using hder
    exact (H.symm.contDiff_symm (f₀' := e) he hsm).contDiffAt
  refine ⟨⟨H.toEquiv, hsmi.contMDiff, hsm.contMDiff⟩, ⟨⟨φ, ψ, hcφ, hcψ, ?_, ?_⟩, ?_, fun _ => rfl⟩,
    fun y => hψ1 y⟩
  · exact fun t w => hφ t w
  · exact hleft
  · intro y
    refine hinj 0 ((hφ 0 y).trans ?_)
    simp only [hψ, clampUnit_zero, zero_smul, add_zero]

theorem exists_isotopic_linearize (g : (Fin N → ℝ) → (Fin N → ℝ)) (U : Set (Fin N → ℝ))
    (hU : IsOpen U) (h0U : (0 : Fin N → ℝ) ∈ U) (hg : ContDiffOn ℝ ∞ g U) (h0 : g 0 = 0)
    (hd : HasFDerivAt g (ContinuousLinearMap.id ℝ (Fin N → ℝ)) 0) :
    ∃ h : Ambient N, Isotopic h ∧ ∃ r > 0, ∀ y, ‖y‖ < r → h (g y) = y := by
  obtain ⟨χ, C, hχs, hχl, hχ, hχ1, hχ0⟩ := exists_bump (Fin N → ℝ)
  set e : (Fin N → ℝ) → (Fin N → ℝ) := fun y => g y - y with he
  set ε : ℝ≥0 := (2 * (C + 1))⁻¹ with hε
  have hεpos : 0 < ε := by positivity
  have hes : ContDiffOn ℝ ∞ e U := hg.sub contDiff_id.contDiffOn
  have he0 : e 0 = 0 := by simp [he, h0]
  have hsd : HasStrictFDerivAt e (0 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) 0 := by
    have h1 : HasFDerivAt e (0 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) 0 := by
      have h := hd.sub (hasFDerivAt_id 0)
      rwa [sub_self] at h
    exact (hes.contDiffAt (hU.mem_nhds h0U)).hasStrictFDerivAt' h1 (by simp)
  have hab := hsd.approximates_deriv_on_nhds (c := ε) (Or.inr hεpos)
  obtain ⟨t, ht, hat⟩ := hab
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem ht (hU.mem_nhds h0U))
  have hlip : ∀ a ∈ closedBall (0 : Fin N → ℝ) r, ∀ b ∈ closedBall (0 : Fin N → ℝ) r,
      ‖e a - e b‖ ≤ ε * ‖a - b‖ := fun a ha b hb => by
    have h := hat a (hrt ha).1 b (hrt hb).1
    simpa using h
  have hbd : ∀ a ∈ closedBall (0 : Fin N → ℝ) r, ‖e a‖ ≤ ε * r := fun a ha => by
    have h := hlip a ha 0 (mem_closedBall_self hr.le)
    rw [he0, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp ha) ε.2)
  set χr : (Fin N → ℝ) → ℝ := fun y => χ (r⁻¹ • y) with hχr
  set f : (Fin N → ℝ) → (Fin N → ℝ) := fun y => χr y • e y with hf
  have hχr0 : ∀ y, r ≤ ‖y‖ → χr y = 0 := fun y hy => by
    refine hχ0 _ ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, le_inv_mul_iff₀ hr, mul_one]
    exact hy
  have hfout : ∀ y, r ≤ ‖y‖ → f y = 0 := fun y hy => by simp only [hf, hχr0 y hy, zero_smul]
  have hχrl : ∀ a b, ‖χr a - χr b‖ ≤ C * r⁻¹ * ‖a - b‖ := fun a b => by
    have h := hχl.norm_sub_le (r⁻¹ • a) (r⁻¹ • b)
    rw [← smul_sub, norm_smul r⁻¹, norm_inv, Real.norm_of_nonneg hr.le, ← mul_assoc] at h
    exact h
  have hεC : (ε : ℝ) * (C + 1) = 1 / 2 := by
    have h : (ε : ℝ) = (2 * ((C : ℝ) + 1))⁻¹ := by
      rw [hε]
      push_cast
      ring
    have hC : (C : ℝ) + 1 ≠ 0 := by positivity
    rw [h]
    field_simp
  have key : ∀ a ∈ closedBall (0 : Fin N → ℝ) r, ∀ b, ‖f a - f b‖ ≤ 1 / 2 * ‖a - b‖ := by
    intro a ha b
    have hχa : ‖χr b‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hχ _).1]
      exact (hχ _).2
    have hsplit : f a - f b = (χr a - χr b) • e a + χr b • (e a - e b) := by
      simp only [hf, sub_smul, smul_sub]
      abel
    by_cases hb : b ∈ closedBall (0 : Fin N → ℝ) r
    · rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have h1 : ‖χr a - χr b‖ * ‖e a‖ ≤ (C * r⁻¹ * ‖a - b‖) * (ε * r) :=
        mul_le_mul (hχrl a b) (hbd a ha) (norm_nonneg _) (by positivity)
      have h2 : ‖χr b‖ * ‖e a - e b‖ ≤ 1 * (ε * ‖a - b‖) :=
        mul_le_mul hχa (hlip a ha b hb) (norm_nonneg _) zero_le_one
      have h3 : (C * r⁻¹ * ‖a - b‖) * (ε * r) = ε * C * ‖a - b‖ := by
        field_simp
      have h4 : (ε : ℝ) * C * ‖a - b‖ + 1 * (ε * ‖a - b‖) = ε * (C + 1) * ‖a - b‖ := by ring
      rw [h3] at h1
      exact (add_le_add h1 h2).trans (by rw [h4, hεC])
    · have hb' : r ≤ ‖b‖ := by
        rw [mem_closedBall_zero_iff, not_le] at hb
        exact hb.le
      have e1 : f a - f b = (χr a - χr b) • e a := by
        rw [hsplit, hχr0 b hb', zero_smul, add_zero]
      rw [e1, norm_smul]
      have h1 : ‖χr a - χr b‖ * ‖e a‖ ≤ (C * r⁻¹ * ‖a - b‖) * (ε * r) :=
        mul_le_mul (hχrl a b) (hbd a ha) (norm_nonneg _) (by positivity)
      have h3 : (C * r⁻¹ * ‖a - b‖) * (ε * r) = ε * C * ‖a - b‖ := by
        field_simp
      refine h1.trans (h3 ▸ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← hεC]
      exact mul_le_mul_of_nonneg_left (by linarith) ε.2
  have hfl : LipschitzWith (1 / 2) f := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h12 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [h12]
    by_cases ha : a ∈ closedBall (0 : Fin N → ℝ) r
    · exact key a ha b
    by_cases hb : b ∈ closedBall (0 : Fin N → ℝ) r
    · rw [norm_sub_rev, norm_sub_rev a]
      exact key b hb a
    rw [mem_closedBall_zero_iff, not_le] at ha hb
    rw [hfout a ha.le, hfout b hb.le, sub_self, norm_zero]
    positivity
  have hfs : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    have hχrs : ContDiff ℝ ∞ χr := hχs.comp (contDiff_id.const_smul r⁻¹)
    by_cases hy : y ∈ U
    · exact hχrs.contDiffAt.smul (hes.contDiffAt (hU.mem_nhds hy))
    have hyr : r < ‖y‖ := by
      refine lt_of_not_ge fun c => hy (hrt (mem_closedBall_zero_iff.mpr c)).2
    have h : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hyr] with z hz
      exact hfout z (le_of_lt hz)
    exact contDiffAt_const.congr_of_eventuallyEq h
  obtain ⟨h, hh, hsymm⟩ := exists_isotopic_perturbation f hfs hfl
  refine ⟨h, hh, r / 2, by positivity, fun y hy => ?_⟩
  have h1 : χr y = 1 := by
    refine hχ1 _ ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    linarith
  have h2 : h.symm y = g y := by
    rw [hsymm]
    simp only [hf, h1, one_smul, he]
    abel
  rw [← h2]
  exact h.apply_symm_apply y

end Novikov.HomotopySphere.Framed
