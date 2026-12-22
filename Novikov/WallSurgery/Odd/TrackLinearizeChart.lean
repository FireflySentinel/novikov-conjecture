module

public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Odd.FingerChart
public import Novikov.WallSurgery.Odd.FingerExist
public import Novikov.WallSurgery.Odd.FingerStraightSetup
public import Novikov.StableHomeomorphism.End.Cut.Level
public import Novikov.StableSmoothing.RadialCompression

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

theorem exists_sheetChart {k : ℕ} (x : HandleSphere (k + 1)) :
    ∃ α : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1), α 0 = x ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ α ∧ Injective α ∧
      ∀ u, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) α u) := by
  obtain ⟨b, y, rfl⟩ := exists_capSphere_eq x
  have htr : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin k) => y + u :=
    contDiff_const.add contDiff_id
  have hs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞
      (fun u => capSphere' (d := k) b (y + u)) :=
    (contMDiff_capSphere' b).comp htr.contMDiff
  refine ⟨fun u => capSphere' b (y + u), congrArg (capSphere' b) (add_zero y), hs,
    (capSphere_injective b).comp (add_right_injective y), fun u => ?_⟩
  set α : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1) :=
    fun u => capSphere' (d := k) b (y + u) with hα
  set inv : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin k) :=
    fun p => (capCoord (d := k) (m := k) b p).1 - y with hinv
  have hmem : capPar (d := k) (m := k) b (y + u, 0) ∈ capDomain b := capPar_mem_capDomain b _
  have h₁ : MDifferentiableAt (tubeModel (k + 1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) inv
      (α u, 0) := by
    have h : ContMDiffAt (tubeModel (k + 1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) ×
        EuclideanSpace ℝ (Fin (k + 1))) ∞ (capCoord (d := k) (m := k) b) (α u, 0) :=
      (contMDiffOn_capCoord b).contMDiffAt ((isOpen_capDomain b).mem_nhds hmem)
    have h' := (contDiff_fst.sub contDiff_const :
      ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) =>
        q.1 - y).contMDiff.contMDiffAt.comp _ h
    exact h'.mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (tubeModel (k + 1) k)
      (fun u => (α u, (0 : EuclideanSpace ℝ (Fin (k + 1))))) u :=
    (hs.mdifferentiable (by simp) u).prodMk mdifferentiableAt_const
  have e : inv ∘ (fun u => (α u, 0)) = id := by
    funext v
    have h := congrArg Prod.fst (capCoord_capPar (d := k) (m := k) b (y + v, 0))
    change (capCoord b (capPar b (y + v, 0))).1 - y = v
    rw [h, add_sub_cancel_left]
  have hc := mfderiv_comp u h₁ h₂
  rw [e, mfderiv_id] at hc
  have h3 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (tubeModel (k + 1) k)
      (fun u => (α u, (0 : EuclideanSpace ℝ (Fin (k + 1))))) u =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) α u).prod 0 := by
    have h := (hs.mdifferentiable (by simp) u).hasMFDerivAt.prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))) (0 : EuclideanSpace ℝ (Fin (k + 1))) u)
    exact h.mfderiv
  have hinj : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) α u) := by
    intro v w hvw
    have h : ∀ z, mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) inv (α u, 0)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (tubeModel (k + 1) k)
          (fun u => (α u, (0 : EuclideanSpace ℝ (Fin (k + 1))))) u z) = z := fun z =>
      (DFunLike.congr_fun hc z).symm
    rw [← h v, ← h w, h3]
    exact congrArg (fun q => mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) inv
      (α u, 0) (q, 0)) hvw
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin k)) =
      finrank ℝ (EuclideanSpace ℝ (Fin (k + 1 - 1))) := by simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (show EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) α u).toLinearMap)).1 hinj⟩

theorem bijective_mfderiv_comp {E E' E'' H H' H'' X X' X'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I₁ : ModelWithCorners ℝ E H} {I₂ : ModelWithCorners ℝ E' H'}
    {I₃ : ModelWithCorners ℝ E'' H''} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace X']
    [ChartedSpace H' X'] [TopologicalSpace X''] [ChartedSpace H'' X''] {g : X' → X''} {f : X → X'}
    {x : X} (hg : MDifferentiableAt I₂ I₃ g (f x)) (hf : MDifferentiableAt I₁ I₂ f x)
    (hgb : Bijective (mfderiv I₂ I₃ g (f x))) (hfb : Bijective (mfderiv I₁ I₂ f x)) :
    Bijective (mfderiv I₁ I₃ (fun y => g (f y)) x) := by
  have h := (hg.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv
  rw [show (fun y => g (f y)) = g ∘ f from rfl, h]
  exact hgb.comp hfb

theorem exists_fingerCompression (k : ℕ) :
    ∃ (ν : FingerSpace k → FingerSpace k) (M : ℝ), (∀ w, ‖w‖ ≤ 20 → ν w = w) ∧
      (∀ w, ‖ν w‖ ≤ M) ∧ Injective ν ∧ ContDiff ℝ ∞ ν ∧ ∀ w, Injective (fderiv ℝ ν w) := by
  set n := finrank ℝ (FingerSpace k) with hn
  let L : FingerSpace k ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun])
  set Li : (Fin n → ℝ) →L[ℝ] FingerSpace k := (L.symm : (Fin n → ℝ) →L[ℝ] FingerSpace k) with hLi
  set C : ℝ := √n * (‖(L : FingerSpace k →L[ℝ] (Fin n → ℝ))‖ * 20) with hC
  have hC0 : 0 ≤ C := by positivity
  set R : ℝ := 2 * C + 1 with hR
  have hR0 : 0 < R := by positivity
  have hsq : ∀ v : Fin n → ℝ, √(Novikov.StableSmoothing.squareNorm v) ≤ √n * ‖v‖ := by
    intro v
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg n)]
    refine Real.sqrt_le_sqrt ?_
    have h : ∀ i ∈ (Finset.univ : Finset (Fin n)), v i ^ 2 ≤ ‖v‖ ^ 2 := fun i _ => by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    have h' := Finset.sum_le_card_nsmul _ _ _ h
    rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
  have hcs : ContDiff ℝ ∞ (Novikov.StableSmoothing.compress (d := n) R) :=
    contDiffOn_univ.1 (Novikov.StableSmoothing.contDiff_compress (r := fun _ => R) (v := id)
      contDiffOn_const (fun _ _ => hR0) contDiffOn_id)
  set O : Set (Fin n → ℝ) :=
    {v | √(Novikov.StableSmoothing.squareNorm v) < R * Novikov.StableSmoothing.profileBound}
    with hO
  have hOo : IsOpen O :=
    isOpen_lt (Novikov.StableSmoothing.contDiff_squareNorm.continuous.sqrt) continuous_const
  have hes : ContDiffOn ℝ ∞ (Novikov.StableSmoothing.expand (d := n) R) O :=
    Novikov.StableSmoothing.contDiffOn_expand (r := fun _ => R) (w := id) hOo contDiffOn_const
      (fun _ _ => hR0) contDiffOn_id fun _ h => h
  set ν : FingerSpace k → FingerSpace k :=
    fun w => Li (Novikov.StableSmoothing.compress R (L w)) with hν
  have hνs : ContDiff ℝ ∞ ν := Li.contDiff.comp (hcs.comp L.contDiff)
  set ei : FingerSpace k → FingerSpace k :=
    fun w => Li (Novikov.StableSmoothing.expand R (L w)) with hei
  have hinv : ∀ w, ei (ν w) = w := by
    intro w
    change L.symm (Novikov.StableSmoothing.expand R
      (L (L.symm (Novikov.StableSmoothing.compress R (L w))))) = w
    rw [L.apply_symm_apply, Novikov.StableSmoothing.expand_compress hR0, L.symm_apply_apply]
  refine ⟨ν, ‖Li‖ * R, fun w hw => ?_, fun w => ?_, LeftInverse.injective hinv, hνs,
    fun w => ?_⟩
  · have h : √(Novikov.StableSmoothing.squareNorm (L w)) < R / 2 := by
      have h₁ : ‖L w‖ ≤ ‖(L : FingerSpace k →L[ℝ] (Fin n → ℝ))‖ * 20 :=
        ((L : FingerSpace k →L[ℝ] (Fin n → ℝ)).le_opNorm w).trans
          (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      have h₂ := (hsq (L w)).trans (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _))
      rw [← hC] at h₂
      rw [hR]
      linarith
    change L.symm (Novikov.StableSmoothing.compress R (L w)) = w
    rw [Novikov.StableSmoothing.compress_of_small hR0 h, L.symm_apply_apply]
  · refine (Li.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (Novikov.StableSmoothing.norm_le_sqrt_squareNorm _).trans
      ((Novikov.StableSmoothing.sqrt_squareNorm_compress_lt hR0 (L w)).le.trans ?_)
    exact mul_le_of_le_one_right hR0.le Novikov.StableSmoothing.profileBound_le_one
  · have hmem : L (ν w) ∈ O := by
      change √(Novikov.StableSmoothing.squareNorm
        (L (L.symm (Novikov.StableSmoothing.compress R (L w))))) < _
      rw [L.apply_symm_apply]
      exact Novikov.StableSmoothing.sqrt_squareNorm_compress_lt hR0 (L w)
    have hed : DifferentiableAt ℝ ei (ν w) := by
      have h := (hes.contDiffAt (hOo.mem_nhds hmem)).differentiableAt (by simp)
      exact Li.differentiableAt.comp _ (h.comp _ L.differentiableAt)
    have h := fderiv_comp w hed (hνs.differentiable (by simp) w)
    rw [show ei ∘ ν = id from funext hinv, fderiv_id] at h
    intro a b hab
    have e : ∀ z, fderiv ℝ ei (ν w) (fderiv ℝ ν w z) = z := fun z =>
      (DFunLike.congr_fun h z).symm
    rw [← e a, ← e b, hab]

universe u

variable {k : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (Fin (2 * k + 1) → ℝ) N]
  [IsManifold 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ N]

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

theorem exists_crossingChart {T : F₂ × F₁ → N} {Z : ℝ × F₂ → N}
    (hT : ContMDiff 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ T)
    (hTd : Bijective (mfderiv 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) T 0))
    (hZ : ContMDiff 𝓘(ℝ, ℝ × F₂) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Z) (h0 : Z 0 = T 0)
    (htr : ∀ (h : ℝ × F₂) (du : F₂),
      (show Fin (2 * k + 1) → ℝ from
        mfderiv 𝓘(ℝ, ℝ × F₂) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) Z 0 h) =
      (show Fin (2 * k + 1) → ℝ from
        mfderiv 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) T 0 (du, 0)) → h = 0) :
    ∃ (ρ : ℝ) (Θ : FingerSpace k → N), 0 < ρ ∧
      ContMDiffOn 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Θ (ball 0 ρ) ∧
      InjOn Θ (ball 0 ρ) ∧
      (∀ w ∈ ball (0 : FingerSpace k) ρ,
        Bijective (mfderiv 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) Θ w)) ∧
      (∀ u, Θ (u, 0, 0) = T (u, 0)) ∧
      ∀ y v, (0, y, v) ∈ ball (0 : FingerSpace k) ρ → Θ (0, y, v) = Z (y, v) := by
  have hdimT : finrank ℝ (F₂ × F₁) = finrank ℝ (Fin (2 * k + 1) → ℝ) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_fin_fun]
    omega
  let A : (F₂ × F₁) ≃L[ℝ] (Fin (2 * k + 1) → ℝ) :=
    (LinearEquiv.ofBijective (show F₂ × F₁ →L[ℝ] (Fin (2 * k + 1) → ℝ) from
      mfderiv 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) T 0).toLinearMap hTd).toContinuousLinearEquiv
  have hTl : IsLocalDiffeomorphAt 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ T 0 :=
    Novikov.EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt isOpen_univ hT.contMDiffOn
      (mem_univ _) A (hT.mdifferentiable (by simp) 0).hasMFDerivAt
  set Ψ := hTl.localInverse with hΨ
  have hmem : T 0 ∈ Ψ.source := hTl.localInverse_mem_source
  have hΨ0 : Ψ (T 0) = 0 := hTl.localInverse_left_inv hTl.localInverse_mem_target
  have hTΨ : ∀ y ∈ Ψ.source, T (Ψ y) = y := fun y hy => hTl.localInverse_right_inv hy
  set G : ℝ × F₂ → F₂ × F₁ := fun q => Ψ (Z q) with hG
  have hG0 : G 0 = 0 := by
    change Ψ (Z 0) = 0
    rw [h0, hΨ0]
  set W : Set (ℝ × F₂) := Z ⁻¹' Ψ.source with hW
  have hWo : IsOpen W := Ψ.open_source.preimage hZ.continuous
  have hW0 : (0 : ℝ × F₂) ∈ W := by
    change Z 0 ∈ Ψ.source
    rw [h0]
    exact hmem
  have hGs : ContDiffOn ℝ ∞ G W := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact Ψ.contMDiffOn_toFun.comp hZ.contMDiffOn fun q hq => hq
  have hGd : DifferentiableAt ℝ G 0 :=
    (hGs.contDiffAt (hWo.mem_nhds hW0)).differentiableAt (by simp)
  set D : ℝ × F₂ →L[ℝ] F₂ × F₁ := fderiv ℝ G 0 with hD
  have hDZ : ∀ h : ℝ × F₂, (show Fin (2 * k + 1) → ℝ from
      mfderiv 𝓘(ℝ, ℝ × F₂) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) Z 0 h) =
      (show Fin (2 * k + 1) → ℝ from
        mfderiv 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) T 0 (D h)) := by
    have e : Z =ᶠ[𝓝 0] T ∘ G := by
      filter_upwards [hWo.mem_nhds hW0] with q hq
      exact (hTΨ _ hq).symm
    have hGm : HasMFDerivAt 𝓘(ℝ, ℝ × F₂) 𝓘(ℝ, F₂ × F₁) G 0 D :=
      hGd.hasFDerivAt.hasMFDerivAt
    have hTm : HasMFDerivAt 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) T (G 0)
        (mfderiv 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) T 0) := by
      rw [hG0]
      exact (hT.mdifferentiable (by simp) 0).hasMFDerivAt
    have h := (hTm.comp 0 hGm).congr_of_eventuallyEq e
    intro q
    rw [h.mfderiv]
    rfl
  set P : FingerSpace k → F₂ × F₁ := fun w => (w.1 + (G w.2).1, (G w.2).2) with hP
  set O : Set (FingerSpace k) := Prod.snd ⁻¹' W with hO
  have hOo : IsOpen O := hWo.preimage continuous_snd
  have hO0 : (0 : FingerSpace k) ∈ O := hW0
  have hPs : ContDiffOn ℝ ∞ P O := by
    have h : ContDiffOn ℝ ∞ (fun w : FingerSpace k => G w.2) O :=
      hGs.comp contDiff_snd.contDiffOn fun w hw => hw
    exact (contDiff_fst.contDiffOn.add h.fst).prodMk h.snd
  have hP0 : P 0 = 0 := by
    change (0 + (G 0).1, (G 0).2) = 0
    rw [hG0]
    exact Prod.ext (add_zero 0) rfl
  set Θ : FingerSpace k → N := T ∘ P with hΘ
  have hΘs : ContMDiffOn 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Θ O :=
    hT.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.2 hPs)
  have hPd : HasFDerivAt P
      ((ContinuousLinearMap.fst ℝ F₂ (ℝ × F₂) +
        (ContinuousLinearMap.fst ℝ F₂ F₁).comp
          (D.comp (ContinuousLinearMap.snd ℝ F₂ (ℝ × F₂)))).prod
        ((ContinuousLinearMap.snd ℝ F₂ F₁).comp
          (D.comp (ContinuousLinearMap.snd ℝ F₂ (ℝ × F₂))))) 0 := by
    have h : HasFDerivAt (fun w : FingerSpace k => G w.2)
        (D.comp (ContinuousLinearMap.snd ℝ F₂ (ℝ × F₂))) 0 :=
      (show HasFDerivAt G D (0 : FingerSpace k).2 from hGd.hasFDerivAt).comp 0 hasFDerivAt_snd
    exact (hasFDerivAt_fst.add h.fst).prodMk h.snd
  have hPinj : Injective (fderiv ℝ P 0) := by
    rw [hPd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
    have h₁ : h.1 + (D h.2).1 = 0 := congrArg Prod.fst hh
    have h₂ : (D h.2).2 = 0 := congrArg Prod.snd hh
    have e : D h.2 = ((D h.2).1, 0) := Prod.ext rfl h₂
    have h₃ : h.2 = 0 := htr h.2 (D h.2).1 (by rw [hDZ, ← e])
    rw [h₃, map_zero] at h₁
    exact Prod.ext (by simpa using h₁) h₃
  have hdim : finrank ℝ (FingerSpace k) = finrank ℝ (F₂ × F₁) := by
    rw [finrank_prod, finrank_prod, finrank_prod, finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  have hPm : HasMFDerivAt 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, F₂ × F₁) P 0 (fderiv ℝ P 0) :=
    hPd.differentiableAt.hasFDerivAt.hasMFDerivAt
  have hTm : HasMFDerivAt 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) T (P 0)
      (mfderiv 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) T 0) := by
    rw [hP0]
    exact (hT.mdifferentiable (by simp) 0).hasMFDerivAt
  have hΘm := hTm.comp 0 hPm
  have hPb : Bijective (fderiv ℝ P 0) :=
    ⟨hPinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (fderiv ℝ P 0).toLinearMap)).1 hPinj⟩
  have hΘb : Bijective (mfderiv 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) Θ 0) := by
    rw [hΘm.mfderiv]
    exact hTd.comp hPb
  let B : FingerSpace k ≃L[ℝ] (Fin (2 * k + 1) → ℝ) :=
    (LinearEquiv.ofBijective (show FingerSpace k →L[ℝ] (Fin (2 * k + 1) → ℝ) from
      mfderiv 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) Θ 0).toLinearMap
      hΘb).toContinuousLinearEquiv
  have hΘl : IsLocalDiffeomorphAt 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Θ 0 :=
    Novikov.EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt hOo hΘs hO0 B
      hΘm.mdifferentiableAt.hasMFDerivAt
  obtain ⟨Φ, hΦ0, hΦ⟩ : ∃ Φ : PartialDiffeomorph 𝓘(ℝ, FingerSpace k)
      𝓘(ℝ, Fin (2 * k + 1) → ℝ) (FingerSpace k) N ∞, (0 : FingerSpace k) ∈ Φ.source ∧
      EqOn Θ Φ Φ.source := by
    refine ⟨hΘl.localInverse.symm, hΘl.localInverse_mem_target, fun w hw => ?_⟩
    have h := hΘl.localInverse_right_inv (hΘl.localInverse.toPartialEquiv.map_target hw)
    have e : hΘl.localInverse (hΘl.localInverse.symm w) = w :=
      hΘl.localInverse.toPartialEquiv.right_inv hw
    exact (congrArg Θ e).symm.trans h
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (Φ.open_source.inter hOo) 0 ⟨hΦ0, hO0⟩
  refine ⟨ρ, Θ, hρ, hΘs.mono fun w hw => (hball hw).2, fun a ha b hb hab => ?_,
    fun w hw => ?_, fun u => ?_, fun y v hw => ?_⟩
  · rw [hΦ (hball ha).1, hΦ (hball hb).1] at hab
    exact Φ.toPartialEquiv.injOn (hball ha).1 (hball hb).1 hab
  · have e : Θ =ᶠ[𝓝 w] Φ := by
      filter_upwards [Φ.open_source.mem_nhds (hball hw).1] with z hz
      exact hΦ hz
    rw [e.mfderiv_eq]
    exact (Φ.isLocalDiffeomorphAt _ _ _ (hball hw).1
      |>.mfderivToContinuousLinearEquiv (by simp)).bijective
  · change T (u + (G 0).1, (G 0).2) = T (u, 0)
    rw [hG0]
    change T (u + 0, 0) = T (u, 0)
    rw [add_zero]
  · have hq : (y, v) ∈ W := (hball hw).2
    change T (0 + (G (y, v)).1, (G (y, v)).2) = Z (y, v)
    rw [zero_add]
    exact hTΨ _ hq

end Novikov.WallSurgery.Odd
