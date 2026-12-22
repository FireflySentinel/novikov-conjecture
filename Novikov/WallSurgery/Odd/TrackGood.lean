module

public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.SmoothCobordism.Whitney.Ambient

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.SmoothCobordism.Whitney (Ambient)

section

variable {k n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Fin n → ℝ) N]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N] (A : Ambient (Fin n → ℝ) N)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "S₁" => HandleSphere (k + 1)

local notation "T₁" => Normal.tubeModel (k + 1) k

local notation "V" => Fin n → ℝ

theorem contMDiffAt_retractPair {q : F₁ × F₁} (hq : q.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, F₁ × F₁) T₁ ∞ (fun q : F₁ × F₁ => (sphereRetract k q.1, q.2)) q := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact ((contMDiffAt_sphereRetract hq).comp q contMDiffAt_fst).prodMk contMDiffAt_snd

omit [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N] in
theorem contDiffAt_tubeData {h : S₁ × F₁ → N} (hh : ContMDiff T₁ 𝓘(ℝ, V) ∞ h) {q : F₁ × F₁}
    (hq : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : F₁ × F₁ => A.e (h (sphereRetract k q.1, q.2))) q :=
  contMDiffAt_iff_contDiffAt.1
    (((A.contMDiff.comp hh) _).comp q (contMDiffAt_retractPair hq))

omit [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N] in
theorem injective_tubeData {h : S₁ × F₁ → N} (hh : ContMDiff T₁ 𝓘(ℝ, V) ∞ h)
    (hi : ∀ p, Injective (mfderiv T₁ 𝓘(ℝ, V) h p))
    (hΦ : ∀ x, DifferentiableAt ℝ (fun w => A.e (A.retract w)) (A.e x)) {q : F₁ × F₁}
    (hq : ‖q.1‖ = 1) :
    Injective (((fderiv ℝ (fun w => A.e (A.retract w))
        (A.e (h (sphereRetract k q.1, q.2)))).comp
      (fderiv ℝ (fun q : F₁ × F₁ => A.e (h (sphereRetract k q.1, q.2))) q)).prod
      ((innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ F₁ F₁))) := by
  have hq0 : q.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hq]; exact one_ne_zero)
  set R : F₁ × F₁ → S₁ × F₁ := fun q => (sphereRetract k q.1, q.2) with hR
  set H : S₁ × F₁ → EuclideanSpace ℝ (Fin A.N) := fun p => A.e (h p) with hH
  set Ht : F₁ × F₁ → EuclideanSpace ℝ (Fin A.N) := fun q => A.e (h (R q)) with hHt
  have hHtd : DifferentiableAt ℝ Ht q :=
    (contDiffAt_tubeData A hh hq0).differentiableAt (by simp)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨a, e⟩ := v
  have h₁ : fderiv ℝ (fun w => A.e (A.retract w)) (Ht q) (fderiv ℝ Ht q (a, e)) = 0 :=
    congrArg Prod.fst hv
  have h₂ : ⟪q.1, a⟫ = 0 := congrArg Prod.snd hv
  have hcomp : (fun w => A.e (A.retract w)) ∘ Ht = Ht := funext fun x => by
    change A.e (A.retract (A.e (h (R x)))) = A.e (h (R x))
    rw [A.retract_e]
  have h₃ : fderiv ℝ Ht q (a, e) = 0 := by
    have h₄ := fderiv_comp q (g := fun w => A.e (A.retract w)) (f := Ht) (hΦ (h (R q))) hHtd
    rw [hcomp] at h₄
    exact (DFunLike.congr_fun h₄ (a, e)).trans h₁
  set z : S₁ := sphereRetract k q.1 with hz
  have hzq : (z : F₁) = q.1 := by
    have : q.1 = (1 : ℝ) • ((⟨q.1, mem_sphere_zero_iff_norm.2 hq⟩ : S₁) : F₁) :=
      (one_smul ℝ _).symm
    rw [hz, this, sphereRetract_smul _ one_pos, ← this]
  have hDr : HasMFDerivAt 𝓘(ℝ, F₁ × F₁) T₁ R q
      (show (F₁ × F₁) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ from
        (show F₁ →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) from
          mfderiv 𝓘(ℝ, F₁) (𝓡 (k + 1 - 1)) (sphereRetract k) q.1).prodMap
          (ContinuousLinearMap.id ℝ F₁)) := by
    have hr : MDifferentiableAt 𝓘(ℝ, F₁) (𝓡 (k + 1 - 1)) (sphereRetract k) q.1 :=
      (contMDiffAt_sphereRetract hq0).mdifferentiableAt (by simp)
    have h' := HasMFDerivAt.prodMap (p := q) hr.hasMFDerivAt
      (hasMFDerivAt_id (I := 𝓘(ℝ, F₁)) q.2)
    rw [mfderiv_id] at h'
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h'
  have hHs : ContMDiff T₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ H := A.contMDiff.comp hh
  have hHd : MDifferentiableAt T₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) H (R q) :=
    hHs.mdifferentiableAt (by simp)
  have h₅ := (hHd.hasMFDerivAt.comp q hDr).mfderiv
  have h₆ : (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
      mfderiv T₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) H (R q))
      ((show F₁ →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) from
        mfderiv 𝓘(ℝ, F₁) (𝓡 (k + 1 - 1)) (sphereRetract k) q.1) a, e) = 0 := by
    rw [mfderiv_eq_fderiv] at h₅
    exact (DFunLike.congr_fun h₅ (a, e)).symm.trans h₃
  have hHi : Injective (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ →L[ℝ]
      EuclideanSpace ℝ (Fin A.N) from
      mfderiv T₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) H (R q)) := by
    have h₉ := mfderiv_comp (R q) (g := A.e) (f := h)
      (A.contMDiff.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp))
    intro x y hxy
    have hxy' := (DFunLike.congr_fun h₉ x).symm.trans (hxy.trans (DFunLike.congr_fun h₉ y))
    exact hi _ (A.injective_mfderiv _ hxy')
  have h₁₀ := (map_eq_zero_iff _ hHi).1 h₆
  have h₁₁ : (show F₁ →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) from
      mfderiv 𝓘(ℝ, F₁) (𝓡 (k + 1 - 1)) (sphereRetract k) q.1) a = 0 := congrArg Prod.fst h₁₀
  have h₁₂ : e = 0 := congrArg Prod.snd h₁₀
  have hadd := mfderiv_val_sphereRetract_add z a
  rw [hzq] at hadd
  rw [h₁₁, h₂, zero_smul, add_zero] at hadd
  exact Prod.ext (hadd.symm.trans (map_zero (mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, F₁)
    ((↑) : S₁ → F₁) z))) h₁₂

theorem injective_mfderiv_of_tubeData {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Sq : F₁ × F₁ → Z} {Φ : Z → Z} {x : S₁} {b : F₁}
    (hS : DifferentiableAt ℝ Sq ((x : F₁), b)) (hΦ : DifferentiableAt ℝ Φ (Sq ((x : F₁), b)))
    (hinj : Injective (((fderiv ℝ Φ (Sq ((x : F₁), b))).comp (fderiv ℝ Sq ((x : F₁), b))).prod
      ((innerSL ℝ (x : F₁)).comp (ContinuousLinearMap.fst ℝ F₁ F₁)))) :
    Injective (mfderiv T₁ 𝓘(ℝ, Z) (fun p : S₁ × F₁ => Φ (Sq ((p.1 : F₁), p.2))) (x, b)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1 - 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hE : HasMFDerivAt T₁ 𝓘(ℝ, F₁ × F₁) (fun p : S₁ × F₁ => ((p.1 : F₁), p.2)) (x, b)
      (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ →L[ℝ] F₁ × F₁ from
        (show EuclideanSpace ℝ (Fin (k + 1 - 1)) →L[ℝ] F₁ from
          mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, F₁) ((↑) : S₁ → F₁) x).prodMap
          (ContinuousLinearMap.id ℝ F₁)) := by
    have hco : MDifferentiableAt (𝓡 (k + 1 - 1)) 𝓘(ℝ, F₁) ((↑) : S₁ → F₁) x :=
      (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
    have h' := HasMFDerivAt.prodMap (p := (x, b)) hco.hasMFDerivAt
      (hasMFDerivAt_id (I := 𝓘(ℝ, F₁)) b)
    rw [mfderiv_id] at h'
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h'
  have h := (hΦ.hasFDerivAt.comp ((x : F₁), b) hS.hasFDerivAt).hasMFDerivAt.comp (x, b) hE
  have h' := h.mfderiv
  intro v v' hv
  refine sub_eq_zero.1 ?_
  have h0 : (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ →L[ℝ] Z from
      mfderiv T₁ 𝓘(ℝ, Z) (fun p : S₁ × F₁ => Φ (Sq ((p.1 : F₁), p.2))) (x, b))
      (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ from v - v') = 0 := by
    exact (map_sub (mfderiv T₁ 𝓘(ℝ, Z) (fun p : S₁ × F₁ => Φ (Sq ((p.1 : F₁), p.2))) (x, b))
      v v').trans (sub_eq_zero.2 hv)
  set d : EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ := v - v' with hd
  set c : F₁ := (show EuclideanSpace ℝ (Fin (k + 1 - 1)) →L[ℝ] F₁ from
    mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, F₁) ((↑) : S₁ → F₁) x) d.1 with hc
  have h2 : fderiv ℝ Φ (Sq ((x : F₁), b)) (fderiv ℝ Sq ((x : F₁), b) (c, d.2)) = 0 :=
    (DFunLike.congr_fun h' d).symm.trans h0
  have h4 := (map_eq_zero_iff _ hinj).1
    (show _ = 0 from Prod.ext h2 (inner_mfderiv_coe_sphere x d.1) :
      (((fderiv ℝ Φ (Sq ((x : F₁), b))).comp (fderiv ℝ Sq ((x : F₁), b))).prod
        ((innerSL ℝ (x : F₁)).comp (ContinuousLinearMap.fst ℝ F₁ F₁))) (c, d.2) = 0)
  have h5 : d.1 = 0 := by
    have h6 : c = 0 := congrArg Prod.fst h4
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact (map_eq_zero_iff _ (injective_mvfderiv_subtypeVal_sphere (n := k) x)).1 h6
  have h7 : d.2 = 0 := congrArg Prod.snd h4
  exact Prod.ext h5 h7

end

end Novikov.WallSurgery.Odd
