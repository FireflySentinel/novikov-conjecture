module

public import Novikov.WallSurgery.Tori.Normal.Collar

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Real
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {K k n : ℕ} {γ : Twist k K} {y y' : StructureRep k n} {e : TwistedEmbedding K γ y}
  {e' : TwistedEmbedding K γ y'} {H : ContinuousMap.Homotopy e.collapse e'.collapse}

def levelFaceChartMap (K k n : ℕ) (s : ℝ)
    (z : (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) : LevelAmbient K k n :=
  (fun i => circleOf (z.1.2 i : AddCircle (1 : ℝ)), hemiBall s z.1.1, z.2)

theorem contDiff_faceChartMap (s : ℝ) : ContDiff ℝ ∞ (levelFaceChartMap K k n s) := by
  have h : ContDiff ℝ ∞ fun t : Fin n → ℝ => fun i => circleOf (t i : AddCircle (1 : ℝ)) :=
    contDiff_pi.2 fun i => contDiff_circleOf.comp (contDiff_pi.1 contDiff_id i)
  exact (h.comp (contDiff_snd.comp contDiff_fst)).prodMk
    (((contDiff_hemiBall s).comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd)

theorem injective_fderiv_faceChartMap {s : ℝ} (hs : s ≠ 0)
    {z : (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K} (hz : ‖z.1.1‖ ≤ 1) :
    Injective (fderiv ℝ (levelFaceChartMap K k n s) z) := by
  have hd : HasFDerivAt (levelFaceChartMap K k n s) (fderiv ℝ (levelFaceChartMap K k n s) z) z :=
    ((contDiff_faceChartMap s).differentiable (by simp) z).hasFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h₁ : HasFDerivAt (fun z => (levelFaceChartMap K k n s z).2.2)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) (Fibre K)) z :=
    hasFDerivAt_snd
  have e₁ := DFunLike.congr_fun (h₁.unique hd.snd.snd) v
  change v.2 = (fderiv ℝ (levelFaceChartMap K k n s) z v).2.2 at e₁
  rw [hv] at e₁
  have h₂ : HasFDerivAt (fun z => (levelFaceChartMap K k n s z).2.1)
      ((fderiv ℝ (hemiBall s) z.1.1).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) z :=
    (((contDiff_hemiBall s).differentiable (by simp) _).hasFDerivAt).comp z
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (Fin n → ℝ)).comp
        (ContinuousLinearMap.fst ℝ _ (Fibre K))).hasFDerivAt
  have e₂ := DFunLike.congr_fun (h₂.unique hd.snd.fst) v
  change fderiv ℝ (hemiBall s) z.1.1 v.1.1 = (fderiv ℝ (levelFaceChartMap K k n s) z v).2.1 at e₂
  rw [hv] at e₂
  have e₃ : v.1.1 = 0 :=
    (injective_iff_map_eq_zero _).1 (injective_fderiv_hemiBall hs hz) _ e₂
  have e₄ : v.1.2 = 0 := by
    funext i
    have h₃ : HasDerivAt (fun t : ℝ => circleOf (t : AddCircle (1 : ℝ)))
        (circleOf (z.1.2 i : AddCircle (1 : ℝ)) * (2 * π * Complex.I)) (z.1.2 i) := by
      have h : HasDerivAt (fun t : ℝ => Complex.exp ((2 * π * t : ℝ) * Complex.I))
          (Complex.exp ((2 * π * z.1.2 i : ℝ) * Complex.I) * (2 * π * Complex.I)) (z.1.2 i) := by
        have h' : HasDerivAt (fun t : ℝ => ((2 * π * t : ℝ) : ℂ) * Complex.I)
            (2 * π * Complex.I) (z.1.2 i) := by
          have h'' := (((hasDerivAt_id (z.1.2 i)).const_mul (2 * π)).ofReal_comp).mul_const
            Complex.I
          simpa using h''
        exact h'.cexp
      simpa only [circleOf_coe] using h
    have h₄ : HasFDerivAt (fun z => (levelFaceChartMap K k n s z).1 i)
        ((ContinuousLinearMap.toSpanSingleton ℝ
          (circleOf (z.1.2 i : AddCircle (1 : ℝ)) * (2 * π * Complex.I))).comp
          (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)).comp
            (ContinuousLinearMap.fst ℝ _ _))) z :=
      HasFDerivAt.comp (g := fun t : ℝ => circleOf (t : AddCircle (1 : ℝ)))
        (f := fun z : (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K => z.1.2 i) z
        h₃.hasFDerivAt (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (Fin n → ℝ))).comp
            (ContinuousLinearMap.fst ℝ _ (Fibre K))).hasFDerivAt
    have h₅ : HasFDerivAt (fun z => (levelFaceChartMap K k n s z).1 i)
        ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
          (fderiv ℝ (levelFaceChartMap K k n s) z))) z :=
      (hasFDerivAt_pi'.1 hd.fst) i
    have e₅ := DFunLike.congr_fun (h₄.unique h₅) v
    change v.1.2 i • (circleOf (z.1.2 i : AddCircle (1 : ℝ)) * (2 * π * Complex.I)) =
      (fderiv ℝ (levelFaceChartMap K k n s) z v).1 i at e₅
    rw [hv] at e₅
    refine (smul_eq_zero.1 e₅).resolve_right (mul_ne_zero (circleOf_ne_zero _) ?_)
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 pi_ne_zero))
      Complex.I_ne_zero
  exact Prod.ext (Prod.ext e₃ e₄) e₁

namespace LevelFunction

variable (Φ : LevelFunction H)

section Face

variable {y₁ : StructureRep k n} (f : TwistedEmbedding K γ y₁) {s : ℝ} (hs : s ^ 2 = 1)
  (hf : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
    p.2.1 = r • hemiBall s v.1 →
      levelValue H p = f.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)))

def faceSource (s : ℝ) (q : y₁.manifold) : LevelAmbient K k n :=
  (fun i => circleOf ((f.toFun (q, 0)).1.2 i),
    hemiBall s ((f.toFun (q, 0)).1.1 : EuclideanSpace ℝ (Fin k)), (f.toFun (q, 0)).2)

include hs

theorem norm_faceSource (q : y₁.manifold) : ‖(faceSource f s q).2.1‖ = 1 :=
  norm_hemiBall hs _

include hf

omit hs in
theorem levelValue_faceSource (q : y₁.manifold) :
    levelValue H (faceSource f s q) = ((0 : Fibre K) : FibreSphere K) := by
  have ht : (fun i => torusOf ((faceSource f s q).1 i)) = (f.toFun (q, 0)).1.2 :=
    funext fun i => torusOf_circleOf _
  rw [hf 1 (by norm_num) (f.toFun (q, 0)).1.1 (faceSource f s q) (one_smul ℝ _).symm, ht]
  exact f.collapseFun_apply (q, 0)

omit hs in
theorem faceSource_mem (q : y₁.manifold) : faceSource f s q ∈ levelDom H :=
  mem_levelDom_of_eq H (fun _ => circleOf_ne_zero _) (levelValue_faceSource f hf q)

theorem toFun_faceSource (q : y₁.manifold) : Φ.toFun (faceSource f s q) = 0 := by
  rw [Φ.eq_of_le _ (faceSource_mem f hf q) (by rw [norm_faceSource f hs]; norm_num)]
  exact levelFun_of_eq H (levelValue_faceSource f hf q)

def faceIncl (q : y₁.manifold) : Φ.Total :=
  Φ.levelPoint (faceSource f s q) (faceSource_mem f hf q) (fun _ => norm_circleOf _)
    (norm_faceSource f hs q).le (Φ.toFun_faceSource f hs hf q)

theorem point_faceIncl (q : y₁.manifold) :
    Φ.point (Φ.faceIncl f hs hf q) = faceSource f s q :=
  Φ.point_levelPoint _ _ _ _ _

theorem faceIncl_mem_faceSet (q : y₁.manifold) : Φ.faceIncl f hs hf q ∈ Φ.faceSet s := by
  refine ⟨?_, ?_⟩
  · rw [point_faceIncl, norm_faceSource f hs]
    norm_num
  rw [point_faceIncl]
  change 0 ≤ s * hemiBall s ((f.toFun (q, 0)).1.1 : EuclideanSpace ℝ (Fin k)) (Fin.last k)
  have h : ‖((f.toFun (q, 0)).1.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 (f.toFun (q, 0)).1.1.2
  rw [hemiBall_last, ← mul_assoc, ← sq, hs, one_mul, hemiCos_sq]
  refine cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · nlinarith [pi_pos, norm_nonneg ((f.toFun (q, 0)).1.1 : EuclideanSpace ℝ (Fin k))]
  · nlinarith [pi_pos]

theorem facePre_faceIncl (q : y₁.manifold) :
    Φ.facePre (Φ.faceIncl f hs hf q) = f.toFun (q, 0) := by
  have h : ‖((f.toFun (q, 0)).1.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 (f.toFun (q, 0)).1.1.2
  refine Prod.ext (Prod.ext (Subtype.ext ?_) (funext fun i => ?_)) ?_
  · change discArcsin (initCoords (‖(Φ.point (Φ.faceIncl f hs hf q)).2.1‖⁻¹ •
      (Φ.point (Φ.faceIncl f hs hf q)).2.1)) = _
    rw [point_faceIncl, norm_faceSource f hs, inv_one, one_smul]
    exact discArcsin_initCoords_hemiBall s h
  · change torusOf ((Φ.point (Φ.faceIncl f hs hf q)).1 i) = _
    rw [point_faceIncl]
    exact torusOf_circleOf _
  · change (Φ.point (Φ.faceIncl f hs hf q)).2.2 = _
    rw [point_faceIncl]
    rfl

theorem faceQ_faceIncl (q : y₁.manifold) : Φ.faceQ f (Φ.faceIncl f hs hf q) = q := by
  have h := (Φ.apply_faceQ f hs hf (Φ.faceIncl_mem_faceSet f hs hf q)).trans
    (Φ.facePre_faceIncl f hs hf q)
  exact congrArg Prod.fst (f.isOpenEmbedding.injective h)

theorem faceData_faceIncl (q : y₁.manifold) :
    Φ.faceData f s (Φ.faceIncl f hs hf q) =
      (hemiBall s ((y₁.map q).1 : EuclideanSpace ℝ (Fin k)), (y₁.map q).2) := by
  have h₁ : projIcc (0 : ℝ) 1 zero_le_one
      (2 * ‖(Φ.point (Φ.faceIncl f hs hf q)).2.1‖ - 1) = 1 := by
    rw [point_faceIncl, norm_faceSource f hs]
    exact projIcc_of_right_le zero_le_one (by norm_num)
  rw [faceData, faceQ_faceIncl, h₁, (faceHomotopy f).apply_one]

theorem injective_faceIncl : Injective (Φ.faceIncl f hs hf) :=
  LeftInverse.injective (g := Φ.faceQ f) (Φ.faceQ_faceIncl f hs hf)

theorem exists_faceLift (q : y₁.manifold) :
    ∃ L : y₁.manifold × Fibre K → (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K,
      ContMDiffAt ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
          𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) ∞ L (q, 0) ∧
        (mfderiv ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
          𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) L (q, 0)).IsInvertible ∧
        ‖(L (q, 0)).1.1‖ ≤ 1 ∧
        (fun p => (Φ.point (Φ.faceIncl f hs hf p))) =ᶠ[𝓝 q]
          fun p => levelFaceChartMap K k n s (L (p, 0)) := by
  obtain ⟨U, hU, L, hL, heq, hinv⟩ := f.smooth (q, 0)
  refine ⟨L, hL.contMDiffAt hU, hinv, ?_, ?_⟩
  · rw [← (heq _ (mem_of_mem_nhds hU)).1]
    exact mem_closedBall_zero_iff.1 (f.toFun (q, 0)).1.1.2
  have hc : Continuous fun p : y₁.manifold => (p, (0 : Fibre K)) :=
    continuous_id.prodMk continuous_const
  filter_upwards [hc.continuousAt.preimage_mem_nhds hU] with p hp
  obtain ⟨h₁, h₂, h₃⟩ := heq _ hp
  rw [point_faceIncl]
  refine Prod.ext (funext fun i => ?_) (Prod.ext (congrArg (hemiBall s) h₁) h₃)
  exact congrArg circleOf (congrFun h₂ i)

theorem isSmoothEmbedding_faceIncl :
    Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + n + 1)) ∞
      (Φ.faceIncl f hs hf) := by
  have hc : Continuous (Φ.faceIncl f hs hf) := by
    have h₁ : Continuous fun q : y₁.manifold => f.toFun (q, 0) :=
      f.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
    have h₂ : Continuous fun q => faceSource f s q := by
      refine (continuous_pi fun i => ?_).prodMk
        (((contDiff_hemiBall s).continuous.comp (continuous_subtype_val.comp
          (continuous_fst.comp (continuous_fst.comp h₁)))).prodMk (continuous_snd.comp h₁))
      exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
        ((continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp h₁))))
    exact ((levelCoords K k n).symm.continuous.comp h₂).subtype_mk _
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hsm : ∀ q, ContMDiffAt (manifoldModel (k + n)) 𝓘(ℝ, Fin (levelRank K k n) → ℝ) ∞
        (fun p => (Φ.faceIncl f hs hf p).1) q ∧
      Injective (mfderiv (manifoldModel (k + n)) 𝓘(ℝ, Fin (levelRank K k n) → ℝ)
        (fun p => (Φ.faceIncl f hs hf p).1) q) := by
    intro q
    obtain ⟨L, hL, hinv, hL1, heq⟩ := Φ.exists_faceLift f hs hf q
    set Λ := fun z => (levelCoords K k n).symm (levelFaceChartMap K k n s z) with hΛ
    have hΛs : ContDiff ℝ ∞ Λ := (levelCoords K k n).symm.contDiff.comp (contDiff_faceChartMap s)
    have hg : (fun p => (Φ.faceIncl f hs hf p).1) =ᶠ[𝓝 q] Λ ∘ fun p => L (p, 0) := by
      filter_upwards [heq] with p hp
      change _ = (levelCoords K k n).symm (levelFaceChartMap K k n s (L (p, 0)))
      rw [← hp]
      exact ((levelCoords K k n).symm_apply_apply _).symm
    have hι : ContMDiffAt (manifoldModel (k + n))
        ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) ∞
        (fun p : y₁.manifold => (p, (0 : Fibre K))) q := contMDiffAt_id.prodMk contMDiffAt_const
    have hLι : ContMDiffAt (manifoldModel (k + n))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) ∞ (fun p => L (p, 0)) q :=
      hL.comp q hι
    have hcomp : ContMDiffAt (manifoldModel (k + n)) 𝓘(ℝ, Fin (levelRank K k n) → ℝ) ∞
        (Λ ∘ fun p => L (p, 0)) q := hΛs.contMDiff.contMDiffAt.comp q hLι
    refine ⟨hcomp.congr_of_eventuallyEq hg, ?_⟩
    have hLd : MDifferentiableAt (manifoldModel (k + n))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) (fun p => L (p, 0)) q :=
      hLι.mdifferentiableAt (by simp)
    have hΛd : MDifferentiableAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K)
        𝓘(ℝ, Fin (levelRank K k n) → ℝ) Λ (L (q, 0)) :=
      (hΛs.contMDiff _).mdifferentiableAt (by simp)
    have h₁ : Injective (mfderiv (manifoldModel (k + n))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) (fun p => L (p, 0)) q) := by
      have h := mfderiv_comp (I' := (manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) q
        (hL.mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp))
      change mfderiv (manifoldModel (k + n))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) (fun p => L (p, 0)) q = _ at h
      rw [h, mfderiv_prod_left]
      exact hinv.injective.comp fun a b hab => congrArg Prod.fst hab
    have h₂ : Injective (fderiv ℝ Λ (L (q, 0))) := by
      have h : HasFDerivAt Λ (((levelCoords K k n).symm :
          LevelAmbient K k n →L[ℝ] Fin (levelRank K k n) → ℝ).comp
          (fderiv ℝ (levelFaceChartMap K k n s) (L (q, 0)))) (L (q, 0)) :=
        (levelCoords K k n).symm.hasFDerivAt.comp _
          ((contDiff_faceChartMap s).differentiable (by simp) _).hasFDerivAt
      rw [h.fderiv]
      exact (levelCoords K k n).symm.injective.comp (injective_fderiv_faceChartMap hs0 hL1)
    have h := mfderiv_comp q hΛd hLd
    rw [mfderiv_eq_fderiv] at h
    intro a b hab
    rw [hg.mfderiv_eq] at hab
    have hab' := (tangentSpaceCast 𝓘(ℝ, Fin (levelRank K k n) → ℝ) _ _).injective hab
    exact h₁ (h₂ ((DFunLike.congr_fun h a).symm.trans (hab'.trans (DFunLike.congr_fun h b))))
  refine Φ.levelSet.isSmoothEmbedding_of_height (Φ.faceIncl f hs hf) hc
    (Φ.injective_faceIncl f hs hf) (fun q => (hsm q).1) (fun q => (hsm q).2) fun q => ?_
  refine (Φ.height_eq_zero_iff _).2 ?_
  change ‖(Φ.point (Φ.faceIncl f hs hf q)).2.1‖ = 1
  rw [point_faceIncl, norm_faceSource f hs]

theorem mem_range_faceIncl {x : Φ.Total} (hx : x ∈ Φ.faceSet s)
    (hb : ‖(Φ.point x).2.1‖ = 1) : x ∈ range (Φ.faceIncl f hs hf) := by
  refine ⟨Φ.faceQ f x, Φ.point_injective ?_⟩
  have hq := Φ.apply_faceQ f hs hf hx
  rw [point_faceIncl]
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
  · have h := norm_mul_circleOf_torusOf ((Φ.point x).1 i)
    rw [Φ.norm_circle, Complex.ofReal_one, one_mul] at h
    change circleOf ((f.toFun (Φ.faceQ f x, 0)).1.2 i) = _
    rw [hq]
    exact h
  · change hemiBall s ((f.toFun (Φ.faceQ f x, 0)).1.1 : EuclideanSpace ℝ (Fin k)) = _
    rw [hq]
    have h := Φ.ball_eq_face hs hx
    rw [hb, one_smul] at h
    exact h.symm
  · change (f.toFun (Φ.faceQ f x, 0)).2 = _
    rw [hq]
    rfl

end Face

theorem last_eq_zero_of_faceData {y₁ : StructureRep k n} (f : TwistedEmbedding K γ y₁) {s : ℝ}
    (hs : s ^ 2 = 1)
    (hf : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
      p.2.1 = r • hemiBall s v.1 →
        levelValue H p = f.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)))
    {x : Φ.Total} (hx : x ∈ Φ.faceSet s) (h : s * (Φ.faceData f s x).1 (Fin.last k) ≤ 0) :
    (Φ.point x).2.1 (Fin.last k) = 0 := by
  set z := (y₁.map (Φ.faceQ f x)).1 with hz
  have hz1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have h0 : 0 ≤ hemiCos (‖z.1‖ ^ 2) := by
    rw [hemiCos_sq]
    refine cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · nlinarith [pi_pos, norm_nonneg z.1]
    · nlinarith [pi_pos]
  change s * hemiBall s z.1 (Fin.last k) ≤ 0 at h
  rw [hemiBall_last, ← mul_assoc, ← sq, hs, one_mul] at h
  have hzn : ‖z.1‖ = 1 := norm_eq_one_of_hemiCos hz1 (le_antisymm h h0)
  obtain ⟨a₁, ha₁, hp₁⟩ := exists_collarPoint_eq_of_le z (y₁.map (Φ.faceQ f x)).2
    (show 3 / 4 ≤ ‖z.1‖ by rw [hzn]; norm_num)
  have hqa : Φ.faceQ f x = y₁.collar.toFun a₁ := collar_eq_of_map_eq y₁ _ a₁ hp₁.symm
  have hpre : Φ.facePre x = (y₁.map (Φ.faceQ f x), 0) := by
    rw [← Φ.apply_faceQ f hs hf hx, hqa, f.collar a₁ ha₁, map_zero, y₁.collar.map_toFun]
  have hv : (Φ.discPoint x).1 = z.1 :=
    congrArg (fun p : Target k n × Fibre K => (p.1.1 : EuclideanSpace ℝ (Fin k))) hpre
  have hb := congrArg (fun w : EuclideanSpace ℝ (Fin (k + 1)) => w (Fin.last k))
    (Φ.ball_eq_face hs hx)
  simp only [PiLp.smul_apply, hemiBall_last, smul_eq_mul] at hb
  rw [hb, hv, le_antisymm h h0, mul_zero, mul_zero]

theorem range_faceIncl {y₁ y₂ : StructureRep k n} (f : TwistedEmbedding K γ y₁)
    (g : TwistedEmbedding K γ y₂) {s : ℝ} (hs : s ^ 2 = 1) (hs' : (-s) ^ 2 = 1)
    (hf : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
      p.2.1 = r • hemiBall s v.1 →
        levelValue H p = f.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)))
    (hg : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
      p.2.1 = r • hemiBall (-s) v.1 →
        levelValue H p = g.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)))
    (hface : ∀ x : Φ.Total, ‖(Φ.point x).2.1‖ = 1 → x ∈ Φ.faceSet s ∨
      x ∈ Φ.faceSet (-s) ∧
        ((Φ.totalMap x).1 : EuclideanSpace ℝ (Fin (k + 1))) = (Φ.faceData g (-s) x).1)
    (htot : ∀ q, ((Φ.totalMap (Φ.faceIncl f hs hf q)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      hemiBall s ((y₁.map q).1 : EuclideanSpace ℝ (Fin k))) :
    range (Φ.faceIncl f hs hf) = {x | x ∈ (manifoldModel (k + n + 1)).boundary Φ.Total ∧
      0 ≤ s * ((Φ.totalMap x).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨q, rfl⟩
    refine ⟨(Φ.mem_boundary_iff _).2 (by rw [point_faceIncl, norm_faceSource f hs]), ?_⟩
    have h : ‖((y₁.map q).1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (y₁.map q).1.2
    rw [htot, hemiBall_last, ← mul_assoc, ← sq, hs, one_mul, hemiCos_sq]
    refine cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · nlinarith [pi_pos, norm_nonneg ((y₁.map q).1 : EuclideanSpace ℝ (Fin k))]
    · nlinarith [pi_pos]
  have hb : ‖(Φ.point x).2.1‖ = 1 := (Φ.mem_boundary_iff x).1 hx.1
  refine Φ.mem_range_faceIncl f hs hf ?_ hb
  rcases hface x hb with h | ⟨h, hm⟩
  · exact h
  have h0 : (Φ.point x).2.1 (Fin.last k) = 0 := by
    refine Φ.last_eq_zero_of_faceData g hs' hg h ?_
    rw [← hm, neg_mul]
    exact neg_nonpos.2 hx.2
  exact ⟨h.1, by rw [h0, mul_zero]⟩

end LevelFunction

end Novikov.WallSurgery.Tori
