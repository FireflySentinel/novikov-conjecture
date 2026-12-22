module

public import Novikov.WallSurgery.Odd.TrackDefs
public import Novikov.WallSurgery.Odd.TrackLinearizeAmbient
public import Novikov.WallSurgery.Odd.TrackLinearizeChart
public import Novikov.SmoothCobordism.Slide.Interior

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite Filter
open scoped Manifold ContDiff Matrix unitInterval Classical

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair)
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.SmoothCobordism.Slide (ManifoldInterior)

universe u v

section

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {k : ℕ} [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
  [IsManifold (manifoldModel (2 * k + 1)) ∞ M]
  {U : UniversalCover π Y} {φ : C(M, Y)} {ι : Type}

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "N" => ManifoldInterior (manifoldModel (2 * k + 1)) M

def trackInt {K : ι → TubeTrack U φ k} (hK : IsTubeTrack K) (l : ι) (q : ℝ × (S × F₁)) : N :=
  ManifoldInterior.mk (K l q).1.1
    (((hK.isLocalDiffeomorph l q.1 q.2).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint)

theorem contMDiff_trackInt {K : ι → TubeTrack U φ k} (hK : IsTubeTrack K) (l : ι) :
    ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (trackInt hK l) :=
  fun q => ManifoldInterior.contMDiffAt_iff_val.mpr (hK.smooth l q)

theorem bijective_mfderiv_interiorVal (y : N) :
    Bijective (mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (manifoldModel (2 * k + 1))
      (ManifoldInterior.val : N → M) y) :=
  (ManifoldInterior.isLocalDiffeomorphAt_val _ |>.mfderivToContinuousLinearEquiv
    (by simp)).bijective

theorem bijective_mfderiv_trackInt {K : ι → TubeTrack U φ k} (hK : IsTubeTrack K) (l : ι) (τ : ℝ)
    (q : S × F₁) : Bijective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
      (fun q => trackInt hK l (τ, q)) q) := by
  set c := trackInt hK
  have h₁ : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ fun q => c l (τ, q) :=
    (contMDiff_trackInt hK l).comp (contMDiff_const.prodMk contMDiff_id)
  have h₂ := (bijective_mfderiv_interiorVal (c l (τ, q))).1
  have h₃ := ((hK.isLocalDiffeomorph l τ q).mfderivToContinuousLinearEquiv (by simp)).bijective
  have h₄ := mfderiv_comp q (g := (ManifoldInterior.val : N → M))
    ((ManifoldInterior.contMDiff_val _).mdifferentiableAt (by simp))
    (h₁.mdifferentiableAt (by simp))
  change mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
    (fun q => (K l (τ, q)).1.1) q = _ at h₄
  rw [(hK.isLocalDiffeomorph l τ q).mfderivToContinuousLinearEquiv_coe (by simp) |>.symm] at h₄
  refine ⟨fun a b hab => h₃.1 ?_, fun v => ?_⟩
  · have e := DFunLike.congr_fun h₄
    exact (e a).trans ((congrArg _ hab).trans (e b).symm)
  · obtain ⟨a, ha⟩ := h₃.2 (mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (manifoldModel (2 * k + 1))
      (ManifoldInterior.val : N → M) (c l (τ, q)) v)
    exact ⟨a, h₂ ((DFunLike.congr_fun h₄ a).symm.trans ha)⟩

structure IsCrossingChart (c : ι → ℝ × (S × F₁) → N) (t₀ : ℝ) (i j : ι) (α β : F₂ → S)
    (Q Qi : ℝ → N → N) (Θ : FingerSpace k → N) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  smooth_α : ContMDiff 𝓘(ℝ, F₂) (𝓡 k) ∞ α
  smooth_β : ContMDiff 𝓘(ℝ, F₂) (𝓡 k) ∞ β
  open_α : IsOpenEmbedding α
  open_β : IsOpenEmbedding β
  bij_α : ∀ u, Bijective (mfderiv 𝓘(ℝ, F₂) (𝓡 k) α u)
  bij_β : ∀ u, Bijective (mfderiv 𝓘(ℝ, F₂) (𝓡 k) β u)
  smooth_Q : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, Fin (2 * k + 1) → ℝ)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞
    fun z : ℝ × N => Q z.1 z.2
  smooth_Qi : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, Fin (2 * k + 1) → ℝ)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞
    fun z : ℝ × N => Qi z.1 z.2
  left_inv : ∀ τ y, Qi τ (Q τ y) = y
  right_inv : ∀ τ y, Q τ (Qi τ y) = y
  base : ∀ y, Qi t₀ y = y
  smooth_Θ : ContMDiffOn 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Θ (ball 0 ρ)
  inj_Θ : InjOn Θ (ball 0 ρ)
  bij_Θ : ∀ w' ∈ ball (0 : FingerSpace k) ρ,
    Bijective (mfderiv 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) Θ w')
  disjoint : i = j → Disjoint (α '' ball 0 ρ) (β '' ball 0 ρ)
  sheetX : ∀ τ, |τ - t₀| < ρ → ∀ u, ‖u‖ < ρ → Qi τ (c i (τ, (α u, 0))) = Θ (u, 0, 0)
  sheetZ : ∀ τ v, |τ - t₀| < ρ → ‖v‖ < ρ → Qi τ (c j (τ, (β v, 0))) = Θ (0, τ - t₀, v)
  unique : ∀ l a l' a', c l (t₀, (a, 0)) = c l' (t₀, (a', 0)) → (l, a) ≠ (l', a') →
    (l, a) = (i, α 0) ∧ (l', a') = (j, β 0) ∨ (l, a) = (j, β 0) ∧ (l', a') = (i, α 0)

theorem exists_isCrossingChart [T2Space M] [SecondCountableTopology M]
    {K : ι → TubeTrack U φ k} (hK : IsTubeTrack K) (hgen : IsGenericTrack K) (t₀ : ℝ)
    (ht₀ : t₀ ∈ crossingTimes K) :
    ∃ (i j : ι) (α β : F₂ → S) (Q Qi : ℝ → N → N) (Θ : FingerSpace k → N) (ρ : ℝ),
      IsCrossingChart (trackInt hK) t₀ i j α β Q Qi Θ ρ := by
  obtain ⟨ht01, ⟨i, x⟩, ⟨j, z₀⟩, hpq, hcore⟩ := ht₀
  set c : ι → ℝ × (S × F₁) → N := trackInt hK with hc
  have hcs : ∀ l, ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (c l) :=
    contMDiff_trackInt hK
  have hslice : ∀ l τ q, Bijective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
      (fun q => c l (τ, q)) q) := bijective_mfderiv_trackInt hK
  have : Nonempty N := ⟨c i (0, (basePoint k, 0))⟩
  have hdp : c i (t₀, (x, 0)) = c j (t₀, (z₀, 0)) := by
    have h : (K i (t₀, (x, 0))).1.1 = (K j (t₀, (z₀, 0))).1.1 := hcore
    exact congrArg (fun y : {y // y ∈ (manifoldModel (2 * k + 1)).interior M} => y)
      (Subtype.ext h)
  have huniq : ∀ l a l' a', c l (t₀, (a, 0)) = c l' (t₀, (a', 0)) → (l, a) ≠ (l', a') →
      (l, a) = (i, x) ∧ (l', a') = (j, z₀) ∨ (l, a) = (j, z₀) ∧ (l', a') = (i, x) := by
    intro l a l' a' h hne
    exact hgen.unique t₀ ht01 (i, x) (j, z₀) (l, a) (l', a') ⟨hpq, hcore⟩
      ⟨hne, congrArg ManifoldInterior.val h⟩
  obtain ⟨α₀, hα0, hαs, hαi, hαd⟩ := exists_sheetChart x
  obtain ⟨β₀, hβ0, hβs, hβi, hβd⟩ := exists_sheetChart z₀
  have hopen : ∀ γ : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ γ → Injective γ →
      (∀ u, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) γ u)) → IsOpenEmbedding γ := by
    intro γ hs hi hd
    have h : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ γ :=
      isLocalDiffeomorph_of_bijective_mfderiv hs hd fun _ => BoundarylessManifold.isInteriorPoint
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap hs.continuous hi
      h.isLocalHomeomorph.isOpenMap
  have hαo := hopen α₀ hαs hαi hαd
  have hβo := hopen β₀ hβs hβi hβd
  obtain ⟨r, hr, hdisj⟩ :
      ∃ r > 0, i = j → Disjoint (α₀ '' closedBall 0 r) (β₀ '' closedBall 0 r) := by
    rcases eq_or_ne i j with hij | hij
    swap
    · exact ⟨1, one_pos, fun h => absurd h hij⟩
    have hxz : x ≠ z₀ := fun h => hpq (by rw [hij, h])
    obtain ⟨O₁, O₂, h₁, h₂, hx, hz, hd⟩ := t2_separation hxz
    have h : α₀ ⁻¹' O₁ ∩ β₀ ⁻¹' O₂ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin k)) :=
      inter_mem (hαs.continuous.continuousAt.preimage_mem_nhds (h₁.mem_nhds (by rwa [hα0])))
        (hβs.continuous.continuousAt.preimage_mem_nhds (h₂.mem_nhds (by rwa [hβ0])))
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
    exact ⟨r, hr, fun _ => hd.mono (image_subset_iff.2 fun u hu => (hsub hu).1)
      (image_subset_iff.2 fun u hu => (hsub hu).2)⟩
  set F : ℝ → EuclideanSpace ℝ (Fin k) → N := fun τ u => c i (τ, (α₀ u, 0)) with hF
  have hα2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (tubeModel (k + 1) k) ∞
      fun u => (α₀ u, (0 : EuclideanSpace ℝ (Fin (k + 1)))) := hαs.prodMk contMDiff_const
  have hFs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞
      fun v : ℝ × EuclideanSpace ℝ (Fin k) => F v.1 v.2 := by
    have h : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞
        fun v : ℝ × EuclideanSpace ℝ (Fin k) => F v.1 v.2 :=
      (hcs i).comp (contMDiff_fst.prodMk (hα2.comp contMDiff_snd))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  have hFinj : InjOn (F t₀) (closedBall 0 r) := by
    intro u hu u' hu' h
    by_contra hne
    have hne' : (i, α₀ u) ≠ (i, α₀ u') := fun e => hne (hαi (Prod.ext_iff.1 e).2)
    rcases huniq _ _ _ _ h hne' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨hij, hz⟩ := Prod.ext_iff.1 h₂
      exact Set.disjoint_left.1 (hdisj hij) (mem_image_of_mem α₀ hu')
        ⟨0, mem_closedBall_self hr.le, hβ0.trans hz.symm⟩
    · obtain ⟨hij, hz⟩ := Prod.ext_iff.1 h₁
      exact Set.disjoint_left.1 (hdisj hij) (mem_image_of_mem α₀ hu)
        ⟨0, mem_closedBall_self hr.le, hβ0.trans hz.symm⟩
  have hFimm : ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) r,
      (∀ᶠ y in 𝓝 u, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞
        (F t₀) y) ∧ Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
          𝓘(ℝ, Fin (2 * k + 1) → ℝ) (F t₀) u) := by
    intro u _
    have h₁ : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ fun q => c i (t₀, q) :=
      (hcs i).comp (contMDiff_const.prodMk contMDiff_id)
    refine ⟨Eventually.of_forall fun y => (h₁.comp hα2).contMDiffAt, ?_⟩
    have h₂ := mfderiv_comp u (g := fun q => c i (t₀, q)) (h₁.mdifferentiableAt (by simp))
      (hα2.mdifferentiableAt (by simp))
    have h₃ := (hαs.mdifferentiable (by simp) u).hasMFDerivAt.prodMk
      (hasMFDerivAt_const («I» := 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))) (0 : EuclideanSpace ℝ (Fin (k + 1))) u)
    change Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
      ((fun q => c i (t₀, q)) ∘ fun u => (α₀ u, (0 : EuclideanSpace ℝ (Fin (k + 1))))) u)
    rw [h₂]
    refine (hslice i t₀ _).1.comp fun a b hab => (hαd u).1 ?_
    have e := h₃.mfderiv
    exact congrArg Prod.fst
      ((DFunLike.congr_fun e a).symm.trans (hab.trans (DFunLike.congr_fun e b)))
  obtain ⟨Q, Qi, δ, hδ, hQ, hQi, hQiQ, hQQi, hQ0, htrack⟩ :=
    exists_ambient_family (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) r)
      (F := F) (t₀ := t₀) (fun u _ => Eventually.of_forall fun _ => hFs.contMDiffAt) hFinj hFimm
  have hQi0 : ∀ y, Qi t₀ y = y := fun y => by
    conv_lhs => rw [← hQ0 y]
    exact hQiQ t₀ y
  have hXfix : ∀ τ, |τ - t₀| ≤ δ → ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) r,
      Qi τ (c i (τ, (α₀ u, 0))) = c i (t₀, (α₀ u, 0)) := by
    intro τ hτ u hu
    have h : Q τ (F t₀ u) = F τ u := htrack.self_of_nhdsSet u hu τ hτ
    change Qi τ (F τ u) = F t₀ u
    rw [← h, hQiQ]
  have hQs : ∀ τ, ContMDiff 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (Q τ) :=
    fun τ => hQ.comp (contMDiff_const.prodMk contMDiff_id)
  have hQis : ∀ τ, ContMDiff 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (Qi τ) :=
    fun τ => hQi.comp (contMDiff_const.prodMk contMDiff_id)
  have hQd : ∀ τ y, Bijective (mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
      (Q τ) y) := fun τ => bijective_mfderiv_of_inverse (hQs τ) (hQis τ) (hQiQ τ) (hQQi τ)
  have hQid : ∀ τ y, Bijective (mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
      (Qi τ) y) := fun τ => bijective_mfderiv_of_inverse (hQis τ) (hQs τ) (hQQi τ) (hQiQ τ)
  set T : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) → N :=
    fun v => c i (t₀, (α₀ v.1, v.2)) with hT
  have hmk : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))
      (tubeModel (k + 1) k) ∞ fun v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) =>
        (α₀ v.1, v.2) := by
    have h : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin k)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))))
        (tubeModel (k + 1) k) ∞ fun v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) =>
          (α₀ v.1, v.2) := (hαs.comp contMDiff_fst).prodMk contMDiff_snd
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  have hsl : ∀ l τ, ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞
      fun q => c l (τ, q) := fun l τ => (hcs l).comp (contMDiff_const.prodMk contMDiff_id)
  have hTs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))
      𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ T := (hsl i t₀).comp hmk
  have hdimT : Module.finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) =
      Module.finrank ℝ (Fin (2 * k + 1) → ℝ) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_fin_fun]
    omega
  have hTd : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))
      𝓘(ℝ, Fin (2 * k + 1) → ℝ) T 0) := by
    have h₁ := ((hαs.mdifferentiable (by simp) 0).hasMFDerivAt.comp
      (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k))
        (EuclideanSpace ℝ (Fin (k + 1)))).hasMFDerivAt).prodMk
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k))
        (EuclideanSpace ℝ (Fin (k + 1)))).hasMFDerivAt
        (x := (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))))
    have hmki : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))
        (tubeModel (k + 1) k) (fun v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) =>
          (α₀ v.1, v.2)) 0) := by
      intro p q hpq'
      have e := h₁.mfderiv
      have h := (DFunLike.congr_fun e p).symm.trans (hpq'.trans (DFunLike.congr_fun e q))
      exact Prod.ext ((hαd 0).1 (congrArg Prod.fst h)) (congrArg Prod.snd h :)
    have h₂ := mfderiv_comp (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))
      (g := fun q => c i (t₀, q)) ((hsl i t₀).mdifferentiableAt (by simp))
      (hmk.mdifferentiableAt (by simp))
    have hinj : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))
        𝓘(ℝ, Fin (2 * k + 1) → ℝ) T 0) := by
      change Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))
        𝓘(ℝ, Fin (2 * k + 1) → ℝ) ((fun q => c i (t₀, q)) ∘
          fun v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) => (α₀ v.1, v.2)) 0)
      rw [h₂]
      exact (hslice i t₀ _).1.comp hmki
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimT
      (f := (show EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
        (Fin (2 * k + 1) → ℝ) from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) ×
          EuclideanSpace ℝ (Fin (k + 1))) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) T 0).toLinearMap)).1 hinj⟩
  set γ : ℝ × EuclideanSpace ℝ (Fin k) →
      ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
    fun v => (t₀ + v.1, (β₀ v.2, 0)) with hγ
  have hγs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) (𝓘(ℝ).prod (tubeModel (k + 1) k)) ∞
      γ := by
    have h : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (𝓘(ℝ).prod (tubeModel (k + 1) k)) ∞ γ :=
      (contMDiff_const.add contMDiff_fst).prodMk
        ((hβs.comp contMDiff_snd).prodMk contMDiff_const)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  set Z : ℝ × EuclideanSpace ℝ (Fin k) → N :=
    fun v => Qi (t₀ + v.1) (c j (γ v)) with hZdef
  have hgs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k))
      (𝓘(ℝ).prod 𝓘(ℝ, Fin (2 * k + 1) → ℝ)) ∞ fun v => (t₀ + v.1, c j (γ v)) :=
    (contDiff_const.add contDiff_fst).contMDiff.prodMk ((hcs j).comp hγs)
  have hZs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Z :=
    hQi.comp hgs
  have h0Z : Z 0 = T 0 := by
    change Qi (t₀ + 0) (c j (t₀ + 0, (β₀ 0, 0))) = c i (t₀, (α₀ 0, 0))
    rw [add_zero, hQi0, hβ0, hα0, hdp]
  have htr : ∀ (h : ℝ × EuclideanSpace ℝ (Fin k)) (du : EuclideanSpace ℝ (Fin k)),
      (show Fin (2 * k + 1) → ℝ from
        mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) Z 0 h) =
      (show Fin (2 * k + 1) → ℝ from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))
          𝓘(ℝ, Fin (2 * k + 1) → ℝ) T 0 (du, 0)) → h = 0 := by
    intro h du hh
    set Pi : ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) := (t₀, (x, 0)) with hPi
    set Pj : ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) := (t₀, (z₀, 0)) with hPj
    set Di : ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ]
        (Fin (2 * k + 1) → ℝ) := mfderiv (𝓘(ℝ).prod (tubeModel (k + 1) k))
          𝓘(ℝ, Fin (2 * k + 1) → ℝ) (c i) Pi with hDi
    set Dj : ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ]
        (Fin (2 * k + 1) → ℝ) := mfderiv (𝓘(ℝ).prod (tubeModel (k + 1) k))
          𝓘(ℝ, Fin (2 * k + 1) → ℝ) (c j) Pj with hDj
    set Da : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) α₀ 0 with hDa
    set Db : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) β₀ 0 with hDb
    set V : Fin (2 * k + 1) → ℝ := Di (1, (0, 0)) with hV
    have hTdu : (show Fin (2 * k + 1) → ℝ from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))
          𝓘(ℝ, Fin (2 * k + 1) → ℝ) T 0 (du, 0)) = Di (0, (Da du, 0)) := by
      set e : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →
          ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
        fun v => (t₀, (α₀ v.1, v.2)) with he
      have h₁ := ((hαs.mdifferentiable (by simp) 0).hasMFDerivAt.comp
        (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k))
          (EuclideanSpace ℝ (Fin (k + 1)))).hasMFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k))
          (EuclideanSpace ℝ (Fin (k + 1)))).hasMFDerivAt
          (x := (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))))
      have h₂ := (hasMFDerivAt_const («I» := 𝓘(ℝ, EuclideanSpace ℝ (Fin k) ×
        EuclideanSpace ℝ (Fin (k + 1)))) («I'» := 𝓘(ℝ)) t₀
        (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))).prodMk h₁
      have hP : e 0 = Pi := by
        change (t₀, (α₀ 0, (0 : EuclideanSpace ℝ (Fin (k + 1))))) = (t₀, (x, 0))
        rw [hα0]
      have h₃ : HasMFDerivAt (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (c i)
          (e 0) Di := by
        rw [hP]
        exact ((hcs i).mdifferentiable (by simp) Pi).hasMFDerivAt
      have h₄ := (h₃.comp
        (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) h₂).mfderiv
      exact DFunLike.congr_fun h₄ (du, 0)
    have hZh : (show Fin (2 * k + 1) → ℝ from
        mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) Z 0 h) =
        Dj (h.1, (Db h.2, 0)) - h.1 • V := by
      set Wf : ℝ × N → N := fun q => Qi q.1 q.2 with hWf
      set x₀ : N := c i Pi with hx₀
      set W : ℝ × (Fin (2 * k + 1) → ℝ) →L[ℝ] (Fin (2 * k + 1) → ℝ) :=
        mfderiv (𝓘(ℝ).prod 𝓘(ℝ, Fin (2 * k + 1) → ℝ)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) Wf (t₀, x₀)
        with hW
      have hWd : HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ, Fin (2 * k + 1) → ℝ)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
          Wf (t₀, x₀) W := (hQi.mdifferentiable (by simp) (t₀, x₀)).hasMFDerivAt
      have hW2 : ∀ η, W (0, η) = η := by
        intro η
        have h₂ := (hasMFDerivAt_const («I» := 𝓘(ℝ, Fin (2 * k + 1) → ℝ)) («I'» := 𝓘(ℝ)) t₀
          x₀).prodMk (hasMFDerivAt_id («I» := 𝓘(ℝ, Fin (2 * k + 1) → ℝ)) x₀)
        have h₃ := (hWd.comp x₀ h₂).mfderiv
        have e : (Wf ∘ Prod.mk t₀) = _root_.id := funext fun y => hQi0 y
        rw [e, mfderiv_id] at h₃
        exact (DFunLike.congr_fun h₃ η).symm
      have hW1 : W (1, V) = 0 := by
        have h₁ : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod (tubeModel (k + 1) k))
            (fun s : ℝ => (s, ((x, 0) : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))))) t₀
            ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
          (hasMFDerivAt_id («I» := 𝓘(ℝ)) t₀).prodMk
            (hasMFDerivAt_const («I» := 𝓘(ℝ)) («I'» := tubeModel (k + 1) k) _ t₀)
        have h₂ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (fun s => c i (s, (x, 0))) t₀
            (Di.comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) :=
          (((hcs i).mdifferentiable (by simp) Pi).hasMFDerivAt).comp t₀ h₁
        have h₃ := (hasMFDerivAt_id («I» := 𝓘(ℝ)) t₀).prodMk h₂
        have h₄ := (hWd.comp t₀ h₃).mfderiv
        have e : (Wf ∘ fun s => (_root_.id s, c i (s, (x, 0)))) =ᶠ[𝓝 t₀] fun _ => x₀ := by
          filter_upwards [Metric.closedBall_mem_nhds t₀ hδ] with s hs
          have h := hXfix s (by rwa [mem_closedBall, Real.dist_eq] at hs) 0
            (mem_closedBall_self hr.le)
          rw [hα0] at h
          exact h
        rw [e.mfderiv_eq, mfderiv_const] at h₄
        exact (DFunLike.congr_fun h₄ (1 : ℝ)).symm
      have hg0 : (t₀ + (0 : ℝ × EuclideanSpace ℝ (Fin k)).1, c j (γ 0)) = (t₀, x₀) := by
        change (t₀ + 0, c j (t₀ + 0, (β₀ 0, 0))) = (t₀, c i (t₀, (x, 0)))
        rw [add_zero, hβ0]
        exact Prod.ext rfl hdp.symm
      have hγd : HasMFDerivAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k))
          (𝓘(ℝ).prod (tubeModel (k + 1) k)) γ 0
          ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k))).prod
            ((Db.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin k)))).prod 0)) := by
        have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ)
            (fun v : ℝ × EuclideanSpace ℝ (Fin k) => t₀ + v.1) 0
            (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k))) :=
          (hasFDerivAt_fst.const_add t₀).hasMFDerivAt
        have h₂ := (hβs.mdifferentiable (by simp) 0).hasMFDerivAt.comp
          (0 : ℝ × EuclideanSpace ℝ (Fin k))
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin k))).hasMFDerivAt
        exact h₁.prodMk (h₂.prodMk (hasMFDerivAt_const («I» := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)))
          («I'» := 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))) (0 : EuclideanSpace ℝ (Fin (k + 1)))
          (0 : ℝ × EuclideanSpace ℝ (Fin k))))
      have hγ0 : γ 0 = Pj := by
        change (t₀ + 0, (β₀ 0, (0 : EuclideanSpace ℝ (Fin (k + 1))))) = (t₀, (z₀, 0))
        rw [add_zero, hβ0]
      have hcj : HasMFDerivAt (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (c j)
          (γ 0) Dj := by
        rw [hγ0]
        exact ((hcs j).mdifferentiable (by simp) Pj).hasMFDerivAt
      have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ)
          (fun v : ℝ × EuclideanSpace ℝ (Fin k) => t₀ + v.1) 0
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k))) :=
        (hasFDerivAt_fst.const_add t₀).hasMFDerivAt
      have h₂ := h₁.prodMk (hcj.comp (0 : ℝ × EuclideanSpace ℝ (Fin k)) hγd)
      have hWd' : HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ, Fin (2 * k + 1) → ℝ)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
          Wf (t₀ + (0 : ℝ × EuclideanSpace ℝ (Fin k)).1, c j (γ 0)) W := by
        rw [hg0]
        exact hWd
      have h₃ := (hWd'.comp (0 : ℝ × EuclideanSpace ℝ (Fin k)) h₂).mfderiv
      have h₄ : (show Fin (2 * k + 1) → ℝ from
          mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) Z 0 h) =
          W (h.1, Dj (h.1, (Db h.2, 0))) := DFunLike.congr_fun h₃ h
      rw [h₄]
      have e : ((h.1, Dj (h.1, (Db h.2, 0))) : ℝ × (Fin (2 * k + 1) → ℝ)) =
          (0, Dj (h.1, (Db h.2, 0)) - h.1 • V) + h.1 • (1, V) := by
        refine Prod.ext ?_ ?_
        · change h.1 = 0 + h.1 * 1
          rw [zero_add, mul_one]
        · change Dj (h.1, (Db h.2, 0)) = Dj (h.1, (Db h.2, 0)) - h.1 • V + h.1 • V
          rw [sub_add_cancel]
      rw [e, map_add, map_smul, hW2, hW1, smul_zero, add_zero]
    have hD : Di (h.1, (Da du, 0)) = Dj (h.1, (Db h.2, 0)) := by
      have e : ((h.1, (Da du, 0)) :
          ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))) =
          h.1 • (1, (0, 0)) + (0, (Da du, 0)) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change h.1 = h.1 * 1 + 0
          rw [mul_one, add_zero]
        · change Da du = h.1 • (0 : EuclideanSpace ℝ (Fin k)) + Da du
          rw [smul_zero, zero_add]
        · change (0 : EuclideanSpace ℝ (Fin (k + 1))) = h.1 • 0 + 0
          rw [smul_zero, add_zero]
      rw [e, map_add, map_smul, ← hV, ← hTdu, ← hh, hZh]
      abel
    have htd : ∀ (l : ι) (P₀ : ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))))
        (v : ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))),
        mfderiv (𝓘(ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1))
          (fun q => (K l q).1.1) P₀ v =
        mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (manifoldModel (2 * k + 1))
          (ManifoldInterior.val : N → M) (c l P₀)
          (mfderiv (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (c l) P₀ v) := by
      intro l P₀ v
      have h := mfderiv_comp P₀ (g := (ManifoldInterior.val : N → M))
        ((ManifoldInterior.contMDiff_val _).mdifferentiableAt (by simp))
        ((hcs l).mdifferentiableAt (x := P₀) (by simp))
      exact DFunLike.congr_fun h v
    have htv : trackDeriv K (i, x) t₀ (h.1, Da du) = trackDeriv K (j, z₀) t₀ (h.1, Db h.2) := by
      have h₁ := htd i Pi (h.1, (Da du, 0))
      have h₂ := htd j Pj (h.1, (Db h.2, 0))
      refine h₁.trans (Eq.trans ?_ h₂.symm)
      have hb : c j Pj = c i Pi := hdp.symm
      change mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (manifoldModel (2 * k + 1))
        (ManifoldInterior.val : N → M) (c i Pi) (Di (h.1, (Da du, 0))) =
        mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (manifoldModel (2 * k + 1))
        (ManifoldInterior.val : N → M) (c j Pj) (Dj (h.1, (Db h.2, 0)))
      rw [hD, hb]
    have hinj := (hgen.transverse t₀ ht01 (i, x) (j, z₀) ⟨hpq, hcore⟩).1
    have h00 : ∀ p, trackDeriv K p t₀ (0, 0) = 0 := fun p =>
      map_zero (mfderiv (𝓘(ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1))
        (fun q => (K p.1 q).1.1) (t₀, (p.2, 0)))
    have h3 : ((h.1, Da du, Db h.2) :
        ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) = (0, 0, 0) := by
      refine hinj ?_
      change trackDeriv K (i, x) t₀ (h.1, Da du) - trackDeriv K (j, z₀) t₀ (h.1, Db h.2) =
        trackDeriv K (i, x) t₀ (0, 0) - trackDeriv K (j, z₀) t₀ (0, 0)
      rw [htv, sub_self, h00, h00, sub_self]
    have hb0 : Db h.2 = 0 := congrArg (fun q => q.2.2) h3
    refine Prod.ext (congrArg Prod.fst h3 :) ((hβd 0).1 ?_)
    change Db h.2 = Db 0
    rw [hb0, map_zero]
  obtain ⟨ρ₁, Θ₁, hρ₁, hΘs₁, hΘi₁, hΘd₁, hΘX, hΘZ⟩ :=
    exists_crossingChart hTs hTd hZs h0Z htr
  set ρ : ℝ := min (min ρ₁ r) δ with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hr) hδ
  have hρr : ρ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hρδ : ρ ≤ δ := min_le_right _ _
  have hsub : ball (0 : FingerSpace k) ρ ⊆ ball 0 ρ₁ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨i, j, α₀, β₀, Q, Qi, Θ₁, ρ, ?_⟩
  refine
    { pos := hρ
      smooth_α := hαs
      smooth_β := hβs
      open_α := hαo
      open_β := hβo
      bij_α := hαd
      bij_β := hβd
      smooth_Q := hQ
      smooth_Qi := hQi
      left_inv := hQiQ
      right_inv := hQQi
      base := hQi0
      smooth_Θ := hΘs₁.mono hsub
      inj_Θ := hΘi₁.mono hsub
      bij_Θ := fun v hv => hΘd₁ v (hsub hv)
      disjoint := fun h => (hdisj h).mono (image_mono ((ball_subset_ball hρr).trans
        ball_subset_closedBall)) (image_mono ((ball_subset_ball hρr).trans ball_subset_closedBall))
      sheetX := fun τ hτ u hu => by
        rw [hΘX]
        exact hXfix τ (hτ.le.trans hρδ) u (mem_closedBall_zero_iff.2 (hu.le.trans hρr))
      sheetZ := fun τ v hτ hv => by
        have h : ((0, τ - t₀, v) : FingerSpace k) ∈ ball (0 : FingerSpace k) ρ := by
          rw [mem_ball_zero_iff]
          exact max_lt (by change ‖(0 : F₂)‖ < ρ; rwa [norm_zero])
            (max_lt (by change ‖τ - t₀‖ < ρ; rwa [Real.norm_eq_abs]) hv)
        rw [hΘZ (τ - t₀) v (hsub h)]
        change _ = Qi (t₀ + (τ - t₀)) (c j (t₀ + (τ - t₀), (β₀ v, 0)))
        rw [add_sub_cancel]
      unique := by rw [hα0, hβ0]; exact huniq }

end

end Novikov.WallSurgery.Odd
