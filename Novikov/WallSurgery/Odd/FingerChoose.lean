module

public import Novikov.WallSurgery.Odd.FingerParameters

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open Novikov.SmoothCobordism (HandleSphere closedModel)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace Novikov.WallSurgery.Odd

universe u v

section Model

variable {k : ℕ}

theorem range_capPar (b : Bool) :
    range (capPar (d := k) (m := k + 1) b) = capDomain (d := k) (m := k + 1) b := by
  refine Subset.antisymm ?_ fun p hp => ⟨capCoord b p, capPar_capCoord hp⟩
  rintro _ ⟨w, rfl⟩
  exact capPar_mem_capDomain b w

theorem chartTube_chartTubeInv (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ]
    EuclideanSpace ℝ (Fin (k + 1)))
    {p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))}
    (hp : p ∈ capDomain (m := k) false) : chartTube ℓ (chartTubeInv ℓ p) = p := by
  have h : ((chartTubeInv ℓ p).1, (chartTubeInv ℓ p).2.1 - 3) = ℓ.symm p.2 :=
    Prod.ext rfl (add_sub_cancel_right _ (3 : ℝ))
  unfold chartTube
  rw [h, ℓ.apply_symm_apply]
  exact Prod.ext (capSphere_capCoord hp) rfl

theorem isOpenEmbedding_chartTube (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ]
    EuclideanSpace ℝ (Fin (k + 1))) : IsOpenEmbedding (chartTube (k := k) ℓ) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (contMDiff_chartTube ℓ).continuous
    (injective_chartTube ℓ) fun O hO => ?_
  have hdom : ∀ v : FingerSpace k, chartTube ℓ v ∈ capDomain (m := k) false := fun v =>
    capPar_mem_capDomain false (v.2.2, ℓ (v.1, v.2.1 - 3))
  have h : chartTube ℓ '' O = capDomain (m := k) false ∩ chartTubeInv ℓ ⁻¹' O := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hdom v, by rwa [mem_preimage, chartTubeInv_chartTube]⟩
    · rintro ⟨hp, hv⟩
      exact ⟨_, hv, chartTube_chartTubeInv ℓ hp⟩
  rw [h]
  have hc : ContinuousOn (chartTubeInv (k := k) ℓ) (capDomain (m := k) false) := fun p hp =>
    (contMDiffAt_chartTubeInv ℓ hp).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (isOpen_capDomain false) hO

end Model

section Setting

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

local notation "𝕀" => tubeModel (k + 1) k

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r : ℝ}

def baseChart (g : FramedTube U P.map k) (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ]
    EuclideanSpace ℝ (Fin (k + 1))) (v : FingerSpace k) : P.manifold :=
  (g (chartTube ℓ v)).1.1

theorem chartBase_eq (g : FramedTube U P.map k) (σ : ℝ) (x1 z1 : F₂) (v : V) :
    chartBase g ℓ σ x1 z1 v = baseChart g ℓ (chartShift σ x1 z1 v) := rfl

theorem contMDiff_base (hf : P.IsTubeSystem f) (l : ι) :
    ContMDiff 𝕀 (manifoldModel (2 * k + 1)) ∞ fun p => (f l p).1.1 :=
  (hf.framed l).isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff

theorem isOpenEmbedding_baseChart (hf : P.IsTubeSystem f) (l : ι) :
    IsOpenEmbedding (baseChart (f l) ℓ) :=
  (hf.framed l).isSmoothOpenEmbedding.isOpenEmbedding.comp (isOpenEmbedding_chartTube ℓ)

theorem continuous_baseChart (hf : P.IsTubeSystem f) (l : ι) :
    Continuous (baseChart (f l) ℓ) := (isOpenEmbedding_baseChart hf l).continuous

theorem bijective_mfderiv_baseChart (hf : P.IsTubeSystem f) (l : ι) (v : V) :
    Bijective (mfderiv 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) (baseChart (f l) ℓ) v) := by
  have hdom : chartTube ℓ v ∈ capDomain (m := k) false :=
    capPar_mem_capDomain false (v.2.2, ℓ (v.1, v.2.1 - 3))
  have h1 : Injective (mfderiv 𝓘(ℝ, V) 𝕀 (chartTube ℓ) v) :=
    injective_mfderiv_of_leftInverseOn (g := chartTubeInv ℓ)
      ((contMDiff_chartTube ℓ v).mdifferentiableAt (by simp))
      ((contMDiffAt_chartTubeInv ℓ hdom).mdifferentiableAt (by simp))
      (Eventually.of_forall (chartTubeInv_chartTube ℓ))
  have hd : finrank ℝ V = finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) := by
    simp only [FingerSpace, finrank_prod, finrank_euclideanSpace_fin, finrank_self]
    omega
  have h2 : Bijective (mfderiv 𝓘(ℝ, V) 𝕀 (chartTube ℓ) v) := by
    refine ⟨h1, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show V →ₗ[ℝ] F₂ × F₁ from
        (mfderiv 𝓘(ℝ, V) 𝕀 (chartTube ℓ) v).toLinearMap)) hd).1 h1
  have hfm := (hf.framed l).isSmoothOpenEmbedding.isLocalDiffeomorph (chartTube ℓ v)
  have h3 : Bijective (mfderiv 𝕀 (manifoldModel (2 * k + 1)) (fun p => (f l p).1.1)
      (chartTube ℓ v)) := by
    let e := hfm.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h4 := hfm.mfderivToContinuousLinearEquiv_coe (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h5 : ∀ u, e u = mfderiv 𝕀 (manifoldModel (2 * k + 1)) (fun p => (f l p).1.1)
        (chartTube ℓ v) u := fun u => DFunLike.congr_fun h4 u
    exact ⟨fun x y hxy => e.injective ((h5 x).trans (hxy.trans (h5 y).symm)), fun y =>
      ⟨e.symm y, (h5 _).symm.trans (e.apply_symm_apply y)⟩⟩
  have h6 : mfderiv 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) (baseChart (f l) ℓ) v =
      (mfderiv 𝕀 (manifoldModel (2 * k + 1)) (fun p => (f l p).1.1) (chartTube ℓ v)).comp
        (mfderiv 𝓘(ℝ, V) 𝕀 (chartTube ℓ) v) :=
    mfderiv_comp v ((contMDiff_base hf l _).mdifferentiableAt (by simp))
      ((contMDiff_chartTube ℓ v).mdifferentiableAt (by simp))
  rw [h6]
  exact h3.comp h2

theorem isLocalDiffeomorph_baseChart (hf : P.IsTubeSystem f) (l : ι) :
    IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ (baseChart (f l) ℓ) :=
  isLocalDiffeomorph_of_bijective_mfderiv
    ((contMDiff_base hf l).comp (contMDiff_chartTube ℓ)) (bijective_mfderiv_baseChart hf l)
    fun _ => (hf.framed l).isInteriorPoint _

theorem core_germ (hs : IsStraightened f H i j a ℓ m r) {x : F₂} (hx : ‖x‖ < r) :
    (H j (capSphere' true x, 0)).1.1 = baseChart (f i) ℓ (x, 0, 0) := by
  have h := hs.germ x 0 hx (by rw [norm_zero]; exact hs.pos)
  rw [map_zero] at h
  rw [h]
  change (f i (capSphere' false 0, ℓ (x, 0 - 3))).1.1 = _
  rfl

theorem core_near (hs : IsStraightened f H i j a ℓ m r) {y : F₂} (hy : ‖y‖ ≤ 1) :
    (H i (capSphere' false y, 0)).1.1 = baseChart (f i) ℓ (0, 3, y) := by
  rw [hs.near y 0 hy (by rw [norm_zero]; exact hs.pos)]
  have h : chartTube ℓ (0, 3, y) = (capSphere' false y, 0) := by
    refine Prod.ext rfl ?_
    change ℓ (0, (3 : ℝ) - 3) = 0
    rw [sub_self]
    exact map_zero ℓ
  unfold baseChart
  rw [h]

theorem chartShift_planeX (σ : ℝ) (x1 z1 : F₂) {v : V} (hv : v ∈ planeX k) :
    chartShift σ x1 z1 v = (σ • ballSquash v.1 + x1, 0, 0) := by
  have h1 : v.2.1 = 0 := hv.1
  have h2 : v.2.2 = 0 := hv.2
  unfold chartShift
  rw [h1, h2, fingerTime_zero, ballSquash_zero, smul_zero, zero_div, sub_zero, one_smul,
    zero_smul, add_zero]

theorem chartShift_planeZ (σ : ℝ) (x1 z1 : F₂) {v : V} (hv : v ∈ planeZ k) :
    chartShift σ x1 z1 v = (0, 3, σ • ballSquash v.2.2 + z1) := by
  have h1 : v.1 = 0 := hv.1
  have h2 : v.2.1 = 3 := hv.2
  unfold chartShift
  rw [h1, h2, fingerTime_three, ballSquash_zero, smul_zero, div_self three_ne_zero, sub_self,
    zero_smul, add_zero, one_smul]

theorem norm_smul_ballSquash_add_le {σ : ℝ} (hσ : 0 ≤ σ) (x y : F₂) :
    ‖σ • ballSquash x + y‖ ≤ ‖y‖ + σ := by
  refine (norm_add_le _ _).trans ?_
  rw [add_comm, norm_smul, Real.norm_of_nonneg hσ]
  exact add_le_add le_rfl (mul_le_of_le_one_right hσ (norm_ballSquash_lt_one x).le)

structure IsFingerOffset (f H : ι → FramedTube U P.map k) (i j : ι)
    (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) (r : ℝ)
    (x1 z1 : EuclideanSpace ℝ (Fin k)) (σ : ℝ) : Prop where
  σpos : 0 < σ
  x1r : ‖x1‖ + σ < r
  x1lt : ‖x1‖ + σ < 1 / 4
  z1lt : ‖z1‖ + σ < 1 / 4
  x1s : ‖x1‖ ≤ 1 / 1000
  x1r2 : 2 * ‖x1‖ + σ < r
  avoid : ∀ s, s ∉ germBall (k := k) true 0 r → (i = j → s ∉ germBall (k := k) false 0 (1 / 2)) →
    ∀ v, (H j (s, 0)).1.1 ≠ chartBase (f i) ℓ σ x1 z1 v

theorem core_planeX {x1 z1 : F₂} {σ : ℝ} (hs : IsStraightened f H i j a ℓ m r)
    (ho : IsFingerOffset f H i j ℓ r x1 z1 σ) {v : V} (hv : v ∈ planeX k) :
    (H j (capSphere' true (σ • ballSquash v.1 + x1), 0)).1.1 = chartBase (f i) ℓ σ x1 z1 v := by
  rw [core_germ hs ((norm_smul_ballSquash_add_le ho.σpos.le _ _).trans_lt ho.x1r), chartBase_eq,
    chartShift_planeX σ x1 z1 hv]

theorem core_planeZ {x1 z1 : F₂} {σ : ℝ} (hs : IsStraightened f H i j a ℓ m r)
    (ho : IsFingerOffset f H i j ℓ r x1 z1 σ) {v : V} (hv : v ∈ planeZ k) :
    (H i (capSphere' false (σ • ballSquash v.2.2 + z1), 0)).1.1 =
      chartBase (f i) ℓ σ x1 z1 v := by
  have h : ‖σ • ballSquash v.2.2 + z1‖ ≤ 1 :=
    (norm_smul_ballSquash_add_le ho.σpos.le _ _).trans (ho.z1lt.le.trans (by norm_num))
  rw [core_near hs h, chartBase_eq, chartShift_planeZ σ x1 z1 hv]

theorem core_eq_chartBase {x1 z1 : F₂} {σ : ℝ} (hf : P.IsTubeSystem f)
    (hs : IsStraightened f H i j a ℓ m r) (ho : IsFingerOffset f H i j ℓ r x1 z1 σ) {l : ι}
    {s : S} {v : V} (h : (H l (s, 0)).1.1 = chartBase (f i) ℓ σ x1 z1 v) :
    (v ∈ planeX k ∧ l = j ∧ s = capSphere' true (σ • ballSquash v.1 + x1)) ∨
      (v ∈ planeZ k ∧ l = i ∧ s = capSphere' false (σ • ballSquash v.2.2 + z1)) := by
  have hσ := ho.σpos
  have hback : ∀ (x t y) , chartShift σ x1 z1 v = (x, fingerTime t, y) → v.2.1 = t := by
    intro x t y hw
    exact strictMono_fingerTime.injective (congrArg (fun w : V => w.2.1) hw)
  have hsq : ∀ y : F₂, σ • ballSquash y = 0 → y = 0 := fun y hy =>
    injective_ballSquash (((smul_eq_zero.1 hy).resolve_left hσ.ne').trans ballSquash_zero.symm)
  have zcase : (f i (s, 0)).1.1 = chartBase (f i) ℓ σ x1 z1 v →
      v ∈ planeZ k ∧ s = capSphere' false (σ • ballSquash v.2.2 + z1) := by
    intro h'
    have hp : (s, (0 : F₁)) = chartTube ℓ (chartShift σ x1 z1 v) :=
      (hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding.injective h'
    have h0 : ℓ ((chartShift σ x1 z1 v).1, (chartShift σ x1 z1 v).2.1 - 3) = ℓ 0 :=
      (congrArg Prod.snd hp).symm.trans (map_zero ℓ).symm
    have h1 := ℓ.injective h0
    have ha : (chartShift σ x1 z1 v).1 = 0 := congrArg Prod.fst h1
    have hb : (chartShift σ x1 z1 v).2.1 = 3 := sub_eq_zero.1 (congrArg Prod.snd h1)
    have ht : v.2.1 = 3 :=
      strictMono_fingerTime.injective (hb.trans fingerTime_three.symm)
    have hx : v.1 = 0 := by
      refine hsq _ ?_
      have h2 := chartShift_sub_fst σ x1 z1 v
      rw [ha, hb, div_self three_ne_zero, sub_self, zero_smul, sub_zero] at h2
      exact h2.symm
    refine ⟨⟨hx, ht⟩, ?_⟩
    have h3 := congrArg Prod.fst hp
    rw [chartShift_planeZ σ x1 z1 (show v ∈ planeZ k from ⟨hx, ht⟩)] at h3
    exact h3
  by_cases hl : l = j
  swap
  · rw [hs.core l hl s] at h
    have hli : l = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hf.disjoint hne) (mem_range_self (s, 0))
        ⟨chartTube ℓ (chartShift σ x1 z1 v), h.symm⟩
    subst hli
    exact Or.inr ⟨(zcase h).1, rfl, (zcase h).2⟩
  subst hl
  by_cases hg : s ∈ germBall (k := k) true 0 r
  · obtain ⟨hd, hn⟩ := hg
    rw [sub_zero] at hn
    have hsc := capSphere_capCoord hd
    set x := (capCoord (d := k) (m := k) true (s, (0 : F₁))).1 with hx
    change capSphere' true x = s at hsc
    rw [← hsc, core_germ hs hn] at h
    have hw : (x, (0 : ℝ), (0 : F₂)) = chartShift σ x1 z1 v := by
      have h' : (f i (chartTube ℓ (x, 0, 0))).1.1 =
          (f i (chartTube ℓ (chartShift σ x1 z1 v))).1.1 := h
      exact injective_chartTube ℓ
        ((hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding.injective h')
    have ht : v.2.1 = 0 := hback x 0 0 (by rw [← hw, fingerTime_zero])
    have hz : v.2.2 = 0 := by
      refine hsq _ ?_
      have h2 := chartShift_sub_snd σ x1 z1 v
      rw [← hw] at h2
      change (0 : F₂) - ((0 : ℝ) / 3) • z1 = _ at h2
      rw [zero_div, zero_smul, sub_zero] at h2
      exact h2.symm
    refine Or.inl ⟨⟨ht, hz⟩, rfl, ?_⟩
    rw [chartShift_planeX σ x1 z1 (show v ∈ planeX k from ⟨ht, hz⟩)] at hw
    rw [← hsc]
    exact congrArg (capSphere' true) (congrArg Prod.fst hw)
  by_cases hij : i = l ∧ s ∈ germBall (k := k) false 0 (1 / 2)
  · obtain ⟨rfl, hd, hn⟩ := hij
    rw [sub_zero] at hn
    have hsc := capSphere_capCoord hd
    set y := (capCoord (d := k) (m := k) false (s, (0 : F₁))).1 with hy
    change capSphere' false y = s at hsc
    have hn1 : ‖y‖ ≤ 1 := hn.le.trans (by norm_num)
    have h' : (f i (s, 0)).1.1 = chartBase (f i) ℓ σ x1 z1 v := by
      rw [← h, ← hsc, hs.near y 0 hn1 (by rw [norm_zero]; exact hs.pos)]
    exact Or.inr ⟨(zcase h').1, rfl, (zcase h').2⟩
  · exact absurd h (ho.avoid s hg (fun e h' => hij ⟨e, h'⟩) v)

theorem exists_fingerOffset (hk : 2 ≤ k) (hf : P.IsTubeSystem f) (hH : P.IsTubeSystem H)
    (hs : IsStraightened f H i j a ℓ m r) :
    ∃ x1 z1 σ, IsFingerOffset f H i j ℓ r x1 z1 σ := by
  have hr := hs.pos
  set c : S → P.manifold := fun s => (H j (s, 0)).1.1 with hc
  have hcs : ContMDiff (𝓡 k) (manifoldModel (2 * k + 1)) ∞ c :=
    (contMDiff_base hH j).comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨x1, z1, hx1, hz1, havoid⟩ := exists_offset hk (isOpenEmbedding_baseChart hf i (ℓ := ℓ))
    (fun w => isLocalDiffeomorph_baseChart hf i w) hcs (η := min (r / 4) (1 / 1000))
    (lt_min (by positivity) (by norm_num))
  have hx1r : ‖x1‖ < r / 4 := hx1.trans_le (min_le_left _ _)
  have hx1k : ‖x1‖ < 1 / 1000 := hx1.trans_le (min_le_right _ _)
  have hx18 : ‖x1‖ < 1 / 8 := hx1k.trans (by norm_num)
  have hz18 : ‖z1‖ < 1 / 8 := (hz1.trans_le (min_le_right _ _)).trans (by norm_num)
  set K : Set S := {s | s ∉ germBall (k := k) true 0 r ∧
    (i = j → s ∉ germBall (k := k) false 0 (1 / 2))} with hK
  have hKc : IsCompact K := by
    refine IsClosed.isCompact ?_
    have h1 : IsClosed {s : S | s ∉ germBall (k := k) true 0 r} :=
      (isOpen_germBall true 0 r).isClosed_compl
    have h2 : IsClosed {s : S | i = j → s ∉ germBall (k := k) false 0 (1 / 2)} := by
      by_cases hij : i = j
      · simp only [hij, forall_const]
        exact (isOpen_germBall false 0 (1 / 2)).isClosed_compl
      · simp only [hij, IsEmpty.forall_iff, ofPred_true, isClosed_univ]
    exact h1.inter h2
  set G : ℝ → S × F₂ × ℝ × F₂ → P.manifold := fun σ q => baseChart (f i) ℓ
    (σ • q.2.1 + (1 - q.2.2.1 / 3) • x1, q.2.2.1, σ • q.2.2.2 + (q.2.2.1 / 3) • z1) with hG
  set Q : Set (S × F₂ × ℝ × F₂) :=
    K ×ˢ closedBall (0 : F₂) 1 ×ˢ Icc (-1 : ℝ) 5 ×ˢ closedBall (0 : F₂) 1 with hQ
  have hQc : IsCompact Q := hKc.prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod (isCompact_closedBall _ _)))
  have hGc : Continuous fun p : ℝ × (S × F₂ × ℝ × F₂) => G p.1 p.2 := by
    have ht : Continuous fun p : ℝ × (S × F₂ × ℝ × F₂) => p.2.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have hu : Continuous fun p : ℝ × (S × F₂ × ℝ × F₂) => p.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hy : Continuous fun p : ℝ × (S × F₂ × ℝ × F₂) => p.2.2.2.2 :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    refine (continuous_baseChart hf i).comp (Continuous.prodMk ?_ (ht.prodMk ?_))
    · exact (continuous_fst.smul hu).add
        ((continuous_const.sub (ht.div_const 3)).smul continuous_const)
    · exact (continuous_fst.smul hy).add ((ht.div_const 3).smul continuous_const)
  have h0 : ∀ q ∈ Q, c q.1 ≠ G 0 q := by
    rintro ⟨s, u, T, y⟩ ⟨⟨hsg, hsf⟩, -, -, -⟩ h
    have hG0 : G 0 (s, u, T, y) = baseChart (f i) ℓ ((1 - T / 3) • x1, T, (T / 3) • z1) := by
      change baseChart (f i) ℓ ((0 : ℝ) • u + (1 - T / 3) • x1, T,
        (0 : ℝ) • y + (T / 3) • z1) = _
      rw [zero_smul, zero_smul, zero_add, zero_add]
    rw [hG0] at h
    by_cases hT0 : T = 0
    · rw [hT0, zero_div, sub_zero, one_smul, zero_smul] at h
      have hxr : ‖x1‖ < r := hx1r.trans (by linarith)
      rw [← core_germ hs hxr] at h
      have h1 : (s, (0 : F₁)) = (capSphere' true x1, 0) :=
        (hH.framed j).isSmoothOpenEmbedding.isOpenEmbedding.injective h
      have h2 : s = capSphere' true x1 := congrArg Prod.fst h1
      refine hsg (h2 ▸ ⟨capSphere_mem_capDomain true x1 0, ?_⟩)
      rw [capCoord_fst_capSphere, sub_zero]
      exact hxr
    by_cases hT3 : T = 3
    · rw [hT3, div_self three_ne_zero, sub_self, zero_smul, one_smul] at h
      have hz1le : ‖z1‖ ≤ 1 := hz18.le.trans (by norm_num)
      rw [← core_near hs hz1le] at h
      by_cases hij : i = j
      · subst hij
        have h1 : (s, (0 : F₁)) = (capSphere' false z1, 0) :=
          (hH.framed i).isSmoothOpenEmbedding.isOpenEmbedding.injective h
        have h2 : s = capSphere' false z1 := congrArg Prod.fst h1
        refine hsf rfl (h2 ▸ ⟨capSphere_mem_capDomain false z1 0, ?_⟩)
        rw [capCoord_fst_capSphere, sub_zero]
        exact hz18.trans (by norm_num)
      · exact Set.disjoint_left.1 (hH.disjoint hij) (mem_range_self (capSphere' false z1, 0))
          ⟨(s, 0), h⟩
    exact havoid s T hT0 hT3 h
  have hev : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ q ∈ Q, c q.1 ≠ G σ q := by
    refine hQc.eventually_forall_of_forall_eventually fun q hq => ?_
    have ho : IsOpen {p : ℝ × (S × F₂ × ℝ × F₂) | c p.2.1 ≠ G p.1 p.2} :=
      (isClosed_eq (hcs.continuous.comp (continuous_fst.comp continuous_snd)) hGc).isOpen_compl
    exact ho.mem_nhds (h0 q hq)
  have hev' : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ < min (r / 4) (1 / 8) ∧ ∀ q ∈ Q, c q.1 ≠ G σ q :=
    nhdsWithin_le_nhds (Filter.Eventually.and
      (show ∀ᶠ σ in 𝓝 (0 : ℝ), σ < min (r / 4) (1 / 8) from
        Iio_mem_nhds (lt_min (by positivity) (by norm_num))) hev)
  obtain ⟨σ, ⟨hσlt, hσQ⟩, hσ⟩ := (hev'.and self_mem_nhdsWithin).exists
  have hσr : σ < r / 4 := hσlt.trans_le (min_le_left _ _)
  have hσ8 : σ < 1 / 8 := hσlt.trans_le (min_le_right _ _)
  refine ⟨x1, z1, σ, hσ, by linarith, by linarith, by linarith, hx1k.le, by linarith,
    fun s hsg hsf v h => ?_⟩
  refine hσQ (s, ballSquash v.1, fingerTime v.2.1, ballSquash v.2.2)
    ⟨⟨hsg, hsf⟩, ?_, ⟨(fingerTime_mem _).1.le, (fingerTime_mem _).2.le⟩, ?_⟩ h
  · exact mem_closedBall_zero_iff.2 (norm_ballSquash_lt_one _).le
  · exact mem_closedBall_zero_iff.2 (norm_ballSquash_lt_one _).le

end Setting

end Novikov.WallSurgery.Odd
