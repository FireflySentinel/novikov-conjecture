module

public import Novikov.WallSurgery.Odd.TrackShrinking
public import Novikov.WallSurgery.Odd.TrackLinearizeNear
public import Novikov.WallSurgery.Odd.TrackLinearizePush
public import Novikov.WallSurgery.Odd.TrackLinearizeGlue

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix unitInterval Classical

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair)
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.SmoothCobordism.Slide (ManifoldInterior)

universe u v

section

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [CWComplex (univ : Set Y)] {A : RelCWComplex.Subcomplex (univ : Set Y)}
  {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

structure IsLinearCrossing {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
    {U' : UniversalCover (Multiplicative (Fin d → ℤ)) Y} {φ : C(M, Y)} {ι : Type*}
    (K : ι → TubeTrack U' φ k) (i j : ι)
    (α β : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1)) (Θ : FingerSpace k → M)
    (s t : ℝ) : Prop where
  lt : s < t
  smooth_sheetX : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ α
  smooth_sheetZ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ β
  isOpenEmbedding_sheetX : IsOpenEmbedding α
  isOpenEmbedding_sheetZ : IsOpenEmbedding β
  bijective_sheetX : ∀ u, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) α u)
  bijective_sheetZ : ∀ u, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) β u)
  smooth_chart : ContMDiff 𝓘(ℝ, FingerSpace k) (manifoldModel (2 * k + 1)) ∞ Θ
  isOpenEmbedding_chart : IsOpenEmbedding Θ
  bijective_chart : ∀ v, Bijective (mfderiv 𝓘(ℝ, FingerSpace k) (manifoldModel (2 * k + 1)) Θ v)
  separate : i = j → Disjoint (α '' closedBall 0 20) (β '' closedBall 0 20)
  core_sheetX : ∀ τ ∈ Icc s t, ∀ u, ‖u‖ ≤ 20 → trackCore K (i, α u) τ = Θ (u, 0, 0)
  core_sheetZ : ∀ τ ∈ Icc s t, ∀ v, ‖v‖ ≤ 20 →
    trackCore K (j, β v) τ = Θ (0, (τ - s) / (t - s) * fingerHeight v / 2 - 1, v)
  static : ∀ τ ∈ Icc s t, ∀ p : ι × HandleSphere (k + 1),
    ¬(p.1 = j ∧ p.2 ∈ β '' closedBall 0 1) → trackCore K p τ = trackCore K p s
  avoid : ∀ p : ι × HandleSphere (k + 1), trackCore K p s ∈ Θ '' closedBall 0 20 →
    p.1 = i ∧ p.2 ∈ α '' closedBall 0 20 ∨ p.1 = j ∧ p.2 ∈ β '' closedBall 0 20
  injective_core : Injective fun p : ι × HandleSphere (k + 1) => trackCore K p s

theorem exists_isLinearCrossing
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) {ι : Type} [Fintype ι]
    (K : ι → TubeTrack U P.map k) (hK : IsTubeTrack K) (hgen : IsGenericTrack K)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f) (h0 : ∀ i p, K i (0, p) = f i p)
    (t₀ : ℝ) (ht₀ : t₀ ∈ crossingTimes K) (a b : ℝ) (ha : 0 ≤ a) (hat : a < t₀) (htb : t₀ < b)
    (hb : b ≤ 1) (hfree : ∀ τ ∈ Icc a b, τ ∈ crossingTimes K → τ = t₀) :
    ∃ s ∈ Ico a t₀, ∃ t ∈ Ioc t₀ b, ∃ (g g' : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g)
      (hg' : P.IsTubeSystem g'), IsShrinking K g s ∧ IsShrinking K g' t ∧
      ∃ (K' : ι → TubeTrack U P.map k) (i j : ι)
        (α β : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1))
        (Θ : FingerSpace k → P.manifold) (s' t' : ℝ) (h h' : ι → FramedTube U P.map k)
        (hh : P.IsTubeSystem h) (hh' : P.IsTubeSystem h'), IsTubeTrack K' ∧
        IsLinearCrossing K' i j α β Θ s' t' ∧ IsShrinking K' h s' ∧ IsShrinking K' h' t' ∧
        hh.relations = hg.relations ∧ hh'.relations = hg'.relations := by
  set c : ι → ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) →
      ManifoldInterior (manifoldModel (2 * k + 1)) P.manifold := trackInt hK with hc
  have hcs : ∀ l, ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (c l) :=
    contMDiff_trackInt hK
  have hsl : ∀ l τ, ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞
      fun q => c l (τ, q) := fun l τ => (hcs l).comp (contMDiff_const.prodMk contMDiff_id)
  have hslice : ∀ l τ q, Bijective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
      (fun q => c l (τ, q)) q) := bijective_mfderiv_trackInt hK
  obtain ⟨i, j, α₀, β₀, Q, Qi, Θ, ρ, H⟩ := exists_isCrossingChart hK hgen t₀ ht₀
  change IsCrossingChart c t₀ i j α₀ β₀ Q Qi Θ ρ at H
  have hρ := H.pos
  have h00 : ‖(0 : EuclideanSpace ℝ (Fin k))‖ < ρ := by rwa [norm_zero]
  have habs : ∀ y : ℝ, |y| ≤ ρ / 4 → |y| < ρ := fun y hy => by linarith
  have hQs : ∀ τ, ContMDiff 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (Q τ) :=
    fun τ => H.smooth_Q.comp (contMDiff_const.prodMk contMDiff_id)
  have hQis : ∀ τ, ContMDiff 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (Qi τ) :=
    fun τ => H.smooth_Qi.comp (contMDiff_const.prodMk contMDiff_id)
  have hQd : ∀ τ y, Bijective (mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
      (Q τ) y) := fun τ =>
    bijective_mfderiv_of_inverse (hQs τ) (hQis τ) (H.left_inv τ) (H.right_inv τ)
  have hQid : ∀ τ y, Bijective (mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
      (Qi τ) y) := fun τ =>
    bijective_mfderiv_of_inverse (hQis τ) (hQs τ) (H.right_inv τ) (H.left_inv τ)
  obtain ⟨ηf, hηf, hfar⟩ := H.exists_far fun l => (hcs l).continuous
  obtain ⟨ηn, hηn, hnear⟩ := H.exists_near fun l => (hcs l).continuous
  obtain ⟨ε₀, hε₀, hpush⟩ := exists_ambient_push hρ H.smooth_Θ H.inj_Θ H.bij_Θ
  obtain ⟨ν, Mν, hνid, hνM, hνi, hνs, hνd⟩ := exists_fingerCompression k
  have hMν : 0 ≤ Mν := (norm_nonneg _).trans (hνM 0)
  have hsm : ∀ e : ℝ, 0 < e → ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ e := fun e he =>
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds he)
  obtain ⟨ε, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hε⟩ :=
    ((((hsm ε₀ hε₀).and ((hsm (ηf / 2) (by positivity)).and
      ((hsm (ρ / 100) (by positivity)).and ((hsm (ηn / 100) (by positivity)).and
      ((hsm (ρ / (2 * (Mν + 1))) (by positivity)).and
      ((hsm ((t₀ - a) / 2) (by linarith)).and (hsm ((b - t₀) / 2) (by linarith))))))))).and
      self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  obtain ⟨Φ, hΦs, hΦb, hΦ0, hΦf, hΦm⟩ := hpush ε ⟨hε, h1⟩
  set s : ℝ := t₀ - ε with hs
  set t : ℝ := t₀ + ε with ht
  have has : a ≤ s := by rw [hs]; linarith
  have htb' : t ≤ b := by rw [ht]; linarith
  have hst : s ≤ t := by rw [hs, ht]; linarith
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans has, hst.trans (htb'.trans hb)⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hsI.1.trans hst, htb'.trans hb⟩
  have hs0 : s - t₀ = -ε := by rw [hs]; ring
  have hsa : |s - t₀| = ε := by rw [hs0, abs_neg, abs_of_pos hε]
  have hfree' : ∀ τ ∈ Icc s t, ∀ l a₁ l' a₂, c l (τ, (a₁, 0)) = c l' (τ, (a₂, 0)) →
      (l, a₁) ≠ (l', a₂) → τ = t₀ := by
    intro τ hτ l a₁ l' a₂ h hne
    have hτab : τ ∈ Icc a b := ⟨has.trans hτ.1, hτ.2.trans htb'⟩
    exact hfree τ hτab ⟨⟨ha.trans hτab.1, hτab.2.trans hb⟩, (l, a₁), (l', a₂), hne,
      congrArg ManifoldInterior.val h⟩
  have hinjc : ∀ τ ∈ Icc s t, τ ≠ t₀ →
      Injective fun p : ι × HandleSphere (k + 1) => c p.1 (τ, (p.2, 0)) := by
    intro τ hτ hne p q h
    by_contra h'
    exact hne (hfree' τ hτ p.1 p.2 q.1 q.2 h h')
  have hnc : ∀ τ ∈ Icc s t, τ ≠ t₀ → τ ∉ crossingTimes K := by
    rintro τ hτ hne ⟨-, p, q, hpq, h⟩
    exact hpq (hinjc τ hτ hne (Subtype.ext (show (c p.1 (τ, (p.2, 0))).val =
      (c q.1 (τ, (q.2, 0))).val from h)))
  have hsne : s ≠ t₀ := by rw [hs]; linarith
  have htne : t ≠ t₀ := by rw [ht]; linarith
  have hsn : s ∉ crossingTimes K := hnc s (left_mem_Icc.2 hst) hsne
  have htn : t ∉ crossingTimes K := hnc t (right_mem_Icc.2 hst) htne
  obtain ⟨κs, hκs, hsyss⟩ := exists_isTubeSystem_capShrink P K hK f hf h0 s hsI hsn
  obtain ⟨κt, hκt, hsyst⟩ := exists_isTubeSystem_capShrink P K hK f hf h0 t htI htn
  set κ : ℝ := min (min κs κt) (ηf / 2) with hκdef
  have hκ0 : 0 < κ := lt_min (lt_min hκs hκt) (by positivity)
  obtain ⟨g, hg, hge⟩ := hsyss κ ⟨hκ0, (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨g', hg', hge'⟩ := hsyst κ ⟨hκ0, (min_le_left _ _).trans (min_le_right _ _)⟩
  set cs : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) →
      HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) :=
    capShrink (d := k) (m := k) κ 1 with hcs'
  have hcsn : ∀ p, ‖(cs p).2‖ < κ := fun p => norm_capRadial_one_lt hκ0 p.2
  have hcs0 : ∀ a₁, cs (a₁, 0) = (a₁, 0) := fun a₁ => by
    refine Prod.ext rfl ?_
    change capRadial κ 1 (0 : EuclideanSpace ℝ (Fin (k + 1))) = 0
    rw [capRadial_one_eq, ballSquash_zero, smul_zero]
  have hcsm : ContMDiff (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ cs :=
    contMDiff_capShrink κ 1
  have hcsb : ∀ p, Bijective (mfderiv (tubeModel (k + 1) k) (tubeModel (k + 1) k) cs p) :=
    fun p => bijective_mfderiv_capShrink hκ0 ⟨zero_le_one, le_rfl⟩ p
  have hcsg : ∀ b' : EuclideanSpace ℝ (Fin (k + 1)), ∀ a₁ : HandleSphere (k + 1),
      cs (a₁, b') = (a₁, (κ * (√(1 + ‖b'‖ ^ 2))⁻¹) • b') := by
    intro b' a₁
    refine Prod.ext rfl ?_
    change capRadial κ 1 b' = _
    simp [capRadial]
  set τf : ℝ → ℝ := fun e => s + Real.smoothTransition e * (t - s) with hτf
  have hτf0 : τf 0 = s := by
    change s + Real.smoothTransition 0 * (t - s) = s
    rw [Real.smoothTransition.zero, zero_mul, add_zero]
  have hτf1 : τf 1 = t := by
    change s + Real.smoothTransition 1 * (t - s) = t
    rw [Real.smoothTransition.one, one_mul, add_sub_cancel]
  have hτfm : ∀ e, τf e ∈ Icc s t := fun e => by
    have h₁ := mul_nonneg (Real.smoothTransition.nonneg e) (sub_nonneg.2 hst)
    have h₂ := mul_le_of_le_one_left (sub_nonneg.2 hst) (Real.smoothTransition.le_one e)
    change s ≤ s + Real.smoothTransition e * (t - s) ∧
      s + Real.smoothTransition e * (t - s) ≤ t
    constructor <;> linarith
  have hτfa : ∀ e, |τf e - t₀| ≤ ε := fun e => by
    have h := hτfm e
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, hs, ht]
  have hτfs : ContDiff ℝ ∞ τf :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  set Bm : ι → ℝ → ℝ → HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) →
      ManifoldInterior (manifoldModel (2 * k + 1)) P.manifold :=
    fun l dd e p => Q s (Qi (τf dd) (c l (τf e, cs p))) with hBm
  set Ψ : ℝ → ManifoldInterior (manifoldModel (2 * k + 1)) P.manifold →
      ManifoldInterior (manifoldModel (2 * k + 1)) P.manifold :=
    fun lam y => Q s (Φ lam (Qi s y)) with hΨ
  have hΨ0 : ∀ y, Ψ 0 y = y := fun y => by
    change Q s (Φ 0 (Qi s y)) = y
    rw [hΦ0, H.right_inv]
  have hΨs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, Fin (2 * k + 1) → ℝ)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞
      fun z : ℝ × ManifoldInterior (manifoldModel (2 * k + 1)) P.manifold => Ψ z.1 z.2 :=
    (hQs s).comp (hΦs.comp (contMDiff_fst.prodMk ((hQis s).comp contMDiff_snd)))
  have hΦls : ∀ lam, ContMDiff 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (Φ lam) :=
    fun lam => hΦs.comp (contMDiff_const.prodMk contMDiff_id)
  have hΨls : ∀ lam, ContMDiff 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (Ψ lam) :=
    fun lam => (hQs s).comp ((hΦls lam).comp (hQis s))
  have hΨb : ∀ lam y, Bijective (mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
      𝓘(ℝ, Fin (2 * k + 1) → ℝ) (Ψ lam) y) := by
    intro lam y
    have b₁ : Bijective (mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
        (fun y => Φ lam (Qi s y)) y) :=
      bijective_mfderiv_comp (g := Φ lam) (f := Qi s) ((hΦls lam).mdifferentiableAt (by simp))
        ((hQis s).mdifferentiableAt (by simp)) (hΦb _ _) (hQid _ _)
    exact bijective_mfderiv_comp (g := Q s) (f := fun y => Φ lam (Qi s y))
      ((hQs s).mdifferentiableAt (by simp))
      (((hΦls lam).comp (hQis s)).mdifferentiableAt (by simp)) (hQd _ _) b₁
  have hBs : ∀ l, ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod (tubeModel (k + 1) k))
      𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ fun q : (ℝ × ℝ) × (HandleSphere (k + 1) ×
        EuclideanSpace ℝ (Fin (k + 1))) => Bm l q.1.1 q.1.2 q.2 := fun l =>
    (hQs s).comp (H.smooth_Qi.comp ((hτfs.contMDiff.comp contMDiff_fst.fst).prodMk
      ((hcs l).comp ((hτfs.contMDiff.comp contMDiff_fst.snd).prodMk (hcsm.comp contMDiff_snd)))))
  have hBl : ∀ l dd e, ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (Bm l dd e) :=
    fun l dd e => (hQs s).comp ((hQis (τf dd)).comp ((hsl l (τf e)).comp hcsm))
  have hBb : ∀ l dd e p, Bijective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
      (Bm l dd e) p) := by
    intro l dd e p₀
    have b₁ : Bijective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
        (fun p => c l (τf e, cs p)) p₀) :=
      bijective_mfderiv_comp (g := fun q => c l (τf e, q)) (f := cs)
        ((hsl l (τf e)).mdifferentiableAt (by simp)) (hcsm.mdifferentiableAt (by simp))
        (hslice l (τf e) _) (hcsb p₀)
    have b₂ : Bijective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
        (fun p => Qi (τf dd) (c l (τf e, cs p))) p₀) :=
      bijective_mfderiv_comp (g := Qi (τf dd)) (f := fun p => c l (τf e, cs p))
        ((hQis _).mdifferentiableAt (by simp))
        (((hsl l (τf e)).comp hcsm).mdifferentiableAt (by simp)) (hQid _ _) b₁
    exact bijective_mfderiv_comp (g := Q s) (f := fun p => Qi (τf dd) (c l (τf e, cs p)))
      ((hQs _).mdifferentiableAt (by simp))
      (((hQis (τf dd)).comp ((hsl l (τf e)).comp hcsm)).mdifferentiableAt (by simp)) (hQd _ _) b₂
  set D2 : Set (HandleSphere (k + 1)) := β₀ '' ball 0 (ρ / 2) with hD2
  set C4 : Set (HandleSphere (k + 1)) := β₀ '' closedBall 0 (ρ / 4) with hC4
  have hD2o : IsOpen D2 := H.open_β.isOpenMap _ isOpen_ball
  have hC4c : IsClosed C4 := ((isCompact_closedBall _ _).image H.smooth_β.continuous).isClosed
  have hC4D : C4 ⊆ D2 := image_mono (closedBall_subset_ball (by linarith))
  have hglue : ∀ lam dd e (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))),
      p.1 ∈ D2 → p.1 ∉ C4 → Ψ lam (Bm j dd e p) = Bm j dd e p := by
    intro lam dd e p hpD hpC
    obtain ⟨v, hv, hvp⟩ := hpD
    have hv2 : ‖v‖ ≤ ρ / 2 := (mem_ball_zero_iff.1 hv).le
    have hv4 : ρ / 4 ≤ ‖v‖ := le_of_not_ge fun h => hpC ⟨v, mem_closedBall_zero_iff.2 h, hvp⟩
    have hY := hfar v hv4 hv2 (τf dd) (τf e) (cs p).2 (by linarith [hτfa dd])
      (by linarith [hτfa e]) (by linarith [hcsn p, min_le_right (min κs κt) (ηf / 2)])
    have e₁ : cs p = (β₀ v, (cs p).2) := Prod.ext hvp.symm rfl
    have hfix : Φ lam (Qi (τf dd) (c j (τf e, cs p))) = Qi (τf dd) (c j (τf e, cs p)) := by
      by_contra h
      obtain ⟨q, hq₁, hq₂, hq⟩ := hΦm _ _ h
      refine hY q hq₁ (hq₂.trans (by linarith)) ?_
      rw [← e₁]
      exact hq
    change Q s (Φ lam (Qi s (Q s (Qi (τf dd) (c j (τf e, cs p)))))) =
      Q s (Qi (τf dd) (c j (τf e, cs p)))
    rw [H.left_inv, hfix]
  set Zf := gluedMap j D2 Bm Ψ with hZf
  have hZs := contMDiff_gluedMap (j := j) (B := Bm) (Ψ := Ψ) hD2o hC4c hC4D hglue hBs hΨs
  have hZb := bijective_mfderiv_gluedMap (j := j) (B := Bm) (Ψ := Ψ) hD2o hC4c hC4D hglue hBl
    hΨls hBb hΨb
  have hZ0 : ∀ l dd e p, Zf l 0 dd e p = Bm l dd e p := fun l dd e p => by
    change (if l = j ∧ p.1 ∈ D2 then Ψ 0 (Bm l dd e p) else Bm l dd e p) = _
    rw [hΨ0, ite_self]
  have hBs0 : ∀ l p, Bm l 0 0 p = c l (s, cs p) := fun l p => by
    change Q s (Qi (τf 0) (c l (τf 0, cs p))) = _
    rw [hτf0, H.right_inv]
  have hlift : ∀ l, ∃ W : C((ℝ × ℝ × ℝ) × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))),
      Cover U P.map),
      (∀ x, (W x).1.1 = (Zf l x.1.1 x.1.2.1 x.1.2.2 x.2).val) ∧
      ∀ x (γ : I → Cover U P.map), Continuous γ →
        (∀ m : I, (γ m).1.1 = (Zf l (m * x.1.1) (m * x.1.2.1) (m * x.1.2.2) x.2).val) →
        γ 0 = g l x.2 → W x = γ 1 := by
    intro l
    have hm : Continuous fun q : I × ((ℝ × ℝ × ℝ) × (HandleSphere (k + 1) ×
        EuclideanSpace ℝ (Fin (k + 1)))) => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hF : Continuous fun q : I × ((ℝ × ℝ × ℝ) × (HandleSphere (k + 1) ×
        EuclideanSpace ℝ (Fin (k + 1)))) =>
        (Zf l (q.1 * q.2.1.1) (q.1 * q.2.1.2.1) (q.1 * q.2.1.2.2) q.2.2).val :=
      ManifoldInterior.contMDiff_val.continuous.comp ((hZs l).continuous.comp
        (((hm.mul continuous_snd.fst.fst).prodMk ((hm.mul continuous_snd.fst.snd.fst).prodMk
          (hm.mul continuous_snd.fst.snd.snd))).prodMk continuous_snd.snd))
    have h00' : ∀ x : (ℝ × ℝ × ℝ) × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))),
        (Zf l (((0 : I) : ℝ) * x.1.1) (((0 : I) : ℝ) * x.1.2.1) (((0 : I) : ℝ) * x.1.2.2)
          x.2).val = ((g l).comp ⟨Prod.snd, continuous_snd⟩ x).1.1 := by
      intro x
      rw [Set.Icc.coe_zero, zero_mul, zero_mul, zero_mul, hZ0, hBs0]
      change (K l (s, cs x.2)).1.1 = (g l x.2).1.1
      rw [hge]
    obtain ⟨W, hW, hu⟩ := exists_trackLift (U := U) P.map ⟨_, hF⟩
      ((g l).comp ⟨Prod.snd, continuous_snd⟩) h00'
    refine ⟨W, fun x => ?_, fun x γ hγ h h0γ => hu x γ hγ h h0γ⟩
    have h := hW x
    change (W x).1.1 = (Zf l (((1 : I) : ℝ) * x.1.1) (((1 : I) : ℝ) * x.1.2.1)
      (((1 : I) : ℝ) * x.1.2.2) x.2).val at h
    rwa [Set.Icc.coe_one, one_mul, one_mul, one_mul] at h
  choose W hWb hWu using hlift
  have hmk : ∀ (lf df ef : ℝ → ℝ), ContDiff ℝ ∞ lf → ContDiff ℝ ∞ df → ContDiff ℝ ∞ ef →
      ∃ T : ι → TubeTrack U P.map k, IsTubeTrack T ∧
        ∀ l τ p, T l (τ, p) = W l ((lf τ, df τ, ef τ), p) := by
    intro lf df ef hlf hdf hef
    have hcont : Continuous fun q : ℝ × (HandleSphere (k + 1) ×
        EuclideanSpace ℝ (Fin (k + 1))) => ((lf q.1, df q.1, ef q.1), q.2) :=
      ((hlf.continuous.comp continuous_fst).prodMk ((hdf.continuous.comp continuous_fst).prodMk
        (hef.continuous.comp continuous_fst))).prodMk continuous_snd
    refine ⟨fun l => (W l).comp ⟨_, hcont⟩, ⟨fun l => ?_, fun l τ => ?_⟩, fun _ _ _ => rfl⟩
    · have h₁ : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k))
          ((𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))).prod (tubeModel (k + 1) k)) ∞
          fun q : ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
            ((lf q.1, df q.1, ef q.1), q.2) :=
        ((hlf.contMDiff.comp contMDiff_fst).prodMk ((hdf.contMDiff.comp contMDiff_fst).prodMk
          (hef.contMDiff.comp contMDiff_fst))).prodMk contMDiff_snd
      exact (ManifoldInterior.contMDiff_val.comp ((hZs l).comp h₁)).congr fun q => hWb l _
    · have h₁ : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞
          fun p => Zf l (lf τ) (df τ) (ef τ) p :=
        (hZs l).comp ((contMDiff_const (c := (lf τ, df τ, ef τ))).prodMk contMDiff_id)
      have e : (fun p => (W l ((lf τ, df τ, ef τ), p)).1.1) =
          fun p => (Zf l (lf τ) (df τ) (ef τ) p).val := funext fun p => hWb l _
      change IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
        fun p => (W l ((lf τ, df τ, ef τ), p)).1.1
      rw [e]
      refine isLocalDiffeomorph_of_bijective_mfderiv (ManifoldInterior.contMDiff_val.comp h₁)
        (fun p => ?_) fun p => ManifoldInterior.val_mem _
      exact bijective_mfderiv_comp (g := ManifoldInterior.val)
        (f := fun p => Zf l (lf τ) (df τ) (ef τ) p)
        (ManifoldInterior.contMDiff_val.mdifferentiableAt (by simp))
        (h₁.mdifferentiableAt (by simp)) (bijective_mfderiv_interiorVal _) (hZb _ _ _ _ _)
  have hcd : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hcd1 : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  have hid : ContDiff ℝ ∞ (fun τ : ℝ => τ) := contDiff_id
  obtain ⟨K', hK't, hK'⟩ := hmk (fun τ => τ) (fun _ => 0) (fun _ => 0) hid hcd hcd
  obtain ⟨G, hGt, hG⟩ := hmk (fun τ => 1 - Real.smoothTransition τ) (fun τ => τ) (fun τ => τ)
    (contDiff_const.sub Real.smoothTransition.contDiff) hid hid
  obtain ⟨L, hLt, hL⟩ := hmk (fun _ => 0) (fun τ => τ) (fun _ => 1) hcd hid hcd1
  have hK0 : ∀ l p, K' l (0, p) = g l p := fun l p => by
    rw [hK']
    refine hWu l _ (fun _ => g l p) continuous_const (fun m => ?_) rfl
    change (g l p).1.1 = (Zf l (m * 0) (m * 0) (m * 0) p).val
    rw [mul_zero, hZ0, hBs0, hge]
    rfl
  have hL0 : ∀ l p, L l (0, p) = g' l p := fun l p => by
    rw [hL]
    have h := hWu l ((0, 0, 1), p) (fun m : I => K l (τf m, cs p))
      ((K l).continuous.comp ((hτfs.continuous.comp continuous_subtype_val).prodMk
        continuous_const)) (fun m => ?_) ?_
    · rw [h, Set.Icc.coe_one, hτf1, hge']
    · change (K l (τf m, cs p)).1.1 = (Zf l (m * 0) (m * 0) (m * 1) p).val
      rw [mul_zero, mul_one, hZ0]
      change _ = (Q s (Qi (τf 0) (c l (τf m, cs p)))).val
      rw [hτf0, H.right_inv]
      rfl
    · change K l (τf ((0 : I) : ℝ), cs p) = g l p
      rw [Set.Icc.coe_zero, hτf0, hge]
  have hG0 : ∀ l p, G l (0, p) = K' l (1, p) := fun l p => by
    rw [hG, hK', Real.smoothTransition.zero, sub_zero]
  have hG1 : ∀ l p, G l (1, p) = L l (1, p) := fun l p => by
    rw [hG, hL, Real.smoothTransition.one, sub_self]
  set Y : ℝ → ι → HandleSphere (k + 1) → ManifoldInterior (manifoldModel (2 * k + 1)) P.manifold :=
    fun τ l a₁ => Qi τ (c l (τ, (a₁, 0))) with hYdef
  set Yh : ℝ → ℝ → ι → HandleSphere (k + 1) →
      ManifoldInterior (manifoldModel (2 * k + 1)) P.manifold :=
    fun lam τ l a₁ => if l = j ∧ a₁ ∈ D2 then Φ lam (Y τ l a₁) else Y τ l a₁ with hYh
  have hZc : ∀ lam dd l a₁, Zf l lam dd dd (a₁, 0) = Q s (Yh lam (τf dd) l a₁) := by
    intro lam dd l a₁
    have hB : Bm l dd dd (a₁, 0) = Q s (Y (τf dd) l a₁) := by
      change Q s (Qi (τf dd) (c l (τf dd, cs (a₁, 0)))) = _
      rw [hcs0]
    change (if l = j ∧ a₁ ∈ D2 then Ψ lam (Bm l dd dd (a₁, 0)) else Bm l dd dd (a₁, 0)) =
      Q s (if l = j ∧ a₁ ∈ D2 then Φ lam (Y (τf dd) l a₁) else Y (τf dd) l a₁)
    rw [hB]
    split_ifs
    · change Q s (Φ lam (Qi s (Q s (Y (τf dd) l a₁)))) = _
      rw [H.left_inv]
    · rfl
  have hQval : Injective fun y : ManifoldInterior (manifoldModel (2 * k + 1)) P.manifold =>
      (Q s y).val := fun y z h => by
    have h' : Q s y = Q s z := Subtype.ext h
    rw [← H.left_inv s y, ← H.left_inv s z, h']
  have coreK : ∀ l a₁ τ, trackCore K' (l, a₁) τ = (Q s (Yh τ s l a₁)).val := by
    intro l a₁ τ
    change (K' l (τ, (a₁, 0))).1.1 = _
    rw [hK', hWb]
    change (Zf l τ 0 0 (a₁, 0)).val = _
    rw [hZc, hτf0]
  have coreG : ∀ l a₁ μ, trackCore G (l, a₁) μ =
      (Q s (Yh (1 - Real.smoothTransition μ) (τf μ) l a₁)).val := by
    intro l a₁ μ
    change (G l (μ, (a₁, 0))).1.1 = _
    rw [hG, hWb]
    change (Zf l (1 - Real.smoothTransition μ) μ μ (a₁, 0)).val = _
    rw [hZc]
  have coreL : ∀ l a₁ μ, trackCore L (l, a₁) μ = (Q s (Qi (τf μ) (c l (t, (a₁, 0))))).val := by
    intro l a₁ μ
    change (L l (μ, (a₁, 0))).1.1 = _
    rw [hL, hWb]
    change (Zf l 0 μ 1 (a₁, 0)).val = _
    rw [hZ0]
    change (Q s (Qi (τf μ) (c l (τf 1, cs (a₁, 0))))).val = _
    rw [hτf1, hcs0]
  have hYX : ∀ τ, |τ - t₀| ≤ ε → ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ < ρ →
      Y τ i (α₀ u) = Θ (u, 0, 0) := fun τ hτ u hu => H.sheetX τ (habs _ (by linarith)) u hu
  have hYZ : ∀ τ, |τ - t₀| ≤ ε → ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ < ρ →
      Y τ j (β₀ v) = Θ (0, τ - t₀, v) := fun τ hτ v hv => H.sheetZ τ v (habs _ (by linarith)) hv
  have hmemZ : ∀ τ, |τ - t₀| ≤ ε → ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ < ρ →
      ((0, τ - t₀, v) : FingerSpace k) ∈ ball (0 : FingerSpace k) ρ := fun τ hτ v hv =>
    mem_ball_fingerSpace h00 (habs _ (by linarith)) hv
  have hnorm : ∀ (y : ℝ) (v : EuclideanSpace ℝ (Fin k)) (B : ℝ), |y| ≤ B → ‖v‖ ≤ B →
      ‖((0, y, v) : FingerSpace k)‖ ≤ B := fun y v B hy hv => by
    refine max_le ?_ (max_le (by rwa [Real.norm_eq_abs]) hv)
    change ‖(0 : EuclideanSpace ℝ (Fin k))‖ ≤ B
    rw [norm_zero]
    exact (abs_nonneg y).trans hy
  have moved : ∀ lam τ, |τ - t₀| ≤ ε → ∀ l a₁, Yh lam τ l a₁ ≠ Y τ l a₁ →
      l = j ∧ ∃ v, ‖v‖ ≤ ε ∧ β₀ v = a₁ ∧ a₁ ∈ D2 := by
    intro lam τ hτ l a₁ h
    by_cases hb' : l = j ∧ a₁ ∈ D2
    swap
    · exact absurd (ite_eq_right hb') h
    obtain ⟨rfl, hD⟩ := hb'
    refine ⟨rfl, ?_⟩
    obtain ⟨v, hv, rfl⟩ := hD
    have hvρ : ‖v‖ < ρ := (mem_ball_zero_iff.1 hv).trans (by linarith)
    have h' : Φ lam (Y τ l (β₀ v)) ≠ Y τ l (β₀ v) := fun e =>
      h ((ite_eq_left (show l = l ∧ β₀ v ∈ D2 from ⟨rfl, v, hv, rfl⟩)).trans e)
    obtain ⟨q, hq₁, hq₂, hq⟩ := hΦm _ _ h'
    rw [hYZ τ hτ v hvρ] at hq
    have e := H.inj_Θ (mem_ball_zero_iff.2 (by linarith)) (hmemZ τ hτ v hvρ) hq
    rw [e] at hq₂
    exact ⟨v, hq₂, rfl, v, hv, rfl⟩
  have pushed : ∀ lam, |lam| ≤ 1 → ∀ τ, |τ - t₀| ≤ ε → ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ ≤ ε →
      Yh lam τ j (β₀ v) =
        Θ (0, τ - t₀ + lam * (ε * fingerHeight (ε⁻¹ • v) / 2), v) := by
    intro lam hlam τ hτ v hv
    have hvρ : ‖v‖ < ρ := by linarith
    have hD : β₀ v ∈ D2 := ⟨v, mem_ball_zero_iff.2 (by linarith), rfl⟩
    refine (ite_eq_left (show j = j ∧ β₀ v ∈ D2 from ⟨rfl, hD⟩)).trans ?_
    rw [hYZ τ hτ v hvρ]
    exact hΦf lam (0, τ - t₀, v) (hnorm _ _ _ (by linarith) (by linarith)) hlam
  have hh : ∀ v : EuclideanSpace ℝ (Fin k), 0 ≤ fingerHeight v ∧ fingerHeight v ≤ 4 := fun v =>
    ⟨isFingerHeight.nonneg v, isFingerHeight.le_four v⟩
  have hh0 : fingerHeight (ε⁻¹ • (0 : EuclideanSpace ℝ (Fin k))) = 4 := by
    rw [smul_zero]
    exact fingerHeight_eq_four (by rw [norm_zero]; norm_num)
  have hGinj : ∀ μ, Injective fun p : ι × HandleSphere (k + 1) =>
      Yh (1 - Real.smoothTransition μ) (τf μ) p.1 p.2 := by
    intro μ
    set E := Real.smoothTransition μ with hE
    set lam := 1 - E with hlamd
    set τ := τf μ with hτd
    have hE0 : 0 ≤ E := Real.smoothTransition.nonneg μ
    have hE1 : E ≤ 1 := Real.smoothTransition.le_one μ
    have hlam : |lam| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hτ : |τ - t₀| ≤ ε := hτfa μ
    have hτE : τ - t₀ = ε * (2 * E - 1) := by
      change s + E * (t - s) - t₀ = _
      rw [hs, ht]
      ring
    have aux : ∀ p q : ι × HandleSphere (k + 1), Yh lam τ p.1 p.2 = Yh lam τ q.1 q.2 →
        Yh lam τ p.1 p.2 ≠ Y τ p.1 p.2 → p = q := by
      rintro ⟨l, a₁⟩ ⟨l', a₂⟩ h hm
      obtain ⟨hl, v, hv, hva, -⟩ := moved lam τ hτ l a₁ hm
      change Yh lam τ l a₁ = Yh lam τ l' a₂ at h
      have hval := pushed lam hlam τ hτ v hv
      rw [← hl, hva] at hval
      set h₁ : ℝ := τ - t₀ + lam * (ε * fingerHeight (ε⁻¹ • v) / 2) with hh₁
      have hh₁b : |h₁| ≤ 3 * ε := by
        have hb₁ := hh (ε⁻¹ • v)
        have h₂ : |lam * (ε * fingerHeight (ε⁻¹ • v) / 2)| ≤ 2 * ε := by
          have h₃ : 0 ≤ ε * fingerHeight (ε⁻¹ • v) / 2 :=
            div_nonneg (mul_nonneg hε.le hb₁.1) zero_le_two
          rw [abs_mul, abs_of_nonneg h₃]
          refine (mul_le_of_le_one_left h₃ hlam).trans ?_
          nlinarith [hb₁.2]
        exact (abs_add_le _ _).trans (by linarith)
      have hP : ((0, h₁, v) : FingerSpace k) ∈ ball (0 : FingerSpace k) ρ :=
        mem_ball_fingerSpace h00 (by linarith) (by linarith)
      rw [hval] at h
      by_cases hm' : Yh lam τ l' a₂ ≠ Y τ l' a₂
      · obtain ⟨hl', v', hv', hva', -⟩ := moved lam τ hτ l' a₂ hm'
        have hval' := pushed lam hlam τ hτ v' hv'
        rw [← hl', hva'] at hval'
        rw [hval'] at h
        have e := H.inj_Θ hP (mem_ball_fingerSpace h00 (by
          have hb₁ := hh (ε⁻¹ • v')
          have h₃ : 0 ≤ ε * fingerHeight (ε⁻¹ • v') / 2 :=
            div_nonneg (mul_nonneg hε.le hb₁.1) zero_le_two
          have h₂ : |lam * (ε * fingerHeight (ε⁻¹ • v') / 2)| ≤ 2 * ε := by
            rw [abs_mul, abs_of_nonneg h₃]
            refine (mul_le_of_le_one_left h₃ hlam).trans ?_
            nlinarith [hb₁.2]
          exact (abs_add_le _ _).trans_lt (by linarith)) (by linarith)) h
        have ev : v = v' := congrArg (fun q : FingerSpace k => q.2.2) e
        refine Prod.ext (hl.trans hl'.symm) ?_
        change a₁ = a₂
        rw [← hva, ← hva', ev]
      · have hY' : Y τ l' a₂ = Θ (0, h₁, v) := (not_not.1 hm').symm.trans h.symm
        rcases hnear τ (by linarith) l' a₂ (0, h₁, v)
          ((hnorm h₁ v (3 * ε) hh₁b (by linarith)).trans_lt (by linarith)) hY'
          with ⟨hli, u, hu, hua⟩ | ⟨hlj, v', hv', hva'⟩
        · have huρ : ‖u‖ < ρ := (mem_ball_zero_iff.1 hu).trans (by linarith)
          rw [hli, ← hua, hYX τ hτ u huρ] at hY'
          have e := H.inj_Θ (mem_ball_fingerSpace huρ (by rwa [abs_zero]) h00) hP hY'
          have ev : (0 : EuclideanSpace ℝ (Fin k)) = v :=
            congrArg (fun q : FingerSpace k => q.2.2) e
          have eh : (0 : ℝ) = h₁ := congrArg (fun q : FingerSpace k => q.2.1) e
          rw [hh₁, ← ev, hh0, hτE, hlamd] at eh
          exact absurd eh (by nlinarith)
        · have hv'ρ : ‖v'‖ < ρ := (mem_ball_zero_iff.1 hv').trans (by linarith)
          rw [hlj, ← hva', hYZ τ hτ v' hv'ρ] at hY'
          have e := H.inj_Θ (hmemZ τ hτ v' hv'ρ) hP hY'
          have ev : v' = v := congrArg (fun q : FingerSpace k => q.2.2) e
          refine Prod.ext (hl.trans hlj.symm) ?_
          change a₁ = a₂
          rw [← hva, ← hva', ev]
    rintro p q h
    change Yh lam τ p.1 p.2 = Yh lam τ q.1 q.2 at h
    by_cases hm : Yh lam τ p.1 p.2 ≠ Y τ p.1 p.2
    · exact aux p q h hm
    by_cases hm' : Yh lam τ q.1 q.2 ≠ Y τ q.1 q.2
    · exact (aux q p h.symm hm').symm
    have eY : Y τ p.1 p.2 = Y τ q.1 q.2 := (not_not.1 hm).symm.trans (h.trans (not_not.1 hm'))
    have ec : c p.1 (τ, (p.2, 0)) = c q.1 (τ, (q.2, 0)) := by
      rw [← H.right_inv τ (c p.1 (τ, (p.2, 0))), ← H.right_inv τ (c q.1 (τ, (q.2, 0)))]
      exact congrArg (Q τ) eY
    by_contra hne
    have hτt : τ = t₀ := hfree' τ (hτfm μ) p.1 p.2 q.1 q.2 ec hne
    have hEh : E = 1 / 2 := by
      rw [hτt, sub_self] at hτE
      rcases mul_eq_zero.1 hτE.symm with h' | h'
      · exact absurd h' hε.ne'
      · linarith
    have hzZ : Yh lam τ j (β₀ 0) ≠ Y τ j (β₀ 0) := by
      have h0ε : ‖(0 : EuclideanSpace ℝ (Fin k))‖ ≤ ε := by
        rw [norm_zero]
        exact hε.le
      rw [pushed lam hlam τ hτ 0 h0ε, hYZ τ hτ 0 h00]
      intro e
      have hb₂ : |τ - t₀ + lam * (ε * fingerHeight (ε⁻¹ • (0 : EuclideanSpace ℝ (Fin k))) / 2)|
          < ρ := by
        rw [hh0, hτt, sub_self, zero_add, hlamd, hEh, abs_of_nonneg (by linarith)]
        linarith
      have e' := H.inj_Θ (mem_ball_fingerSpace h00 hb₂ h00) (hmemZ τ hτ 0 h00) e
      have eh := congrArg (fun q : FingerSpace k => q.2.1) e'
      change τ - t₀ + lam * (ε * fingerHeight (ε⁻¹ • (0 : EuclideanSpace ℝ (Fin k))) / 2) =
        τ - t₀ at eh
      rw [hh0, hlamd, hEh] at eh
      linarith
    rw [hτt] at ec
    rcases H.unique _ _ _ _ ec hne with ⟨-, h₂⟩ | ⟨h₁, -⟩
    · have hqj : q.1 = j := congrArg Prod.fst h₂
      have hqa : q.2 = β₀ 0 := congrArg Prod.snd h₂
      exact hm' (by rw [hqj, hqa]; exact hzZ)
    · have hpj : p.1 = j := congrArg Prod.fst h₁
      have hpa : p.2 = β₀ 0 := congrArg Prod.snd h₁
      exact hm (by rw [hpj, hpa]; exact hzZ)
  have hfreeG : ∀ μ ∈ Icc (0 : ℝ) 1, μ ∉ crossingTimes G := by
    rintro μ - ⟨-, p, q, hpq, h⟩
    rw [coreG, coreG] at h
    exact hpq (hGinj μ (hQval h))
  have hfreeL : ∀ μ ∈ Icc (0 : ℝ) 1, μ ∉ crossingTimes L := by
    rintro μ - ⟨-, p, q, hpq, h⟩
    rw [coreL, coreL] at h
    have h' := hQval h
    have h'' : c p.1 (t, (p.2, 0)) = c q.1 (t, (q.2, 0)) := by
      rw [← H.right_inv (τf μ) (c p.1 (t, (p.2, 0))), ← H.right_inv (τf μ) (c q.1 (t, (q.2, 0)))]
      exact congrArg (Q (τf μ)) h'
    exact hpq (hinjc t (right_mem_Icc.2 hst) htne h'')
  have coreK1 : ∀ p, trackCore K' p 1 = trackCore G p 0 := fun p => by
    change (K' p.1 (1, (p.2, 0))).1.1 = (G p.1 (0, (p.2, 0))).1.1
    rw [hG0]
  have hfree1 : (1 : ℝ) ∉ crossingTimes K' := by
    rintro ⟨-, p, q, hpq, h⟩
    refine hfreeG 0 (left_mem_Icc.2 zero_le_one) ⟨left_mem_Icc.2 zero_le_one, p, q, hpq, ?_⟩
    rwa [← coreK1, ← coreK1]
  obtain ⟨h', hh', hs'⟩ := exists_shrinking_tubeSystem P K' hK't g hg hK0 1
    (right_mem_Icc.2 zero_le_one) hfree1
  obtain ⟨g₂, hg₂, hs₂⟩ := exists_shrinking_tubeSystem P L hLt g' hg' hL0 1
    (right_mem_Icc.2 zero_le_one) (hfreeL 1 (right_mem_Icc.2 zero_le_one))
  have sh1 : IsShrinking L g' 0 := fun l =>
    ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun a₁ b' => by rw [one_smul, hL0]⟩
  have sh3 : IsShrinking G h' 0 := fun l => by
    obtain ⟨r, hr, hr0, he⟩ := hs' l
    exact ⟨r, hr, hr0, fun a₁ b' => by rw [hG0]; exact he a₁ b'⟩
  have sh4 : IsShrinking G g₂ 1 := fun l => by
    obtain ⟨r, hr, hr0, he⟩ := hs₂ l
    exact ⟨r, hr, hr0, fun a₁ b' => by rw [hG1]; exact he a₁ b'⟩
  have r1 := relations_eq_of_isShrinking P L hLt 0 1 le_rfl zero_le_one le_rfl hfreeL
    g' g₂ hg' hg₂ sh1 hs₂
  have r2 := relations_eq_of_isShrinking P G hGt 0 1 le_rfl zero_le_one le_rfl hfreeG
    h' g₂ hh' hg₂ sh3 sh4
  have shg : IsShrinking K g s := fun l => by
    refine ⟨fun b' => κ * (√(1 + ‖b'‖ ^ 2))⁻¹, ?_, fun b' => ?_, fun a₁ b' => ?_⟩
    · exact continuous_const.mul (((continuous_const.add (continuous_norm.pow 2)).sqrt).inv₀
        fun b' => (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖b'‖ ^ 2 by positivity)).ne')
    · exact mul_pos hκ0 (inv_pos.2 (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖b'‖ ^ 2 by positivity)))
    · rw [hge, hcsg]
  have shg' : IsShrinking K g' t := fun l => by
    refine ⟨fun b' => κ * (√(1 + ‖b'‖ ^ 2))⁻¹, ?_, fun b' => ?_, fun a₁ b' => ?_⟩
    · exact continuous_const.mul (((continuous_const.add (continuous_norm.pow 2)).sqrt).inv₀
        fun b' => (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖b'‖ ^ 2 by positivity)).ne')
    · exact mul_pos hκ0 (inv_pos.2 (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖b'‖ ^ 2 by positivity)))
    · rw [hge', hcsg]
  have shK : IsShrinking K' g 0 := fun l =>
    ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun a₁ b' => by rw [one_smul, hK0]⟩
  have hεball : ∀ v : FingerSpace k, ε • ν v ∈ ball (0 : FingerSpace k) ρ := fun v => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]
    refine (mul_le_mul_of_nonneg_left (hνM v) hε.le).trans_lt ?_
    have h := (le_div_iff₀ (show (0 : ℝ) < 2 * (Mν + 1) by positivity)).1 h5
    nlinarith
  set Θf : FingerSpace k → P.manifold := fun v => (Q s (Θ (ε • ν v))).val with hΘf
  have hsc : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin k) => ε • u := contDiff_const_smul ε
  have hsheet : ∀ γ : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ γ → IsOpenEmbedding γ →
      (∀ u, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) γ u)) →
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ (fun u => γ (ε • u)) ∧
      IsOpenEmbedding (fun u => γ (ε • u)) ∧
      ∀ u, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) (fun u => γ (ε • u)) u) := by
    intro γ hγs hγo hγd
    refine ⟨hγs.comp hsc.contMDiff, hγo.comp (Homeomorph.smulOfNeZero ε hε.ne').isOpenEmbedding,
      fun u => bijective_mfderiv_comp (g := γ) (f := fun u => ε • u)
        (hγs.mdifferentiableAt (by simp)) (hsc.contMDiff.mdifferentiableAt (by simp)) (hγd _) ?_⟩
    rw [mfderiv_eq_fderiv, fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id]
    refine ⟨fun x y h => smul_right_injective (EuclideanSpace ℝ (Fin k)) hε.ne' h, fun y => ?_⟩
    exact ⟨ε⁻¹ • y, smul_inv_smul₀ hε.ne' y⟩
  obtain ⟨αs, αo, αd⟩ := hsheet α₀ H.smooth_α H.open_α H.bij_α
  obtain ⟨βs, βo, βd⟩ := hsheet β₀ H.smooth_β H.open_β H.bij_β
  have hνsc : ContDiff ℝ ∞ fun v : FingerSpace k => ε • ν v := hνs.const_smul ε
  have hΘat : ∀ v, ContMDiffAt 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞
      (fun v => Θ (ε • ν v)) v := fun v =>
    (H.smooth_Θ.contMDiffAt (isOpen_ball.mem_nhds (hεball v))).comp v hνsc.contMDiff.contMDiffAt
  have hΘfs : ContMDiff 𝓘(ℝ, FingerSpace k) (manifoldModel (2 * k + 1)) ∞ Θf := fun v =>
    ManifoldInterior.contMDiff_val.contMDiffAt.comp v ((hQs s).contMDiffAt.comp v (hΘat v))
  have hΘfd : ∀ v, Bijective (mfderiv 𝓘(ℝ, FingerSpace k) (manifoldModel (2 * k + 1)) Θf v) := by
    intro v
    have b₀ : Bijective (mfderiv 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, FingerSpace k)
        (fun v => ε • ν v) v) := by
      rw [mfderiv_eq_fderiv, fderiv_fun_const_smul (hνs.differentiable (by simp) v)]
      have hi : Injective (ε • fderiv ℝ ν v) := fun x y h =>
        hνd v (smul_right_injective (FingerSpace k) hε.ne' h)
      exact ⟨hi, (LinearMap.injective_iff_surjective (f := (ε • fderiv ℝ ν v).toLinearMap)).1 hi⟩
    have b₁ : Bijective (mfderiv 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
        (fun v => Θ (ε • ν v)) v) :=
      bijective_mfderiv_comp (g := Θ) (f := fun v => ε • ν v)
        ((H.smooth_Θ.contMDiffAt (isOpen_ball.mem_nhds (hεball v))).mdifferentiableAt (by simp))
        (hνsc.contMDiff.mdifferentiableAt (by simp)) (H.bij_Θ _ (hεball v)) b₀
    have b₂ : Bijective (mfderiv 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
        (fun v => Q s (Θ (ε • ν v))) v) :=
      bijective_mfderiv_comp (g := Q s) (f := fun v => Θ (ε • ν v))
        ((hQs s).mdifferentiableAt (by simp)) ((hΘat v).mdifferentiableAt (by simp)) (hQd _ _) b₁
    exact bijective_mfderiv_comp (g := ManifoldInterior.val) (f := fun v => Q s (Θ (ε • ν v)))
      (ManifoldInterior.contMDiff_val.mdifferentiableAt (by simp))
      (((hQs s).contMDiffAt.comp v (hΘat v)).mdifferentiableAt (by simp))
      (bijective_mfderiv_interiorVal _) b₂
  have hΘfo : IsOpenEmbedding Θf := by
    have hl : IsLocalDiffeomorph 𝓘(ℝ, FingerSpace k) (manifoldModel (2 * k + 1)) ∞ Θf :=
      isLocalDiffeomorph_of_bijective_mfderiv hΘfs hΘfd fun v => ManifoldInterior.val_mem _
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hΘfs.continuous (fun x y h => ?_)
      hl.isLocalHomeomorph.isOpenMap
    have h' := H.inj_Θ (hεball x) (hεball y) (hQval h)
    exact hνi (smul_right_injective (FingerSpace k) hε.ne' h')
  have hΘfv : ∀ v : FingerSpace k, ‖v‖ ≤ 20 → Θf v = (Q s (Θ (ε • v))).val := fun v hv => by
    change (Q s (Θ (ε • ν v))).val = _
    rw [hνid v hv]
  have hsε : |s - t₀| ≤ ε := hsa.le
  have hY0 : ∀ l a₁, Yh 0 s l a₁ = Y s l a₁ := fun l a₁ => by
    change (if l = j ∧ a₁ ∈ D2 then Φ 0 (Y s l a₁) else Y s l a₁) = _
    rw [hΦ0, ite_self]
  have hsmall : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ ≤ 20 → ‖ε • u‖ ≤ 20 * ε := fun u hu => by
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hu hε.le
  have hlin : IsLinearCrossing K' i j (fun u => α₀ (ε • u)) (fun u => β₀ (ε • u)) Θf 0 1 := by
    refine
      { lt := zero_lt_one
        smooth_sheetX := αs
        smooth_sheetZ := βs
        isOpenEmbedding_sheetX := αo
        isOpenEmbedding_sheetZ := βo
        bijective_sheetX := αd
        bijective_sheetZ := βd
        smooth_chart := hΘfs
        isOpenEmbedding_chart := hΘfo
        bijective_chart := hΘfd
        separate := fun hij => ?_
        core_sheetX := fun τ hτ u hu => ?_
        core_sheetZ := fun τ hτ v hv => ?_
        static := fun τ hτ p hp => ?_
        avoid := fun p hp => ?_
        injective_core := ?_ }
    · have hsub : ∀ γ : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1),
          (fun u => γ (ε • u)) '' closedBall 0 20 ⊆ γ '' ball 0 ρ := by
        rintro γ _ ⟨u, hu, rfl⟩
        refine ⟨ε • u, mem_ball_zero_iff.2 ?_, rfl⟩
        linarith [hsmall u (mem_closedBall_zero_iff.1 hu)]
      exact (H.disjoint hij).mono (hsub α₀) (hsub β₀)
    · have huρ : ‖ε • u‖ < ρ := by linarith [hsmall u hu]
      have hn : ‖((u, 0, 0) : FingerSpace k)‖ ≤ 20 :=
        max_le hu (max_le (by change ‖(0 : ℝ)‖ ≤ 20; simp)
          (by change ‖(0 : EuclideanSpace ℝ (Fin k))‖ ≤ 20; simp))
      have hb' : ¬(i = j ∧ α₀ (ε • u) ∈ D2) := by
        rintro ⟨hij, v, hv, e⟩
        exact Set.disjoint_left.1 (H.disjoint hij)
          (mem_image_of_mem α₀ (mem_ball_zero_iff.2 huρ))
          ⟨v, mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hv).trans (by linarith)), e⟩
      rw [coreK, hΘfv _ hn]
      have e₁ : Yh τ s i (α₀ (ε • u)) = Y s i (α₀ (ε • u)) := ite_eq_right hb'
      have e₂ : ε • ((u, 0, 0) : FingerSpace k) = (ε • u, 0, 0) := by
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · exact smul_zero ε
        · exact smul_zero ε
      rw [e₁, hYX s hsε _ huρ, e₂]
    · have hvρ : ‖ε • v‖ < ρ / 2 := by linarith [hsmall v hv]
      have hτ1 : |τ| ≤ 1 := by
        rw [abs_of_nonneg hτ.1]
        exact hτ.2
      have hb' := hh v
      have hx : |τ * fingerHeight v / 2 - 1| ≤ 1 := by
        have h₁ := mul_nonneg hτ.1 hb'.1
        have h₂ : τ * fingerHeight v ≤ 4 := (mul_le_of_le_one_left hb'.1 hτ.2).trans hb'.2
        rw [abs_le]
        constructor <;> linarith
      have ex : (τ - 0) / (1 - 0) * fingerHeight v / 2 - 1 = τ * fingerHeight v / 2 - 1 := by
        rw [sub_zero, sub_zero, div_one]
      have hn : ‖((0, τ * fingerHeight v / 2 - 1, v) : FingerSpace k)‖ ≤ 20 :=
        hnorm _ _ _ (hx.trans (by norm_num)) hv
      rw [coreK, ex, hΘfv _ hn]
      have hD : β₀ (ε • v) ∈ D2 := ⟨ε • v, mem_ball_zero_iff.2 hvρ, rfl⟩
      have e₁ : Yh τ s j (β₀ (ε • v)) = Φ τ (Y s j (β₀ (ε • v))) :=
        ite_eq_left (show j = j ∧ β₀ (ε • v) ∈ D2 from ⟨rfl, hD⟩)
      have hw : ‖((0, -ε, ε • v) : FingerSpace k)‖ ≤ ρ / 4 :=
        hnorm _ _ _ (by rw [abs_neg, abs_of_pos hε]; linarith) (by linarith [hsmall v hv])
      have e₂ : ε • ((0, τ * fingerHeight v / 2 - 1, v) : FingerSpace k) =
          (0, -ε + τ * (ε * fingerHeight (ε⁻¹ • (ε • v)) / 2), ε • v) := by
        rw [inv_smul_smul₀ hε.ne']
        refine Prod.ext (smul_zero ε) (Prod.ext ?_ rfl)
        change ε * (τ * fingerHeight v / 2 - 1) = -ε + τ * (ε * fingerHeight v / 2)
        ring
      rw [e₁, hYZ s hsε _ (by linarith), hs0, hΦf τ _ hw hτ1, e₂]
    · rw [coreK, coreK, hY0]
      have e : Yh τ s p.1 p.2 = Y s p.1 p.2 := by
        by_contra hm
        obtain ⟨hl, v, hv, hva, -⟩ := moved τ s hsε p.1 p.2 hm
        refine hp ⟨hl, ε⁻¹ • v, mem_closedBall_zero_iff.2 ?_, ?_⟩
        · rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_eq_div, div_le_one hε]
          exact hv
        · change β₀ (ε • ε⁻¹ • v) = p.2
          rw [smul_inv_smul₀ hε.ne', hva]
      rw [e]
    · obtain ⟨v, hv, e⟩ := hp
      have hv20 : ‖v‖ ≤ 20 := mem_closedBall_zero_iff.1 hv
      rw [coreK, hY0, hΘfv v hv20] at e
      have eY : Y s p.1 p.2 = Θ (ε • v) := (hQval e).symm
      have hεv : ‖ε • v‖ ≤ 20 * ε := by
        rw [norm_smul, Real.norm_of_nonneg hε.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hv20 hε.le
      have h1v : ‖v.1‖ ≤ 20 := (norm_fst_le v).trans hv20
      have h3v : ‖v.2.2‖ ≤ 20 := ((norm_snd_le v.2).trans (norm_snd_le v)).trans hv20
      have hεvb : ε • v ∈ ball (0 : FingerSpace k) ρ := mem_ball_zero_iff.2 (by linarith)
      rcases hnear s (by linarith) p.1 p.2 (ε • v) (by linarith) eY
        with ⟨hli, u, hu, hua⟩ | ⟨hlj, v', hv', hva'⟩
      · have huρ : ‖u‖ < ρ := (mem_ball_zero_iff.1 hu).trans (by linarith)
        rw [hli, ← hua, hYX s hsε u huρ] at eY
        have e' := H.inj_Θ (mem_ball_fingerSpace huρ (by rwa [abs_zero]) h00) hεvb eY
        have eu : u = ε • v.1 := congrArg (fun q : FingerSpace k => q.1) e'
        refine Or.inl ⟨hli, v.1, mem_closedBall_zero_iff.2 h1v, ?_⟩
        change α₀ (ε • v.1) = p.2
        rw [← eu, hua]
      · have hv'ρ : ‖v'‖ < ρ := (mem_ball_zero_iff.1 hv').trans (by linarith)
        rw [hlj, ← hva', hYZ s hsε v' hv'ρ] at eY
        have e' := H.inj_Θ (hmemZ s hsε v' hv'ρ) hεvb eY
        have ev : v' = ε • v.2.2 := congrArg (fun q : FingerSpace k => q.2.2) e'
        refine Or.inr ⟨hlj, v.2.2, mem_closedBall_zero_iff.2 h3v, ?_⟩
        change β₀ (ε • v.2.2) = p.2
        rw [← ev, hva']
    · intro p q h
      change trackCore K' (p.1, p.2) 0 = trackCore K' (q.1, q.2) 0 at h
      rw [coreK, coreK, hY0, hY0] at h
      have h' := hQval h
      refine hinjc s (left_mem_Icc.2 hst) hsne ?_
      change c p.1 (s, (p.2, 0)) = c q.1 (s, (q.2, 0))
      rw [← H.right_inv s (c p.1 (s, (p.2, 0))), ← H.right_inv s (c q.1 (s, (q.2, 0)))]
      exact congrArg (Q s) h'
  exact ⟨s, ⟨has, by rw [hs]; linarith⟩, t, ⟨by rw [ht]; linarith, htb'⟩, g, g', hg, hg', shg,
    shg', K', i, j, _, _, Θf, 0, 1, g, h', hg, hh', hK't, hlin, shK, hs', rfl, r2.trans r1.symm⟩

end

end Novikov.WallSurgery.Odd
