module

public import Novikov.WallSurgery.Odd.TrackFingerEnd

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y] [CWComplex (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => FingerSpace k

theorem relations_eq_of_fingerTubes (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    {ι : Type} [Fintype ι] (K : ι → TubeTrack U P.map k) (hK : IsTubeTrack K)
    {K₀ : ι → TubeTrack U P.map k} {i j : ι} {α β : F₂ → S} {Θ : V → P.manifold} {N : ℕ}
    (C : CrossData K₀ i j α β Θ N) {s t : ℝ} {β₀ : ι → F₁ → F₁}
    (hK₀v : ∀ l τ a v, K₀ l (τ, (a, v)) = K l (s + τ * (t - s), (a, β₀ l v)))
    (hβ₀ : ∀ l, ∃ sf : F₁ → ℝ, Continuous sf ∧ (∀ v, 0 < sf v) ∧ ∀ v, β₀ l v = sf v • v)
    (h' : ι → FramedTube U P.map k) (hh' : P.IsTubeSystem h') (ht : IsShrinking K h' t)
    {f H G : ι → FramedTube U P.map k} (hf : P.IsTubeSystem f) (hH : P.IsTubeSystem H)
    (hG : P.IsTubeSystem G) {a : Multiplicative (Fin d → ℤ)} {ℓ : (F₂ × ℝ) ≃L[ℝ] F₁}
    {m : F₁ ≃L[ℝ] ℝ × F₂} {r σ κ : ℝ} (hstr : IsStraightened f H i j a ℓ m r)
    (hp : IsFingerParameters f H i j ℓ m r 0 0 σ κ)
    (hoffG : ∀ l, l ≠ j → ∀ p, G l p = H l (capShrink κ 1 p))
    (hinner : ∀ p, p.1 ∈ germBall (k := k) true 0 (σ * squash 2) →
      G j p = a⁻¹ • f i (fingerMap ℓ m σ κ 0 0 1 p))
    (houter : ∀ p, p.1 ∉ germBall (k := k) true 0 (σ * squash 2) → G j p = H j (capShrink κ 1 p))
    {lam ε₀ ρf : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 100) (hε : 0 < ε₀) (hε4 : ε₀ ≤ 1 / 4)
    (hrρ : r ≤ ρf)
    (hgf : ∀ (x u : F₂) (s : ℝ), ‖x‖ ≤ 1 → ‖u‖ ≤ ρf → |s| ≤ 6 →
      (f i (capSphere' false u, ℓ (x, s))).1.1 = Θ (ε₀ • u, lam * s, lam • x))
    {Z : ι → ℝ → S × F₁ → S × F₁} {γ : ι → ℝ → S → S} (hZ : ∀ l, IsSourceMove (Z l) (γ l))
    (hup : ∀ x : F₂, ‖x‖ ≤ 1 / 4 → γ j 1 (capSphere' true x) = β (lam • x))
    {L : C(ℝ × Cover U P.map, Cover U P.map)} (hL : IsPushLift Θ N L)
    {ψ : F₁ → F₁} (hψ : IsRadial ψ)
    (hHin : ∀ l p, l = j → γ l 1 p.1 ∈ β '' closedBall 0 20 →
      H l p = L ((1 - 3 * lam) / 2, K₀ l (0, Z l 1 (p.1, ψ p.2))))
    (hHout : ∀ l p, ¬(l = j ∧ γ l 1 p.1 ∈ β '' closedBall 0 20) →
      H l p = K₀ l (0, Z l 1 (p.1, ψ p.2)))
    (thin : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (p : S × F₁) (x : F₂), 10 ≤ ‖x‖ → ‖x‖ ≤ 20 →
      γ j 1 p.1 = β x → (K₀ j (τ, Z j 1 (p.1, ψ p.2))).1.1 ∉ Θ '' shearBox k) :
    hG.relations = hh'.relations := by
  classical
  have hσ := hp.σpos
  have hσ4 := hp.σlt
  have hκ := hp.κpos
  have hσr : σ < r := by
    have h := hp.x1r
    rwa [norm_zero, zero_add] at h
  set σa : ℝ := (1 - 3 * lam) / 2 with hσa
  have hσa0 : 0 ≤ σa := by
    rw [hσa]
    linarith
  have hσa2 : σa ≤ 1 / 2 := by
    rw [hσa]
    linarith
  set st : ℝ → ℝ := Real.smoothTransition with hst
  have hst0 : ∀ θ, 0 ≤ st θ := Real.smoothTransition.nonneg
  have hst1 : ∀ θ, st θ ≤ 1 := Real.smoothTransition.le_one
  have hsts : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff
  have hstz : st 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hsto : st 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have h2l : ∀ θ, 0 ≤ st θ * (2 * lam) ∧ st θ * (2 * lam) ≤ 1 / 50 := by
    intro θ
    have h₁ := mul_le_of_le_one_left (show 0 ≤ 2 * lam by positivity) (hst1 θ)
    exact ⟨mul_nonneg (hst0 θ) (by positivity), by linarith⟩
  have hsq2 : 0 < squash 2 := by
    have h := strictMono_squash (show (0 : ℝ) < 2 by norm_num)
    have e : squash 0 = 0 := by
      unfold squash
      rw [zero_div]
    rwa [e] at h
  have hsq21 : squash 2 < 1 := squash_lt_one' 2
  have h32 : σ * squash (3 / 2) < σ * squash 2 :=
    mul_lt_mul_of_pos_left (strictMono_squash (by norm_num)) hσ
  have hσsq : σ * squash 2 < σ := mul_lt_of_lt_one_right hσ hsq21
  set cs : S × F₁ → S × F₁ := capShrink κ 1 with hcs
  have hcsR := isRadial_capRadial (k := k) hκ
  have hcsv : ∀ p : S × F₁, cs p = (p.1, capRadial κ 1 p.2) := fun _ => rfl
  have hcsm : ContMDiff (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ cs :=
    contMDiff_fst.prodMk (hcsR.smooth.contMDiff.comp contMDiff_snd)
  have hcsd : IsLocalDiffeomorph (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ cs := fun p =>
    isLocalDiffeomorphAt_prodMap ((Diffeomorph.refl (𝓡 k) S ∞).isLocalDiffeomorph p.1)
      (hcsR.isLocalDiffeomorph p.2)
  have hcs0 : ∀ b : S, cs (b, 0) = (b, 0) := fun b => by
    rw [hcsv, hcsR.zero]
  have hHl : ∀ l, IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (H l p).1.1 := fun l => (hH.framed l).isSmoothOpenEmbedding.isLocalDiffeomorph
  have hGl : ∀ l, IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (G l p).1.1 := fun l => (hG.framed l).isSmoothOpenEmbedding.isLocalDiffeomorph
  have hfl : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (f i p).1.1 := (hf.framed i).isSmoothOpenEmbedding.isLocalDiffeomorph
  set qH : TubeTrack U P.map k := (H j).comp ⟨fun q : ℝ × (S × F₁) => cs q.2,
    hcsm.continuous.comp continuous_snd⟩ with hqH
  have hqHs : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1)) ∞
      fun x => (qH x).1.1 := (hHl j).contMDiff.comp (hcsm.comp contMDiff_snd)
  have hqHd : ∀ θ, IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (qH (θ, p)).1.1 := fun _ p =>
    IsLocalDiffeomorphAt.comp (hf := hcsd p) (hg := hHl j _)
  have hγc : Continuous (γ j 1) := by
    have h₁ : Continuous fun b : S => (Z j 1 (b, (0 : F₁))).1 :=
      continuous_fst.comp ((hZ j).continuous.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    have e : (fun b : S => (Z j 1 (b, (0 : F₁))).1) = γ j 1 := funext fun b => by
      rw [(hZ j).core]
    rwa [e] at h₁
  have hqHthin : ∀ θ (p : S × F₁) (x : F₂), 10 ≤ ‖x‖ → ‖x‖ ≤ 20 → γ j 1 p.1 = β x →
      (qH (θ, p)).1.1 ∉ Θ '' shearBox k := by
    intro θ p x h10 h20 e
    have hmem : γ j 1 p.1 ∈ β '' closedBall 0 20 := ⟨x, mem_closedBall_zero_iff.2 h20, e.symm⟩
    change (H j (cs p)).1.1 ∉ _
    have h₁ := thin 0 (left_mem_Icc.2 zero_le_one) (p.1, capRadial κ 1 p.2) x h10 h20 e
    rw [hcsv, hHin j (p.1, capRadial κ 1 p.2) rfl hmem, hL.fixed _ _ h₁]
    exact h₁
  obtain ⟨Λm, hms, hmd, hmin, hmout⟩ := exists_maskedPush C.chart hL β
    C.isOpenEmbedding_sheetZ (γ j 1) hγc qH hqHs hqHd (fun θ => st θ * (2 * lam))
    (hsts.mul contDiff_const) (fun θ => by
      rw [abs_of_nonneg (h2l θ).1]
      exact (h2l θ).2.trans (by norm_num)) hqHthin
  set W : Set S := germBall (k := k) true 0 (σ * squash 2) with hW
  set xc : S × F₁ → F₂ := fun p => (capCoord (d := k) (m := k) true p).1 with hxc
  have hWd : ∀ p : S × F₁, p.1 ∈ W → p ∈ capDomain (m := k) true ∧ ‖xc p‖ < σ * squash 2 ∧
      capSphere' true (xc p) = p.1 := by
    intro p hpW
    obtain ⟨h₁, h₂⟩ := hpW
    have h₃ : ‖xc p‖ < σ * squash 2 := by
      change ‖(capCoord (d := k) (m := k) true (p.1, 0)).1 - 0‖ < _ at h₂
      rw [sub_zero] at h₂
      exact h₂
    exact ⟨h₁, h₃, congrArg Prod.fst (capPar_capCoord (d := k) (m := k) (p := p) h₁)⟩
  have hdom : ∀ p : S × F₁, p.1 ∈ W → germParam m κ p ∈ chartOmega σ (0 : F₂) 0 := by
    intro p hpW
    obtain ⟨h₁, h₂, -⟩ := hWd p hpW
    refine hp.dom p h₁ ?_
    rwa [sub_zero]
  have hdom' : ∀ p : S × F₁, p.1 ∈ W → germParam m κ p ∈ slideDomain σ ∧
      ‖(germParam m κ p).2.2‖ < σ := by
    intro p hpW
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hdom p hpW
    rw [smul_zero, sub_zero] at h₃ h₄
    exact ⟨⟨h₃, h₁, h₂⟩, h₄⟩
  have hv' : ∀ v : F₁, ‖capRadial κ 1 v‖ < r := by
    intro v
    rw [capRadial_one_eq, norm_smul, Real.norm_of_nonneg hκ.le]
    exact (mul_le_of_le_one_right hκ.le (norm_ballSquash_lt_one v).le).trans_lt hp.κr
  have hHg : ∀ p : S × F₁, p.1 ∈ W → H j (cs p) = a⁻¹ • f i (capSphere' false
      (germParam m κ p).2.2, ℓ ((germParam m κ p).1, (germParam m κ p).2.1 - 3)) := by
    intro p hpW
    obtain ⟨-, h₂, h₃⟩ := hWd p hpW
    have h₄ := hstr.germ (xc p) (capRadial κ 1 p.2) (h₂.trans (hσsq.trans hσr)) (hv' p.2)
    rw [h₃] at h₄
    exact h₄
  have hfour : ∀ x : F₂, ‖x‖ < σ → fingerHeight (lam • x) = 4 := by
    intro x hx
    refine fingerHeight_eq_four ?_
    have h₁ : ‖lam • x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le]
      have h₂ := mul_le_mul hlam1 (hx.le.trans hσ4.le) (norm_nonneg x) (by norm_num)
      linarith
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    linarith
  have hfm : ∀ (x u : F₂) (t' : ℝ), ‖x‖ < σ → ‖u‖ < σ → -4 ≤ t' → t' ≤ 6 →
      (f i (capSphere' false u, ℓ (x, t'))).1.1 = Θ (ε₀ • u, lam * t', lam • x) := by
    intro x u t' hx hu h₁ h₂
    refine hgf x u t' (hx.le.trans (hσ4.le.trans (by norm_num)))
      (hu.le.trans (hσr.le.trans hrρ)) ?_
    rw [abs_le]
    constructor <;> linarith
  have hpush : ∀ p : S × F₁, p.1 ∈ W → ∀ θ, a⁻¹ • f i (capSphere' false (germParam m κ p).2.2,
      ℓ ((germParam m κ p).1, (germParam m κ p).2.1 + 4 * st θ - 3)) =
        L (st θ * (2 * lam), H j (cs p)) := by
    intro p hpW θ
    obtain ⟨hD, hu⟩ := hdom' p hpW
    obtain ⟨hx, ht₁, ht₂⟩ := hD
    set x := (germParam m κ p).1 with hxdef
    set u := (germParam m κ p).2.2 with hudef
    set tt := (germParam m κ p).2.1 with httdef
    have hc₁ : Continuous fun θ : ℝ =>
        a⁻¹ • f i (capSphere' false u, ℓ (x, tt + 4 * st θ - 3)) :=
      (continuous_const_smul a⁻¹).comp ((f i).continuous.comp (continuous_const.prodMk
        (ℓ.continuous.comp (continuous_const.prodMk
          ((continuous_const.add (continuous_const.mul hsts.continuous)).sub continuous_const)))))
    have hc₂ : Continuous fun θ : ℝ => L (st θ * (2 * lam), H j (cs p)) :=
      L.continuous.comp ((hsts.continuous.mul continuous_const).prodMk continuous_const)
    refine cover_eq_of_fst ⟨_, hc₁⟩ ⟨_, hc₂⟩ (fun θ => ?_) 0 ?_ θ
    · change (f i (capSphere' false u, ℓ (x, tt + 4 * st θ - 3))).1.1 =
        (L (st θ * (2 * lam), H j (cs p))).1.1
      have e₀ : (H j (cs p)).1.1 = Θ (ε₀ • u, lam * (tt - 3), lam • x) := by
        rw [hHg p hpW]
        exact hfm x u (tt - 3) hx hu (by linarith) (by linarith)
      rw [hL.val, e₀, ambientPush_chart C.chart,
        hfm x u (tt + 4 * st θ - 3) hx hu (by linarith [hst0 θ]) (by linarith [hst1 θ])]
      have hε₁ : ‖ε₀ • u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hε.le]
        have h₁ := mul_le_mul hε4 (hu.le.trans hσ4.le) (norm_nonneg _) (by norm_num)
        linarith
      have hb : ∀ t' : ℝ, -4 ≤ t' → t' ≤ 6 → |lam * t'| ≤ 4 := by
        intro t' h₁ h₂
        rw [abs_mul, abs_of_pos hlam]
        have h₃ := mul_le_mul hlam1 (show |t'| ≤ 6 by
          rw [abs_le]
          constructor <;> linarith) (abs_nonneg _) (by norm_num)
        linarith
      have e₁ : lam * (tt - 3) + st θ * (2 * lam) * (fingerHeight (lam • x) / 2) =
          lam * (tt + 4 * st θ - 3) := by
        rw [hfour x hx]
        ring
      rw [shear_axis k N C.chart.pos (lam • x) hε₁ (hb _ (by linarith) (by linarith))
        (by rw [e₁]; exact hb _ (by linarith [hst0 θ]) (by linarith [hst1 θ])), e₁]
    · change a⁻¹ • f i (capSphere' false u, ℓ (x, tt + 4 * st 0 - 3)) =
        L (st 0 * (2 * lam), H j (cs p))
      rw [hstz, mul_zero, add_zero, zero_mul, hL.zero, hHg p hpW]
  set I₀ : ℝ × (S × F₁) → Cover U P.map := fun q =>
    a⁻¹ • f i (chartTube ℓ (slideTime σ (st q.1) (germParam m κ q.2))) with hI₀
  set U₁ : Set (ℝ × (S × F₁)) := {q | q.2.1 ∈ W} with hU₁
  have hU₁o : IsOpen U₁ :=
    (isOpen_germBall true 0 _).preimage (continuous_fst.comp continuous_snd)
  set Kc : Set S := capSphere' true '' closedBall (0 : F₂) (σ * squash (3 / 2)) with hKc
  set U₂ : Set (ℝ × (S × F₁)) := {q | q.2.1 ∉ Kc} with hU₂
  have hU₂o : IsOpen U₂ :=
    (isClosed_capBall true _).isOpen_compl.preimage (continuous_fst.comp continuous_snd)
  have hcov : ∀ q : ℝ × (S × F₁), q ∈ U₁ ∨ q ∈ U₂ := by
    intro q
    by_cases hq : q ∈ U₂
    · exact Or.inr hq
    obtain ⟨x, hx, e⟩ := not_not.1 hq
    change capSphere' true x = q.2.1 at e
    refine Or.inl ?_
    change q.2.1 ∈ W
    rw [← e]
    exact capSphere_mem_germBall true ((mem_closedBall_zero_iff.1 hx).trans_lt h32)
  have hsl : ∀ q ∈ U₁, ContMDiffAt (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V) ∞
      (fun q : ℝ × (S × F₁) => slideTime σ (st q.1) (germParam m κ q.2)) q := by
    intro q hq
    obtain ⟨h₁, -, -⟩ := hWd q.2 hq
    have h₂ : ContMDiffAt (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, ℝ × V) ∞
        (fun q : ℝ × (S × F₁) => ((st q.1, germParam m κ q.2) : ℝ × V)) q :=
      (hsts.contMDiff.contMDiffAt.comp q contMDiffAt_fst).prodMk_space
        (ContMDiffAt.comp (I' := tubeModel (k + 1) k) q (g := germParam m κ)
          (contMDiffAt_germParam m κ h₁) contMDiffAt_snd)
    have h₃ : ContDiffAt ℝ ∞ (fun q : ℝ × V => slideTime σ q.1 q.2)
        (st q.1, germParam m κ q.2) := contDiffAt_slideTime hσ (hdom' q.2 hq).1
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × V)) q (g := fun q : ℝ × V => slideTime σ q.1 q.2)
      h₃.contMDiffAt h₂
  have hIs : ∀ q ∈ U₁, ContMDiffAt (𝓘(ℝ).prod (tubeModel (k + 1) k)) (tubeModel (k + 1) k) ∞
      (fun q : ℝ × (S × F₁) => chartTube ℓ (slideTime σ (st q.1) (germParam m κ q.2))) q :=
    fun q hq => (contMDiff_chartTube ℓ).contMDiffAt.comp q (hsl q hq)
  have hIc : ∀ q ∈ U₁, ContinuousAt I₀ q := fun q hq =>
    ((continuous_const_smul a⁻¹).comp (f i).continuous).continuousAt.comp (hIs q hq).continuousAt
  have hId : ∀ θ (p : S × F₁), p.1 ∈ W → IsLocalDiffeomorphAt (tubeModel (k + 1) k)
      (manifoldModel (2 * k + 1)) ∞ (fun p => (I₀ (θ, p)).1.1) p := by
    intro θ p hpW
    set F : S × F₁ → S × F₁ := fun p => chartTube ℓ (slideTime σ (st θ) (germParam m κ p))
      with hF
    set O : Set (S × F₁) := {p | p.1 ∈ W} with hO
    have hOo : IsOpen O := (isOpen_germBall true 0 _).preimage continuous_fst
    have hFs : ContMDiffOn (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ F O := by
      intro p' hp'
      refine ContMDiffAt.contMDiffWithinAt ?_
      have h₁ : ContMDiffAt (tubeModel (k + 1) k) (𝓘(ℝ).prod (tubeModel (k + 1) k)) ∞
          (fun p : S × F₁ => (θ, p)) p' := contMDiffAt_const.prodMk contMDiffAt_id
      exact (hIs (θ, p') hp').comp p' h₁
    have h₁ : IsLocalDiffeomorphAt (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ F p :=
      Novikov.WallSurgery.Tori.isLocalDiffeomorphAt_of_injective_mfderiv rfl hOo hFs hpW
        (injective_mfderiv_slide ℓ m hσ hκ (hst0 θ) (hst1 θ) (hWd p hpW).1 (hdom' p hpW).1)
    exact IsLocalDiffeomorphAt.comp (hf := h₁) (hg := hfl _)
  set Λj : ℝ × (S × F₁) → Cover U P.map := fun q => if q.2.1 ∈ W then I₀ q else Λm q with hΛj
  have hΛ₁ : ∀ q ∈ U₁, Λj q = I₀ q := fun q hq => ite_eq_left hq
  have hIm : ∀ θ (p : S × F₁), p.1 ∈ W → p.1 ∉ Kc → I₀ (θ, p) = Λm (θ, p) := by
    intro θ p hpW hpK
    obtain ⟨-, h₂, h₃⟩ := hWd p hpW
    obtain ⟨hD, -⟩ := hdom' p hpW
    have hx4 : ‖xc p‖ ≤ 1 / 4 := h₂.le.trans (hσsq.le.trans hσ4.le)
    have hmem : γ j 1 p.1 ∈ β '' closedBall 0 20 := by
      refine ⟨lam • xc p, mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hlam.le]
        have h₄ := mul_le_mul hlam1 hx4 (norm_nonneg _) (by norm_num)
        linarith
      · rw [← h₃, hup _ hx4]
    rw [hmin θ p hmem]
    change _ = L (st θ * (2 * lam), H j (cs p))
    rw [← hpush p hpW θ]
    have h32' : σ * squash (3 / 2) < ‖xc p‖ := by
      by_contra h
      exact hpK ⟨xc p, mem_closedBall_zero_iff.2 (not_lt.1 h), h₃⟩
    have hz : fingerHeight (ballStretch (σ⁻¹ • (germParam m κ p).1)) = 0 := by
      refine fingerHeight_eq_zero (le_trans (show (1 : ℝ) ≤ 3 / 2 by norm_num) ?_)
      have hn : ‖σ⁻¹ • (germParam m κ p).1‖ < 1 := norm_inv_smul_lt hσ hD.1
      have h₄ : squash (3 / 2) ≤ ‖σ⁻¹ • (germParam m κ p).1‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ.le, le_inv_mul_iff₀ hσ]
        exact h32'.le
      rw [← ballSquash_ballStretch hn, norm_ballSquash] at h₄
      exact strictMono_squash.le_iff_le.1 h₄
    have e : slideTime σ (st θ) (germParam m κ p) =
        ((germParam m κ p).1, (germParam m κ p).2.1 + 4 * st θ, (germParam m κ p).2.2) := by
      unfold slideTime
      rw [hz, add_zero, fingerTime_fingerTimeInv hD.2.1 hD.2.2]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      change (1 - st θ) * (germParam m κ p).2.1 + st θ * ((germParam m κ p).2.1 + 4) =
        (germParam m κ p).2.1 + 4 * st θ
      ring
    change a⁻¹ • f i (chartTube ℓ (slideTime σ (st θ) (germParam m κ p))) = _
    rw [e]
    rfl
  have hΛ₂ : ∀ q ∈ U₂, Λj q = Λm q := by
    intro q hq
    by_cases hqW : q.2.1 ∈ W
    · exact (ite_eq_left hqW).trans (hIm q.1 q.2 hqW hq)
    · exact ite_eq_right hqW
  have hΛc : Continuous Λj := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    rcases hcov q with hq | hq
    · refine (hIc q hq).congr ?_
      filter_upwards [hU₁o.mem_nhds hq] with y hy
      exact (hΛ₁ y hy).symm
    · refine Λm.continuous.continuousAt.congr ?_
      filter_upwards [hU₂o.mem_nhds hq] with y hy
      exact (hΛ₂ y hy).symm
  set Λ : ι → TubeTrack U P.map k := fun l =>
    if l = j then ⟨Λj, hΛc⟩ else (G l).comp ⟨Prod.snd, continuous_snd⟩ with hΛ
  have hΛjv : ∀ q, Λ j q = Λj q := fun q => by
    have e : Λ j = ⟨Λj, hΛc⟩ := ite_eq_left rfl
    rw [e]
    rfl
  have hΛlv : ∀ l, l ≠ j → ∀ q, Λ l q = G l q.2 := fun l hl q => by
    have e : Λ l = (G l).comp ⟨Prod.snd, continuous_snd⟩ := ite_eq_right hl
    rw [e]
    rfl
  have hΛt : IsTubeTrack Λ := by
    refine ⟨fun l => ?_, fun l θ => ?_⟩
    · by_cases hl : l = j
      · rw [hl]
        have e : (fun q => (Λ j q).1.1) = fun q => (Λj q).1.1 := funext fun q => by rw [hΛjv]
        rw [e]
        intro q
        rcases hcov q with hq | hq
        · have h₁ : ContMDiffAt (𝓘(ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1)) ∞
              (fun q => (I₀ q).1.1) q := (hfl.contMDiff.contMDiffAt).comp q (hIs q hq)
          refine h₁.congr_of_eventuallyEq ?_
          filter_upwards [hU₁o.mem_nhds hq] with y hy
          rw [hΛ₁ y hy]
        · refine hms.contMDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [hU₂o.mem_nhds hq] with y hy
          rw [hΛ₂ y hy]
      · have e : (fun q => (Λ l q).1.1) = fun q => (G l q.2).1.1 := funext fun q => by
          rw [hΛlv l hl]
        rw [e]
        exact (hGl l).contMDiff.comp contMDiff_snd
    · by_cases hl : l = j
      · rw [hl]
        have e : (fun p => (Λ j (θ, p)).1.1) = fun p => (Λj (θ, p)).1.1 := funext fun p => by
          rw [hΛjv]
        rw [e]
        intro p
        have hsl' : Continuous fun p : S × F₁ => (θ, p) := continuous_const.prodMk continuous_id
        rcases hcov (θ, p) with hq | hq
        · refine Novikov.HomotopySphere.EvenSurgery.isLocalDiffeomorphAt_congr (hId θ p hq) ?_
          filter_upwards [hsl'.continuousAt.preimage_mem_nhds (hU₁o.mem_nhds hq)] with y hy
          rw [hΛ₁ (θ, y) hy]
        · refine Novikov.HomotopySphere.EvenSurgery.isLocalDiffeomorphAt_congr (hmd θ p) ?_
          filter_upwards [hsl'.continuousAt.preimage_mem_nhds (hU₂o.mem_nhds hq)] with y hy
          rw [hΛ₂ (θ, y) hy]
      · have e : (fun p => (Λ l (θ, p)).1.1) = fun p => (G l p).1.1 := funext fun p => by
          rw [hΛlv l hl]
        rw [e]
        exact hGl l
  have hΛ0 : ∀ l p, Λ l (0, p) = G l p := by
    intro l p
    by_cases hl : l = j
    swap
    · rw [hΛlv l hl]
    rw [hl, hΛjv]
    by_cases hpW : p.1 ∈ W
    · rw [show Λj (0, p) = I₀ (0, p) from ite_eq_left hpW, hinner p hpW]
      change a⁻¹ • f i (chartTube ℓ (slideTime σ (st 0) (germParam m κ p))) = _
      rw [hstz, ← chartShift_slide hσ (hdom p hpW)]
      rfl
    · rw [show Λj (0, p) = Λm (0, p) from ite_eq_right hpW, houter p hpW]
      by_cases hm' : γ j 1 p.1 ∈ β '' closedBall 0 20
      · rw [hmin 0 p hm', hstz, zero_mul, hL.zero]
        rfl
      · rw [hmout 0 p hm']
        rfl
  have hγi : ∀ l, Injective (γ l 1) := fun l => (hZ l).injective 1 (right_mem_Icc.2 zero_le_one)
  have hψ0 := hψ.zero
  have hcoreH : ∀ (l : ι) (b : S), (K₀ l (0, Z l 1 (b, ψ 0))).1.1 =
      trackCore K₀ (l, γ l 1 b) 0 := fun l b => by
    rw [hψ0, (hZ l).core]
    rfl
  have ht0 : fingerTimeInv 0 = 0 := by
    have h₁ := fingerTime_fingerTimeInv (s := 0) (by norm_num) (by norm_num)
    exact strictMono_fingerTime.injective (h₁.trans fingerTime_zero.symm)
  have hinj : ∀ τ ∈ Icc (0 : ℝ) 1, Injective fun q : ι × S => trackCore Λ q τ := by
    intro θ _
    set s' := st θ with hs'
    set Pr : F₂ → ℝ := fun x => if ‖lam⁻¹ • x‖ < σ * squash 2 then
        lam * ((1 - s') * fingerTime (fingerTimeInv 0 +
          fingerHeight (ballStretch (σ⁻¹ • (lam⁻¹ • x)))) + s' * 4 - 3)
      else -1 + (σa + s' * (2 * lam)) * (fingerHeight x / 2) with hPr
    have hs0 : 0 ≤ s' := hst0 θ
    have hs1 : s' ≤ 1 := hst1 θ
    have hc01 : 0 ≤ σa + s' * (2 * lam) ∧ σa + s' * (2 * lam) ≤ 1 := by
      have h₁ := h2l θ
      exact ⟨add_nonneg hσa0 h₁.1, by linarith [h₁.2]⟩
    refine injective_family C (fun l => γ l 1) hγi _ Pr ?_ (fun x _ => ?_)
      (fun b x hx e => ?_) (fun l b hlb => ?_)
    · have h₁ : ‖lam⁻¹ • (0 : F₂)‖ < σ * squash 2 := by
        rw [smul_zero, norm_zero]
        exact mul_pos hσ hsq2
      have h₂ : fingerHeight (ballStretch (σ⁻¹ • (lam⁻¹ • (0 : F₂)))) = 4 := by
        rw [smul_zero, smul_zero]
        have e : ballStretch (0 : F₂) = 0 := by
          unfold ballStretch
          rw [smul_zero]
        rw [e]
        exact fingerHeight_eq_four (by rw [norm_zero]; norm_num)
      change (if ‖lam⁻¹ • (0 : F₂)‖ < σ * squash 2 then _ else _) ≠ 0
      rw [ite_eq_left h₁, h₂, ht0, zero_add]
      have h₃ : 3 < fingerTime 4 := by
        have h := strictMono_fingerTime (show (3 : ℝ) < 4 by norm_num)
        rwa [fingerTime_three] at h
      refine (mul_pos hlam ?_).ne'
      rcases hs1.lt_or_eq with h | h
      · have h₄ := mul_pos (sub_pos.2 h) (sub_pos.2 h₃)
        nlinarith
      · rw [h]
        norm_num
    · change |if ‖lam⁻¹ • x‖ < σ * squash 2 then _ else _| ≤ 20
      split_ifs
      · have h₁ := fingerTime_mem (fingerTimeInv 0 +
          fingerHeight (ballStretch (σ⁻¹ • (lam⁻¹ • x))))
        have h₂ := mul_le_mul_of_nonneg_left h₁.2.le (sub_nonneg.2 hs1)
        have h₃ := mul_le_mul_of_nonneg_left h₁.1.le (sub_nonneg.2 hs1)
        rw [abs_mul, abs_of_pos hlam]
        refine (mul_le_mul hlam1 (show |(1 - s') * fingerTime (fingerTimeInv 0 +
          fingerHeight (ballStretch (σ⁻¹ • (lam⁻¹ • x)))) + s' * 4 - 3| ≤ 20 by
            rw [abs_le]
            constructor <;> linarith) (abs_nonneg _) (by norm_num)).trans (by norm_num)
      · have h₁ := isFingerHeight.le_four (k := k) x
        have h₂ := isFingerHeight.nonneg (k := k) x
        have h₃ := mul_le_mul hc01.2 (show fingerHeight x / 2 ≤ 2 by linarith) (by positivity)
          zero_le_one
        have h₄ := mul_nonneg hc01.1 (show 0 ≤ fingerHeight x / 2 by positivity)
        rw [abs_le]
        constructor <;> linarith
    · have hmem : γ j 1 b ∈ β '' closedBall 0 20 := ⟨x, mem_closedBall_zero_iff.2 hx, e.symm⟩
      change (Λ j (θ, (b, 0))).1.1 = _
      rw [hΛjv]
      by_cases hbW : b ∈ W
      · obtain ⟨-, h₂, h₃⟩ := hWd (b, 0) hbW
        obtain ⟨hD, -⟩ := hdom' (b, 0) hbW
        set y := xc (b, 0) with hy
        have hy4 : ‖y‖ ≤ 1 / 4 := h₂.le.trans (hσsq.le.trans hσ4.le)
        have hxy : x = lam • y := by
          refine C.isOpenEmbedding_sheetZ.injective ?_
          have h₄ : capSphere' true y = b := h₃
          rw [← e, ← h₄]
          exact hup y hy4
        have hy' : lam⁻¹ • x = y := by
          rw [hxy, inv_smul_smul₀ hlam.ne']
        have hgp : germParam m κ (b, (0 : F₁)) = (y, 0, 0) := by
          have h₄ : m (capRadial κ 1 (0 : F₁)) = 0 := by
            rw [hcsR.zero, map_zero]
          unfold germParam
          rw [h₄]
          rfl
        rw [show Λj (θ, (b, 0)) = I₀ (θ, (b, 0)) from ite_eq_left hbW]
        change (f i (chartTube ℓ (slideTime σ (st θ) (germParam m κ (b, 0))))).1.1 = _
        set T := (1 - s') * fingerTime (fingerTimeInv 0 +
          fingerHeight (ballStretch (σ⁻¹ • y))) + s' * (0 + 4) with hT
        have e₁ : slideTime σ (st θ) (germParam m κ (b, (0 : F₁))) = (y, T, 0) := by
          rw [hgp]
          rfl
        have hTb : -4 ≤ T - 3 ∧ T - 3 ≤ 6 := by
          have h₄ := fingerTime_mem (fingerTimeInv 0 + fingerHeight (ballStretch (σ⁻¹ • y)))
          have h₅ := mul_le_mul_of_nonneg_left h₄.2.le (sub_nonneg.2 hs1)
          have h₆ := mul_le_mul_of_nonneg_left h₄.1.le (sub_nonneg.2 hs1)
          rw [hT]
          constructor <;> linarith
        rw [e₁]
        change (f i (capSphere' false 0, ℓ (y, T - 3))).1.1 = _
        rw [hfm y 0 (T - 3) (h₂.trans hσsq) (by rw [norm_zero]; exact hσ) hTb.1 hTb.2, smul_zero]
        have e₂ : Pr x = lam * (T - 3) := by
          have h₄ : ‖lam⁻¹ • x‖ < σ * squash 2 := by
            rw [hy']
            exact h₂
          refine (ite_eq_left h₄).trans ?_
          rw [hy', hT, zero_add]
        rw [e₂, hxy]
      · have h₁ : ¬‖lam⁻¹ • x‖ < σ * squash 2 := by
          intro h
          have h₄ : ‖lam⁻¹ • x‖ ≤ 1 / 4 := h.le.trans (hσsq.le.trans hσ4.le)
          have h₅ : γ j 1 (capSphere' true (lam⁻¹ • x)) = γ j 1 b := by
            rw [hup _ h₄, smul_inv_smul₀ hlam.ne', e]
          exact hbW (hγi j h₅ ▸ capSphere_mem_germBall true h)
        have e₁ : Pr x = -1 + (σa + s' * (2 * lam)) * (fingerHeight x / 2) := ite_eq_right h₁
        rw [show Λj (θ, (b, 0)) = Λm (θ, (b, 0)) from ite_eq_right hbW,
          hmin θ (b, 0) hmem, hL.val, e₁]
        change ambientPush Θ N (st θ * (2 * lam)) (H j (cs (b, 0))).1.1 = _
        rw [hcs0, hHin j (b, 0) rfl hmem, hL.val, hcoreH, e,
          C.inside 0 (left_mem_Icc.2 zero_le_one) x hx, zero_mul, zero_div, zero_sub,
          ambientPush_chart C.chart, ← hs']
        have h₂ := isFingerHeight.le_four (k := k) x
        have h₃ := isFingerHeight.nonneg (k := k) x
        set Hx := fingerHeight x / 2 with hHx
        have hH0 : 0 ≤ Hx := by positivity
        have hH2 : Hx ≤ 2 := by
          rw [hHx]
          linarith
        have hb : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → |-1 + c * Hx| ≤ 4 := by
          intro c hc₀ hc₁
          have h₄ := mul_le_mul hc₁ hH2 hH0 zero_le_one
          have h₅ := mul_nonneg hc₀ hH0
          rw [abs_le]
          constructor <;> linarith
        have e₂ : -1 + σa * Hx + s' * (2 * lam) * Hx = -1 + (σa + s' * (2 * lam)) * Hx := by ring
        rw [shear_axis k N C.chart.pos x (by rw [norm_zero]; norm_num) (by norm_num)
          (by rw [← hHx]; exact hb _ hσa0 (hσa2.trans (by norm_num))), ← hHx,
          ambientPush_chart C.chart,
          shear_axis k N C.chart.pos x (by rw [norm_zero]; norm_num)
            (hb _ hσa0 (hσa2.trans (by norm_num))) (by rw [← hHx, e₂]; exact hb _ hc01.1 hc01.2),
          ← hHx, e₂]
    · change (Λ l (θ, (b, 0))).1.1 = _
      by_cases hl : l = j
      · have hm' : γ j 1 b ∉ β '' closedBall 0 20 := fun h => hlb ⟨hl, hl ▸ h⟩
        have hbW : b ∉ W := by
          intro hbW
          obtain ⟨-, h₂, h₃⟩ := hWd (b, 0) hbW
          have h₄ : ‖xc (b, 0)‖ ≤ 1 / 4 := h₂.le.trans (hσsq.le.trans hσ4.le)
          refine hm' ⟨lam • xc (b, 0), mem_closedBall_zero_iff.2 ?_, ?_⟩
          · rw [norm_smul, Real.norm_of_nonneg hlam.le]
            have h₅ := mul_le_mul hlam1 h₄ (norm_nonneg _) (by norm_num)
            linarith
          · rw [← hup _ h₄, h₃]
        rw [hl, hΛjv, show Λj (θ, (b, 0)) = Λm (θ, (b, 0)) from ite_eq_right hbW,
          hmout θ (b, 0) hm']
        change (H j (cs (b, 0))).1.1 = _
        rw [hcs0, hHout j (b, 0) fun h => hm' h.2, hcoreH]
      · rw [hΛlv l hl]
        change (G l (b, 0)).1.1 = _
        rw [hoffG l hl]
        rw [hcs0, hHout l (b, 0) fun h => hl h.1, hcoreH]
  obtain ⟨g3, hg3, ψ3, hψ3, hg3v, hr3⟩ := exists_radial_step P G hG Λ hΛt hΛ0 hinj
  set Φ : F₁ → F₁ := ψ ∘ capRadial κ 1 ∘ ψ3 with hΦ
  have hΦr : IsRadial Φ := hψ.comp (hcsR.comp hψ3)
  have hfin : ∀ p : S × F₁, Λj (1, p) = Λm (1, p) := by
    intro p
    by_cases hpW : p.1 ∈ W
    swap
    · exact ite_eq_right hpW
    obtain ⟨-, h₂, h₃⟩ := hWd p hpW
    have hx4 : ‖xc p‖ ≤ 1 / 4 := h₂.le.trans (hσsq.le.trans hσ4.le)
    have hmem : γ j 1 p.1 ∈ β '' closedBall 0 20 := by
      refine ⟨lam • xc p, mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hlam.le]
        have h₄ := mul_le_mul hlam1 hx4 (norm_nonneg _) (by norm_num)
        linarith
      · rw [← h₃, hup _ hx4]
    rw [show Λj (1, p) = I₀ (1, p) from ite_eq_left hpW, hmin 1 p hmem]
    change _ = L (st 1 * (2 * lam), H j (cs p))
    rw [← hpush p hpW 1]
    have e : slideTime σ (st 1) (germParam m κ p) =
        ((germParam m κ p).1, (germParam m κ p).2.1 + 4 * st 1, (germParam m κ p).2.2) := by
      unfold slideTime
      rw [hsto, sub_self, zero_mul, zero_add, one_mul, mul_one]
    change a⁻¹ • f i (chartTube ℓ (slideTime σ (st 1) (germParam m κ p))) = _
    rw [e]
    rfl
  have hg3j : ∀ p : S × F₁, g3 j p = Λm (1, (p.1, ψ3 p.2)) := by
    intro p
    rw [show p = (p.1, p.2) from rfl, hg3v, hΛjv, hfin]
  rw [← hr3]
  refine relations_eq_of_pushed P K hK C hK₀v hβ₀ h' hh' ht hZ hL hlam hlam1 hΦr
    (fun τ hτ p x h10 h20 e => thin τ hτ (p.1, capRadial κ 1 (ψ3 p.2)) x h10 h20 e)
    g3 hg3 (fun l p hl hm' => ?_) fun l p hlp => ?_
  · have hm'' : γ j 1 p.1 ∈ β '' closedBall 0 20 := hl ▸ hm'
    rw [hl, hg3j, hmin 1 (p.1, ψ3 p.2) hm'', hsto, one_mul]
    change L (2 * lam, H j (cs (p.1, ψ3 p.2))) = _
    rw [hcsv, hHin j (p.1, capRadial κ 1 (ψ3 p.2)) rfl hm'']
    rfl
  · by_cases hl : l = j
    · have hm' : γ j 1 p.1 ∉ β '' closedBall 0 20 := fun h => hlp ⟨hl, hl ▸ h⟩
      rw [hl, hg3j, hmout 1 (p.1, ψ3 p.2) hm']
      change H j (cs (p.1, ψ3 p.2)) = _
      rw [hcsv, hHout j (p.1, capRadial κ 1 (ψ3 p.2)) fun h => hm' h.2]
      rfl
    · rw [show p = (p.1, p.2) from rfl, hg3v, hΛlv l hl, hoffG l hl, hcsv,
        hHout l _ fun h => hl h.1]
      rfl

end Novikov.WallSurgery.Odd
