module

public import NovikovDefinitions.KernelControl
public import Novikov.KernelEnvelope
public import Novikov.Transport

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords Set Filter
open scoped ENNReal Topology Classical Matrix.Norms.Operator

variable {G : Type*} {n N : ℕ} {c₀ c₁ : ℝ}

theorem PositionField.bad_translate [Group G] (s : PositionField G N)
    (g : G) (x y : Path G) (r : ℝ) :
    s.bad r (x.translate g) (y.translate g) ↔ s.bad r x y := by
  have hd : dist (s.π (x.translate g)) (s.π (y.translate g)) = dist (s.π x) (s.π y) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_positions_sq,dist_positions_sq]
    simp only [s.equivariant]
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun i => (s.π x i - s.π y i)^2)
  rw [bad,bad,hd,s.invariant,s.invariant]

theorem PositionField.leftBad_common [Group G] (s : PositionField G N)
    (w : SmoothedWord G) (g : G) (i : RowIndex G) (r : ℝ) :
    s.leftBad r w g i ↔ s.bad r (i.path.translate g⁻¹) w.path := by
  rw [leftBad,← s.bad_translate g⁻¹ i.path (w.path.translate g)]
  simp only [Path.translate_translate,inv_mul_cancel,Path.translate_one]

theorem radius_penalty_eventually (c₀ : ℝ) (hc₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop, c₀*n ≤ c₁ * (n:ℝ)^(9/8:ℝ) * (radius n / 2)^2 := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (4*c₀/c₁))] with n hn he
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := (div_le_iff₀ hc₁).mp (show 4*c₀/c₁ ≤ (n:ℝ)^(1/16:ℝ) from he)
  refine le_trans (b:=c₁ * (n:ℝ)^(1/16:ℝ) * n / 4) ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_right h hn'.le]
  unfold radius
  rw [div_pow,← Real.rpow_mul_natCast hn'.le]
  apply le_of_eq
  calc
    _ = c₁ * ((n:ℝ)^(1/16:ℝ) * (n:ℝ)^(1:ℝ)) / 4 := by rw [Real.rpow_one]; ring
    _ = c₁ * ((n:ℝ)^(9/8:ℝ) * (n:ℝ)^(-(1/32:ℝ)*(2:ℕ))) / 4 := by
      rw [← Real.rpow_add hn',← Real.rpow_add hn']
      norm_num
    _ = _ := by ring

variable {T V L η : ℝ}

def transportLoss (b : Option Side) (s : Side) (c₀ : ℝ) (n : ℕ) :=
  if b = some s then c₀*n else 0

theorem transportLoss_sum (b : Option Side) (c₀ : ℝ) (n : ℕ) :
    transportLoss b .x c₀ n + transportLoss b .y c₀ n = kernelLoss b c₀ n := by
  rcases b with _|(_|_) <;> simp [transportLoss,kernelLoss]

theorem penalty_bound [Group G] (s : PositionField G N) (x y : Path G)
    (τ : Icc (0:ℝ) 1) (b : Option Side) (t : Side)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hT : 0 ≤ T) (hη : 0 ≤ η) (hV : 0 ≤ V) (hL : 0 < L)
    (hn : c₀*n ≤ c₁ * (n:ℝ)^(9/8:ℝ) * (radius n / 2)^2)
    (hb : b = some t → (τ:ℝ) = 1 ∧ s.bad (radius n) x y) :
    (τ:ℝ) * (20*T*η*n + 2*V/L -
      c₀*n*(if min (s.q x) (s.q y) ≤ 72/100 then 1 else 0) -
      c₁*(n:ℝ)^(9/8:ℝ)*dist (s.π y) (s.π x)^2) ≤
        20*T*η*n + 2*V/L - transportLoss b t c₀ n := by
  have hA : 0 ≤ 20*T*η*n + 2*V/L := by positivity
  have hB : 0 ≤ c₀*n*(if min (s.q x) (s.q y) ≤ 72/100 then 1 else 0) := by
    split <;> positivity
  have hC : 0 ≤ c₁*(n:ℝ)^(9/8:ℝ)*dist (s.π y) (s.π x)^2 := by positivity
  unfold transportLoss
  by_cases he : b = some t
  · rw [ite_eq_left he]
    obtain ⟨hτ,hbad⟩ := hb he
    rw [hτ,one_mul]
    rcases hbad with hq|hd
    · rw [ite_eq_left (by norm_num at hq ⊢; exact hq)]
      linarith
    · rw [dist_comm] at hd
      have hd' := hn.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (radius_nonneg _) (by norm_num)) hd.le 2) (by positivity))
      linarith
  · rw [ite_eq_right he,sub_zero]
    exact (mul_le_mul_of_nonneg_left ((sub_le_self _ hC).trans
      (sub_le_self _ hB)) τ.property.1).trans (mul_le_of_le_one_left hA τ.property.2)

theorem sideTime_le_limit {m : ℕ} (q : IntegratedWord m) (u : Times m)
    (hu : u ∈ timeSimplex m T) (ht : ∀ t, 2 ≤ IntegratedWords.sideTime q t u) (s : Side) :
    IntegratedWords.sideTime q s u ≤ T := by
  have hl := show totalTime u ≤ T from hu.2
  rw [← IntegratedWords.sideTime_add] at hl
  cases s <;> linarith [ht .x,ht .y]

theorem score_side_log {G A : Type*} [Group G] [DecidableEq G] [Fintype A]
    (P : Group.Generators G A) (cG : ℝ) (hL : 1 ≤ L) (hn : 0 < (n:ℝ))
    (hη0 : 0 < η) (hη1 : η ≤ 1/1000) (J : ℕ) (hJ : 0 < J)
    (hJmin : dyadicRadius L n J ≤ 1/32) (hJmax : 1/32 < dyadicRadius L n (J+1))
    {l : RawSeries} (x : WordPoint G l) (hx : x.active) (hu : x.2 ∈ timeSimplex x.1.1 T)
    (s : Side) (i : RowIndex G) (τ : Icc (0:ℝ) 1) (b : Option Side) (hT : 0 ≤ T)
    (hr : scorePositionRadius/5*n ≤ scoreTransportConstant scorePositionRoot T *
      (n:ℝ)^(9/8:ℝ)*(radius n/2)^2) :
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P cG L n hL hn η hη0 hη1 J hJmin
    let field := scorePositionField P L n hL hn J hJ hJmin hJmax
    let y := i.path.translate (if s=.x then x.increments.prod⁻¹ else x.increments.prod)
    (b = some s → (τ:ℝ) = 1 ∧ field.bad (radius n) y (x.side hx s).path) →
    Real.log (i.full.transportProduct (p.connection τ) (x.side hx s).letters) ≤
      20*T*η*n + 2*(pathVariation dist i.path + totalLength x.1.2.2)/L -
        transportLoss b s (scorePositionRadius/5) n := by
  let := P.normedGroup
  intro p field y hb
  have hV : 0 ≤ pathVariation dist i.path + totalLength x.1.2.2 :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg)
      (totalLength_nonneg _)
  have ht := prop_transport_kernelSide P cG L n hL hn η hη0 hη1 J hJ hJmin hJmax
    x.1.term x.2 x.1.2.2 hx.1 hx.2 s i τ T (pathVariation dist i.path + totalLength x.1.2.2)
    (sideTime_le_limit _ _ hu hx.2 s) le_rfl
  obtain ⟨hc₀,hc₁⟩ := scorePosition_transport_constants_pos hT
  exact ht.trans (penalty_bound field y (x.side hx s).path τ b s hc₀ hc₁ hT hη0.le
    hV (zero_lt_one.trans_le hL) hr hb)

def rowTransportLog [Group G] (C : ChartConnection G)
    (w : SmoothedWord G) (i : RowIndex G) : ℝ :=
  Real.log (i.full.transportProduct C w.letters)

def inputVariation [SeminormedGroup G] (i j : RowIndex G) :=
  pathVariation dist i.path + pathVariation dist j.path

theorem kernel_transport_log {G A : Type*} [Group G] [DecidableEq G] [Fintype A]
    (P : Group.Generators G A) (cG : ℝ) (hL : 1 ≤ L) (hn : 0 < (n:ℝ))
    (hη0 : 0 < η) (hη1 : η ≤ 1/1000) (J : ℕ) (hJ : 0 < J)
    (hJmin : dyadicRadius L n J ≤ 1/32) (hJmax : 1/32 < dyadicRadius L n (J+1))
    {l : RawSeries} (x : WordPoint G l) (hx : x.active) (hu : x.2 ∈ timeSimplex x.1.1 T)
    (i j : RowIndex G) (τ : Icc (0:ℝ) 1) (b : Option Side) (hT : 0 ≤ T)
    (hr : scorePositionRadius/5*n ≤ scoreTransportConstant scorePositionRoot T *
      (n:ℝ)^(9/8:ℝ)*(radius n/2)^2)
    {κ γ : ℝ} (hk : 2/L ≤ κ/2) (he : 40*T*η ≤ γ/8)
    (hτ : b ≠ none → (τ:ℝ) = 1) :
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P cG L n hL hn η hη0 hη1 J hJmin
    let field := scorePositionField P L n hL hn J hJ hJmin hJmax
    (b = some .x → field.leftBad (radius n) (x.side hx .x) x.increments.prod i) →
    (b = some .y → field.rightBad (radius n) (x.side hx .y) x.increments.prod j) →
    rowTransportLog (p.connection τ) (x.side hx .x) i +
      rowTransportLog (p.connection τ) (x.side hx .y) j ≤
      γ/8*n + κ/2*(inputVariation i j + 2*totalLength x.1.2.2) -
      kernelLoss b (scorePositionRadius/5) n := by
  let := P.normedGroup
  intro p field hi hj
  have h₁ := score_side_log P cG hL hn hη0 hη1 J hJ hJmin hJmax x hx hu .x i τ b hT hr
    (fun h => ⟨hτ (by simp [h]),(field.leftBad_common _ _ _ _).mp (hi h)⟩)
  have h₂ := score_side_log P cG hL hn hη0 hη1 J hJ hJmin hJmax x hx hu .y j τ b hT hr
    (fun h => ⟨hτ (by simp [h]),hj h⟩)
  have hV (i : RowIndex G) : 0 ≤ pathVariation dist i.path :=
    add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg
  have hV' := add_nonneg (add_nonneg (hV i) (hV j))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (totalLength_nonneg x.1.2.2))
  refine (add_le_add h₁ h₂).trans ?_
  rw [← transportLoss_sum,inputVariation]
  have hv := mul_le_mul_of_nonneg_right hk hV'
  have ht := mul_le_mul_of_nonneg_right he hn.le
  refine le_trans (le_of_eq ?_) (sub_le_sub (add_le_add ht hv) le_rfl)
  ring

end Novikov.PathCalculus
