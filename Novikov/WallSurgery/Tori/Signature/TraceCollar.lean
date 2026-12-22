module

public import Novikov.WallSurgery.Tori.Signature.TraceSide
public import Novikov.NullBordism

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori.SurgeryTrace

open SmoothCobordism (closedModel)
open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts instHausdorffSheet instCompactSheet
  instSecondCountableSheet

namespace Trace

variable {m r q : ℕ} (T : Trace m r q)

variable (A : Attach T)

def edge : ClosedOrientedManifold.{0} (m + 1) :=
  sumClosedManifold (sumClosedManifold (T.sheet true) (T.sheet false)) A.target

def wall (b : Bool) (x : (T.sheet b).space) : (T.edge A).space :=
  match b, x with
  | true, x => Sum.inl (Sum.inl x)
  | false, x => Sum.inl (Sum.inr x)

def cap (y : A.target.space) : (T.edge A).space := Sum.inr y

theorem edge_cases (z : (T.edge A).space) :
    (∃ b x, z = T.wall A b x) ∨ ∃ y, z = T.cap A y := by
  rcases z with (x | x) | y
  · exact Or.inl ⟨true, x, rfl⟩
  · exact Or.inl ⟨false, x, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

theorem exists_collarMap : ∃ κ : C((T.edge A).space × I, T.Total),
    (∀ b x (θ : I), κ (T.wall A b x, θ) = T.pt b x ((θ : ℝ) / 4)) ∧
      ∀ y θ, κ (T.cap A y, θ) = T.side A (y, θ) := by
  have low (b : Bool) : Continuous fun p : (T.sheet b).space × I => T.pt b p.1 ((p.2 : ℝ) / 4) :=
    (T.continuous_pt b).comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).div_const 4))
  let walls : C(((T.sheet true).space ⊕ (T.sheet false).space) × I, T.Total) :=
    ⟨Sum.elim (fun p => T.pt true p.1 ((p.2 : ℝ) / 4)) (fun p => T.pt false p.1 ((p.2 : ℝ) / 4)) ∘
      Homeomorph.sumProdDistrib, ((low true).sumElim (low false)).comp
        Homeomorph.sumProdDistrib.continuous⟩
  let all : C((((T.sheet true).space ⊕ (T.sheet false).space) ⊕ A.target.space) × I, T.Total) :=
    ⟨Sum.elim walls (T.side A) ∘ Homeomorph.sumProdDistrib,
      (walls.continuous.sumElim (T.side A).continuous).comp Homeomorph.sumProdDistrib.continuous⟩
  refine ⟨all, fun b x θ => ?_, fun y θ => rfl⟩
  cases b <;> rfl

def collarMap : C((T.edge A).space × I, T.Total) := (T.exists_collarMap A).choose

theorem collarMap_wall (b : Bool) (x : (T.sheet b).space) (θ : I) :
    T.collarMap A (T.wall A b x, θ) = T.pt b x ((θ : ℝ) / 4) :=
  (T.exists_collarMap A).choose_spec.1 b x θ

theorem collarMap_cap (y : A.target.space) (θ : I) :
    T.collarMap A (T.cap A y, θ) = T.side A (y, θ) := (T.exists_collarMap A).choose_spec.2 y θ

theorem side_data (y : A.target.space) (θ : I) :
    ∃ b, ∃ u : boxComplement (T.sheet b) (T.box b), ∃ x τ, A.map b u = y ∧ 0 ≤ τ ∧
      τ ≤ (θ : ℝ) / 2 ∧ T.side A (y, θ) = T.pt b x (1 - τ) ∧
      ((u.1 ∉ openBox (T.sheet b) (T.box b) 2 ∧ x = u.1 ∧ τ = (θ : ℝ) / 2) ∨
        ∃ t w, u.1 = T.box b (t, w) ∧ Real.sqrt 2 ≤ ‖w‖ ∧ ‖w‖ < 2 ∧
          x = T.box b (t, (radius (neckCoordinate ‖w‖) ((θ : ℝ) / 2) / ‖w‖) • w) ∧
          τ = depth (neckCoordinate ‖w‖) ((θ : ℝ) / 2)) := by
  have s0 : 0 ≤ (θ : ℝ) / 2 := div_nonneg θ.2.1 zero_le_two
  obtain ⟨b, u, hu, h | ⟨t, w, e, h₁, h₂, h⟩⟩ := T.side_cases A y θ
  · exact ⟨b, u, u.1, _, hu, s0, le_rfl, h.2, Or.inl ⟨h.1, rfl, rfl⟩⟩
  have a0 : 0 ≤ neckCoordinate ‖w‖ := by
    rw [← neckCoordinate_sqrt_two]
    exact strictMonoOn_neckCoordinate.monotoneOn (Real.sqrt_pos.2 two_pos)
      (lt_of_lt_of_le (Real.sqrt_pos.2 two_pos) h₁) h₁
  exact ⟨b, u, _, _, hu, depth_nonneg a0 s0, depth_le _ s0, h,
    Or.inr ⟨t, w, e, h₁, h₂, rfl, rfl⟩⟩

theorem neck_radius {w : EuclideanSpace ℝ (Fin q)} (h₁ : Real.sqrt 2 ≤ ‖w‖) (h₂ : ‖w‖ < 2)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    0 ≤ neckCoordinate ‖w‖ ∧ neckCoordinate ‖w‖ < 1 ∧
      ‖(radius (neckCoordinate ‖w‖) s / ‖w‖) • w‖ = radius (neckCoordinate ‖w‖) s ∧
      radius (neckCoordinate ‖w‖) s < 2 := by
  have pos : 0 < ‖w‖ := lt_of_lt_of_le (Real.sqrt_pos.2 two_pos) h₁
  have a0 : 0 ≤ neckCoordinate ‖w‖ := by
    rw [← neckCoordinate_sqrt_two]
    exact strictMonoOn_neckCoordinate.monotoneOn (Real.sqrt_pos.2 two_pos) pos h₁
  have a1 := neckCoordinate_lt_one pos h₂
  have R := radius_pos (neckCoordinate ‖w‖) hs hs'
  refine ⟨a0, a1, ?_, radius_lt_two a0 a1⟩
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg R.le pos.le), div_mul_cancel₀ _ pos.ne']

theorem side_injective {y y' : A.target.space} {θ θ' : I}
    (h : T.side A (y, θ) = T.side A (y', θ')) : y = y' ∧ θ = θ' := by
  have small (θ : I) : 0 ≤ (θ : ℝ) / 2 ∧ (θ : ℝ) / 2 ≤ 1 / 2 :=
    ⟨div_nonneg θ.2.1 zero_le_two, by linarith [θ.2.2]⟩
  have level : (θ : ℝ) / 2 = (θ' : ℝ) / 2 → θ = θ' := fun e => Subtype.ext (by linarith)
  obtain ⟨b, u, x, τ, hu, t0, t1, e, d⟩ := T.side_data A y θ
  obtain ⟨b', u', x', τ', hu', t0', t1', e', d'⟩ := T.side_data A y' θ'
  have mem : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(small θ).2], by linarith⟩
  have mem' : 1 - τ' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(small θ').2], by linarith⟩
  have E : T.pt b x (1 - τ) = T.pt b' x' (1 - τ') := e.symm.trans (h.trans e')
  rcases Bool.eq_or_eq_not b' b with same | diff
  · subst same
    obtain ⟨ex, eτ⟩ := (T.pt_eq_same mem mem').1 E
    have eτ' : τ = τ' := by linarith
    rcases d with ⟨o, ox, oτ⟩ | ⟨t, w, eu, w₁, w₂, ex₁, eτ₁⟩ <;>
      rcases d' with ⟨o', ox', oτ'⟩ | ⟨t', w', eu', w₁', w₂', ex₁', eτ₁'⟩
    · have : u = u' := Subtype.ext (ox.symm.trans (ex.trans ox'))
      exact ⟨by rw [← hu, ← hu', this], level (oτ.symm.trans (eτ'.trans oτ'))⟩
    · have n := neck_radius w₁' w₂' (small θ').1 (small θ').2
      refine absurd ?_ o
      rw [← ox, ex, ex₁']
      exact T.box_mem_openBox.2 (n.2.2.1.trans_lt n.2.2.2)
    · have n := neck_radius w₁ w₂ (small θ).1 (small θ).2
      refine absurd ?_ o'
      rw [← ox', ← ex, ex₁]
      exact T.box_mem_openBox.2 (n.2.2.1.trans_lt n.2.2.2)
    · have n := neck_radius w₁ w₂ (small θ).1 (small θ).2
      have n' := neck_radius w₁' w₂' (small θ').1 (small θ').2
      rw [ex₁, ex₁'] at ex
      obtain ⟨et, ew⟩ := Prod.ext_iff.1 ((T.box_open _).injective ex)
      change t = t' at et
      change (radius (neckCoordinate ‖w‖) ((θ : ℝ) / 2) / ‖w‖) • w =
        (radius (neckCoordinate ‖w'‖) ((θ' : ℝ) / 2) / ‖w'‖) • w' at ew
      have eR : radius (neckCoordinate ‖w‖) ((θ : ℝ) / 2) =
          radius (neckCoordinate ‖w'‖) ((θ' : ℝ) / 2) := by
        rw [← n.2.2.1, ← n'.2.2.1, ew]
      obtain ⟨ea, es⟩ := eq_of_radius_depth n.1 n'.1 (small θ).1 (small θ').1 eR
        (eτ₁.symm.trans (eτ'.trans eτ₁'))
      have eρ : ‖w‖ = ‖w'‖ := strictMonoOn_neckCoordinate.injOn
        (lt_of_lt_of_le (Real.sqrt_pos.2 two_pos) w₁)
        (lt_of_lt_of_le (Real.sqrt_pos.2 two_pos) w₁') ea
      have ww : w = w' := by
        rw [← eR, ← eρ] at ew
        refine smul_right_injective _ (div_ne_zero (radius_pos _ (small θ).1 (small θ).2).ne'
          (lt_of_lt_of_le (Real.sqrt_pos.2 two_pos) w₁).ne') ew
      have : u = u' := Subtype.ext (by rw [eu, eu', et, ww])
      exact ⟨by rw [← hu, ← hu', this], level es⟩
  · have cb : b' ≠ b := diff ▸ Bool.not_ne_self b
    obtain ⟨h1, h1', z, hz, ex, ex'⟩ := (T.pt_eq_other cb mem mem').1 E
    have τ0 : τ = 0 := by linarith
    have τ0' : τ' = 0 := by linarith
    have neck {b : Bool} {u : boxComplement (T.sheet b) (T.box b)} {x : (T.sheet b).space}
        {τ : ℝ} {θ : I} (τ0 : τ = 0) (ex : x = T.box b z)
        (d : (u.1 ∉ openBox (T.sheet b) (T.box b) 2 ∧ x = u.1 ∧ τ = (θ : ℝ) / 2) ∨
          ∃ t w, u.1 = T.box b (t, w) ∧ Real.sqrt 2 ≤ ‖w‖ ∧ ‖w‖ < 2 ∧
            x = T.box b (t, (radius (neckCoordinate ‖w‖) ((θ : ℝ) / 2) / ‖w‖) • w) ∧
            τ = depth (neckCoordinate ‖w‖) ((θ : ℝ) / 2)) :
        ∃ t w, u.1 = T.box b (t, w) ∧ ‖w‖ = Real.sqrt 2 ∧
          z = (t, (radius 0 ((θ : ℝ) / 2) / ‖w‖) • w) ∧
          radius 0 ((θ : ℝ) / 2) = 1 - ((θ : ℝ) / 2) ^ 2 := by
      have R0 : radius 0 ((θ : ℝ) / 2) = 1 - ((θ : ℝ) / 2) ^ 2 := by
        rw [radius, damping_eq_one (by norm_num)]
        ring
      rcases d with ⟨o, ox, -⟩ | ⟨t, w, eu, w₁, w₂, ex₁, eτ₁⟩
      · refine absurd ?_ o
        rw [← ox, ex]
        exact T.box_mem_openBox.2 (hz.trans_lt one_lt_two)
      have n := neck_radius w₁ w₂ (small θ).1 (small θ).2
      have ez := (T.box_open b).injective (ex.symm.trans ex₁)
      have R1 : radius (neckCoordinate ‖w‖) ((θ : ℝ) / 2) ≤ 1 := by
        rw [← n.2.2.1]
        rw [ez] at hz
        exact hz
      have a0 : neckCoordinate ‖w‖ = 0 := by
        by_contra ha
        have ap : 0 < neckCoordinate ‖w‖ := lt_of_le_of_ne n.1 (Ne.symm ha)
        rcases mul_eq_zero.1 (eτ₁.symm.trans τ0) with hs | hs
        · rw [hs, radius] at R1
          nlinarith [pow_pos ap 2]
        · exact (slope_pos ap).ne' hs
      have ρ : ‖w‖ = Real.sqrt 2 := strictMonoOn_neckCoordinate.injOn
        (lt_of_lt_of_le (Real.sqrt_pos.2 two_pos) w₁) (Real.sqrt_pos.2 two_pos)
        (a0.trans neckCoordinate_sqrt_two.symm)
      exact ⟨t, w, eu, ρ, by rw [ez, a0], R0⟩
    obtain ⟨t, w, eu, ρ, ez, R⟩ := neck τ0 ex d
    obtain ⟨t', w', eu', ρ', ez', R'⟩ := neck τ0' ex' d'
    obtain ⟨et, ew⟩ := Prod.ext_iff.1 (ez.symm.trans ez')
    change t = t' at et
    change (radius 0 ((θ : ℝ) / 2) / ‖w‖) • w = (radius 0 ((θ' : ℝ) / 2) / ‖w'‖) • w' at ew
    have s2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
    have pos (θ : I) : 0 < radius 0 ((θ : ℝ) / 2) := radius_pos _ (small θ).1 (small θ).2
    have nr (θ : I) (w : EuclideanSpace ℝ (Fin q)) (ρ : ‖w‖ = Real.sqrt 2) :
        ‖(radius 0 ((θ : ℝ) / 2) / ‖w‖) • w‖ = radius 0 ((θ : ℝ) / 2) := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (pos θ).le (norm_nonneg _)),
        div_mul_cancel₀ _ (ρ ▸ s2.ne')]
    have eR : radius 0 ((θ : ℝ) / 2) = radius 0 ((θ' : ℝ) / 2) := by
      rw [← nr θ w ρ, ← nr θ' w' ρ', ew]
    have es : (θ : ℝ) / 2 = (θ' : ℝ) / 2 :=
      (pow_left_inj₀ (small θ).1 (small θ').1 two_ne_zero).1 (by linarith)
    have ww : w = w' := by
      rw [← eR, ρ', ← ρ] at ew
      exact smul_right_injective _ (div_ne_zero (pos θ).ne' (ρ ▸ s2.ne')) ew
    refine ⟨?_, level es⟩
    rw [← hu, ← hu']
    refine (A.overlap b b' diff u u').2 ⟨t, w, ?_, ?_, eu, ?_⟩
    · rw [ρ]
      exact lt_trans (by norm_num) five_quarters_lt_sqrt_two
    · rw [ρ]
      exact sqrt_two_lt.trans (by norm_num)
    · rw [eu', ← et, ← ww, ρ, Real.sq_sqrt zero_le_two, div_self two_ne_zero, one_smul]

theorem injective_collarMap : Injective (T.collarMap A) := by
  have walls {b b' : Bool} {x : (T.sheet b).space} {x' : (T.sheet b').space} {θ θ' : I}
      (e : T.pt b x ((θ : ℝ) / 4) = T.pt b' x' ((θ' : ℝ) / 4)) :
      (T.wall A b x, θ) = (T.wall A b' x', θ') := by
    have mem (θ : I) : (θ : ℝ) / 4 ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg θ.2.1 (by norm_num), by linarith [θ.2.2]⟩
    rcases Bool.eq_or_eq_not b' b with same | diff
    · subst same
      obtain ⟨ex, es⟩ := (T.pt_eq_same (mem θ) (mem θ')).1 e
      rw [ex, show θ = θ' from Subtype.ext (by linarith)]
    · have := ((T.pt_eq_other (diff ▸ Bool.not_ne_self b) (mem θ) (mem θ')).1 e).1
      linarith [θ.2.2]
  have mixed {b : Bool} {x : (T.sheet b).space} {θ θ' : I} {y : A.target.space}
      (e : T.pt b x ((θ : ℝ) / 4) = T.side A (y, θ')) : False := by
    obtain ⟨b', u, x', τ, -, t0, t1, e', -⟩ := T.side_data A y θ'
    have mem : (θ : ℝ) / 4 ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg θ.2.1 (by norm_num), by linarith [θ.2.2]⟩
    have mem' : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [θ'.2.2], by linarith⟩
    rcases Bool.eq_or_eq_not b' b with same | diff
    · subst same
      have := ((T.pt_eq_same mem mem').1 (e.trans e')).2
      linarith [θ.2.2, θ'.2.2]
    · have := ((T.pt_eq_other (diff ▸ Bool.not_ne_self b) mem mem').1 (e.trans e')).1
      linarith [θ.2.2]
  rintro ⟨z, θ⟩ ⟨z', θ'⟩ e
  rcases T.edge_cases A z with ⟨b, x, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases T.edge_cases A z' with ⟨b', x', rfl⟩ | ⟨y', rfl⟩
  · rw [T.collarMap_wall, T.collarMap_wall] at e
    exact walls e
  · rw [T.collarMap_wall, T.collarMap_cap] at e
    exact (mixed e).elim
  · rw [T.collarMap_wall, T.collarMap_cap] at e
    exact (mixed e.symm).elim
  · rw [T.collarMap_cap, T.collarMap_cap] at e
    obtain ⟨rfl, rfl⟩ := T.side_injective A e
    rfl

end Trace

end Novikov.WallSurgery.Tori.SurgeryTrace
