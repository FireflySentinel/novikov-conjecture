module

public import Novikov.WallSurgery.Odd.TrackFingerHelpers
public import Novikov.WallSurgery.Odd.TrackFingerOrient
public import Novikov.WallSurgery.Odd.TrackLinearGerm

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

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

theorem isSphereMove_dilation (b : Bool) {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (hl1 : l ≤ 1) :
    IsSphereMove (k := k) fun τ => capDil b a (fadeFactor l τ) where
  smooth := contMDiff_capDil b ha _ (contDiff_fadeFactor l)
  isLocalDiffeomorph τ := isLocalDiffeomorph_capDil b ha (fadeFactor_mem hl hl1 τ).1
    (fadeFactor_mem hl hl1 τ).2
  injective τ := injective_capDil b (fadeFactor_mem hl hl1 τ).1 (fadeFactor_mem hl hl1 τ).2
  zero p := by rw [fadeFactor_zero, capDil_one]

theorem IsSphereMove.sourceMove {φ : ℝ → S → S} (h : IsSphereMove φ) :
    IsSourceMove (fun τ p => (φ τ p.1, p.2)) φ :=
  isSourceMove_sphere φ h.smooth h.isLocalDiffeomorph h.injective h.zero

theorem exists_move_step (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) {ι : Type}
    [Fintype ι] {K : ι → TubeTrack U P.map k} {i j : ι} {α β : F₂ → S} {Θ : V → P.manifold}
    {N : ℕ} (C : CrossData K i j α β Θ N) (h : ι → FramedTube U P.map k)
    (hh : P.IsTubeSystem h) (h0 : ∀ l p, K l (0, p) = h l p) (Z : ι → ℝ → S × F₁ → S × F₁)
    (γ : ι → ℝ → S → S) (hZ : ∀ l, IsSourceMove (Z l) (γ l)) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g),
        (∀ l a v, g l (a, v) = K l (0, Z l 1 (a, linShrink 1 r v))) ∧
          hg.relations = hh.relations := by
  obtain ⟨Λ, hΛ, he⟩ := exists_sourceTrack K C.track (fun _ => 0) contDiff_const Z
    (fun l => (hZ l).smooth) (fun l => (hZ l).isLocalDiffeomorph)
  obtain ⟨r₀, hr₀, hstep⟩ := exists_step P h hh Λ hΛ
    (fun l p => by rw [he, (hZ l).zero, h0]) fun τ hτ => by
      have e : (fun q : ι × S => trackCore Λ q τ) =
          (fun q => trackCore K q 0) ∘ fun q => (q.1, γ q.1 τ q.2) := by
        funext q
        change (Λ q.1 (τ, (q.2, 0))).1.1 = _
        rw [he, (hZ q.1).core]
        rfl
      rw [e]
      refine C.injective.comp fun q q' e => ?_
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
      change q.1 = q'.1 at h₁
      change γ q.1 τ q.2 = γ q'.1 τ q'.2 at h₂
      rw [← h₁] at h₂
      exact Prod.ext h₁ ((hZ q.1).injective τ hτ h₂)
  refine ⟨r₀, hr₀, fun r hr hr' => ?_⟩
  obtain ⟨g, hg, hge, hrel⟩ := hstep r hr hr'
  exact ⟨g, hg, fun l a v => (hge l a v).trans (he _ _ _), hrel⟩

theorem exists_frameChart {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) (φ₀ : (F₂ × ℝ) ≃L[ℝ] F₁) :
    ∃ A₁ : (F₂ × F₁) ≃L[ℝ] V, ∀ (y x : F₂) (s : ℝ), A₁ (y, φ₀ (x, s)) = (ε₀ • y, s, x) := by
  set J : (F₂ × (F₂ × ℝ)) ≃ₗ[ℝ] V :=
    { toFun := fun q => (ε₀ • q.1, q.2.2, q.2.1)
      map_add' := fun q q' => by
        refine Prod.ext ?_ rfl
        exact smul_add ε₀ q.1 q'.1
      map_smul' := fun c q => by
        refine Prod.ext ?_ rfl
        exact smul_comm ε₀ c q.1
      invFun := fun v => (ε₀⁻¹ • v.1, v.2.2, v.2.1)
      left_inv := fun q => Prod.ext (inv_smul_smul₀ hε₀ q.1) rfl
      right_inv := fun v => Prod.ext (smul_inv_smul₀ hε₀ v.1) rfl } with hJ
  refine ⟨((ContinuousLinearEquiv.refl ℝ F₂).prodCongr φ₀.symm).trans
    J.toContinuousLinearEquiv, fun y x s => ?_⟩
  change J (y, φ₀.symm (φ₀ (x, s))) = _
  rw [φ₀.symm_apply_apply]
  rfl

theorem exists_fingerPre (hk : 2 ≤ k) (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    {ι : Type} [Fintype ι] {K : ι → TubeTrack U P.map k} {i j : ι} {α β : F₂ → S}
    {Θ : V → P.manifold} {N : ℕ} (C : CrossData K i j α β Θ N)
    (h : ι → FramedTube U P.map k) (hh : P.IsTubeSystem h) (h0 : ∀ l p, K l (0, p) = h l p)
    (φ : ι → ℝ → S → S) (hφ : ∀ l, IsSphereMove (φ l)) (ρ : ℝ) (hρ : 0 < ρ)
    (hg₁ : ∀ y : F₂, ‖y‖ ≤ ρ → φ i 1 (capSphere' false y) = α y)
    (hg₂ : ∀ y : F₂, ‖y‖ ≤ ρ → φ j 1 (capSphere' true y) = β y) :
    ∃ (Z : ι → ℝ → S × F₁ → S × F₁) (γ : ι → ℝ → S → S) (Ξ : ℝ × (S × F₁) → S × F₁)
      (ℓ : (F₂ × ℝ) ≃L[ℝ] F₁) (m : F₁ ≃L[ℝ] ℝ × F₂) (ε : ℤˣ)
      (f : ι → FramedTube U P.map k) (_ : P.IsTubeSystem f) (lam ε₀ ρf ρj : ℝ),
      IsFingerFrame ℓ m ε ∧ (∀ l, IsSourceMove (Z l) (γ l)) ∧
      IsSourceMove (fun τ p => Ξ (τ, p)) (fun _ a => a) ∧
      (∀ τ a v, a ∉ capSphere' true '' closedBall (0 : F₂) (1 / 4) → Ξ (τ, (a, v)) = (a, v)) ∧
      0 < lam ∧ lam ≤ 1 / 100 ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ 0 < ρf ∧ 0 < ρj ∧
      (∀ x : F₂, ‖x‖ ≤ 1 / 4 → γ j 1 (capSphere' true x) = β (lam • x)) ∧
      (∀ y : F₂, ‖y‖ ≤ 1 → γ i 1 (capSphere' false y) = α (ε₀ • y)) ∧
      (∀ (x u : F₂) (s : ℝ), ‖x‖ ≤ 1 → ‖u‖ ≤ ρf → |s| ≤ 6 →
        (f i (capSphere' false u, ℓ (x, s))).1.1 = Θ (ε₀ • u, lam * s, lam • x)) ∧
      (∀ (x : F₂) (v : F₁), ‖x‖ ≤ ρj → ‖v‖ ≤ ρj →
        (K j (0, Z j 1 (Ξ (1, (capSphere' true x, v))))).1.1 =
          Θ (ε₀ • (m v).2, -1 + lam * (m v).1, lam • x)) ∧
      (∀ l, l ≠ j → ∀ s, f l (s, 0) = K l (0, (γ l 1 s, 0))) ∧
      ∀ (y : F₂) (v : F₁), ‖y‖ ≤ 1 → ‖v‖ ≤ 1 →
        f i (capSphere' false y, v) = K i (0, Z i 1 (capSphere' false y, lam • v)) := by
  classical
  have hΘ := C.chart.isLocalDiffeomorph
  set ε₀ : ℝ := min ρ (1 / 4) with hε
  have hε0 : 0 < ε₀ := lt_min hρ (by norm_num)
  have hε4 : ε₀ ≤ 1 / 4 := min_le_right _ _
  have hερ : ε₀ ≤ ρ := min_le_left _ _
  set D : ι → ℝ → S → S := fun l =>
    if l = i then fun τ => capDil false 1 (fadeFactor ε₀ τ) else fun _ a => a with hD
  have hDm : ∀ l, IsSphereMove (D l) := by
    intro l
    by_cases hl : l = i
    · have e : D l = fun τ => capDil false 1 (fadeFactor ε₀ τ) := ite_eq_left hl
      rw [e]
      exact isSphereMove_dilation false one_pos hε0 (hε4.trans (by norm_num))
    · have e : D l = fun _ a => a := ite_eq_right hl
      rw [e]
      exact isSphereMove_id
  set γ1 : ι → ℝ → S → S := fun l τ a => φ l τ (D l τ a) with hγ1
  set Z1 : ι → ℝ → S × F₁ → S × F₁ := fun l τ p => (γ1 l τ p.1, p.2) with hZ1
  have hZ1m : ∀ l, IsSourceMove (Z1 l) (γ1 l) := fun l => ((hφ l).comp (hDm l)).sourceMove
  have hlow1 : ∀ y : F₂, ‖y‖ ≤ 1 → γ1 i 1 (capSphere' false y) = α (ε₀ • y) := by
    intro y hy
    have e : D i = fun τ => capDil false 1 (fadeFactor ε₀ τ) := ite_eq_left rfl
    change φ i 1 (D i 1 (capSphere' false y)) = _
    rw [e]
    change φ i 1 (capDil false 1 (fadeFactor ε₀ 1) (capSphere' false y)) = _
    rw [fadeFactor_one, capDil_capSphere, radMap_of_le hy]
    refine hg₁ _ ?_
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    exact (mul_le_of_le_one_right hε0.le hy).trans hερ
  obtain ⟨r1, hr1, hstep1⟩ := exists_move_step P C h hh h0 Z1 γ1 hZ1m
  obtain ⟨g1, hg1, hg1e, -⟩ := hstep1 r1 hr1 le_rfl
  have hg1c : ∀ (l : ι) (a : S), (g1 l (a, 0)).1.1 = trackCore K (l, γ1 l 1 a) 0 := by
    intro l a
    rw [hg1e]
    have e : linShrink 1 r1 (0 : F₁) = 0 := (isRadial_linShrink one_pos hr1).zero
    rw [e, (hZ1m l).core]
    rfl
  obtain ⟨ℓ₁, m₁, -, τ₁, -, hℓ₁⟩ := exists_fingerFrame_det hk 1
  set φ₀ : (F₂ × ℝ) ≃L[ℝ] F₁ := ℓ₁.trans τ₁.symm.toContinuousLinearEquiv with hφ₀
  have hφ₀v : ∀ (x : F₂) (s : ℝ),
      φ₀ (x, s) = coordinateInclusion k (k + 1) x + s • pole k := by
    intro x s
    change τ₁.symm (ℓ₁ (x, s)) = _
    rw [hℓ₁, τ₁.symm_apply_apply]
  obtain ⟨A₁, hA₁⟩ := exists_frameChart hε0.ne' φ₀
  obtain ⟨χ, hχ, horient⟩ := exists_positive_transition P Θ hΘ A₁
  have hsf := (sign_det_coordDerivative_capPar P (g1 i) (hg1.framed i) false).2
  set sf : ℤ := capSphereSign k false with hsfd
  have hsf2 : sf * sf = 1 := by
    have h₁ : ∀ t : SignType, (t : ℤ) ≠ 0 → (t : ℤ) * (t : ℤ) = 1 := by decide
    exact h₁ _ hsf
  obtain ⟨ε, hεv⟩ := IsUnit.of_mul_eq_one (χ * sf) (show χ * sf * (χ * sf) = 1 by
    rw [mul_mul_mul_comm, hχ, hsf2, one_mul])
  obtain ⟨ℓ, m, hframe, τ, hdet, hℓ⟩ := exists_fingerFrame_det hk ε
  have hℓφ : ∀ (x : F₂) (s : ℝ), ℓ (x, s) = τ (φ₀ (x, s)) := by
    intro x s
    rw [hℓ, hφ₀v]
  set τl : F₁ →L[ℝ] F₁ := τ.symm.toContinuousLinearEquiv.toContinuousLinearMap with hτl
  have hτlv : ∀ (x : F₂) (s : ℝ), τl (ℓ (x, s)) = φ₀ (x, s) := by
    intro x s
    change τ.symm (ℓ (x, s)) = _
    rw [hℓφ, τ.symm_apply_apply]
  have hτld : LinearMap.det τl.toLinearMap = ((ε : ℤ) : ℝ) := by
    have h₁ : LinearMap.det τl.toLinearMap =
        (LinearMap.det (τ.toLinearEquiv : F₁ →ₗ[ℝ] F₁))⁻¹ :=
      LinearEquiv.det_coe_symm τ.toLinearEquiv
    rw [h₁, hdet]
    rcases Int.units_eq_one_or ε with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  have hsgnε : (SignType.sign (((ε : ℤ) : ℝ)) : ℤ) = (ε : ℤ) := by
    rcases Int.units_eq_one_or ε with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  have hdetA : ∀ G : (F₂ × F₁) →L[ℝ] (F₂ × F₁),
      A₁.symm.toContinuousLinearMap.comp (A₁.toContinuousLinearMap.comp G) = G := by
    intro G
    exact ContinuousLinearMap.ext fun q => A₁.symm_apply_apply (G q)
  set Bi : (F₂ × F₁) →L[ℝ] V := A₁.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ F₂).prodMap τl) with hBi
  have hBiv : ∀ (y x : F₂) (s : ℝ), Bi (y, ℓ (x, s)) = (ε₀ • y, s, x) := by
    intro y x s
    change A₁ (y, τl (ℓ (x, s))) = _
    rw [hτlv, hA₁]
  set C₁ : F₂ →L[ℝ] V := Bi.comp (ContinuousLinearMap.inl ℝ F₂ F₁) with hC₁
  set B₁ : F₁ →L[ℝ] V := Bi.comp (ContinuousLinearMap.inr ℝ F₂ F₁) with hB₁
  have hsplit₁ : ∀ q : F₂ × F₁, C₁ q.1 + B₁ q.2 = Bi q := by
    intro q
    change Bi (q.1, 0) + Bi (0, q.2) = Bi q
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hC₁v : ∀ y : F₂, C₁ y = (ε₀ • y, 0, 0) := by
    intro y
    have h₁ := hBiv y 0 0
    have e : ℓ ((0 : F₂), (0 : ℝ)) = 0 := map_zero ℓ
    rw [e] at h₁
    exact h₁
  have hc₁ : ∀ y : F₂, ‖y‖ ≤ 1 / 40 → (g1 i (capSphere' false y, 0)).1.1 = Θ (0 + C₁ y) := by
    intro y hy
    rw [hg1c, hlow1 y (hy.trans (by norm_num)), zero_add, hC₁v]
    refine C.sheetX _ ?_
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    have h₁ := mul_le_of_le_one_left (norm_nonneg y) (hε4.trans (by norm_num : (1 : ℝ) / 4 ≤ 1))
    linarith
  obtain ⟨D₁, hD₁, hD₁v⟩ := horient 0 Bi (g1 i) (hg1.framed i) false (by
      rw [hc₁ 0 (by rw [norm_zero]; norm_num), map_zero, add_zero]) (by
    have hc : (A₁.symm.toContinuousLinearMap.comp Bi).toLinearMap =
        (LinearMap.id : F₂ →ₗ[ℝ] F₂).prodMap τl.toLinearMap := by
      rw [hBi, hdetA]
      rfl
    rw [hc, LinearMap.det_prodMap, LinearMap.det_id, one_mul, hτld, hsgnε, hεv])
  obtain ⟨Ξi, hΞs, hΞd, hΞ0, hΞc, hΞo, ρ₁, hρ₁, hΞg⟩ := exists_linearGermTrack P g1 hg1 i false Θ
    C.chart.smooth 0 C₁ B₁ (r₀ := 1 / 40) (by norm_num) hc₁ ⟨D₁, hD₁, fun v => by
      have e : (fun q : F₂ × F₁ => Θ (0 + C₁ q.1 + B₁ q.2)) = fun q => Θ (0 + Bi q) := by
        funext q
        rw [add_assoc, hsplit₁]
      rw [e]
      exact hD₁v v⟩
  have hΞim : IsSourceMove (fun τ p => Ξi (τ, p)) (fun _ a => a) :=
    ⟨hΞs, hΞd, hΞ0, hΞc, fun _ _ => injective_id⟩
  set Ξ' : ι → ℝ → S × F₁ → S × F₁ := fun l =>
    if l = i then fun τ p => Ξi (τ, p) else fun _ p => p with hΞ'
  have hΞ'm : ∀ l, IsSourceMove (Ξ' l) (fun _ a => a) := by
    intro l
    by_cases hl : l = i
    · have e : Ξ' l = fun τ p => Ξi (τ, p) := ite_eq_left hl
      rw [e]
      exact hΞim
    · have e : Ξ' l = fun _ p => p := ite_eq_right hl
      rw [e]
      exact isSourceMove_id
  set Z2 : ι → ℝ → S × F₁ → S × F₁ := fun l τ p => Z1 l τ (Ξ' l τ p) with hZ2
  have hZ2m : ∀ l, IsSourceMove (Z2 l) (γ1 l) := fun l => (hZ1m l).comp (hΞ'm l)
  obtain ⟨ρ₂, hρ₂, hsm⟩ := exists_small_fibre (fun y : F₂ => capSphere' (d := k) false y)
    (contMDiff_capSphere' false).continuous Ξi hΞim.continuous (fun a => hΞc 1 a) hr1
  set ρi : ℝ := min ρ₁ ρ₂ with hρi
  have hρi0 : 0 < ρi := lt_min hρ₁ hρ₂
  have hgerm₁ : ∀ (y : F₂) (v : F₁), ‖y‖ ≤ ρi → ‖v‖ ≤ ρi →
      (K i (0, Z2 i 1 (capSphere' false y, v))).1.1 = Θ (Bi (y, v)) := by
    intro y v hy hv
    have h₁ := hΞg y v (hy.trans (min_le_left _ _)) (hv.trans (min_le_left _ _))
    have h₂ := hsm y v (hy.trans (min_le_right _ _)) (hv.trans (min_le_right _ _))
    have e : Ξ' i = fun τ p => Ξi (τ, p) := ite_eq_left rfl
    change (K i (0, Z1 i 1 (Ξ' i 1 (capSphere' false y, v)))).1.1 = _
    rw [e]
    have h₃ := hg1e i (Ξi (1, (capSphere' false y, v))).1 (Ξi (1, (capSphere' false y, v))).2
    rw [linShrink_one_of_le hr1 h₂] at h₃
    refine (congrArg (fun q : Cover U P.map => q.1.1) h₃).symm.trans (h₁.trans ?_)
    rw [zero_add]
    exact congrArg Θ (hsplit₁ (y, v))
  obtain ⟨r2, hr2, hstep2⟩ := exists_move_step P C h hh h0 Z2 γ1 hZ2m
  obtain ⟨g2, hg2, hg2e, -⟩ := hstep2 r2 hr2 le_rfl
  obtain ⟨κ₀, hκ₀, hthin⟩ := exists_thinned P g2 hg2
  set lam : ℝ := min (1 / 100) (min ρ (min (r2 / 16) (min (ρi / 8) (κ₀ / 8)))) with hlam
  have hlam0 : 0 < lam :=
    lt_min (by norm_num) (lt_min hρ (lt_min (by positivity) (lt_min (by positivity)
      (by positivity))))
  have hlam1 : lam ≤ 1 / 100 := min_le_left _ _
  have hlamρ : lam ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hlamr : lam ≤ r2 / 16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlami : lam ≤ ρi / 8 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hlamκ : lam ≤ κ₀ / 8 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨f, hf, hfe⟩ := hthin lam 8 hlam0 (by norm_num) (by linarith)
  have hfg : ∀ l a (v : F₁), ‖v‖ ≤ 8 → f l (a, v) = K l (0, Z2 l 1 (a, lam • v)) := by
    intro l a v hv
    rw [hfe, hg2e, linShrink_of_norm_le (by norm_num : (0 : ℝ) < 8) hv]
    have h₁ : ‖lam • v‖ ≤ r2 := by
      rw [norm_smul, Real.norm_of_nonneg hlam0.le]
      have h₂ := mul_le_mul hlamr hv (norm_nonneg v) (by positivity)
      linarith
    rw [linShrink_one_of_le hr2 h₁]
  set Du : ι → ℝ → S → S := fun l =>
    if l = j then fun τ => capDil true (1 / 4) (fadeFactor lam τ) else fun _ a => a with hDu
  have hDum : ∀ l, IsSphereMove (Du l) := by
    intro l
    by_cases hl : l = j
    · have e : Du l = fun τ => capDil true (1 / 4) (fadeFactor lam τ) := ite_eq_left hl
      rw [e]
      exact isSphereMove_dilation true (by norm_num) hlam0 (hlam1.trans (by norm_num))
    · have e : Du l = fun _ a => a := ite_eq_right hl
      rw [e]
      exact isSphereMove_id
  set γ3 : ι → ℝ → S → S := fun l τ a => γ1 l τ (Du l τ a) with hγ3
  set Z3 : ι → ℝ → S × F₁ → S × F₁ := fun l τ p => Z2 l τ (Du l τ p.1, p.2) with hZ3
  have hZ3m : ∀ l, IsSourceMove (Z3 l) (γ3 l) := fun l =>
    (hZ2m l).comp (hDum l).sourceMove
  have hup : ∀ x : F₂, ‖x‖ ≤ 1 / 4 → γ3 j 1 (capSphere' true x) = β (lam • x) := by
    intro x hx
    have hlx : ‖lam • x‖ < 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hlam0.le]
      have h₁ := mul_le_mul hlam1 hx (norm_nonneg x) (by norm_num)
      linarith
    have hlρ : ‖lam • x‖ ≤ ρ := by
      rw [norm_smul, Real.norm_of_nonneg hlam0.le]
      exact (mul_le_of_le_one_right hlam0.le (hx.trans (by norm_num))).trans hlamρ
    have e : Du j = fun τ => capDil true (1 / 4) (fadeFactor lam τ) := ite_eq_left rfl
    have e₁ : Du j 1 (capSphere' true x) = capSphere' true (lam • x) := by
      rw [e]
      change capDil true (1 / 4) (fadeFactor lam 1) (capSphere' true x) = _
      rw [fadeFactor_one, capDil_capSphere, radMap_of_le hx]
    have e₂ : D j 1 (capSphere' true (lam • x)) = capSphere' true (lam • x) := by
      by_cases hj : j = i
      · have e' : D j = fun τ => capDil false 1 (fadeFactor ε₀ τ) := ite_eq_left hj
        rw [e']
        refine capDil_of_notMem false one_pos ?_
        rw [mul_one]
        exact capSphere_true_notMem_false hlx
      · have e' : D j = fun _ a => a := ite_eq_right hj
        rw [e']
    change φ j 1 (D j 1 (Du j 1 (capSphere' true x))) = _
    rw [e₁, e₂]
    exact hg₂ _ hlρ
  have hDulow : ∀ y : F₂, ‖y‖ ≤ 1 → Du i 1 (capSphere' false y) = capSphere' false y := by
    intro y hy
    by_cases hij : i = j
    · have e : Du i = fun τ => capDil true (1 / 4) (fadeFactor lam τ) := ite_eq_left hij
      rw [e]
      refine capDil_of_notMem true (by norm_num) ?_
      rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      exact capSphere_false_notMem_true hy
    · have e : Du i = fun _ a => a := ite_eq_right hij
      rw [e]
  have hlow : ∀ y : F₂, ‖y‖ ≤ 1 → γ3 i 1 (capSphere' false y) = α (ε₀ • y) := by
    intro y hy
    change γ1 i 1 (Du i 1 (capSphere' false y)) = _
    rw [hDulow y hy]
    exact hlow1 y hy
  obtain ⟨r3, hr3, hstep3⟩ := exists_move_step P C h hh h0 Z3 γ3 hZ3m
  obtain ⟨g3, hg3, hg3e, -⟩ := hstep3 r3 hr3 le_rfl
  have hg3c : ∀ (l : ι) (a : S), (g3 l (a, 0)).1.1 = trackCore K (l, γ3 l 1 a) 0 := by
    intro l a
    rw [hg3e]
    have e : linShrink 1 r3 (0 : F₁) = 0 := (isRadial_linShrink one_pos hr3).zero
    rw [e, (hZ3m l).core]
    rfl
  set T : (F₂ × F₁) →L[ℝ] (F₂ × F₁) := (fingerTransition m ℓ).toContinuousLinearMap with hT
  set Bj : (F₂ × F₁) →L[ℝ] V := A₁.toContinuousLinearMap.comp
    (((ContinuousLinearMap.id ℝ F₂).prodMap (lam • τl)).comp T) with hBj
  have hBjv : ∀ (x : F₂) (v : F₁), Bj (x, v) = (ε₀ • (m v).2, lam * (m v).1, lam • x) := by
    intro x v
    change A₁ ((m v).2, lam • τl (ℓ (x, (m v).1))) = _
    rw [hτlv, ← map_smul, Prod.smul_mk, smul_eq_mul, hA₁]
  set c₀ : V := (0, -1, 0) with hc₀
  set Cj : F₂ →L[ℝ] V := Bj.comp (ContinuousLinearMap.inl ℝ F₂ F₁) with hCj
  set Vj : F₁ →L[ℝ] V := Bj.comp (ContinuousLinearMap.inr ℝ F₂ F₁) with hVj
  have hsplit₂ : ∀ q : F₂ × F₁, Cj q.1 + Vj q.2 = Bj q := by
    intro q
    change Bj (q.1, 0) + Bj (0, q.2) = Bj q
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hcadd : ∀ (x : F₂) (v : F₁),
      c₀ + Bj (x, v) = (ε₀ • (m v).2, -1 + lam * (m v).1, lam • x) := by
    intro x v
    rw [hBjv]
    refine Prod.ext (zero_add _) (Prod.ext rfl (zero_add _))
  have hc₂ : ∀ x : F₂, ‖x‖ ≤ 1 / 4 → (g3 j (capSphere' true x, 0)).1.1 = Θ (c₀ + Cj x) := by
    intro x hx
    have h₁ : ‖lam • x‖ ≤ 20 := by
      rw [norm_smul, Real.norm_of_nonneg hlam0.le]
      have h₂ := mul_le_mul hlam1 hx (norm_nonneg x) (by norm_num)
      linarith
    rw [hg3c, hup x hx, C.inside 0 (left_mem_Icc.2 zero_le_one) _ h₁]
    change _ = Θ (c₀ + Bj (x, 0))
    rw [hcadd]
    have e : m (0 : F₁) = 0 := map_zero m
    rw [e, Prod.snd_zero, Prod.fst_zero, smul_zero, mul_zero, add_zero, zero_mul, zero_div,
      zero_sub]
  have hsgnT : SignType.sign (LinearMap.det T.toLinearMap) = -1 := sign_neg hframe.det
  have hdj : (SignType.sign (LinearMap.det
      (A₁.symm.toContinuousLinearMap.comp Bj).toLinearMap) : ℤ) = χ * capSphereSign k true := by
    have hc : (A₁.symm.toContinuousLinearMap.comp Bj).toLinearMap =
        ((LinearMap.id : F₂ →ₗ[ℝ] F₂).prodMap (lam • τl.toLinearMap)) ∘ₗ T.toLinearMap := by
      rw [hBj, hdetA]
      rfl
    have hfr : Module.finrank ℝ F₁ = k + 1 := finrank_euclideanSpace_fin
    rw [hc, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
      LinearMap.det_smul, hfr, hτld, sign_mul, sign_mul, sign_pos (pow_pos hlam0 _), one_mul,
      hsgnT, SignType.coe_mul, hsgnε, hεv, capSphereSign_true, ← hsfd]
    change χ * sf * -1 = χ * -sf
    ring
  obtain ⟨D₂, hD₂, hD₂v⟩ := horient c₀ Bj (g3 j) (hg3.framed j) true (by
      rw [hc₂ 0 (by rw [norm_zero]; norm_num), map_zero, add_zero]) hdj
  obtain ⟨Ξj, hJs, hJd, hJ0, hJc, hJo, ρ₃, hρ₃, hJg⟩ := exists_linearGermTrack P g3 hg3 j true Θ
    C.chart.smooth c₀ Cj Vj (r₀ := 1 / 4) (by norm_num) hc₂ ⟨D₂, hD₂, fun v => by
      have e : (fun q : F₂ × F₁ => Θ (c₀ + Cj q.1 + Vj q.2)) = fun q => Θ (c₀ + Bj q) := by
        funext q
        rw [add_assoc, hsplit₂]
      rw [e]
      exact hD₂v v⟩
  have hJm : IsSourceMove (fun τ p => Ξj (τ, p)) (fun _ a => a) :=
    ⟨hJs, hJd, hJ0, hJc, fun _ _ => injective_id⟩
  obtain ⟨ρ₄, hρ₄, hsm'⟩ := exists_small_fibre (fun y : F₂ => capSphere' (d := k) true y)
    (contMDiff_capSphere' true).continuous Ξj hJm.continuous (fun a => hJc 1 a) hr3
  refine ⟨Z3, γ3, Ξj, ℓ, m, ε, f, hf, lam, ε₀, ρi, min ρ₃ ρ₄, hframe, hZ3m, hJm, hJo, hlam0,
    hlam1, hε0, hε4, hρi0, lt_min hρ₃ hρ₄, hup, hlow, ?_, ?_, ?_, ?_⟩
  · intro x u s hx hu hs
    have hn : ‖ℓ (x, s)‖ ≤ 7 := by
      rw [hℓφ, τ.norm_map, hφ₀v]
      refine (norm_add_le _ _).trans ?_
      have h₁ : ‖coordinateInclusion k (k + 1) x‖ = ‖x‖ :=
        (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
          (norm_sq_coordinateInclusion (by omega) x)
      have h₂ : ‖s • (pole k : F₁)‖ ≤ 6 := by
        rw [norm_smul, norm_pole, mul_one, Real.norm_eq_abs]
        exact hs
      linarith
    rw [hfg i _ _ (hn.trans (by norm_num))]
    have h₃ : ‖lam • ℓ (x, s)‖ ≤ ρi := by
      rw [norm_smul, Real.norm_of_nonneg hlam0.le]
      have h₄ := mul_le_mul hlami hn (norm_nonneg _) (by positivity)
      linarith
    rw [hgerm₁ u _ hu h₃]
    have e : lam • ℓ (x, s) = ℓ (lam • x, lam * s) := by
      rw [← map_smul, Prod.smul_mk, smul_eq_mul]
    rw [e, hBiv]
  · intro x v hx hv
    have h₁ := hJg x v (hx.trans (min_le_left _ _)) (hv.trans (min_le_left _ _))
    have h₂ := hsm' x v (hx.trans (min_le_right _ _)) (hv.trans (min_le_right _ _))
    have h₃ := hg3e j (Ξj (1, (capSphere' true x, v))).1 (Ξj (1, (capSphere' true x, v))).2
    rw [linShrink_one_of_le hr3 h₂] at h₃
    refine (congrArg (fun q : Cover U P.map => q.1.1) h₃).symm.trans (h₁.trans ?_)
    rw [add_assoc, hsplit₂ (x, v), hcadd]
  · intro l hl s
    have e : Du l = fun _ a => a := ite_eq_right hl
    rw [hfg l s 0 (by rw [norm_zero]; norm_num), smul_zero, (hZ2m l).core]
    change K l (0, (γ1 l 1 s, 0)) = K l (0, (γ1 l 1 (Du l 1 s), 0))
    rw [e]
  · intro y v hy hv
    rw [hfg i _ v (hv.trans (by norm_num))]
    change _ = K i (0, Z2 i 1 (Du i 1 (capSphere' false y), lam • v))
    rw [hDulow y hy]

end Novikov.WallSurgery.Odd
