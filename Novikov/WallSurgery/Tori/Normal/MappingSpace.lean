module

public import Novikov.SerreClass.Sphere.Finite
public import Novikov.SerreClass.Projection.Statements
public import Novikov.WallSurgery.Tori.Target
public import Novikov.WallSurgery.Tori.Normal.FramingAux
public import Novikov.WallSurgery.Tori.Normal.Embedding
public import Novikov.SerreClass.HomotopyMap

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Serre (genLoopMap homotopyGroupMapFun)
open SmoothCobordism (HandleSphere)

section Cube

variable {N : Type*} [Fintype N]

def cubeDist (t : N → I) : ℝ := ‖fun i => 2 * (t i : ℝ) - 1‖

theorem continuous_cubeDist : Continuous (cubeDist (N := N)) :=
  (continuous_pi fun i => (continuous_const.mul
    (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const).norm

def cubeShrink (a : ℝ) (t : N → I) : N → I := fun i =>
  projIcc 0 1 zero_le_one (1 / 2 + ((t i : ℝ) - 1 / 2) / a)

def cubeRay (r : ℝ) (t : N → I) : N → I := fun i =>
  projIcc 0 1 zero_le_one (1 / 2 + r * ((t i : ℝ) - 1 / 2) / cubeDist t)

theorem cubeDist_le_one (t : N → I) : cubeDist t ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have h₀ := (t i).2.1
  have h₁ := (t i).2.2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem cubeDist_of_mem_boundary {t : N → I} (ht : t ∈ Cube.boundary N) : cubeDist t = 1 := by
  refine le_antisymm (cubeDist_le_one t) ?_
  obtain ⟨i, hi⟩ := ht
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rcases hi with h | h
  · simp [h]
  · rw [h]
    norm_num

theorem exists_abs_eq_cubeDist {t : N → I} (ht : 0 < cubeDist t) :
    ∃ i, |2 * (t i : ℝ) - 1| = cubeDist t := by
  have : Nonempty N := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : (fun i => 2 * (t i : ℝ) - 1) = 0 := Subsingleton.elim _ _
    rw [cubeDist, this, norm_zero] at ht
    exact lt_irrefl _ ht
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => ‖2 * (t i : ℝ) - 1‖₊
  refine ⟨i, ?_⟩
  rw [cubeDist, Pi.norm_def, hi, coe_nnnorm, Real.norm_eq_abs]

theorem projIcc_half_mem {a x : ℝ} (ha : 0 < a) (h : a ≤ |2 * x - 1|) :
    projIcc 0 1 zero_le_one (1 / 2 + (x - 1 / 2) / a) = 0 ∨
      projIcc 0 1 zero_le_one (1 / 2 + (x - 1 / 2) / a) = 1 := by
  rcases le_abs.1 h with h | h
  · right
    refine projIcc_of_right_le _ ?_
    have : 1 / 2 ≤ (x - 1 / 2) / a := by
      rw [le_div_iff₀ ha]
      linarith
    linarith
  · left
    refine projIcc_of_le_left _ ?_
    have : (x - 1 / 2) / a ≤ -(1 / 2) := by
      rw [div_le_iff₀ ha]
      linarith
    linarith

theorem cubeShrink_mem_boundary {a : ℝ} (ha : 0 < a) {t : N → I} (h : a ≤ cubeDist t) :
    cubeShrink a t ∈ Cube.boundary N := by
  obtain ⟨i, hi⟩ := exists_abs_eq_cubeDist (ha.trans_le h)
  exact ⟨i, projIcc_half_mem ha (hi ▸ h)⟩

omit [Fintype N] in
theorem cubeShrink_one (t : N → I) : cubeShrink 1 t = t := by
  funext i
  change projIcc 0 1 zero_le_one (1 / 2 + ((t i : ℝ) - 1 / 2) / 1) = t i
  rw [div_one, add_sub_cancel, projIcc_val]

theorem cubeRay_one_of_mem_boundary {t : N → I} (ht : t ∈ Cube.boundary N) : cubeRay 1 t = t := by
  funext i
  change projIcc 0 1 zero_le_one (1 / 2 + 1 * ((t i : ℝ) - 1 / 2) / cubeDist t) = t i
  rw [cubeDist_of_mem_boundary ht, one_mul, div_one, add_sub_cancel, projIcc_val]

theorem continuousOn_cubeRay {S : Type*} [TopologicalSpace S] {r : S → ℝ} {t : S → N → I}
    {s : Set S} (hr : Continuous r) (ht : Continuous t) (h : ∀ q ∈ s, cubeDist (t q) ≠ 0) :
    ContinuousOn (fun q => cubeRay (r q) (t q)) s := by
  refine continuousOn_pi.2 fun i => continuous_projIcc.comp_continuousOn ?_
  exact continuousOn_const.add ((hr.continuousOn.mul ((continuous_subtype_val.comp
    ((continuous_apply i).comp ht)).continuousOn.sub continuousOn_const)).div
      (continuous_cubeDist.comp ht).continuousOn h)

omit [Fintype N] in
theorem continuous_cubeShrink {S : Type*} [TopologicalSpace S] {a : S → ℝ} {t : S → N → I}
    (ha : Continuous a) (ht : Continuous t) (h : ∀ q, a q ≠ 0) :
    Continuous fun q => cubeShrink (a q) (t q) := by
  refine continuous_pi fun i => continuous_projIcc.comp ?_
  exact continuous_const.add (((continuous_subtype_val.comp
    ((continuous_apply i).comp ht)).sub continuous_const).div ha h)

end Cube

section Conjugation

variable {N : Type*} [Fintype N] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem continuous_conjFun {S : Type*} [TopologicalSpace S] {P : S × (N → I) → X}
    (hP : Continuous P) {Γ : S × I → X} (hΓ : Continuous Γ)
    (h : ∀ τ, ∀ s ∈ Cube.boundary N, P (τ, s) = Γ (τ, 1)) :
    Continuous fun q : S × (N → I) => if cubeDist q.2 ≤ 1 / 2 then P (q.1, cubeShrink (1 / 2) q.2)
      else Γ (q.1, projIcc 0 1 zero_le_one (2 - 2 * cubeDist q.2)) := by
  have hd : Continuous fun q : S × (N → I) => cubeDist q.2 := continuous_cubeDist.comp continuous_snd
  refine continuous_if_le hd continuous_const ?_ ?_ fun q hq => ?_
  · exact (hP.comp (continuous_fst.prodMk (continuous_cubeShrink continuous_const continuous_snd
      fun _ => by norm_num))).continuousOn
  · exact (hΓ.comp (continuous_fst.prodMk (continuous_projIcc.comp
      (continuous_const.sub (continuous_const.mul hd))))).continuousOn
  · rw [h _ _ (cubeShrink_mem_boundary (by norm_num) hq.ge), hq,
      show (2 : ℝ) - 2 * (1 / 2) = 1 by norm_num, projIcc_right]
    rfl

def conjLoop (Γ : C(I, X)) (p : C(N → I, X)) (h : ∀ s ∈ Cube.boundary N, p s = Γ 1) :
    Ω^ N X (Γ 0) :=
  ⟨⟨fun t => if cubeDist t ≤ 1 / 2 then p (cubeShrink (1 / 2) t)
      else Γ (projIcc 0 1 zero_le_one (2 - 2 * cubeDist t)),
    (continuous_conjFun (N := N) (S := Unit) (P := fun q => p q.2) (p.continuous.comp continuous_snd)
      (Γ := fun q => Γ q.2) (Γ.continuous.comp continuous_snd) fun _ => h).comp
        (continuous_const.prodMk continuous_id : Continuous fun t : N → I => ((), t))⟩, by
    intro t ht
    change (if cubeDist t ≤ 1 / 2 then _ else _) = Γ 0
    rw [cubeDist_of_mem_boundary ht, ite_eq_right (by norm_num),
      show (2 : ℝ) - 2 * 1 = 0 by norm_num, projIcc_left]
    rfl⟩

omit [Fintype N] in
theorem homotopic_of_family {x : X} {p q : Ω^ N X x} (F : C(I × (N → I), X))
    (h₀ : ∀ t, F (0, t) = p t) (h₁ : ∀ t, F (1, t) = q t)
    (h : ∀ τ, ∀ t ∈ Cube.boundary N, F (τ, t) = x) : GenLoop.Homotopic p q :=
  ⟨{ toContinuousMap := F, map_zero_left := h₀, map_one_left := h₁
     prop' := fun τ t ht => (h τ t ht).trans (p.2 t ht).symm }⟩

theorem homotopic_conj_const {x : X} (p : Ω^ N X x) (q : Ω^ N X x)
    (hq : ∀ t, q t = if cubeDist t ≤ 1 / 2 then p (cubeShrink (1 / 2) t) else x) :
    GenLoop.Homotopic p q := by
  have hpos : ∀ τ : I, (0 : ℝ) < 1 + τ := fun τ => by linarith [τ.2.1]
  refine homotopic_of_family ⟨fun z => p (cubeShrink (1 + (z.1 : ℝ))⁻¹ z.2),
    p.1.continuous.comp (continuous_cubeShrink ((continuous_const.add
      (continuous_subtype_val.comp continuous_fst)).inv₀ fun z => (hpos z.1).ne') continuous_snd
        fun z => inv_ne_zero (hpos z.1).ne')⟩ (fun t => ?_) (fun t => ?_) fun τ t ht => ?_
  · change p (cubeShrink (1 + ((0 : I) : ℝ))⁻¹ t) = p t
    rw [Icc.coe_zero, add_zero, inv_one, cubeShrink_one]
  · change p (cubeShrink (1 + ((1 : I) : ℝ))⁻¹ t) = q t
    rw [Icc.coe_one, show (1 + 1 : ℝ)⁻¹ = 1 / 2 by norm_num, hq]
    split_ifs with hd
    · rfl
    · exact p.2 _ (cubeShrink_mem_boundary (by norm_num) (not_le.1 hd).le)
  · refine p.2 _ (cubeShrink_mem_boundary (inv_pos.2 (hpos τ)) ?_)
    rw [cubeDist_of_mem_boundary ht]
    exact inv_le_one_of_one_le₀ (by linarith [τ.2.1])

theorem conjLoop_homotopic (Γ : C(I, X)) {p q : Ω^ N X (Γ 1)} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (conjLoop Γ p.1 p.2) (conjLoop Γ q.1 q.2) := by
  obtain ⟨H⟩ := h
  have hH : ∀ τ : I, ∀ s ∈ Cube.boundary N, H (τ, s) = Γ 1 := fun τ s hs =>
    (H.eq_fst τ hs).trans (p.2 s hs)
  refine homotopic_of_family ⟨_, continuous_conjFun (P := H) H.continuous
    (Γ := fun z => Γ z.2) (Γ.continuous.comp continuous_snd) hH⟩ (fun t => ?_) (fun t => ?_)
    fun τ t ht => ?_
  · change (if cubeDist t ≤ 1 / 2 then H (0, cubeShrink (1 / 2) t) else _) = _
    rw [H.apply_zero]
    rfl
  · change (if cubeDist t ≤ 1 / 2 then H (1, cubeShrink (1 / 2) t) else _) = _
    rw [H.apply_one]
    rfl
  · change (if cubeDist t ≤ 1 / 2 then _ else _) = Γ 0
    rw [cubeDist_of_mem_boundary ht, ite_eq_right (by norm_num),
      show (2 : ℝ) - 2 * 1 = 0 by norm_num, projIcc_left]
    rfl

theorem homotopic_conjLoop_of_free (R : C(I × (N → I), X)) (Γ : C(I, X))
    (h : ∀ τ, ∀ s ∈ Cube.boundary N, R (τ, s) = Γ τ) (p : Ω^ N X (Γ 0)) (q : C(N → I, X))
    (hp : ∀ t, p t = R (0, t)) (hq : ∀ t, q t = R (1, t))
    (hqb : ∀ s ∈ Cube.boundary N, q s = Γ 1) : GenLoop.Homotopic p (conjLoop Γ q hqb) := by
  set c : Ω^ N X (Γ 0) := conjLoop (ContinuousMap.const I (Γ 0)) p.1 p.2 with hc
  refine (homotopic_conj_const p c fun t => rfl).trans ?_
  have hmul : Continuous fun z : I × I => (z.1 * z.2 : I) :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) _
  have hb : ∀ τ : I, ∀ s ∈ Cube.boundary N, R (τ, s) = Γ (τ * 1) := fun τ s hs => by
    rw [mul_one]
    exact h τ s hs
  refine homotopic_of_family ⟨_, continuous_conjFun (P := R) R.continuous
    (Γ := fun z => Γ (z.1 * z.2)) (Γ.continuous.comp hmul) hb⟩ (fun t => ?_) (fun t => ?_)
    fun τ t ht => ?_
  · change (if cubeDist t ≤ 1 / 2 then R (0, cubeShrink (1 / 2) t) else
        Γ (0 * projIcc 0 1 zero_le_one (2 - 2 * cubeDist t))) =
      if cubeDist t ≤ 1 / 2 then p (cubeShrink (1 / 2) t) else Γ 0
    rw [zero_mul, hp]
  · change (if cubeDist t ≤ 1 / 2 then R (1, cubeShrink (1 / 2) t) else
        Γ (1 * projIcc 0 1 zero_le_one (2 - 2 * cubeDist t))) =
      if cubeDist t ≤ 1 / 2 then q (cubeShrink (1 / 2) t)
        else Γ (projIcc 0 1 zero_le_one (2 - 2 * cubeDist t))
    rw [one_mul, hq]
  · change (if cubeDist t ≤ 1 / 2 then _ else _) = Γ 0
    rw [cubeDist_of_mem_boundary ht, ite_eq_right (by norm_num),
      show (2 : ℝ) - 2 * 1 = 0 by norm_num, projIcc_left]
    exact congrArg Γ (mul_zero τ)

theorem finite_of_homotopyInverse (f : C(X, Y)) (g : C(Y, X))
    (R : (ContinuousMap.id X).Homotopy (g.comp f)) (x : X)
    [Finite (HomotopyGroup N Y (f x))] : Finite (HomotopyGroup N X x) := by
  refine Finite.of_injective (homotopyGroupMapFun (N := N) f x) fun a b => ?_
  induction a, b using Quotient.inductionOn₂ with
  | h p q =>
    intro e
    have hfpq : GenLoop.Homotopic (genLoopMap f x p) (genLoopMap f x q) := Quotient.exact e
    set Γ : C(I, X) := ⟨fun τ => R (τ, x), R.continuous.comp (continuous_id.prodMk
      continuous_const)⟩ with hΓ
    have h0 : Γ 0 = x := show R (0, x) = x from R.apply_zero x
    have h1 : Γ 1 = g (f x) := show R (1, x) = g (f x) from R.apply_one x
    have key : ∀ r : Ω^ N X x, ∃ hb : ∀ s ∈ Cube.boundary N, g (f (r s)) = Γ 1,
        ∀ r' : Ω^ N X (Γ 0), (∀ t, r' t = r t) →
          GenLoop.Homotopic r' (conjLoop Γ (g.comp (f.comp r.1)) hb) := by
      intro r
      have hb : ∀ s ∈ Cube.boundary N, g (f (r s)) = Γ 1 := fun s hs => by
        rw [h1, show r s = x from r.2 s hs]
      refine ⟨hb, fun r' hr' => ?_⟩
      refine homotopic_conjLoop_of_free ⟨fun z => R (z.1, r z.2), R.continuous.comp
        (continuous_fst.prodMk (r.1.continuous.comp continuous_snd))⟩ Γ (fun τ s hs => ?_) r' _
          (fun t => ?_) (fun t => ?_) hb
      · change R (τ, r s) = R (τ, x)
        rw [show r s = x from r.2 s hs]
      · exact (hr' t).trans (R.apply_zero _).symm
      · exact (R.apply_one _).symm
    obtain ⟨hp, Hp⟩ := key p
    obtain ⟨hq, Hq⟩ := key q
    set p' : Ω^ N X (Γ 0) := ⟨p.1, fun t ht => (p.2 t ht).trans h0.symm⟩ with hp'
    set q' : Ω^ N X (Γ 0) := ⟨q.1, fun t ht => (q.2 t ht).trans h0.symm⟩ with hq'
    have hmid : GenLoop.Homotopic
        (⟨g.comp (f.comp p.1), hp⟩ : Ω^ N X (Γ 1)) ⟨g.comp (f.comp q.1), hq⟩ := by
      obtain ⟨H⟩ := hfpq
      refine ⟨{ toContinuousMap := g.comp H.toContinuousMap
                map_zero_left := fun t => ?_, map_one_left := fun t => ?_
                prop' := fun τ t ht => ?_ }⟩
      · exact congrArg g (H.apply_zero t)
      · exact congrArg g (H.apply_one t)
      · exact congrArg g (H.eq_fst τ ht)
    have h := ((Hp p' fun _ => rfl).trans (conjLoop_homotopic Γ hmid)).trans (Hq q' fun _ => rfl).symm
    refine Quotient.sound ?_
    obtain ⟨H⟩ := h
    exact ⟨{ toHomotopy := H.toHomotopy, prop' := H.prop' }⟩

theorem finite_of_joined {x y : X} (h : Joined x y) [Finite (HomotopyGroup N X y)] :
    Finite (HomotopyGroup N X x) := by
  obtain ⟨γ⟩ := h
  set Γ : C(I, X) := γ.symm.toContinuousMap with hΓ
  have h0 : Γ 0 = y := γ.symm.source
  have h1 : Γ 1 = x := γ.symm.target
  have hb : ∀ p : Ω^ N X x, ∀ s ∈ Cube.boundary N, p s = Γ 1 := fun p s hs =>
    (p.2 s hs).trans h1.symm
  let φ : Ω^ N X x → Ω^ N X y := fun p =>
    ⟨(conjLoop Γ p.1 (hb p)).1, fun t ht => ((conjLoop Γ p.1 (hb p)).2 t ht).trans h0⟩
  have hφ : ∀ p q, GenLoop.Homotopic p q → GenLoop.Homotopic (φ p) (φ q) := by
    intro p q hpq
    have hpq' : GenLoop.Homotopic (⟨p.1, hb p⟩ : Ω^ N X (Γ 1)) ⟨q.1, hb q⟩ := by
      obtain ⟨H⟩ := hpq
      exact ⟨{ toHomotopy := H.toHomotopy, prop' := H.prop' }⟩
    obtain ⟨H⟩ := conjLoop_homotopic Γ hpq'
    exact ⟨{ toHomotopy := H.toHomotopy, prop' := H.prop' }⟩
  refine Finite.of_injective (β := HomotopyGroup N X y) (Quotient.map φ hφ) fun a b => ?_
  induction a, b using Quotient.inductionOn₂ with
  | h p q =>
    intro e
    have hpq : GenLoop.Homotopic (φ p) (φ q) := Quotient.exact e
    have hmul : Continuous fun z : I × I => Γ (projIcc 0 1 zero_le_one
        (1 - (z.1 : ℝ) + z.1 * z.2)) :=
      Γ.continuous.comp (continuous_projIcc.comp ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).add ((continuous_subtype_val.comp
          continuous_fst).mul (continuous_subtype_val.comp continuous_snd))))
    set Δ : C(I, X) := ⟨fun τ => Γ (unitInterval.symm τ), Γ.continuous.comp unitInterval.continuous_symm⟩ with hΔ
    have key : ∀ r : Ω^ N X x, ∀ r' : Ω^ N X (Δ 0), (∀ t, r' t = r t) →
        ∃ hc : ∀ s ∈ Cube.boundary N, φ r s = Δ 1,
          GenLoop.Homotopic r' (conjLoop Δ (φ r).1 hc) := by
      intro r r' hr'
      have hc : ∀ s ∈ Cube.boundary N, φ r s = Δ 1 := fun s hs => by
        rw [show (φ r) s = y from (φ r).2 s hs, ← h0]
        change Γ 0 = Γ (unitInterval.symm 1)
        rw [unitInterval.symm_one]
      refine ⟨hc, ?_⟩
      have hΔ0 : Δ 0 = x := by
        change Γ (unitInterval.symm 0) = x
        rw [unitInterval.symm_zero, h1]
      have hend : ∀ τ : I, projIcc 0 1 zero_le_one (1 - (τ : ℝ) + τ * ((1 : I) : ℝ)) = 1 := fun τ => by
        rw [Icc.coe_one, mul_one, sub_add_cancel, projIcc_right]
        rfl
      have hbd : ∀ τ : I, ∀ s ∈ Cube.boundary N,
          r s = Γ (projIcc 0 1 zero_le_one (1 - (τ : ℝ) + τ * ((1 : I) : ℝ))) := fun τ s hs => by
        rw [hend, h1]
        exact r.2 s hs
      set R : C(I × (N → I), X) := ⟨_, continuous_conjFun (P := fun z => r z.2)
        (r.1.continuous.comp continuous_snd) hmul hbd⟩ with hR
      set r'' : Ω^ N X (Δ 0) := conjLoop (ContinuousMap.const I (Δ 0)) r'.1 r'.2 with hr''
      have hstart : ∀ τ : I, projIcc 0 1 zero_le_one (1 - ((0 : I) : ℝ) + (0 : I) * (τ : ℝ)) = 1 :=
        fun τ => by
          rw [Icc.coe_zero, sub_zero, zero_mul, add_zero, projIcc_right]
          rfl
      refine (homotopic_conj_const r' r'' fun t => rfl).trans ?_
      refine homotopic_conjLoop_of_free R Δ (fun τ s hs => ?_) r'' _ (fun t => ?_) (fun t => ?_) hc
      · change (if cubeDist s ≤ 1 / 2 then _ else _) = Γ (unitInterval.symm τ)
        rw [cubeDist_of_mem_boundary hs, ite_eq_right (by norm_num),
          show (2 : ℝ) - 2 * 1 = 0 by norm_num, projIcc_left]
        refine congrArg Γ ?_
        change projIcc 0 1 zero_le_one (1 - (τ : ℝ) + τ * ((0 : I) : ℝ)) = unitInterval.symm τ
        rw [Icc.coe_zero, mul_zero, add_zero]
        exact projIcc_of_mem zero_le_one (unitInterval.symm τ).2
      · change (if cubeDist t ≤ 1 / 2 then r' (cubeShrink (1 / 2) t) else Δ 0) =
          if cubeDist t ≤ 1 / 2 then r (cubeShrink (1 / 2) t)
            else Γ (projIcc 0 1 zero_le_one (1 - ((0 : I) : ℝ) + (0 : I) *
              (projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * cubeDist t) : ℝ)))
        rw [hr', hstart, h1, hΔ0]
      · change (if cubeDist t ≤ 1 / 2 then r (cubeShrink (1 / 2) t)
            else Γ (projIcc 0 1 zero_le_one (2 - 2 * cubeDist t))) =
          if cubeDist t ≤ 1 / 2 then r (cubeShrink (1 / 2) t)
            else Γ (projIcc 0 1 zero_le_one (1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) *
              (projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * cubeDist t) : ℝ)))
        rw [Icc.coe_one, sub_self, zero_add, one_mul, projIcc_val]
    have hp' : ∀ t ∈ Cube.boundary N, p t = Δ 0 := fun t ht => by
      rw [show p t = x from p.2 t ht]
      change x = Γ (unitInterval.symm 0)
      rw [unitInterval.symm_zero, h1]
    have hq' : ∀ t ∈ Cube.boundary N, q t = Δ 0 := fun t ht => by
      rw [show q t = x from q.2 t ht]
      change x = Γ (unitInterval.symm 0)
      rw [unitInterval.symm_zero, h1]
    obtain ⟨hcp, Hp⟩ := key p ⟨p.1, hp'⟩ fun _ => rfl
    obtain ⟨hcq, Hq⟩ := key q ⟨q.1, hq'⟩ fun _ => rfl
    have hmid : GenLoop.Homotopic (⟨(φ p).1, hcp⟩ : Ω^ N X (Δ 1)) ⟨(φ q).1, hcq⟩ := by
      obtain ⟨H⟩ := hpq
      exact ⟨{ toHomotopy := H.toHomotopy, prop' := H.prop' }⟩
    have h := (Hp.trans (conjLoop_homotopic Δ hmid)).trans Hq.symm
    refine Quotient.sound ?_
    obtain ⟨H⟩ := h
    exact ⟨{ toHomotopy := H.toHomotopy, prop' := H.prop' }⟩

end Conjugation

section Currying

variable {X : Type*} [TopologicalSpace X] {x : X}

theorem finite_loops_curry {M S T : Type*} (e : M ≃ S ⊕ T) [Finite (HomotopyGroup M X x)] :
    Finite (HomotopyGroup S (Ω^ T X x) GenLoop.const) := by
  have hb : ∀ p : Ω^ S (Ω^ T X x) GenLoop.const,
      ∃ F : Ω^ M X x, ∀ t, F t = p (fun i => t (e.symm (Sum.inl i)))
        (fun j => t (e.symm (Sum.inr j))) := by
    intro p
    have hc : Continuous fun t : M → I => p (fun i => t (e.symm (Sum.inl i)))
        (fun j => t (e.symm (Sum.inr j))) :=
      continuous_eval.comp ((continuous_subtype_val.comp (p.1.continuous.comp
        (continuous_pi fun i => continuous_apply (e.symm (Sum.inl i))))).prodMk
          (continuous_pi fun j => continuous_apply (e.symm (Sum.inr j))))
    refine ⟨⟨⟨_, hc⟩, fun t ht => ?_⟩, fun t => rfl⟩
    obtain ⟨m, hm⟩ := ht
    obtain ⟨z, rfl⟩ := e.symm.surjective m
    change p (fun i => t (e.symm (Sum.inl i))) (fun j => t (e.symm (Sum.inr j))) = x
    rcases z with i | j
    · exact congrArg (fun q : Ω^ T X x => q fun j => t (e.symm (Sum.inr j)))
        (p.2 (fun i => t (e.symm (Sum.inl i))) ⟨i, hm⟩)
    · exact (p fun i => t (e.symm (Sum.inl i))).2 (fun j => t (e.symm (Sum.inr j))) ⟨j, hm⟩
  choose F hF using hb
  have hmap : ∀ p q, GenLoop.Homotopic p q → GenLoop.Homotopic (F p) (F q) := by
    rintro p q ⟨H⟩
    have hc : Continuous fun z : I × (M → I) => H (z.1, fun i => z.2 (e.symm (Sum.inl i)))
        (fun j => z.2 (e.symm (Sum.inr j))) :=
      continuous_eval.comp ((continuous_subtype_val.comp (H.continuous.comp
        (continuous_fst.prodMk (continuous_pi fun i =>
          (continuous_apply (e.symm (Sum.inl i))).comp continuous_snd)))).prodMk
            (continuous_pi fun j => (continuous_apply (e.symm (Sum.inr j))).comp continuous_snd))
    refine homotopic_of_family ⟨_, hc⟩ (fun t => ?_) (fun t => ?_) fun τ t ht => ?_
    · change H (0, _) _ = F p t
      rw [H.apply_zero, hF]
      rfl
    · change H (1, _) _ = F q t
      rw [H.apply_one, hF]
      rfl
    · change H (τ, fun i => t (e.symm (Sum.inl i))) (fun j => t (e.symm (Sum.inr j))) = x
      obtain ⟨m, hm⟩ := ht
      obtain ⟨z, rfl⟩ := e.symm.surjective m
      rcases z with i | j
      · exact congrArg (fun q : Ω^ T X x => q fun j => t (e.symm (Sum.inr j)))
          ((H.eq_fst τ (x := fun i => t (e.symm (Sum.inl i))) ⟨i, hm⟩).trans
            (p.2 (fun i => t (e.symm (Sum.inl i))) ⟨i, hm⟩))
      · exact (H (τ, fun i => t (e.symm (Sum.inl i)))).2 (fun j => t (e.symm (Sum.inr j))) ⟨j, hm⟩
  refine Finite.of_injective (β := HomotopyGroup M X x) (Quotient.map F hmap) fun a b => ?_
  induction a, b using Quotient.inductionOn₂ with
  | h p q =>
    intro h
    have hpq : GenLoop.Homotopic (F p) (F q) := Quotient.exact h
    obtain ⟨H⟩ := hpq
    have hJc : Continuous fun z : (I × (S → I)) × (T → I) =>
        H (z.1.1, fun m => Sum.elim z.1.2 z.2 (e m)) :=
      H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_pi fun m => by
        rcases e m with i | j
        · exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)
        · exact (continuous_apply j).comp continuous_snd))
    set J : C(I × (S → I), C((T → I), X)) := ContinuousMap.curry ⟨_, hJc⟩ with hJdef
    have hJ : ∀ z u, J z u = H (z.1, fun m => Sum.elim z.2 u (e m)) := fun _ _ => rfl
    have hbd : ∀ (z : I × (S → I)), ∀ u ∈ Cube.boundary T, J z u = x := by
      intro z u ⟨j, hj⟩
      have hm : (fun m => Sum.elim z.2 u (e m)) ∈ Cube.boundary M := ⟨e.symm (Sum.inr j), by
        simpa using hj⟩
      rw [hJ, H.eq_fst z.1 hm]
      exact (F p).2 _ hm
    have helim : ∀ (s : S → I) (u : T → I),
        (fun i => Sum.elim s u (e (e.symm (Sum.inl i)))) = s ∧
          (fun j => Sum.elim s u (e (e.symm (Sum.inr j)))) = u := fun s u =>
      ⟨funext fun i => by simp, funext fun j => by simp⟩
    refine Quotient.sound (homotopic_of_family
      ⟨fun z => ⟨J z, hbd z⟩, (J).continuous.subtype_mk _⟩
      (fun s => ?_) (fun s => ?_) fun τ s hs => ?_)
    · refine GenLoop.ext _ _ fun u => ?_
      change J (0, s) u = p s u
      rw [hJ, H.apply_zero]
      refine (hF p _).trans ?_
      rw [(helim s u).1, (helim s u).2]
    · refine GenLoop.ext _ _ fun u => ?_
      change J (1, s) u = q s u
      rw [hJ, H.apply_one]
      refine (hF q _).trans ?_
      rw [(helim s u).1, (helim s u).2]
    · refine GenLoop.ext _ _ fun u => ?_
      change J (τ, s) u = x
      obtain ⟨i, hi⟩ := hs
      have hm : (fun m => Sum.elim s u (e m)) ∈ Cube.boundary M := ⟨e.symm (Sum.inl i), by
        simpa using hi⟩
      rw [hJ, H.eq_fst τ hm]
      exact (F p).2 _ hm

end Currying

section Loops

variable {N : Type*} [Fintype N] {Z : Type*} [TopologicalSpace Z]

theorem finite_path_of_const {y : Z} (c : Path y y)
    [Finite (HomotopyGroup N (Path y y) (Path.refl y))] : Finite (HomotopyGroup N (Path y y) c) := by
  let f : C(Path y y, Path y y) := ⟨fun p => p.trans c.symm,
    Path.continuous_trans.comp (continuous_id.prodMk continuous_const)⟩
  let g : C(Path y y, Path y y) := ⟨fun q => q.trans c,
    Path.continuous_trans.comp (continuous_id.prodMk continuous_const)⟩
  have hj : Joined (f c) (Path.refl y) := by
    obtain ⟨H⟩ := (⟨Path.Homotopy.reflTransSymm c⟩ :
      Path.Homotopic (Path.refl y) (c.trans c.symm))
    refine Joined.symm ⟨{ toFun := fun τ => H.eval τ
                          continuous_toFun := Path.continuous_uncurry_iff.1 H.continuous
                          source' := H.eval_zero, target' := H.eval_one }⟩
  have : Finite (HomotopyGroup N (Path y y) (f c)) := finite_of_joined hj
  have htr : ∀ {X : Type _} [TopologicalSpace X] (a : X → Path y y) (b : X → Path y y),
      Continuous a → Continuous b → Continuous fun z => (a z).trans (b z) := fun a b ha hb =>
    Path.continuous_trans.comp (ha.prodMk hb)
  have h₁ : ContinuousMap.Homotopic (ContinuousMap.id (Path y y))
      ⟨fun p => p.trans (Path.refl y), htr _ _ continuous_id continuous_const⟩ := by
    have hr : Continuous fun z : (I × Path y y) × I =>
        projIcc (0 : ℝ) 1 zero_le_one ((1 + (z.1.1 : ℝ)) * z.2) :=
      continuous_projIcc.comp ((continuous_const.add (continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst))).mul (continuous_subtype_val.comp continuous_snd))
    let H : I × Path y y → Path y y := fun z =>
      { toFun := fun t => z.2 (projIcc (0 : ℝ) 1 zero_le_one ((1 + (z.1 : ℝ)) * t))
        continuous_toFun := z.2.continuous.comp (hr.comp (continuous_const.prodMk continuous_id :
          Continuous fun t : I => (z, t)))
        source' := by
          rw [Icc.coe_zero, mul_zero, projIcc_left]
          exact z.2.source
        target' := by
          rw [Icc.coe_one, mul_one, projIcc_of_right_le _ (by linarith [z.1.2.1])]
          exact z.2.target }
    have hH : Continuous H := Path.continuous_uncurry_iff.1
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk hr))
    refine ⟨{ toFun := H, continuous_toFun := hH, map_zero_left := fun p => ?_
              map_one_left := fun p => ?_ }⟩
    · refine Path.ext (funext fun t => ?_)
      change p (projIcc (0 : ℝ) 1 zero_le_one ((1 + ((0 : I) : ℝ)) * t)) = p t
      rw [Icc.coe_zero, add_zero, one_mul, projIcc_val]
    · refine Path.ext (funext fun t => ?_)
      change p (projIcc (0 : ℝ) 1 zero_le_one ((1 + ((1 : I) : ℝ)) * t)) =
        (p.trans (Path.refl y)) t
      rw [Icc.coe_one, one_add_one_eq_two, Path.trans_apply]
      split_ifs with ht
      · rw [projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩]
      · rw [projIcc_of_right_le _ (by linarith [not_le.1 ht])]
        exact p.target
  obtain ⟨H₀⟩ := (⟨Path.Homotopy.reflTransSymm c.symm⟩ :
    Path.Homotopic (Path.refl y) (c.symm.trans c.symm.symm))
  have hκ : Continuous fun τ : I => H₀.eval τ := Path.continuous_uncurry_iff.1 H₀.continuous
  have h₂ : ContinuousMap.Homotopic
      (⟨fun p => p.trans (Path.refl y), htr _ _ continuous_id continuous_const⟩ :
        C(Path y y, Path y y))
      ⟨fun p => p.trans (c.symm.trans c), htr _ _ continuous_id continuous_const⟩ := by
    refine ⟨{ toFun := fun z => z.2.trans (H₀.eval z.1)
              continuous_toFun := htr _ _ continuous_snd (hκ.comp continuous_fst)
              map_zero_left := fun p => ?_, map_one_left := fun p => ?_ }⟩
    · exact congrArg p.trans H₀.eval_zero
    · exact congrArg p.trans (H₀.eval_one.trans (by rw [Path.symm_symm]))
  have h₃ : ContinuousMap.Homotopic
      (⟨fun p => p.trans (c.symm.trans c), htr _ _ continuous_id continuous_const⟩ :
        C(Path y y, Path y y)) (g.comp f) := by
    set φ : I → I := fun t => ⟨Path.Homotopy.transAssocReparamAux t,
      Path.Homotopy.transAssocReparamAux_mem_I t⟩ with hφ
    have hφc : Continuous φ :=
      Continuous.subtype_mk Path.Homotopy.continuous_transAssocReparamAux _
    have hφ0 : φ 0 = 0 := Subtype.ext Path.Homotopy.transAssocReparamAux_zero
    have hφ1 : φ 1 = 1 := Subtype.ext Path.Homotopy.transAssocReparamAux_one
    have hmem : ∀ τ t : I, (1 - (τ : ℝ)) * t + τ * φ t ∈ I := fun τ t =>
      convex_Icc (0 : ℝ) 1 t.2 (φ t).2 (sub_nonneg.2 τ.2.2) τ.2.1 (by ring)
    set ψ : I → I → I := fun τ t => ⟨(1 - (τ : ℝ)) * t + τ * φ t, hmem τ t⟩ with hψ
    have hψc : Continuous fun z : I × I => ψ z.1 z.2 :=
      Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp
        continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp (hφc.comp continuous_snd)))) _
    have hψ0 : ∀ τ : I, ψ τ 0 = 0 := fun τ => Subtype.ext (by
      change (1 - (τ : ℝ)) * ((0 : I) : ℝ) + τ * (φ 0 : ℝ) = 0
      rw [hφ0, Icc.coe_zero, mul_zero, mul_zero, add_zero])
    have hψ1 : ∀ τ : I, ψ τ 1 = 1 := fun τ => Subtype.ext (by
      change (1 - (τ : ℝ)) * ((1 : I) : ℝ) + τ * (φ 1 : ℝ) = 1
      rw [hφ1, Icc.coe_one, mul_one, mul_one, sub_add_cancel])
    let H : I × Path y y → Path y y := fun z =>
      (z.2.trans (c.symm.trans c)).reparam (ψ z.1)
        (hψc.comp (continuous_const.prodMk continuous_id)) (hψ0 _) (hψ1 _)
    have hH : Continuous H := by
      refine Path.continuous_uncurry_iff.1 ?_
      have h : Continuous fun w : (I × Path y y) × I => w.1.2.trans (c.symm.trans c) :=
        htr _ _ (continuous_snd.comp continuous_fst) continuous_const
      exact continuous_eval.comp (h.prodMk (hψc.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
    refine ⟨{ toFun := H, continuous_toFun := hH, map_zero_left := fun p => ?_
              map_one_left := fun p => ?_ }⟩
    · refine Path.ext (funext fun t => ?_)
      change (p.trans (c.symm.trans c)) (ψ 0 t) = (p.trans (c.symm.trans c)) t
      refine congrArg _ (Subtype.ext ?_)
      change (1 - ((0 : I) : ℝ)) * t + ((0 : I) : ℝ) * (φ t : ℝ) = t
      rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    · change _ = (p.trans c.symm).trans c
      rw [Path.Homotopy.trans_assoc_reparam]
      refine Path.ext (funext fun t => ?_)
      change (p.trans (c.symm.trans c)) (ψ 1 t) = (p.trans (c.symm.trans c)) (φ t)
      refine congrArg _ (Subtype.ext ?_)
      change (1 - ((1 : I) : ℝ)) * t + ((1 : I) : ℝ) * (φ t : ℝ) = φ t
      rw [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  obtain ⟨R⟩ := (h₁.trans h₂).trans h₃
  exact finite_of_homotopyInverse f g R c

theorem finite_genLoop {X : Type*} [TopologicalSpace X] {x : X} {s T : ℕ} (hT : 0 < T)
    [Finite (HomotopyGroup (Fin (s + T)) X x)] (c : Ω^ (Fin T) X x) :
    Finite (HomotopyGroup (Fin s) (Ω^ (Fin T) X x) c) := by
  set e := GenLoop.loopHomeo (X := X) (x := x) (⟨0, hT⟩ : Fin T) with he
  have h₀ : e.symm (Path.refl GenLoop.const) = GenLoop.const := GenLoop.ext _ _ fun _ => rfl
  have : Finite (HomotopyGroup (Fin s) (Ω^ (Fin T) X x) GenLoop.const) :=
    finite_loops_curry (finSumFinEquiv.symm : Fin (s + T) ≃ Fin s ⊕ Fin T)
  have : Finite (HomotopyGroup (Fin s) (Ω^ (Fin T) X x) (e.symm (Path.refl GenLoop.const))) :=
    h₀.symm ▸ this
  have : Finite (HomotopyGroup (Fin s)
      (Path (GenLoop.const : Ω^ {j : Fin T // j ≠ ⟨0, hT⟩} X x) GenLoop.const)
      (Path.refl GenLoop.const)) :=
    finite_of_homotopyInverse (N := Fin s) (⟨e.symm, e.symm.continuous⟩ : C(_, _))
      (⟨e, e.continuous⟩ : C(_, _))
      ((ContinuousMap.Homotopy.refl _).cast rfl
        (ContinuousMap.ext fun p => (e.apply_symm_apply p).symm)) (Path.refl GenLoop.const)
  have : Finite (HomotopyGroup (Fin s)
      (Path (GenLoop.const : Ω^ {j : Fin T // j ≠ ⟨0, hT⟩} X x) GenLoop.const) (e c)) :=
    finite_path_of_const (e c)
  exact finite_of_homotopyInverse (N := Fin s) (⟨e, e.continuous⟩ : C(_, _))
    (⟨e.symm, e.symm.continuous⟩ : C(_, _))
    ((ContinuousMap.Homotopy.refl _).cast rfl
      (ContinuousMap.ext fun p => (e.symm_apply_apply p).symm)) c

end Loops

section RelativeCube

variable {k : ℕ} {Y : Type*} [TopologicalSpace Y]

def cubeCenter (k : ℕ) : Fin k → I := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

theorem cubeRay_zero (t : Fin k → I) : cubeRay 0 t = cubeCenter k := by
  funext i
  change projIcc 0 1 zero_le_one (1 / 2 + 0 * ((t i : ℝ) - 1 / 2) / cubeDist t) = _
  rw [zero_mul, zero_div, add_zero]
  exact projIcc_of_mem zero_le_one (by norm_num)

theorem cubeRay_one (t : Fin k → I) : cubeRay 1 t = cubeShrink (cubeDist t) t := by
  funext i
  change projIcc 0 1 zero_le_one (1 / 2 + 1 * ((t i : ℝ) - 1 / 2) / cubeDist t) = _
  rw [one_mul]
  rfl

theorem coe_cubeShrink {a : ℝ} (ha : 0 < a) {t : Fin k → I} (h : cubeDist t ≤ a) (i : Fin k) :
    (cubeShrink a t i : ℝ) = 1 / 2 + ((t i : ℝ) - 1 / 2) / a := by
  have h₁ : ‖2 * (t i : ℝ) - 1‖ ≤ a :=
    (norm_le_pi_norm (fun j => 2 * (t j : ℝ) - 1) i).trans h
  rw [Real.norm_eq_abs, abs_le] at h₁
  have h₂ : -(1 / 2) ≤ ((t i : ℝ) - 1 / 2) / a := by
    rw [le_div_iff₀ ha]
    linarith [h₁.1]
  have h₃ : ((t i : ℝ) - 1 / 2) / a ≤ 1 / 2 := by
    rw [div_le_iff₀ ha]
    linarith [h₁.2]
  change (projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + ((t i : ℝ) - 1 / 2) / a) : ℝ) = _
  rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]

theorem cubeDist_cubeShrink {a : ℝ} (ha : 0 < a) {t : Fin k → I} (h : cubeDist t ≤ a) :
    cubeDist (cubeShrink a t) = cubeDist t / a := by
  have e : (fun i => 2 * (cubeShrink a t i : ℝ) - 1) = a⁻¹ • fun i => 2 * (t i : ℝ) - 1 := by
    funext i
    rw [coe_cubeShrink ha h, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [cubeDist, e, norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_eq_div]
  rfl

theorem cubeRay_cubeShrink {a r : ℝ} (ha : 0 < a) {t : Fin k → I} (h : cubeDist t ≤ a)
    (h0 : 0 < cubeDist t) : cubeRay r (cubeShrink a t) = cubeRay r t := by
  funext i
  refine congrArg (projIcc (0 : ℝ) 1 zero_le_one) ?_
  rw [coe_cubeShrink ha h, cubeDist_cubeShrink ha h]
  have := h0.ne'
  field_simp
  ring

def RelCube (c : C(Fin k → I, Y)) :=
  {F : C(Fin k → I, Y) // ∀ t ∈ Cube.boundary (Fin k), F t = c t}

instance (c : C(Fin k → I, Y)) : TopologicalSpace (RelCube c) := instTopologicalSpaceSubtype

theorem finite_relCube {s : ℕ} (c : C(Fin k → I, Y))
    [∀ y : Y, Finite (HomotopyGroup (Fin (s + k)) Y y)] :
    Finite (HomotopyGroup (Fin s) (RelCube c) ⟨c, fun _ _ => rfl⟩) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hb : ∀ t : Fin 0 → I, t ∉ Cube.boundary (Fin 0) := fun _ ⟨i, _⟩ => i.elim0
    let f : C(RelCube c, Y) := ⟨fun F => F.1 (cubeCenter 0),
      (continuous_eval_const _).comp continuous_subtype_val⟩
    let g : C(Y, RelCube c) := ⟨fun y => ⟨ContinuousMap.const _ y, fun t ht => (hb t ht).elim⟩,
      ContinuousMap.const'.continuous.subtype_mk _⟩
    have h : g.comp f = ContinuousMap.id (RelCube c) := by
      refine ContinuousMap.ext fun F => Subtype.ext (ContinuousMap.ext fun t => ?_)
      exact congrArg F.1 (Subsingleton.elim _ _)
    have : Finite (HomotopyGroup (Fin s) Y (f ⟨c, fun _ _ => rfl⟩)) :=
      inferInstanceAs (Finite (HomotopyGroup (Fin (s + 0)) Y (c (cubeCenter 0))))
    exact finite_of_homotopyInverse (N := Fin s) f g
      ((ContinuousMap.Homotopy.refl _).cast rfl h.symm) _
  set φ := c (cubeCenter k) with hφ
  have hray : ∀ {Z : Type _} [TopologicalSpace Z] (r : Z → ℝ) (t : Z → Fin k → I) (S : Set Z),
      Continuous r → Continuous t → (∀ z ∈ S, cubeDist (t z) ≠ 0) →
      ContinuousOn (fun z => c (cubeRay (r z) (t z))) S := fun r t S hr ht h =>
    c.continuous.comp_continuousOn (continuousOn_cubeRay hr ht h)
  have hpos : ∀ t : Fin k → I, 1 / 2 ≤ cubeDist t → cubeDist t ≠ 0 := fun t ht => by
    intro h
    linarith
  have hsh : ∀ t : Fin k → I, cubeDist t = 1 / 2 → cubeShrink (1 / 2) t ∈ Cube.boundary (Fin k) :=
    fun t ht => cubeShrink_mem_boundary (by norm_num) ht.ge
  have hTc : Continuous fun z : RelCube c × (Fin k → I) =>
      if cubeDist z.2 ≤ 1 / 2 then z.1.1 (cubeShrink (1 / 2) z.2)
      else c (cubeRay (2 - 2 * cubeDist z.2) z.2) := by
    have hd : Continuous fun z : RelCube c × (Fin k → I) => cubeDist z.2 :=
      continuous_cubeDist.comp continuous_snd
    refine continuous_if_le hd continuous_const ?_ ?_ fun z hz => ?_
    · exact (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_cubeShrink continuous_const continuous_snd fun _ => by
          norm_num))).continuousOn
    · exact hray _ _ _ (continuous_const.sub (continuous_const.mul hd)) continuous_snd
        fun z hz => hpos _ hz
    · rw [z.1.2 _ (hsh _ hz), show (2 : ℝ) - 2 * cubeDist z.2 = 1 by rw [hz]; norm_num,
        cubeRay_one, hz]
  have hSc : Continuous fun z : Ω^ (Fin k) Y φ × (Fin k → I) =>
      if cubeDist z.2 ≤ 1 / 2 then z.1 (cubeShrink (1 / 2) z.2)
      else c (cubeRay (2 * cubeDist z.2 - 1) z.2) := by
    have hd : Continuous fun z : Ω^ (Fin k) Y φ × (Fin k → I) => cubeDist z.2 :=
      continuous_cubeDist.comp continuous_snd
    refine continuous_if_le hd continuous_const ?_ ?_ fun z hz => ?_
    · exact (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_cubeShrink continuous_const continuous_snd fun _ => by
          norm_num))).continuousOn
    · exact hray _ _ _ ((continuous_const.mul hd).sub continuous_const) continuous_snd
        fun z hz => hpos _ hz
    · rw [show z.1 (cubeShrink (1 / 2) z.2) = φ from z.1.2 _ (hsh _ hz),
        show (2 : ℝ) * cubeDist z.2 - 1 = 0 by rw [hz]; norm_num, cubeRay_zero]
  have hTb : ∀ F : RelCube c, ∀ t ∈ Cube.boundary (Fin k),
      (if cubeDist t ≤ 1 / 2 then F.1 (cubeShrink (1 / 2) t)
        else c (cubeRay (2 - 2 * cubeDist t) t)) = φ := fun F t ht => by
    rw [cubeDist_of_mem_boundary ht, ite_eq_right (by norm_num),
      show (2 : ℝ) - 2 * 1 = 0 by norm_num, cubeRay_zero]
  have hSb : ∀ G : Ω^ (Fin k) Y φ, ∀ t ∈ Cube.boundary (Fin k),
      (if cubeDist t ≤ 1 / 2 then G (cubeShrink (1 / 2) t)
        else c (cubeRay (2 * cubeDist t - 1) t)) = c t := fun G t ht => by
    rw [ite_eq_right (by rw [cubeDist_of_mem_boundary ht]; norm_num),
      show (2 : ℝ) * cubeDist t - 1 = 1 by rw [cubeDist_of_mem_boundary ht]; norm_num,
      cubeRay_one_of_mem_boundary ht]
  let T : C(RelCube c, Ω^ (Fin k) Y φ) :=
    ⟨fun F => ⟨ContinuousMap.curry ⟨_, hTc⟩ F, hTb F⟩,
      (ContinuousMap.curry ⟨_, hTc⟩).continuous.subtype_mk _⟩
  let S : C(Ω^ (Fin k) Y φ, RelCube c) :=
    ⟨fun G => ⟨ContinuousMap.curry ⟨_, hSc⟩ G, hSb G⟩,
      (ContinuousMap.curry ⟨_, hSc⟩).continuous.subtype_mk _⟩
  set a : I → ℝ := fun τ => 1 - 3 * (τ : ℝ) / 4 with ha
  have haq : ∀ τ : I, 1 / 4 ≤ a τ ∧ a τ ≤ 1 := fun τ => by
    have h₀ := τ.2.1
    have h₁ := τ.2.2
    rw [ha]
    constructor <;> dsimp only <;> linarith
  have hapos : ∀ τ : I, 0 < a τ := fun τ => by linarith [(haq τ).1]
  have hac : Continuous a :=
    continuous_const.sub ((continuous_const.mul continuous_subtype_val).div_const 4)
  set r : ℝ → ℝ → ℝ := fun b d => max (1 - 4 * (d - b)) (1 - 2 * (1 - d)) with hr
  have hHc : Continuous fun z : (I × RelCube c) × (Fin k → I) =>
      if cubeDist z.2 ≤ a z.1.1 then z.1.2.1 (cubeShrink (a z.1.1) z.2)
      else c (cubeRay (r (a z.1.1) (cubeDist z.2)) z.2) := by
    have hd : Continuous fun z : (I × RelCube c) × (Fin k → I) => cubeDist z.2 :=
      continuous_cubeDist.comp continuous_snd
    have hb : Continuous fun z : (I × RelCube c) × (Fin k → I) => a z.1.1 :=
      hac.comp (continuous_fst.comp continuous_fst)
    refine continuous_if_le hd hb ?_ ?_ fun z hz => ?_
    · exact (continuous_eval.comp ((continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst)).prodMk
          (continuous_cubeShrink hb continuous_snd fun z => (hapos _).ne'))).continuousOn
    · refine hray _ _ _ ?_ continuous_snd fun z hz => ?_
      · exact (continuous_const.sub (continuous_const.mul (hd.sub hb))).max
          (continuous_const.sub (continuous_const.mul (continuous_const.sub hd)))
      · have h₁ : a z.1.1 ≤ cubeDist z.2 := hz
        have h₂ := hapos z.1.1
        intro h
        linarith
    · have h₁ := cubeDist_le_one z.2
      have h₂ : r (a z.1.1) (cubeDist z.2) = 1 := by
        rw [hr]
        dsimp only
        rw [hz, sub_self, mul_zero, sub_zero]
        exact max_eq_left (by rw [← hz]; linarith)
      rw [h₂, cubeRay_one, hz]
      exact z.1.2.2 _ (cubeShrink_mem_boundary (hapos _) hz.ge)
  have hHb : ∀ w : I × RelCube c, ∀ t ∈ Cube.boundary (Fin k),
      (if cubeDist t ≤ a w.1 then w.2.1 (cubeShrink (a w.1) t)
        else c (cubeRay (r (a w.1) (cubeDist t)) t)) = c t := fun w t ht => by
    rw [cubeDist_of_mem_boundary ht]
    split_ifs with h
    · have h₁ : a w.1 = 1 := le_antisymm (haq _).2 h
      rw [h₁, cubeShrink_one]
      exact w.2.2 t ht
    · have h₁ : r (a w.1) 1 = 1 := by
        rw [hr]
        dsimp only
        rw [sub_self, mul_zero, sub_zero]
        exact max_eq_right (by linarith [(haq w.1).2])
      rw [h₁, cubeRay_one_of_mem_boundary ht]
  let H : C(I × RelCube c, RelCube c) :=
    ⟨fun w => ⟨ContinuousMap.curry ⟨_, hHc⟩ w, hHb w⟩,
      (ContinuousMap.curry ⟨_, hHc⟩).continuous.subtype_mk _⟩
  have R : (ContinuousMap.id (RelCube c)).Homotopy (S.comp T) := by
    refine { toContinuousMap := H, map_zero_left := fun F => ?_, map_one_left := fun F => ?_ }
    · refine Subtype.ext (ContinuousMap.ext fun t => ?_)
      have h₀ : a 0 = 1 := by
        rw [ha]
        simp
      change (if cubeDist t ≤ a 0 then F.1 (cubeShrink (a 0) t)
        else c (cubeRay (r (a 0) (cubeDist t)) t)) = F.1 t
      rw [h₀, ite_eq_left (cubeDist_le_one t), cubeShrink_one]
    · refine Subtype.ext (ContinuousMap.ext fun t => ?_)
      have h₁ : a 1 = 1 / 4 := by
        rw [ha]
        norm_num
      change (if cubeDist t ≤ a 1 then F.1 (cubeShrink (a 1) t)
          else c (cubeRay (r (a 1) (cubeDist t)) t)) =
        if cubeDist t ≤ 1 / 2 then (T F) (cubeShrink (1 / 2) t)
        else c (cubeRay (2 * cubeDist t - 1) t)
      rw [h₁]
      have hT : ∀ u, (T F) u = if cubeDist u ≤ 1 / 2 then F.1 (cubeShrink (1 / 2) u)
          else c (cubeRay (2 - 2 * cubeDist u) u) := fun _ => rfl
      by_cases h2 : cubeDist t ≤ 1 / 2
      · rw [ite_eq_left h2, hT, cubeDist_cubeShrink (by norm_num) h2]
        by_cases h4 : cubeDist t ≤ 1 / 4
        · rw [ite_eq_left h4, ite_eq_left (by linarith)]
          refine congrArg F.1 (funext fun i => Subtype.ext ?_)
          have h₅ : cubeDist (cubeShrink (1 / 2) t) ≤ 1 / 2 := by
            rw [cubeDist_cubeShrink (by norm_num) h2]
            linarith
          rw [coe_cubeShrink (by norm_num) h4, coe_cubeShrink (by norm_num) h₅,
            coe_cubeShrink (by norm_num) h2]
          ring
        · have h0 : 0 < cubeDist t := by linarith [not_le.1 h4]
          have h₅ : ¬cubeDist t / (1 / 2) ≤ 1 / 2 := by
            intro h
            exact h4 (by linarith)
          rw [ite_eq_right h4, ite_eq_right h₅, cubeRay_cubeShrink (by norm_num) h2 h0]
          refine congrArg (fun q => c (cubeRay q t)) ?_
          rw [hr]
          dsimp only
          rw [max_eq_left (by linarith)]
          ring
      · rw [ite_eq_right h2, ite_eq_right (by linarith [not_le.1 h2])]
        refine congrArg (fun q => c (cubeRay q t)) ?_
        rw [hr]
        dsimp only
        rw [max_eq_right (by linarith [not_le.1 h2])]
        ring
  have : Finite (HomotopyGroup (Fin s) (Ω^ (Fin k) Y φ) (T ⟨c, fun _ _ => rfl⟩)) :=
    finite_genLoop hk _
  exact finite_of_homotopyInverse (N := Fin s) T S R _

end RelativeCube

section Sphere

theorem finite_pi_fibreSphere {n K : ℕ} (hn : 0 < n) (hK : n + 1 < K) :
    Finite (HomotopyGroup (Fin (n + K)) (FibreSphere K) OnePoint.infty) := by
  let e : FibreSphere K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (K + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have : Finite (HomotopyGroup (Fin (n + K)) (sphere (0 : EuclideanSpace ℝ (Fin (K + 1))) 1)
      (e OnePoint.infty)) := _root_.Novikov.Serre.finite_homotopyGroup_sphere hn hK _
  exact finite_of_homotopyInverse (N := Fin (n + K)) (⟨e, e.continuous⟩ : C(_, _))
    (⟨e.symm, e.symm.continuous⟩ : C(_, _))
    ((ContinuousMap.Homotopy.refl _).cast rfl
      (ContinuousMap.ext fun p => (e.symm_apply_apply p).symm)) OnePoint.infty

def fibreCollapse (m : ℕ) : C(Fin (m + 1) → I, FibreSphere (m + 1)) :=
  (Homeomorph.onePointCongr (PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin (m + 1) => ℝ).symm.toHomeomorph : C(_, _)).comp
      (_root_.Novikov.Serre.cubeSphereModel m).map

theorem fibreCollapse_surjective (m : ℕ) : Surjective (fibreCollapse m) :=
  (Homeomorph.surjective _).comp (_root_.Novikov.Serre.cubeSphereModel m).surj

theorem fibreCollapse_eq_infty {m : ℕ} {w : Fin (m + 1) → I}
    (hw : w ∈ Cube.boundary (Fin (m + 1))) : fibreCollapse m w = OnePoint.infty := by
  change Homeomorph.onePointCongr _ (Novikov.HomotopySphere.cubeCollapse (m + 1) w) = _
  rw [Novikov.HomotopySphere.cubeCollapse_boundary hw]
  rfl

theorem fibreCollapse_fib {m : ℕ} {w w' : Fin (m + 1) → I}
    (h : fibreCollapse m w = fibreCollapse m w') :
    w = w' ∨ w ∈ Cube.boundary (Fin (m + 1)) ∧ w' ∈ Cube.boundary (Fin (m + 1)) :=
  (_root_.Novikov.Serre.cubeSphereModel m).fib w w' ((Homeomorph.injective _) h)

theorem norm_discCube {k : ℕ} (t : Fin k → I) :
    ‖((discCube k).symm t : EuclideanSpace ℝ (Fin k))‖ = cubeDist t :=
  norm_cubeHomeomorph _

theorem finite_pi_twistedSphereMap {k K s : ℕ} {γ : Twist k K} (h : 1 ≤ s + k) (hK : s + k + 2 ≤ K)
    (c : TwistedSphereMap γ) : Finite (HomotopyGroup (Fin s) (TwistedSphereMap γ) c) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  set q := fibreCollapse m with hq
  let Z := Ω^ (Fin (m + 1)) (FibreSphere (m + 1)) OnePoint.infty
  have hZ : ∀ y : Z, Finite (HomotopyGroup (Fin (s + k)) Z y) := fun y => by
    have : Finite (HomotopyGroup (Fin (s + k + (m + 1))) (FibreSphere (m + 1)) OnePoint.infty) :=
      finite_pi_fibreSphere (by omega) (by omega)
    exact finite_genLoop (Nat.succ_pos m) y
  have hev : Continuous fun z : (TwistedSphereMap γ × (Fin k → I)) × (Fin (m + 1) → I) =>
      z.1.1.1 ((discCube k).symm z.1.2, q z.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      ((((discCube k).symm.continuous).comp (continuous_snd.comp continuous_fst)).prodMk
        (q.continuous.comp continuous_snd)))
  set Φ₀ : C(TwistedSphereMap γ × (Fin k → I), C(Fin (m + 1) → I, FibreSphere (m + 1))) :=
    ContinuousMap.curry ⟨_, hev⟩ with hΦ₀
  have hmem : ∀ z, ∀ w ∈ Cube.boundary (Fin (m + 1)), Φ₀ z w = OnePoint.infty := fun z w hw => by
    change z.1.1 ((discCube k).symm z.2, q w) = OnePoint.infty
    rw [hq, fibreCollapse_eq_infty hw]
    exact z.1.2.1 _
  let Φ₁ : C(TwistedSphereMap γ × (Fin k → I), Z) :=
    ⟨fun z => ⟨Φ₀ z, hmem z⟩, Φ₀.continuous.subtype_mk _⟩
  set Φ := Φ₁.curry with hΦ
  have hΦa : ∀ F t w, (Φ F t) w = F.1 ((discCube k).symm t, q w) := fun _ _ _ => rfl
  have hbd : ∀ F : TwistedSphereMap γ, ∀ t ∈ Cube.boundary (Fin k), Φ F t = Φ c t := by
    intro F t ht
    refine GenLoop.ext _ _ fun w => ?_
    rw [hΦa, hΦa]
    have hu : ((discCube k).symm t : EuclideanSpace ℝ (Fin k)) ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_discCube, cubeDist_of_mem_boundary ht]
    rcases eq_or_ne (q w) OnePoint.infty with h0 | h0
    · rw [h0, F.2.1, c.2.1]
    · obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 h0
      rw [← hv]
      exact (F.2.2 ⟨_, hu⟩ v).trans (c.2.2 ⟨_, hu⟩ v).symm
  let f : C(TwistedSphereMap γ, RelCube (Φ c)) :=
    ⟨fun F => ⟨Φ F, hbd F⟩, Φ.continuous.subtype_mk _⟩
  set p : (Fin k → I) × (Fin (m + 1) → I) → Disc k × FibreSphere (m + 1) :=
    Prod.map ((discCube k).symm) q with hp
  have hpc : Continuous p := ((discCube k).symm.continuous).prodMap q.continuous
  have hps : Surjective p := ((discCube k).symm.surjective).prodMap (fibreCollapse_surjective m)
  have hpq : IsQuotientMap (Prod.map (id : RelCube (Φ c) → RelCube (Φ c)) p) :=
    (isProperMap_id.prodMap hpc.isProperMap).isClosedMap.isQuotientMap
      (continuous_id.prodMap hpc) (surjective_id.prodMap hps)
  choose sec hsec using hps
  set ev : RelCube (Φ c) × (Disc k × FibreSphere (m + 1)) → FibreSphere (m + 1) := fun z =>
    (z.1.1 (sec z.2).1) (sec z.2).2 with hevdef
  have hwell : ∀ (G : RelCube (Φ c)) (a : (Fin k → I) × (Fin (m + 1) → I)),
      ev (G, p a) = (G.1 a.1) a.2 := by
    intro G a
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hsec (p a))
    have e₁ : (sec (p a)).1 = a.1 := (discCube k).symm.injective h₁
    change (G.1 (sec (p a)).1) (sec (p a)).2 = _
    rw [e₁]
    rcases fibreCollapse_fib h₂ with e₂ | ⟨b₁, b₂⟩
    · rw [e₂]
    · exact ((G.1 a.1).2 _ b₁).trans ((G.1 a.1).2 _ b₂).symm
  have hevc : Continuous ev := by
    rw [hpq.continuous_iff]
    have h : ev ∘ Prod.map id p = fun z : RelCube (Φ c) × ((Fin k → I) × (Fin (m + 1) → I)) =>
        (z.1.1 z.2.1) z.2.2 := funext fun z => hwell z.1 z.2
    rw [h]
    have h₁ : Continuous fun G : RelCube (Φ c) => (G.1 : C(Fin k → I, Z)) := continuous_induced_dom
    have h₂ : Continuous fun z : RelCube (Φ c) × ((Fin k → I) × (Fin (m + 1) → I)) =>
        z.1.1 z.2.1 := continuous_eval.comp
      ((h₁.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
    have h₃ : Continuous fun z : RelCube (Φ c) × ((Fin k → I) × (Fin (m + 1) → I)) =>
        ((z.1.1 z.2.1).1 : C(Fin (m + 1) → I, FibreSphere (m + 1))) :=
      continuous_subtype_val.comp h₂
    exact continuous_eval.comp (h₃.prodMk (continuous_snd.comp continuous_snd))
  set E : C(RelCube (Φ c), C(Disc k × FibreSphere (m + 1), FibreSphere (m + 1))) :=
    ContinuousMap.curry (⟨ev, hevc⟩ : C(RelCube (Φ c) × (Disc k × FibreSphere (m + 1)),
      FibreSphere (m + 1))) with hE
  have hEa : ∀ (G : RelCube (Φ c)) (a : (Fin k → I) × (Fin (m + 1) → I)),
      E G (p a) = (G.1 a.1) a.2 := hwell
  have hEb : ∀ G : RelCube (Φ c), (∀ d, E G (d, OnePoint.infty) = OnePoint.infty) ∧
      ∀ (u : HandleSphere k) (w : Fibre (m + 1)),
        E G (⟨u.1, sphere_subset_closedBall u.2⟩, (w : FibreSphere (m + 1))) =
          ((((γ u)⁻¹ : (Fibre (m + 1) →L[ℝ] Fibre (m + 1))ˣ) :
            Fibre (m + 1) →L[ℝ] Fibre (m + 1)) w : FibreSphere (m + 1)) := by
    intro G
    refine ⟨fun d => ?_, fun u w => ?_⟩
    · obtain ⟨t, rfl⟩ := (discCube k).symm.surjective d
      have h0 : q (fun _ => 0) = OnePoint.infty := fibreCollapse_eq_infty ⟨0, Or.inl rfl⟩
      have e : ((discCube k).symm t, OnePoint.infty) = p (t, fun _ => 0) := by
        rw [← h0]
        rfl
      rw [e, hEa]
      exact (G.1 t).2 _ ⟨0, Or.inl rfl⟩
    · obtain ⟨t, ht⟩ := (discCube k).symm.surjective ⟨u.1, sphere_subset_closedBall u.2⟩
      obtain ⟨z, hz⟩ := fibreCollapse_surjective m (w : FibreSphere (m + 1))
      have htb : t ∈ Cube.boundary (Fin k) := by
        have h1 : cubeDist t = 1 := by
          rw [← norm_discCube, ht]
          exact mem_sphere_zero_iff_norm.1 u.2
        have h2 := cubeShrink_mem_boundary (a := 1) one_pos (t := t) h1.ge
        rwa [cubeShrink_one] at h2
      have e : ((⟨u.1, sphere_subset_closedBall u.2⟩ : Disc k), (w : FibreSphere (m + 1))) =
          p (t, z) := by
        rw [← ht, ← hz]
        rfl
      have e' : E G (p (t, z)) = c.1 (p (t, z)) := by
        rw [hEa, show G.1 t = Φ c t from G.2 t htb]
        rfl
      rw [e, e', ← e]
      exact c.2.2 u w
  let g : C(RelCube (Φ c), TwistedSphereMap γ) :=
    ⟨fun G => ⟨E G, hEb G⟩, E.continuous.subtype_mk _⟩
  have hgf : g.comp f = ContinuousMap.id (TwistedSphereMap γ) := by
    refine ContinuousMap.ext fun F => Subtype.ext (ContinuousMap.ext fun z => ?_)
    obtain ⟨a, rfl⟩ : ∃ a, p a = z := ⟨sec z, hsec z⟩
    exact hEa (f F) a
  have : Finite (HomotopyGroup (Fin s) (RelCube (Φ c)) (f c)) :=
    finite_relCube (Φ c)
  exact finite_of_homotopyInverse (N := Fin s) f g
    ((ContinuousMap.Homotopy.refl _).cast rfl hgf.symm) c

end Sphere

end Novikov.WallSurgery.Tori
