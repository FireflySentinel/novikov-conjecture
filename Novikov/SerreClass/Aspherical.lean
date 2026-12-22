module

public import Novikov.SerreClass.BoxLift
public import Novikov.SerreClass.Connected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Topology.Homotopy unitInterval

namespace Novikov.Serre

universe u

variable {X : Type u} [TopologicalSpace X]

theorem segment_half_mem (b : I) (r : I) :
    ((segment ⟨1 / 2, by norm_num⟩ b r : I) : ℝ) - 1 / 2 = r * ((b : ℝ) - 1 / 2) := by
  change (1 - (r : ℝ)) * (1 / 2) + r * b - 1 / 2 = r * ((b : ℝ) - 1 / 2)
  ring

theorem exists_radialExtension {n : ℕ} (x : X)
    (Φ : {z : Fin (n + 1) → I // z ∈ Cube.boundary (Fin (n + 1))} × I → X) (hΦ : Continuous Φ)
    (h1 : ∀ b, Φ (b, 1) = x) :
    ∃ E : C(Fin (n + 1) → I, X), ∀ b, E b.1 = Φ (b, 0) := by
  classical
  let half : I := ⟨1 / 2, by norm_num⟩
  have closed : IsClosed (Cube.boundary (Fin (n + 1))) := by
    have e : Cube.boundary (Fin (n + 1)) = ⋃ i, ({z | z i = 0} ∪ {z | z i = 1}) := by
      ext z
      simp [Cube.boundary, mem_iUnion]
    rw [e]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  have : CompactSpace {z : Fin (n + 1) → I // z ∈ Cube.boundary (Fin (n + 1))} :=
    isCompact_iff_compactSpace.mp closed.isCompact
  let q : {z : Fin (n + 1) → I // z ∈ Cube.boundary (Fin (n + 1))} × I → (Fin (n + 1) → I) :=
    fun w i => segment half (w.1.1 i) w.2
  have qc : Continuous q := continuous_pi fun i => by
    have h : Continuous fun w : {z : Fin (n + 1) → I // z ∈ Cube.boundary (Fin (n + 1))} × I =>
        (half, w.1.1 i, w.2) :=
      continuous_const.prodMk (((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
    exact (continuous_segment.comp h :)
  let δ : (Fin (n + 1) → I) → (Fin (n + 1) → ℝ) := fun z i => (z i : ℝ) - 1 / 2
  have δq : ∀ w, δ (q w) = (w.2 : ℝ) • δ w.1.1 := fun w =>
    funext fun i => segment_half_mem _ _
  have δb : ∀ z ∈ Cube.boundary (Fin (n + 1)), ‖δ z‖ = 1 / 2 := by
    rintro z ⟨i, hi⟩
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k => ?_) ?_
    · rw [Real.norm_eq_abs, abs_le]
      have := (z k).2
      constructor <;> simp only [δ] <;> linarith [this.1, this.2]
    · refine le_trans ?_ (norm_le_pi_norm (δ z) i)
      rcases hi with e | e <;> simp [δ, e]; norm_num
  have qs : Function.Surjective q := by
    intro z
    by_cases hz : δ z = 0
    · refine ⟨(⟨0, ⟨0, Or.inl rfl⟩⟩, 0), funext fun i => ?_⟩
      have h : δ z i = 0 := congrFun hz i
      refine (segment_zero _ _).trans (Subtype.ext ?_)
      change (1 / 2 : ℝ) = z i
      simp only [δ] at h
      linarith
    have pos : 0 < ‖δ z‖ := norm_pos_iff.mpr hz
    have le : ‖δ z‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k => by
      rw [Real.norm_eq_abs, abs_le]
      have := (z k).2
      constructor <;> simp only [δ] <;> linarith [this.1, this.2]
    let r : I := ⟨2 * ‖δ z‖, by positivity, by linarith⟩
    have bm : ∀ k, δ z k / (2 * ‖δ z‖) + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
      intro k
      have hk : |δ z k| ≤ ‖δ z‖ := norm_le_pi_norm (δ z) k
      have := abs_le.mp hk
      have h2 : |δ z k / (2 * ‖δ z‖)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ‖δ z‖),
          div_le_iff₀ (by positivity)]
        linarith
      have := abs_le.mp h2
      constructor <;> linarith [this.1, this.2]
    let b : Fin (n + 1) → I := fun k => ⟨δ z k / (2 * ‖δ z‖) + 1 / 2, bm k⟩
    have bb : b ∈ Cube.boundary (Fin (n + 1)) := by
      obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖δ z j‖)
        Finset.univ_nonempty
      have hn : ‖δ z‖ = |δ z j| :=
        le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun k =>
          hj k (Finset.mem_univ _)) (norm_le_pi_norm (δ z) j)
      refine ⟨j, ?_⟩
      rcases abs_cases (δ z j) with ⟨e, -⟩ | ⟨e, -⟩
      · right
        refine Subtype.ext ?_
        change δ z j / (2 * ‖δ z‖) + 1 / 2 = 1
        rw [show δ z j = ‖δ z‖ by rw [hn, e]]
        field_simp
        ring
      · left
        refine Subtype.ext ?_
        change δ z j / (2 * ‖δ z‖) + 1 / 2 = 0
        rw [show δ z j = -‖δ z‖ by rw [hn, e, neg_neg]]
        field_simp
        ring
    refine ⟨(⟨b, bb⟩, r), funext fun k => Subtype.ext ?_⟩
    change (1 - 2 * ‖δ z‖) * (1 / 2) + 2 * ‖δ z‖ * (δ z k / (2 * ‖δ z‖) + 1 / 2) = z k
    field_simp
    simp only [δ]
    ring
  have quot : IsQuotientMap q := IsQuotientMap.of_surjective_continuous qs qc
  let Ψ : C({z : Fin (n + 1) → I // z ∈ Cube.boundary (Fin (n + 1))} × I, X) :=
    ⟨fun w => Φ (w.1, unitInterval.symm w.2),
      hΦ.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩
  have fac : Function.FactorsThrough Ψ (⟨q, qc⟩ : C(_, _)) := by
    intro w w' e
    have e' : (w.2 : ℝ) • δ w.1.1 = (w'.2 : ℝ) • δ w'.1.1 := by
      rw [← δq, ← δq]
      exact congrArg δ e
    have rr : w.2 = w'.2 := by
      have h := congrArg norm e'
      rw [norm_smul, norm_smul, δb _ w.1.2, δb _ w'.1.2, Real.norm_of_nonneg w.2.2.1,
        Real.norm_of_nonneg w'.2.2.1] at h
      exact Subtype.ext (by linarith)
    change Φ (w.1, unitInterval.symm w.2) = Φ (w'.1, unitInterval.symm w'.2)
    by_cases h0 : w.2 = 0
    · rw [← rr, h0, unitInterval.symm_zero, h1, h1]
    · have : δ w.1.1 = δ w'.1.1 := by
        rw [← rr] at e'
        exact smul_right_injective _ (fun h => h0 (Subtype.ext h)) e'
      have b : w.1 = w'.1 := by
        refine Subtype.ext (funext fun i => Subtype.ext ?_)
        have h := congrFun this i
        simp only [δ] at h
        linarith
      rw [b, rr]
  refine ⟨quot.lift Ψ fac, fun b => ?_⟩
  have e : q (b, 1) = b.1 := funext fun i => segment_one _ _
  have h := DFunLike.congr_fun (quot.lift_comp Ψ fac) (b, 1)
  change quot.lift Ψ fac (q (b, 1)) = Φ (b, unitInterval.symm 1) at h
  rwa [e, unitInterval.symm_one] at h

theorem exists_cubeExtension {m : ℕ} (x : X) [Subsingleton (π_ (m + 1) X x)]
    (T : Fin (m + 2) → Bool → C(Fin (m + 1) → I, X))
    (hT : ∀ (j i : Fin (m + 1)), j ≤ i → ∀ (ε ε' : Bool) (y : Fin m → I),
      T j.castSucc ε (faceInclusion i ε' y) = T i.succ ε' (faceInclusion j ε y))
    (h0 : T 0 false 0 = x) :
    ∃ E : Cube X (m + 2), ∀ i ε, face i ε E = T i ε := by
  classical
  have cons := face_consistent (fun j ε y => T j ε y) hT
  let G : (Fin (m + 2) → I) → X := fun z =>
    if h : ∃ s : Fin (m + 2) × Bool, z s.1 = endPoint s.2 then
      T h.choose.1 h.choose.2 (h.choose.1.removeNth z)
    else x
  have Gface : ∀ (z) (j : Fin (m + 2)) (ε : Bool), z j = endPoint ε →
      G z = T j ε (j.removeNth z) := by
    intro z j ε h
    have hex : ∃ s : Fin (m + 2) × Bool, z s.1 = endPoint s.2 := ⟨(j, ε), h⟩
    simp only [G, dite_eq_left hex]
    exact cons _ _ _ _ _ hex.choose_spec h
  have G0 : G 0 = x := by
    rw [Gface 0 0 false rfl]
    exact h0
  have faceClosed : ∀ (j : Fin (m + 2)) (c : I), IsClosed {z : Fin (m + 2) → I | z j = c} :=
    fun j c => isClosed_eq (continuous_apply j) continuous_const
  have Gc : ∀ s : Fin (m + 2) × Bool, ContinuousOn G {z | z s.1 = endPoint s.2} := by
    intro s
    have c : Continuous fun z : Fin (m + 2) → I => T s.1 s.2 (s.1.removeNth z) :=
      (T s.1 s.2).continuous.comp (continuous_pi fun k => continuous_apply (s.1.succAbove k))
    exact c.continuousOn.congr fun z hz => Gface z s.1 s.2 hz
  have Gbd : ContinuousOn G (Cube.boundary (Fin (m + 2))) := by
    refine ((locallyFinite_of_finite _).continuousOn_iUnion
      (fun s : Fin (m + 2) × Bool => faceClosed _ _) Gc).mono ?_
    rintro z ⟨i, h | h⟩
    · exact mem_iUnion.mpr ⟨(i, false), h⟩
    · exact mem_iUnion.mpr ⟨(i, true), h⟩
  let ap : (Fin 1 → I) × (Fin (m + 1) → I) → (Fin (m + 2) → I) := fun w => Fin.cons (w.1 0) w.2
  have apc : Continuous ap := by
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero =>
      change Continuous fun w : (Fin 1 → I) × (Fin (m + 1) → I) => w.1 0
      exact (continuous_apply 0).comp continuous_fst
    | succ i =>
      change Continuous fun w : (Fin 1 → I) × (Fin (m + 1) → I) => w.2 i
      exact (continuous_apply i).comp continuous_snd
  let J : Set (Fin (m + 2) → I) := {z | z 0 = 0 ∨ ∃ j : Fin (m + 1), z j.succ = 0 ∨ z j.succ = 1}
  have Jb : J ⊆ Cube.boundary (Fin (m + 2)) := by
    rintro z (h | ⟨j, h⟩)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨j.succ, h⟩
  obtain ⟨ρ, ρ1, ρ2⟩ := exists_boxRetraction 1 (m + 1)
  let split : (Fin (m + 2) → I) → (Fin 1 → I) × (Fin (m + 1) → I) :=
    fun z => (fun _ => z 0, Fin.tail z)
  have splitc : Continuous split := (continuous_pi fun _ => continuous_apply 0).prodMk
    (continuous_pi fun i => continuous_apply i.succ)
  let r : (Fin (m + 2) → I) → (Fin (m + 2) → I) := fun z => ap (ρ (split z))
  have rc : Continuous r := apc.comp (ρ.continuous.comp splitc)
  have rJ : ∀ z, r z ∈ J := by
    intro z
    rcases ρ1 (split z) with h | ⟨j, h⟩
    · left
      change (ρ (split z)).1 0 = 0
      rw [h]
      rfl
    · exact Or.inr ⟨j, h⟩
  have rfix : ∀ z ∈ J, r z = z := by
    intro z hz
    have mem : split z ∈ boxSet 1 (m + 1) := by
      rcases hz with h | ⟨j, h⟩
      · exact Or.inl (funext fun _ => h)
      · exact Or.inr ⟨j, h⟩
    change ap (ρ (split z)) = z
    rw [ρ2 _ mem]
    exact Fin.cons_self_tail z
  have r0 : r 0 = 0 := rfix 0 (Or.inl rfl)
  let C : (Fin (m + 2) → I) × I → (Fin (m + 2) → I) :=
    fun w => r fun i => segment (w.1 i) 0 w.2
  have Cc : Continuous C := rc.comp (continuous_pi fun i => by
    have h : Continuous fun w : (Fin (m + 2) → I) × I => (w.1 i, (0 : I), w.2) :=
      ((continuous_apply i).comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
    exact (continuous_segment.comp h :))
  have CJ : ∀ w, C w ∈ J := fun w => rJ fun i => segment (w.1 i) 0 w.2
  have C0 : ∀ z ∈ J, C (z, 0) = z := by
    intro z hz
    change r (fun i => segment (z i) 0 0) = z
    simp only [segment_zero]
    exact rfix z hz
  have C1 : ∀ z, C (z, 1) = 0 := by
    intro z
    change r (fun i => segment (z i) 0 1) = 0
    simp only [segment_one]
    exact r0
  let top : (Fin (m + 1) → I) → (Fin (m + 2) → I) := fun y => Fin.cons 1 y
  have topc : Continuous top := by
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact continuous_apply i
  have topb : ∀ y, top y ∈ Cube.boundary (Fin (m + 2)) := fun y => ⟨0, Or.inr rfl⟩
  have topJ : ∀ y ∈ Cube.boundary (Fin (m + 1)), top y ∈ J := by
    rintro y ⟨i, hi⟩
    exact Or.inr ⟨i, hi⟩
  let g : (Fin 1 → I) × (Fin (m + 1) → I) → X := fun w =>
    if w.1 = 0 then G (top w.2) else G (C (top w.2, w.1 0))
  have gside : ∀ w : (Fin 1 → I) × (Fin (m + 1) → I), w.2 ∈ Cube.boundary (Fin (m + 1)) →
      g w = G (C (top w.2, w.1 0)) := by
    intro w h
    simp only [g]
    split_ifs with h1
    · rw [h1]
      change _ = G (C (top w.2, 0))
      rw [C0 _ (topJ _ h)]
    · rfl
  have gc : ContinuousOn g (boxSet 1 (m + 1)) := by
    have k1 : ContinuousOn g {w | w.1 = 0} := by
      have c : Continuous fun w : (Fin 1 → I) × (Fin (m + 1) → I) => G (top w.2) :=
        Gbd.comp_continuous (topc.comp continuous_snd) fun w => topb _
      exact c.continuousOn.congr fun w hw => ite_eq_left hw
    have k2 : ContinuousOn g (⋃ i : Fin (m + 1), {w | w.2 i = 0 ∨ w.2 i = 1}) := by
      have c : Continuous fun w : (Fin 1 → I) × (Fin (m + 1) → I) => G (C (top w.2, w.1 0)) :=
        Gbd.comp_continuous (Cc.comp ((topc.comp continuous_snd).prodMk
          ((continuous_apply 0).comp continuous_fst))) fun w => Jb (CJ _)
      refine c.continuousOn.congr fun w hw => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      exact gside w ⟨i, hi⟩
    refine (k1.union_of_isClosed k2 (isClosed_eq continuous_fst continuous_const)
      (isClosed_iUnion_of_finite fun i =>
        (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const).union
          (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const))).mono ?_
    rintro w (h | ⟨j, hj⟩)
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
  obtain ⟨τ, τ1, τ2⟩ := exists_boxRetraction 1 (m + 1)
  let K1 : C((Fin 1 → I) × (Fin (m + 1) → I), X) :=
    ⟨fun w => g (τ w), gc.comp_continuous τ.continuous τ1⟩
  have K10 : ∀ y, K1 (0, y) = G (top y) := by
    intro y
    change g (τ (0, y)) = _
    rw [τ2 _ (show (0 : Fin 1 → I) = 0 ∨ _ from Or.inl rfl)]
    exact ite_eq_left rfl
  have K1side : ∀ (t : Fin 1 → I) y, y ∈ Cube.boundary (Fin (m + 1)) →
      K1 (t, y) = G (C (top y, t 0)) := by
    intro t y hy
    have mem : (t, y) ∈ boxSet 1 (m + 1) := Or.inr hy
    change g (τ (t, y)) = _
    rw [τ2 _ mem, gside _ hy]
  let w1 : GenLoop (Fin (m + 1)) X x :=
    ⟨⟨fun y => K1 (fun _ => 1, y), K1.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun y hy => by
        change K1 (fun _ => 1, y) = x
        rw [K1side _ _ hy, C1, G0]⟩
  have hw : GenLoop.Homotopic w1 GenLoop.const :=
    Quotient.exact (s := GenLoop.Homotopic.setoid (Fin (m + 1)) x)
      (Subsingleton.elim (α := π_ (m + 1) X x) _ _)
  obtain ⟨K2⟩ := hw
  let bdry := {z : Fin (m + 2) → I // z ∈ Cube.boundary (Fin (m + 2))}
  let SJ : Set (bdry × I) := {w | w.1.1 ∈ J}
  let ST : Set (bdry × I) := {w | w.1.1 0 = 1}
  have cover : ∀ w : bdry × I, w ∈ SJ ∨ w ∈ ST := by
    rintro ⟨⟨z, i, hi⟩, l⟩
    induction i using Fin.cases with
    | zero =>
      rcases hi with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    | succ i => exact Or.inl (Or.inr ⟨i, hi⟩)
  have valc : Continuous fun w : bdry × I => w.1.1 := continuous_subtype_val.comp continuous_fst
  have SJc : IsClosed SJ := by
    have c : IsClosed J := by
      have e : J = {z | z 0 = 0} ∪ ⋃ j : Fin (m + 1), ({z | z j.succ = 0} ∪ {z | z j.succ = 1}) := by
        ext z
        simp [J, mem_iUnion]
      rw [e]
      exact (faceClosed _ _).union (isClosed_iUnion_of_finite fun j =>
        (faceClosed _ _).union (faceClosed _ _))
    exact c.preimage valc
  have STc : IsClosed ST := (faceClosed 0 1).preimage valc
  have both : ∀ w : bdry × I, w ∈ SJ → w ∈ ST → Fin.tail w.1.1 ∈ Cube.boundary (Fin (m + 1)) := by
    rintro w (h | ⟨j, h⟩) h'
    · exact absurd (h.symm.trans h') zero_ne_one
    · exact ⟨j, h⟩
  have topT : ∀ w : bdry × I, w ∈ ST → top (Fin.tail w.1.1) = w.1.1 := by
    intro w h
    change Fin.cons 1 (Fin.tail w.1.1) = w.1.1
    rw [← show w.1.1 0 = 1 from h]
    exact Fin.cons_self_tail _
  have tailc : Continuous fun w : bdry × I => Fin.tail w.1.1 :=
    continuous_pi fun i => (continuous_apply i.succ).comp valc
  let clampT : ℝ → I := projIcc 0 1 (zero_le_one' ℝ)
  have clampc : Continuous clampT := continuous_projIcc
  have clamp0 : clampT 0 = 0 := projIcc_left (zero_le_one' ℝ)
  have clamp1 : clampT 1 = 1 := projIcc_right (zero_le_one' ℝ)
  have lc : Continuous fun w : bdry × I => (w.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  let P1 : bdry × I → X := fun w =>
    if w.1.1 ∈ J then G (C (w.1.1, clampT (2 * (w.2 : ℝ))))
    else K1 (fun _ => clampT (2 * (w.2 : ℝ)), Fin.tail w.1.1)
  have c2 : Continuous fun w : bdry × I => clampT (2 * (w.2 : ℝ)) :=
    clampc.comp (continuous_const.mul lc)
  have P1T : ∀ w ∈ ST, P1 w = K1 (fun _ => clampT (2 * (w.2 : ℝ)), Fin.tail w.1.1) := by
    intro w h
    simp only [P1]
    split_ifs with h1
    · rw [K1side _ _ (both w h1 h), topT w h]
    · rfl
  have P1c : Continuous P1 := by
    rw [← continuousOn_univ]
    have k1 : ContinuousOn P1 SJ := by
      have c : Continuous fun w : bdry × I => G (C (w.1.1, clampT (2 * (w.2 : ℝ)))) :=
        Gbd.comp_continuous (Cc.comp (valc.prodMk c2)) fun w => Jb (CJ _)
      exact c.continuousOn.congr fun w hw => ite_eq_left hw
    have k2 : ContinuousOn P1 ST := by
      have c : Continuous fun w : bdry × I =>
          K1 (fun _ => clampT (2 * (w.2 : ℝ)), Fin.tail w.1.1) :=
        K1.continuous.comp ((continuous_pi fun _ => c2).prodMk tailc)
      exact c.continuousOn.congr fun w hw => P1T w hw
    exact (k1.union_of_isClosed k2 SJc STc).mono fun w _ => cover w
  let P2 : bdry × I → X := fun w =>
    if w.1.1 ∈ J then x else K2 (clampT (2 * (w.2 : ℝ) - 1), Fin.tail w.1.1)
  have c3 : Continuous fun w : bdry × I => clampT (2 * (w.2 : ℝ) - 1) :=
    clampc.comp ((continuous_const.mul lc).sub continuous_const)
  have K2x : ∀ (l : I) y, y ∈ Cube.boundary (Fin (m + 1)) → K2 (l, y) = x := by
    intro l y hy
    exact (K2.eq_fst l hy).trans (w1.2 y hy)
  have P2c : Continuous P2 := by
    rw [← continuousOn_univ]
    have k1 : ContinuousOn P2 SJ := continuousOn_const.congr fun w hw => ite_eq_left hw
    have k2 : ContinuousOn P2 ST := by
      have c : Continuous fun w : bdry × I => K2 (clampT (2 * (w.2 : ℝ) - 1), Fin.tail w.1.1) :=
        K2.continuous.comp (c3.prodMk tailc)
      refine c.continuousOn.congr fun w hw => ?_
      simp only [P2]
      split_ifs with h1
      · exact (K2x _ _ (both w h1 hw)).symm
      · rfl
    exact (k1.union_of_isClosed k2 SJc STc).mono fun w _ => cover w
  let Φ : bdry × I → X := fun w => if (w.2 : ℝ) ≤ 1 / 2 then P1 w else P2 w
  have Φc : Continuous Φ := by
    refine Continuous.if_le P1c P2c lc continuous_const fun w h => ?_
    have e1 : 2 * (w.2 : ℝ) = 1 := by rw [h]; norm_num
    simp only [P1, P2, e1, sub_self, clamp0, clamp1]
    split_ifs with h1
    · rw [C1, G0]
    · exact (K2.apply_zero _).symm
  have Φ1 : ∀ b : bdry, Φ (b, 1) = x := by
    intro b
    have e : 2 * ((1 : I) : ℝ) - 1 = 1 := by
      change 2 * (1 : ℝ) - 1 = 1
      norm_num
    simp only [Φ, P2, e, clamp1]
    rw [ite_eq_right (by change ¬(1 : ℝ) ≤ 1 / 2; norm_num)]
    split_ifs
    · rfl
    · exact K2.apply_one _
  have Φ0 : ∀ b : bdry, Φ (b, 0) = G b.1 := by
    intro b
    have e : 2 * ((0 : I) : ℝ) = 0 := mul_zero _
    simp only [Φ, P1, e, clamp0]
    rw [ite_eq_left (by change (0 : ℝ) ≤ 1 / 2; norm_num)]
    split_ifs with h1
    · rw [C0 _ h1]
    · have h : b.1 0 = 1 := by
        rcases cover (b, 0) with h | h
        · exact absurd h h1
        · exact h
      change K1 (0, Fin.tail b.1) = _
      rw [K10, topT (b, 0) h]
  obtain ⟨E, hE⟩ := exists_radialExtension x Φ Φc Φ1
  refine ⟨E, fun i ε => ContinuousMap.ext fun y => ?_⟩
  have mem : faceInclusion i ε y ∈ Cube.boundary (Fin (m + 2)) := by
    refine ⟨i, ?_⟩
    rw [faceInclusion_apply, Fin.insertNth_apply_same]
    cases ε
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hi : faceInclusion i ε y i = endPoint ε := by
    rw [faceInclusion_apply, Fin.insertNth_apply_same]
  change E (faceInclusion i ε y) = T i ε y
  rw [hE ⟨_, mem⟩, Φ0, Gface _ i ε hi, removeNth_faceInclusion]

theorem square_loops {x : X} (S : C(I × I, X)) (h00 : S (0, 0) = x) (h11 : S (1, 1) = x) (b r l t : Path x x) (hb : ∀ s, b s = S (s, 0))
    (hr : ∀ s, r s = S (1, s)) (hl : ∀ s, l s = S (0, s)) (ht : ∀ s, t s = S (s, 1)) :
    Path.Homotopic (b.trans r) (l.trans t) := by
  let bot : Path ((0 : I), (0 : I)) (1, 0) := (Path.id.prod (Path.refl (0 : I)) :)
  let rig : Path ((1 : I), (0 : I)) (1, 1) := ((Path.refl (1 : I)).prod Path.id :)
  let lef : Path ((0 : I), (0 : I)) (0, 1) := ((Path.refl (0 : I)).prod Path.id :)
  let tp : Path ((0 : I), (1 : I)) (1, 1) := (Path.id.prod (Path.refl (1 : I)) :)
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  have h := (SimplyConnectedSpace.paths_homotopic (bot.trans rig) (lef.trans tp)).map S
  have e1 : ∀ s, (b.trans r) s = (bot.trans rig).map S.continuous s := by
    intro s
    change (b.trans r) s = S ((bot.trans rig) s)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hb _
    · exact hr _
  have e2 : ∀ s, (l.trans t) s = (lef.trans tp).map S.continuous s := by
    intro s
    change (l.trans t) s = S ((lef.trans tp) s)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hl _
    · exact ht _
  have c1 : b.trans r = ((bot.trans rig).map S.continuous).cast h00.symm h11.symm :=
    Path.ext (funext e1)
  have c2 : l.trans t = ((lef.trans tp).map S.continuous).cast h00.symm h11.symm :=
    Path.ext (funext e2)
  rw [c1, c2]
  obtain ⟨F⟩ := h
  exact ⟨F.cast rfl rfl⟩

theorem exists_squareFiller {x : X} (γ δ u : Path x x) (h : Path.Homotopic (γ.trans u) δ) :
    ∃ E : Cube X 2,
      (∀ a, E ![0, a] = x) ∧ (∀ a, E ![1, a] = u a) ∧ (∀ s, E ![s, 0] = γ s) ∧
        ∀ s, E ![s, 1] = δ s := by
  classical
  obtain ⟨H⟩ := h
  let τ : I × I → I := fun w => ⟨(w.1 : ℝ) * (1 + w.2) / 2, by
    have h1 := w.1.2
    have h2 := w.2.2
    constructor
    · exact div_nonneg (mul_nonneg h1.1 (by linarith [h2.1])) (by norm_num)
    · nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  let lv : I × I → ℝ := fun w =>
    if (w.1 : ℝ) = 1 then 0 else max 0 (1 - (1 - (w.2 : ℝ)) / (1 - (w.1 : ℝ)))
  have lm : ∀ w, lv w ∈ Icc (0 : ℝ) 1 := by
    intro w
    simp only [lv]
    split_ifs with h1
    · exact ⟨le_rfl, zero_le_one⟩
    · have h2 : (w.1 : ℝ) < 1 := lt_of_le_of_ne w.1.2.2 h1
      have : 0 ≤ (1 - (w.2 : ℝ)) / (1 - (w.1 : ℝ)) :=
        div_nonneg (by linarith [w.2.2.2]) (by linarith)
      exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
  let lam : I × I → I := fun w => ⟨lv w, lm w⟩
  have τc : Continuous τ := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.add (continuous_subtype_val.comp continuous_snd))).div_const 2
  have s1c : Continuous fun w : I × I => (w.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have a1c : Continuous fun w : I × I => (w.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have Ec : Continuous fun w => H (lam w, τ w) := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases h1 : (w.1 : ℝ) = 1
    · by_cases h2 : (w.2 : ℝ) = 1
      · have τ1 : τ w = 1 := Subtype.ext (by
          change (w.1 : ℝ) * (1 + w.2) / 2 = 1
          rw [h1, h2]
          norm_num)
        have val : H (lam w, τ w) = x := by
          rw [τ1]
          exact H.target _
        rw [ContinuousAt, val]
        refine tendsto_nhds.mpr fun U hU xU => ?_
        have tube : (univ : Set I) ×ˢ ({1} : Set I) ⊆ (fun q : I × I => H q) ⁻¹' U := by
          rintro ⟨l, t⟩ ⟨-, ht⟩
          obtain rfl : t = 1 := ht
          change H (l, 1) ∈ U
          rw [show H (l, 1) = x from H.target _]
          exact xU
        obtain ⟨V, W, -, hW, hV, h1W, hVW⟩ := generalized_tube_lemma isCompact_univ
          isCompact_singleton (hU.preimage H.continuous) tube
        have mem : τ ⁻¹' W ∈ 𝓝 w :=
          (hW.preimage τc).mem_nhds (by
            rw [mem_preimage, τ1]
            exact h1W rfl)
        exact mem_of_superset mem fun v hv => hVW ⟨hV (mem_univ _), hv⟩
      · have h2' : (w.2 : ℝ) < 1 := lt_of_le_of_ne w.2.2.2 h2
        have ev : ∀ᶠ v in 𝓝 w, lam v = 0 := by
          have o : IsOpen {v : I × I | 1 - (v.1 : ℝ) < 1 - (v.2 : ℝ)} :=
            isOpen_lt (continuous_const.sub s1c) (continuous_const.sub a1c)
          have mem : w ∈ {v : I × I | 1 - (v.1 : ℝ) < 1 - (v.2 : ℝ)} := by
            change 1 - (w.1 : ℝ) < 1 - (w.2 : ℝ)
            linarith
          filter_upwards [o.mem_nhds mem] with v hv
          refine Subtype.ext ?_
          change lv v = 0
          simp only [lv]
          split_ifs with h3
          · rfl
          have h4 : (v.1 : ℝ) < 1 := lt_of_le_of_ne v.1.2.2 h3
          refine max_eq_left (sub_nonpos.mpr ?_)
          rw [le_div_iff₀ (by linarith), one_mul]
          exact le_of_lt hv
        have c : ContinuousAt (fun v => H (0, τ v)) w :=
          (H.continuous.comp (continuous_const.prodMk τc)).continuousAt
        exact c.congr (ev.mono fun v hv => by
          change H (0, τ v) = H (lam v, τ v)
          rw [hv])
    · have lc : ContinuousAt lam w := by
        have c : ContinuousAt (fun v : I × I => max 0 (1 - (1 - (v.2 : ℝ)) / (1 - (v.1 : ℝ)))) w :=
          continuousAt_const.max (continuousAt_const.sub
            ((continuous_const.sub a1c).continuousAt.div (continuous_const.sub s1c).continuousAt
              (sub_ne_zero.mpr (Ne.symm h1))))
        have ev : ∀ᶠ v in 𝓝 w, (v.1 : ℝ) ≠ 1 :=
          (isOpen_ne_fun s1c continuous_const).mem_nhds h1
        have e : ContinuousAt lv w := c.congr (ev.mono fun v hv => (ite_eq_right hv).symm)
        exact tendsto_subtype_rng.mpr e
      exact H.continuous.continuousAt.comp (lc.prodMk τc.continuousAt)
  let E : Cube X 2 := ⟨fun z => H (lam (z 0, z 1), τ (z 0, z 1)),
    Ec.comp ((continuous_apply 0).prodMk (continuous_apply 1))⟩
  have Ev : ∀ s a : I, E ![s, a] = H (lam (s, a), τ (s, a)) := fun _ _ => rfl
  have l1 : ∀ a : I, lam (1, a) = 0 := fun a => Subtype.ext (ite_eq_left rfl)
  have la0 : ∀ s : I, lam (s, 0) = 0 := by
    intro s
    refine Subtype.ext ?_
    change lv (s, 0) = 0
    simp only [lv]
    split_ifs with h1
    · rfl
    have h2 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 h1
    refine max_eq_left (sub_nonpos.mpr ?_)
    change 1 ≤ (1 - (0 : ℝ)) / (1 - (s : ℝ))
    rw [sub_zero, le_div_iff₀ (by linarith), one_mul]
    linarith [s.2.1]
  have la1 : ∀ s : I, (s : ℝ) ≠ 1 → lam (s, 1) = 1 := by
    intro s hs
    refine Subtype.ext ?_
    change lv (s, 1) = 1
    simp only [lv]
    rw [ite_eq_right hs]
    change max 0 (1 - (1 - (1 : ℝ)) / (1 - (s : ℝ))) = 1
    rw [sub_self, zero_div, sub_zero, max_eq_right zero_le_one]
  have H0 : ∀ t, H (0, t) = (γ.trans u) t := fun t => H.apply_zero t
  have H1 : ∀ t, H (1, t) = δ t := fun t => H.apply_one t
  have tr1 : ∀ (s : I) (t : I), (t : ℝ) = (s : ℝ) / 2 → (γ.trans u) t = γ s := by
    intro s t e
    rw [Path.trans_apply, dite_eq_left (by rw [e]; linarith [s.2.2] : (t : ℝ) ≤ 1 / 2)]
    exact congrArg γ (Subtype.ext (by change 2 * (t : ℝ) = s; rw [e]; ring))
  have tr2 : ∀ (a : I) (t : I), (t : ℝ) = (1 + (a : ℝ)) / 2 → (γ.trans u) t = u a := by
    intro a t e
    rw [Path.trans_apply]
    split_ifs with h
    · have a0 : a = 0 := Subtype.ext (by
        change (a : ℝ) = 0
        linarith [a.2.1])
      have t1 : (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff two_pos).2 ⟨t.2.1, h⟩⟩ : I) = 1 :=
        Subtype.ext (by
          change 2 * (t : ℝ) = 1
          rw [e, a0]
          norm_num)
      rw [t1, γ.target, a0, u.source]
    · exact congrArg u (Subtype.ext (by change 2 * (t : ℝ) - 1 = a; rw [e]; ring))
  refine ⟨E, fun a => ?_, fun a => ?_, fun s => ?_, fun s => ?_⟩
  · rw [Ev, show τ (0, a) = 0 from Subtype.ext (by
      change (0 : ℝ) * (1 + a) / 2 = 0
      ring)]
    exact H.source _
  · rw [Ev, l1, H0]
    exact tr2 a _ (by
      change (1 : ℝ) * (1 + a) / 2 = (1 + a) / 2
      ring)
  · rw [Ev, la0, H0]
    exact tr1 s _ (by
      change (s : ℝ) * (1 + 0) / 2 = s / 2
      ring)
  · rw [Ev]
    have e : τ (s, 1) = s := Subtype.ext (by
      change (s : ℝ) * (1 + 1) / 2 = s
      ring)
    by_cases h : (s : ℝ) = 1
    · have s1 : s = 1 := Subtype.ext h
      rw [e, s1, δ.target]
      exact H.target _
    · rw [la1 s h, e, H1]

theorem insertNth_zero_update {n : ℕ} (j : Fin (n + 1)) (i : Fin n) (t : I) :
    faceInclusion j false (Function.update (0 : Fin n → I) i t) = Function.update (0 : Fin (n + 1) → I) (j.succAbove i) t := by
  rw [faceInclusion_apply]
  refine Fin.insertNth_eq_iff.mpr ⟨?_, funext fun k => ?_⟩
  · change (0 : I) = Function.update (0 : Fin (n + 1) → I) (j.succAbove i) t j
    rw [Function.update_of_ne (Fin.succAbove_ne j i).symm]
    rfl
  · change Function.update (0 : Fin n → I) i t k =
      Function.update (0 : Fin (n + 1) → I) (j.succAbove i) t (j.succAbove k)
    by_cases h : k = i
    · rw [h, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h,
        Function.update_of_ne fun e => h (Fin.succAbove_right_injective e)]
      rfl

theorem isVertex_update {n : ℕ} (ω : Fin n → Bool) (i : Fin n) (b : Bool) :
    Function.update (vertexPoint ω) i (endPoint b) = vertexPoint (Function.update ω i b) := by
  funext k
  by_cases h : k = i
  · subst h
    simp [vertexPoint]
  · simp [vertexPoint, h]

def edgePath {x : X} {n : ℕ} {u : Cube X n} (h : IsBased x u) (i : Fin n) : Path x x where
  toFun t := u (Function.update (0 : Fin n → I) i t)
  continuous_toFun := u.continuous.comp (continuous_const.update i continuous_id)
  source' := by
    change u (Function.update (vertexPoint fun _ => false) i (endPoint false)) = x
    rw [isVertex_update]
    exact h _
  target' := by
    change u (Function.update (vertexPoint fun _ => false) i (endPoint true)) = x
    rw [isVertex_update]
    exact h _

abbrev Loops (x : X) := Path.Homotopic.Quotient x x

def edgeClass {x : X} {n : ℕ} {u : Cube X n} (h : IsBased x u) (i : Fin n) : Loops x :=
  Path.Homotopic.Quotient.mk (edgePath h i)

def shiftClass {x : X} {n : ℕ} {u : Cube X n} (g : Loops x) (h : IsBased x u) (i : Fin n) :
    Bool → Loops x
  | false => g
  | true => g.trans (edgeClass h i)

theorem edgeClass_face_zero {x : X} {n : ℕ} {u : Cube X (n + 1)} (h : IsBased x u)
    (j : Fin (n + 1)) (i : Fin n) :
    edgeClass (h.face j false) i = edgeClass h (j.succAbove i) := by
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  change u (faceInclusion j false (Function.update (0 : Fin n → I) i t)) = u (Function.update (0 : Fin (n + 1) → I) (j.succAbove i) t)
  rw [insertNth_zero_update]

theorem shiftClass_cocycle {x : X} {n : ℕ} {u : Cube X (n + 2)} (h : IsBased x u) (g : Loops x)
    (j i : Fin (n + 1)) (hji : j ≤ i) (ε ε' : Bool) :
    shiftClass (shiftClass g h j.castSucc ε) (h.face j.castSucc ε) i ε' =
      shiftClass (shiftClass g h i.succ ε') (h.face i.succ ε') j ε := by
  have a1 : j.castSucc.succAbove i = i.succ :=
    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hji)
  have a2 : i.succ.succAbove j = j.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hji)
  have e1 : edgeClass (h.face j.castSucc false) i = edgeClass h i.succ := by
    rw [edgeClass_face_zero, a1]
  have e2 : edgeClass (h.face i.succ false) j = edgeClass h j.castSucc := by
    rw [edgeClass_face_zero, a2]
  cases ε <;> cases ε'
  · rfl
  · change g.trans (edgeClass (h.face j.castSucc false) i) = g.trans (edgeClass h i.succ)
    rw [e1]
  · change g.trans (edgeClass h j.castSucc) = g.trans (edgeClass (h.face i.succ false) j)
    rw [e2]
  · change (g.trans (edgeClass h j.castSucc)).trans (edgeClass (h.face j.castSucc true) i) =
      (g.trans (edgeClass h i.succ)).trans (edgeClass (h.face i.succ true) j)
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc]
    refine congrArg _ ?_
    have ne : j.castSucc ≠ i.succ := (Fin.castSucc_lt_succ_iff.mpr hji).ne
    let S : C(I × I, X) := u.comp
      ⟨fun w => Function.update (Function.update (0 : Fin (n + 2) → I) j.castSucc w.1) i.succ w.2,
        Continuous.update (Continuous.update
          (continuous_const (y := (0 : Fin (n + 2) → I))) j.castSucc continuous_fst)
          i.succ continuous_snd⟩
    have corner : ∀ b c : Bool, S (endPoint b, endPoint c) = x := by
      intro b c
      change u (Function.update (Function.update (vertexPoint fun _ => false) j.castSucc
        (endPoint b)) i.succ (endPoint c)) = x
      rw [isVertex_update, isVertex_update]
      exact h _
    have up : ∀ s t : I, faceInclusion j.castSucc true (Function.update (0 : Fin (n + 1) → I) i t) =
        Function.update (Function.update (0 : Fin (n + 2) → I) j.castSucc 1) i.succ t := by
      intro _ t
      rw [faceInclusion_apply]
      refine Fin.insertNth_eq_iff.mpr ⟨?_, funext fun k => ?_⟩
      · change (1 : I) = Function.update (Function.update (0 : Fin (n + 2) → I) j.castSucc 1)
          i.succ t j.castSucc
        rw [Function.update_of_ne ne, Function.update_self]
      · change Function.update (0 : Fin (n + 1) → I) i t k =
          Function.update (Function.update (0 : Fin (n + 2) → I) j.castSucc 1) i.succ t
            (j.castSucc.succAbove k)
        by_cases hk : k = i
        · rw [hk, a1, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hk, Function.update_of_ne, Function.update_of_ne]
          · rfl
          · exact Fin.succAbove_ne _ _
          · rw [← a1]
            exact fun e => hk (Fin.succAbove_right_injective e)
    have rt : ∀ s : I, faceInclusion i.succ true (Function.update (0 : Fin (n + 1) → I) j s) =
        Function.update (Function.update (0 : Fin (n + 2) → I) j.castSucc s) i.succ 1 := by
      intro s
      rw [faceInclusion_apply]
      refine Fin.insertNth_eq_iff.mpr ⟨?_, funext fun k => ?_⟩
      · change (1 : I) = Function.update (Function.update (0 : Fin (n + 2) → I) j.castSucc s)
          i.succ 1 i.succ
        rw [Function.update_self]
      · change Function.update (0 : Fin (n + 1) → I) j s k =
          Function.update (Function.update (0 : Fin (n + 2) → I) j.castSucc s) i.succ 1
            (i.succ.succAbove k)
        rw [Function.update_of_ne (Fin.succAbove_ne _ _)]
        by_cases hk : k = j
        · rw [hk, a2, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hk, Function.update_of_ne]
          · rfl
          · rw [← a2]
            exact fun e => hk (Fin.succAbove_right_injective e)
    exact Quotient.sound (square_loops S (corner false false) (corner true true)
      (edgePath h j.castSucc)
      (edgePath (h.face j.castSucc true) i) (edgePath h i.succ) (edgePath (h.face i.succ true) j)
      (fun s => by
        change u (Function.update (0 : Fin (n + 2) → I) j.castSucc s) =
          u (Function.update (Function.update (0 : Fin (n + 2) → I) j.castSucc s) i.succ 0)
        refine congrArg u ?_
        rw [Function.update_comm ne]
        exact (congrArg (fun f : Fin (n + 2) → I => Function.update f j.castSucc s)
          (Function.update_eq_self i.succ (0 : Fin (n + 2) → I))).symm)
      (fun s => congrArg u (up 0 s))
      (fun s => by
        change u (Function.update (0 : Fin (n + 2) → I) i.succ s) =
          u (Function.update (Function.update (0 : Fin (n + 2) → I) j.castSucc 0) i.succ s)
        refine congrArg u (congrArg (fun f : Fin (n + 2) → I => Function.update f i.succ s) ?_)
        exact (Function.update_eq_self j.castSucc (0 : Fin (n + 2) → I)).symm)
      (fun s => congrArg u (rt s)))

theorem edgeClass_degen_last {x : X} {n : ℕ} {v : Cube X n} (h : IsBased x (degen v)) :
    edgeClass h (Fin.last n) = Path.Homotopic.Quotient.refl x := by
  have hv : IsBased x v := by
    have := h.face (Fin.last n) false
    rwa [face_last_degen] at this
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  change v (Fin.init (α := fun _ : Fin (n + 1) => I) (Function.update (0 : Fin (n + 1) → I) (Fin.last n) t)) = x
  rw [Fin.init_update_last]
  exact hv fun _ => false

theorem edgeClass_degen_castSucc {x : X} {n : ℕ} {v : Cube X n} (h : IsBased x (degen v))
    (hv : IsBased x v) (i : Fin n) : edgeClass h i.castSucc = edgeClass hv i := by
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  change v (Fin.init (α := fun _ : Fin (n + 1) => I) (Function.update (0 : Fin (n + 1) → I) i.castSucc t)) = v (Function.update (0 : Fin n → I) i t)
  rw [Fin.init_update_castSucc]
  rfl

theorem shiftClass_degen_last {x : X} {n : ℕ} {v : Cube X n} (h : IsBased x (degen v))
    (g : Loops x) (ε : Bool) : shiftClass g h (Fin.last n) ε = g := by
  cases ε
  · rfl
  · change g.trans (edgeClass h (Fin.last n)) = g
    rw [edgeClass_degen_last, Path.Homotopic.Quotient.trans_refl]

theorem shiftClass_degen_castSucc {x : X} {n : ℕ} {v : Cube X n} (h : IsBased x (degen v))
    (hv : IsBased x v) (g : Loops x) (i : Fin n) (ε : Bool) :
    shiftClass g h i.castSucc ε = shiftClass g hv i ε := by
  cases ε
  · rfl
  · change g.trans _ = g.trans _
    rw [edgeClass_degen_castSucc h hv]

structure ConeCube {n : ℕ} (x : X) (u : Cube X n) where
  cube : Cube X (n + 1)
  zero : ∀ a, cube (Fin.cons 0 a) = x
  one : ∀ a, cube (Fin.cons 1 a) = u a

structure ConeStage (x : X) (n : ℕ) where
  low : Loops x → ∀ u : Cube X n, IsBased x u → ConeCube x u
  high : Loops x → ∀ u : Cube X (n + 1), IsBased x u → ConeCube x u
  compat : ∀ (g : Loops x) (u : Cube X (n + 1)) (h : IsBased x u) (i : Fin (n + 1)) (ε : Bool),
    face i.succ ε (high g u h).cube =
      (low (shiftClass g h i ε) (face i ε u) (h.face i ε)).cube
  degenerate : ∀ (g : Loops x) (u : Cube X n) (h : IsBased x u),
    (high g (degen u) h.degen).cube = degen (low g u h).cube

theorem ConeStage.low_congr {x : X} {n : ℕ} (S : ConeStage x n) {g g' : Loops x}
    {u u' : Cube X n} (eg : g = g') (eu : u = u') (h : IsBased x u) (h' : IsBased x u') :
    (S.low g u h).cube = (S.low g' u' h').cube := by
  subst eg
  subst eu
  rfl

theorem ConeStage.high_congr {x : X} {n : ℕ} (S : ConeStage x n) {g g' : Loops x}
    {u u' : Cube X (n + 1)} (eg : g = g') (eu : u = u') (h : IsBased x u) (h' : IsBased x u') :
    (S.high g u h).cube = (S.high g' u' h').cube := by
  subst eg
  subst eu
  rfl

def ConeCube.degenerate {x : X} {n : ℕ} {u : Cube X n} (c : ConeCube x u) :
    ConeCube x (Novikov.Serre.degen u) where
  cube := Novikov.Serre.degen c.cube
  zero a := by
    change c.cube (Fin.init (α := fun _ : Fin (n + 2) => I) (Fin.cons 0 a)) = x
    rw [show Fin.init (α := fun _ : Fin (n + 2) => I) (Fin.cons 0 a) = Fin.cons 0 (Fin.init a) by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl]
    exact c.zero _
  one a := by
    change c.cube (Fin.init (α := fun _ : Fin (n + 2) => I) (Fin.cons 1 a)) = u (Fin.init a)
    rw [show Fin.init (α := fun _ : Fin (n + 2) => I) (Fin.cons 1 a) = Fin.cons 1 (Fin.init a) by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl]
    exact c.one _

theorem exists_coneStage_zero (x : X) : ∃ S : ConeStage x 0,
    ∀ (g : Loops x) (u : Cube X 0) (hu : IsBased x u),
      (S.low g u hu).cube = (Quotient.out g).toContinuousMap.comp
        ⟨fun z => z 0, continuous_apply 0⟩ := by
  classical
  let low : Loops x → ∀ u : Cube X 0, IsBased x u → ConeCube x u := fun g u hu =>
    { cube := (Quotient.out g).toContinuousMap.comp ⟨fun z => z 0, continuous_apply 0⟩
      zero := fun _ => (Quotient.out g).source
      one := fun a => by
        have : a = vertexPoint fun i => i.elim0 := funext fun i => i.elim0
        rw [this, hu]
        exact (Quotient.out g).target }
  have high : ∀ (g : Loops x) (u : Cube X 1) (hu : IsBased x u), ∃ c : ConeCube x u,
      (∀ (i : Fin 1) (ε : Bool), face i.succ ε c.cube =
        (low (shiftClass g hu i ε) (face i ε u) (hu.face i ε)).cube) ∧
      (∀ (v : Cube X 0) (hv : IsBased x v), u = degen v → c.cube = degen (low g v hv).cube) := by
    intro g u hu
    by_cases hd : ∃ v : Cube X 0, u = degen v
    · obtain ⟨v, e⟩ := hd
      subst e
      have hv : IsBased x v := by
        have := hu.face (Fin.last 0) false
        rwa [face_last_degen] at this
      refine ⟨(low g v hv).degenerate, fun i ε => ?_, fun v' hv' e => ?_⟩
      · obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
        have l : (Fin.last 0).succ = Fin.last 1 := rfl
        rw [l]
        refine (face_last_degen (n := 1) ε _).trans ?_
        have congr : ∀ (g g' : Loops x) (w w' : Cube X 0) (_ : g = g') (_ : w = w')
            (h : IsBased x w) (h' : IsBased x w'), (low g w h).cube = (low g' w' h').cube := by
          intro g g' w w' eg ew h h'
          subst eg
          subst ew
          rfl
        exact congr _ _ _ _ (shiftClass_degen_last hu g ε).symm (face_last_degen ε v).symm hv
          (hu.face (Fin.last 0) ε)
      · have : v = v' := by
          have := congrArg (face (Fin.last 0) false) e
          rwa [face_last_degen, face_last_degen] at this
        subst this
        rfl
    · have rep : Path.Homotopic ((Quotient.out g).trans (edgePath hu 0))
          (Quotient.out (shiftClass g hu 0 true)) := by
        refine Path.Homotopic.Quotient.exact ?_
        rw [Path.Homotopic.Quotient.mk_trans]
        have o : ∀ q : Loops x, Path.Homotopic.Quotient.mk (Quotient.out q) = q :=
          fun q => Quotient.out_eq q
        rw [o, o]
        rfl
      obtain ⟨E, E0, E1, Ea0, Ea1⟩ := exists_squareFiller _ _ _ rep
      have pair : ∀ z : Fin 2 → I, z = ![z 0, z 1] := fun z => by
        funext i
        induction i using Fin.cases with
        | zero => rfl
        | succ i =>
          obtain rfl : i = 0 := Fin.ext (by omega)
          rfl
      have cons : ∀ (s : I) (a : Fin 1 → I), (Fin.cons s a : Fin 2 → I) = ![s, a 0] := fun s a =>
        pair _
      have single : ∀ a : Fin 1 → I, u a = edgePath hu 0 (a 0) := by
        intro a
        refine congrArg u (funext fun i => ?_)
        obtain rfl : i = 0 := Fin.ext (by omega)
        exact (Function.update_self (0 : Fin 1) (a 0) (0 : Fin 1 → I)).symm
      refine ⟨⟨E, fun a => ?_, fun a => ?_⟩, fun i ε => ?_,
        fun v _ e => absurd ⟨v, e⟩ hd⟩
      · rw [cons]
        exact E0 _
      · rw [cons, E1, single]
      · obtain rfl : i = 0 := Fin.ext (by omega)
        refine ContinuousMap.ext fun y => ?_
        change E (faceInclusion (Fin.succ 0) ε y) = (Quotient.out (shiftClass g hu 0 ε)) (y 0)
        have e : faceInclusion (Fin.succ (0 : Fin 1)) ε y = ![y 0, endPoint ε] := by
          refine (pair _).trans ?_
          have a : faceInclusion (Fin.succ (0 : Fin 1)) ε y 0 = y 0 := by
            rw [faceInclusion_apply]
            exact Fin.insertNth_apply_succAbove (α := fun _ => I) (Fin.succ 0) (endPoint ε) y 0
          have b : faceInclusion (Fin.succ (0 : Fin 1)) ε y 1 = endPoint ε := by
            rw [faceInclusion_apply]
            exact Fin.insertNth_apply_same (α := fun _ => I) (Fin.succ 0) (endPoint ε) y
          rw [a, b]
        rw [e]
        cases ε
        · exact Ea0 _
        · exact Ea1 _
  choose c h1 h2 using high
  refine ⟨⟨low, c, h1, fun g u h => h2 g _ h.degen u h rfl⟩, fun _ _ _ => rfl⟩

theorem ConeStage.exists_succ {x : X} {n : ℕ} [Subsingleton (π_ (n + 2) X x)]
    (S : ConeStage x n) : ∃ T : ConeStage x (n + 1), T.low = S.high := by
  classical
  have high : ∀ (g : Loops x) (u : Cube X (n + 2)) (hu : IsBased x u), ∃ c : ConeCube x u,
      (∀ (i : Fin (n + 2)) (ε : Bool), face i.succ ε c.cube =
        (S.high (shiftClass g hu i ε) (face i ε u) (hu.face i ε)).cube) ∧
      (∀ (v : Cube X (n + 1)) (hv : IsBased x v), u = degen v →
        c.cube = degen (S.high g v hv).cube) := by
    intro g u hu
    by_cases hd : ∃ v : Cube X (n + 1), u = degen v
    · obtain ⟨v, e⟩ := hd
      subst e
      have hv : IsBased x v := by
        have := hu.face (Fin.last (n + 1)) false
        rwa [face_last_degen] at this
      refine ⟨(S.high g v hv).degenerate, fun i ε => ?_, fun v' hv' e => ?_⟩
      · induction i using Fin.lastCases with
        | last =>
          have l : (Fin.last (n + 1)).succ = Fin.last (n + 2) := rfl
          rw [l]
          refine (face_last_degen (n := n + 2) ε _).trans ?_
          exact S.high_congr (shiftClass_degen_last hu g ε).symm (face_last_degen ε v).symm _ _
        | cast i =>
          have l : (i.castSucc).succ = (i.succ).castSucc := rfl
          rw [l]
          refine (face_castSucc_degen (n := n + 1) i.succ ε (S.high g v hv).cube).trans ?_
          rw [S.compat]
          refine (S.degenerate _ _ (hv.face i ε)).symm.trans ?_
          exact S.high_congr (shiftClass_degen_castSucc hu hv g i ε).symm
            (face_castSucc_degen i ε v).symm _ _
      · have : v = v' := by
          have := congrArg (face (Fin.last (n + 1)) false) e
          rwa [face_last_degen, face_last_degen] at this
        subst this
        rfl
    · let T : Fin (n + 3) → Bool → C(Fin (n + 2) → I, X) :=
        Fin.cons (α := fun _ => Bool → C(Fin (n + 2) → I, X))
          (fun ε => cond ε u (ContinuousMap.const _ x))
          (fun i ε => (S.high (shiftClass g hu i ε) (face i ε u) (hu.face i ε)).cube)
      have Ts : ∀ (i : Fin (n + 2)) ε, T i.succ ε =
          (S.high (shiftClass g hu i ε) (face i ε u) (hu.face i ε)).cube := fun _ _ => rfl
      obtain ⟨E, hE⟩ := exists_cubeExtension (m := n + 1) x T (fun j i hji ε ε' y => by
        induction j using Fin.cases with
        | zero =>
          rw [Fin.castSucc_zero, Ts, faceInclusion_zero_cons]
          cases ε
          · exact (((S.high (shiftClass g hu i ε') (face i ε' u) (hu.face i ε')).zero y)).symm
          · refine Eq.trans ?_
              (((S.high (shiftClass g hu i ε') (face i ε' u) (hu.face i ε')).one y)).symm
            rfl
        | succ j =>
          induction i using Fin.cases with
          | zero => exact absurd hji (by simp)
          | succ i =>
            have hji' : j ≤ i := Fin.succ_le_succ_iff.mp hji
            rw [Fin.castSucc_succ, Ts, Ts]
            have a := congrArg (fun c : Cube X (n + 1) => c y)
              (S.compat (shiftClass g hu j.castSucc ε) (face j.castSucc ε u) (hu.face _ _) i ε')
            have b := congrArg (fun c : Cube X (n + 1) => c y)
              (S.compat (shiftClass g hu i.succ ε') (face i.succ ε' u) (hu.face _ _) j ε)
            refine a.trans (Eq.trans ?_ b.symm)
            exact congrArg (fun c : Cube X (n + 1) => c y) (S.low_congr
              (shiftClass_cocycle hu g j i hji' ε ε') (face_face hji' ε ε' u).symm _ _)) rfl
      refine ⟨⟨E, fun a => ?_, fun a => ?_⟩, fun i ε => hE i.succ ε,
        fun v _ e => absurd ⟨v, e⟩ hd⟩
      · change E (Fin.cons (endPoint false) a) = x
        rw [← faceInclusion_zero_cons false a]
        exact congrArg (fun c : Cube X (n + 2) => c a) (hE 0 false)
      · change E (Fin.cons (endPoint true) a) = u a
        rw [← faceInclusion_zero_cons true a]
        exact congrArg (fun c : Cube X (n + 2) => c a) (hE 0 true)
  choose c h1 h2 using high
  exact ⟨⟨S.high, c, h1, fun g u h => h2 g _ h.degen u h rfl⟩, rfl⟩

theorem exists_coneCubes (x : X) (asph : ∀ n, Subsingleton (π_ (n + 2) X x)) :
    ∃ c : Loops x → ∀ (n : ℕ) (u : Cube X n), IsBased x u → ConeCube x u,
      (∀ (g : Loops x) (n : ℕ) (u : Cube X (n + 1)) (h : IsBased x u) (i : Fin (n + 1))
        (ε : Bool), face i.succ ε (c g (n + 1) u h).cube =
          (c (shiftClass g h i ε) n (face i ε u) (h.face i ε)).cube) ∧
      (∀ (g : Loops x) (n : ℕ) (u : Cube X n) (h : IsBased x u),
        (c g (n + 1) (degen u) h.degen).cube = degen (c g n u h).cube) ∧
      (∀ (g : Loops x) (u : Cube X 0) (h : IsBased x u), (c g 0 u h).cube =
        (Quotient.out g).toContinuousMap.comp ⟨fun z => z 0, continuous_apply 0⟩) := by
  obtain ⟨S0, S0spec⟩ := exists_coneStage_zero x
  have step : ∀ n, ∀ S : ConeStage x n, ∃ T : ConeStage x (n + 1), T.low = S.high := by
    intro n S
    have := asph n
    exact S.exists_succ
  let seq : (n : ℕ) → ConeStage x n := fun n => Nat.rec S0 (fun n S => (step n S).choose) n
  have low_succ : ∀ n, (seq (n + 1)).low = (seq n).high := fun n => (step n (seq n)).choose_spec
  refine ⟨fun g n => (seq n).low g, fun g n u h i ε => ?_, fun g n u h => ?_,
    fun g u h => S0spec g u h⟩
  · change face i.succ ε ((seq (n + 1)).low g u h).cube = ((seq n).low _ _ (h.face i ε)).cube
    rw [low_succ]
    exact (seq n).compat g u h i ε
  · change ((seq (n + 1)).low g (degen u) h.degen).cube = degen ((seq n).low g u h).cube
    rw [low_succ]
    exact (seq n).degenerate g u h

theorem exists_boundary_of_aspherical [PathConnectedSpace X] (x : X) [Finite (π_ 1 X x)]
    (asph : ∀ n, Subsingleton (π_ (n + 2) X x)) (n : ℕ) (z : NChains ℚ X (n + 1))
    (hz : boundary ℚ X n z = 0) : ∃ b : NChains ℚ X (n + 2), boundary ℚ X (n + 1) b = z := by
  classical
  have : Finite (Loops x) :=
    Finite.of_equiv (π_ 1 X x)
      ((homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).trans CategoryTheory.End.homEquiv)
  have := Fintype.ofFinite (Loops x)
  have : Nonempty (Loops x) := ⟨Path.Homotopic.Quotient.refl x⟩
  obtain ⟨c, compat, degenerate, -⟩ := exists_coneCubes x asph
  have card : (Fintype.card (Loops x) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let N : ℚ := Fintype.card (Loops x)
  let K : ∀ m, NChains ℚ X m →ₗ[ℚ] NChains ℚ X (m + 1) := fun m =>
    NChains.lift (fun u => if h : IsBased x u then
      N⁻¹ • ∑ g : Loops x, cube (c g m u h).cube else 0) (by
        intro u hu
        split_ifs with h
        swap
        · rfl
        cases m with
        | zero => exact hu.elim
        | succ m =>
          obtain ⟨v, rfl⟩ := hu
          have hv : IsBased x v := by
            have := h.face (Fin.last m) false
            rwa [face_last_degen] at this
          have zero : ∀ g : Loops x,
              (cube (c g (m + 1) (degen v) h).cube : NChains ℚ X (m + 2)) = 0 := fun g => by
            rw [degenerate g m v hv]
            exact cube_degen (n := m + 1) _
          rw [Finset.sum_eq_zero fun g _ => zero g, smul_zero])
  have Kc : ∀ (m : ℕ) (u : Cube X m) (h : IsBased x u),
      K m (cube u) = N⁻¹ • ∑ g : Loops x, cube (c g m u h).cube := by
    intro m u h
    simp only [K, NChains.lift_cube, dite_eq_left h]
  have shift : ∀ (m : ℕ) (u : Cube X (m + 1)) (h : IsBased x u) (i : Fin (m + 1)) (ε : Bool),
      ∑ g : Loops x, (cube (c (shiftClass g h i ε) m (face i ε u) (h.face i ε)).cube : NChains ℚ X (m + 1)) =
        ∑ g : Loops x, cube (c g m (face i ε u) (h.face i ε)).cube := by
    intro m u h i ε
    cases ε
    · rfl
    · let e : Loops x ≃ Loops x :=
        { toFun := fun g => g.trans (edgeClass h i)
          invFun := fun g => g.trans (edgeClass h i).symm
          left_inv := fun g => by
            change (g.trans (edgeClass h i)).trans (edgeClass h i).symm = g
            rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
              Path.Homotopic.Quotient.trans_refl]
          right_inv := fun g => by
            change (g.trans (edgeClass h i).symm).trans (edgeClass h i) = g
            rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
              Path.Homotopic.Quotient.trans_refl] }
      exact Equiv.sum_comp e fun g => (cube (c g m (face i true u) (h.face i true)).cube : NChains ℚ X (m + 1))
  have identity : ∀ (m : ℕ), ∀ w ∈ basedChains ℚ x (m + 1),
      boundary ℚ X (m + 1) (K (m + 1) w) = -w - K m (boundary ℚ X m w) := by
    intro m w hw
    refine basedChains_induction (M := LinearMap.eqLocus (boundary ℚ X (m + 1) ∘ₗ K (m + 1))
      (-LinearMap.id - K m ∘ₗ boundary ℚ X m)) (fun u hu => ?_) hw
    change boundary ℚ X (m + 1) (K (m + 1) (cube u)) = -cube u - K m (boundary ℚ X m (cube u))
    have one : ∀ g : Loops x, boundary ℚ X (m + 1) (cube (c g (m + 1) u hu).cube) =
        -cube u - ∑ i : Fin (m + 1), (-1 : ℚ) ^ (i : ℕ) •
          (cube (c (shiftClass g hu i false) m (face i false u) (hu.face i false)).cube -
            cube (c (shiftClass g hu i true) m (face i true u) (hu.face i true)).cube) := by
      intro g
      have f0 : (cube (face 0 false (c g (m + 1) u hu).cube) : NChains ℚ X (m + 1)) = 0 := by
        refine cube_degenerate ⟨ContinuousMap.const _ x, ContinuousMap.ext fun a => ?_⟩
        change (c g (m + 1) u hu).cube (faceInclusion 0 false a) = x
        rw [faceInclusion_zero_cons]
        exact (c g (m + 1) u hu).zero a
      have f1 : face 0 true (c g (m + 1) u hu).cube = u := by
        refine ContinuousMap.ext fun a => ?_
        change (c g (m + 1) u hu).cube (faceInclusion 0 true a) = u a
        rw [faceInclusion_zero_cons]
        exact (c g (m + 1) u hu).one a
      rw [boundary_cube, cubeBoundary_eq_sum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul,
        f0, f1, zero_sub, sub_eq_add_neg (-cube u), ← Finset.sum_neg_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [compat, compat, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    rw [Kc (m + 1) u hu, map_smul, map_sum, Finset.sum_congr rfl fun g _ => one g,
      Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ]
    have av : N⁻¹ • (Fintype.card (Loops x) • (cube u : NChains ℚ X (m + 1))) = cube u := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ card, one_smul]
    rw [smul_neg (Fintype.card (Loops x)), smul_neg N⁻¹, av]
    refine congrArg _ ?_
    rw [boundary_cube, cubeBoundary_eq_sum, map_sum, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_sub, Kc m _ (hu.face i false), Kc m _ (hu.face i true), ← smul_sub,
      ← Finset.smul_sum, Finset.sum_sub_distrib, shift, shift, smul_comm]
  obtain ⟨r, P, r1, _, _, h4⟩ := exists_basedRetraction (R := ℚ) x
  have zr : boundary ℚ X n (r (n + 1) z) = 0 := by
    have e : r (n + 1) z = z - boundary ℚ X (n + 1) (P (n + 1) z) := by
      rw [h4, hz, map_zero, sub_zero, sub_sub_cancel]
    rw [e, map_sub, hz, zero_sub, neg_eq_zero]
    exact LinearMap.congr_fun (boundary_boundary n) _
  have hK := identity n _ (r1 (n + 1) z)
  rw [zr, map_zero, sub_zero] at hK
  refine ⟨P (n + 1) z - K (n + 1) (r (n + 1) z), ?_⟩
  rw [map_sub, hK, h4, hz, map_zero, sub_zero]
  abel

end Novikov.Serre
