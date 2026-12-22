module

public import Novikov.WallSurgery.Tori.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval
open scoped Topology Topology.Homotopy

namespace Novikov.WallSurgery.Tori

def torusNsmul (n l : ℕ) : C(Torus n, Torus n) := ⟨fun z => l • z, continuous_nsmul l⟩

def torusSkeleton (n r : ℕ) : Set (Torus n) :=
  {z | ∃ S : Finset (Fin n), S.card ≤ r ∧ ∀ i ∉ S, z i = 0}

def cubeTorus (s : ℕ) : C(Fin s → I, Torus s) :=
  ⟨fun t => torusMk fun j => (t j : ℝ), (continuous_torusMk s).comp
    (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))⟩

def torusExtend {s n : ℕ} (e : Fin s ↪ Fin n) : C(Torus s, Torus n) :=
  ⟨fun w => Function.extend e w 0, continuous_pi fun i => by
    by_cases h : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := h
      simpa only [e.injective.extend_apply] using continuous_apply j
    · simpa only [Function.extend_apply' _ _ _ h] using continuous_const⟩

theorem cubeTorus_surjective (s : ℕ) : Surjective (cubeTorus s) := by
  intro w
  have h : ∀ j, ∃ a : I, ((a : ℝ) : AddCircle (1 : ℝ)) = w j := fun j => by
    have hw : w j ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc 0 (0 + 1) := by
      rw [AddCircle.coe_image_Icc_eq]
      trivial
    obtain ⟨a, ha, e⟩ := hw
    rw [zero_add] at ha
    exact ⟨⟨a, ha⟩, e⟩
  choose t ht using h
  exact ⟨t, funext ht⟩

theorem eq_or_endpoints_of_coe_eq {a b : I}
    (h : ((a : ℝ) : AddCircle (1 : ℝ)) = ((b : ℝ) : AddCircle (1 : ℝ))) :
    a = b ∨ (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) := by
  have h' : (((a : ℝ) - b : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 h'
  rw [zsmul_one] at hk
  have ha₀ := a.2.1
  have ha₁ := a.2.2
  have hb₀ := b.2.1
  have hb₁ := b.2.2
  have h₁ : -1 ≤ k := by exact_mod_cast (show (-1 : ℝ) ≤ k by linarith)
  have h₂ : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 by linarith)
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · push_cast at hk
    exact Or.inr ⟨Or.inl (Subtype.ext (show (a : ℝ) = 0 by linarith)),
      Or.inr (Subtype.ext (show (b : ℝ) = 1 by linarith))⟩
  · push_cast at hk
    exact Or.inl (Subtype.ext (by linarith))
  · push_cast at hk
    exact Or.inr ⟨Or.inr (Subtype.ext (show (a : ℝ) = 1 by linarith)),
      Or.inl (Subtype.ext (show (b : ℝ) = 0 by linarith))⟩

theorem eq_or_boundary_of_cubeTorus_eq {s : ℕ} {t u : Fin s → I}
    (h : cubeTorus s t = cubeTorus s u) :
    t = u ∨ t ∈ Cube.boundary (Fin s) ∧ u ∈ Cube.boundary (Fin s) := by
  by_cases e : t = u
  · exact Or.inl e
  obtain ⟨j, hj⟩ := Function.ne_iff.1 e
  have := (eq_or_endpoints_of_coe_eq (congrFun h j)).resolve_left hj
  exact Or.inr ⟨⟨j, this.1⟩, ⟨j, this.2⟩⟩

theorem exists_torus_descent {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] {s : ℕ}
    {x : X} (F : C(Y × (Fin s → I), X)) (hF : ∀ y, ∀ t ∈ Cube.boundary (Fin s), F (y, t) = x) :
    ∃ G : C(Y × Torus s, X), (∀ y t, G (y, cubeTorus s t) = F (y, t)) ∧
      ∀ y w, (∃ j, w j = 0) → G (y, w) = x := by
  let G : Y × Torus s → X := fun p => F (p.1, surjInv (cubeTorus_surjective s) p.2)
  have hG : ∀ y t, G (y, cubeTorus s t) = F (y, t) := fun y t => by
    rcases eq_or_boundary_of_cubeTorus_eq
      (surjInv_eq (cubeTorus_surjective s) (cubeTorus s t)) with h | ⟨h₁, h₂⟩
    · exact congrArg (fun v => F (y, v)) h
    · exact (hF y _ h₁).trans (hF y _ h₂).symm
  have q : IsQuotientMap (Prod.map (id : Y → Y) (cubeTorus s)) :=
    (isProperMap_id.prodMap (cubeTorus s).continuous.isProperMap).isClosedMap.isQuotientMap
      (continuous_id.prodMap (cubeTorus s).continuous)
      (surjective_id.prodMap (cubeTorus_surjective s))
  refine ⟨⟨G, q.continuous_iff.2 (F.continuous.congr fun p => (hG p.1 p.2).symm)⟩, hG, ?_⟩
  rintro y w ⟨j, hj⟩
  obtain ⟨t, rfl⟩ := cubeTorus_surjective s w
  have e : cubeTorus s (update t j 0) = cubeTorus s t := by
    funext i
    rcases eq_or_ne i j with rfl | h
    · rw [hj]
      change (((update t i 0 i : I) : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [update_self]
      rfl
    · change (((update t j 0 i : I) : ℝ) : AddCircle (1 : ℝ)) = ((t i : ℝ) : AddCircle (1 : ℝ))
      rw [update_of_ne h]
  exact (congrArg (fun v => G (y, v)) e.symm).trans
    ((hG _ _).trans (hF y _ ⟨j, Or.inl (update_self _ _ _)⟩))

theorem exists_circleShrink :
    ∃ θ : C(Icc (0 : ℝ) (1 / 4) × AddCircle (1 : ℝ), AddCircle (1 : ℝ)),
      (∀ (ε : Icc (0 : ℝ) (1 / 4)) w, (ε : ℝ) = 0 → θ (ε, w) = w) ∧
      ∀ (ε : Icc (0 : ℝ) (1 / 4)) (w : AddCircle (1 : ℝ)), ‖w‖ ≤ ε → θ (ε, w) = 0 := by
  have hd : ∀ ε : Icc (0 : ℝ) (1 / 4), (0 : ℝ) < 1 - 2 * ε := fun ε => by
    have := ε.2.2
    linarith
  let F : C(Icc (0 : ℝ) (1 / 4) × (Fin 1 → I), AddCircle (1 : ℝ)) :=
    ⟨fun p => ((projIcc (0 : ℝ) 1 zero_le_one
      (((p.2 0 : ℝ) - p.1) / (1 - 2 * p.1)) : ℝ) : AddCircle (1 : ℝ)), by
      refine (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp
        (continuous_projIcc.comp (Continuous.div ?_ ?_ fun p => (hd p.1).ne')))
      · fun_prop
      · fun_prop⟩
  have low : ∀ (ε : Icc (0 : ℝ) (1 / 4)) (t : Fin 1 → I), (t 0 : ℝ) ≤ ε → F (ε, t) = 0 := by
    intro ε t h
    change ((projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (hd ε).le)]
    rfl
  have high : ∀ (ε : Icc (0 : ℝ) (1 / 4)) (t : Fin 1 → I), 1 - (t 0 : ℝ) ≤ ε →
      F (ε, t) = 0 := by
    intro ε t h
    change ((projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [projIcc_of_right_le _ ((one_le_div (hd ε)).2 (by linarith))]
    exact AddCircle.coe_period 1
  obtain ⟨G, hG, -⟩ := exists_torus_descent F (x := 0) fun ε t ht => by
    obtain ⟨j, hj⟩ := ht
    rw [Subsingleton.elim j 0] at hj
    rcases hj with hj | hj
    · refine low ε t ?_
      rw [hj]
      exact ε.2.1
    · refine high ε t ?_
      rw [hj, Icc.coe_one, sub_self]
      exact ε.2.1
  have rep : ∀ w : AddCircle (1 : ℝ), ∃ a : I, cubeTorus 1 (fun _ => a) = fun _ => w := by
    intro w
    obtain ⟨t, ht⟩ := cubeTorus_surjective 1 fun _ => w
    refine ⟨t 0, Eq.trans (congrArg (cubeTorus 1) (funext fun i => ?_)) ht⟩
    rw [Subsingleton.elim i 0]
  refine ⟨⟨fun p => G (p.1, fun _ => p.2), G.continuous.comp
    (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))⟩, ?_, ?_⟩
  · intro ε w hε
    obtain ⟨a, ha⟩ := rep w
    change G (ε, fun _ => w) = w
    rw [← ha, hG]
    change ((projIcc (0 : ℝ) 1 zero_le_one (((a : ℝ) - ε) / (1 - 2 * ε)) : ℝ) :
      AddCircle (1 : ℝ)) = w
    rw [hε, sub_zero, mul_zero, sub_zero, div_one, projIcc_val]
    exact congrFun ha 0
  · intro ε w hw
    obtain ⟨a, ha⟩ := rep w
    change G (ε, fun _ => w) = 0
    rw [← ha, hG]
    have e : ((a : ℝ) : AddCircle (1 : ℝ)) = w := congrFun ha 0
    rcases a.2.2.eq_or_lt with h1 | h1
    · refine high ε _ ?_
      rw [h1, sub_self]
      exact ε.2.1
    rw [← e, UnitAddCircle.norm_eq, abs_sub_round_eq_min,
      Int.fract_eq_self.2 ⟨a.2.1, h1⟩, min_le_iff] at hw
    exact hw.elim (low ε fun _ => a) (high ε fun _ => a)

theorem isClosed_torusFace {n : ℕ} (S : Finset (Fin n)) :
    IsClosed {z : Torus n | ∀ i ∉ S, z i = 0} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

theorem isClosed_torusSkeleton (n r : ℕ) : IsClosed (torusSkeleton n r) := by
  have e : torusSkeleton n r =
      ⋃ S : {S : Finset (Fin n) // S.card ≤ r}, {z | ∀ i ∉ S.1, z i = 0} := by
    ext z
    simp [torusSkeleton]
  rw [e]
  exact isClosed_iUnion_of_finite fun S => isClosed_torusFace _

theorem exists_homotopy_extension_torusSkeleton {n r : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Torus n, Y)) (H : I × Torus n → Y)
    (hH : ContinuousOn H (univ ×ˢ torusSkeleton n r))
    (h0 : ∀ z ∈ torusSkeleton n r, H (0, z) = g z) :
    ∃ G : C(I × Torus n, Y), (∀ z, G (0, z) = g z) ∧
      ∀ t, ∀ z ∈ torusSkeleton n r, G (t, z) = H (t, z) := by
  obtain ⟨θ, θzero, θnear⟩ := exists_circleShrink
  have hA := isClosed_torusSkeleton n r
  have ne : (torusSkeleton n r).Nonempty := ⟨0, ∅, Nat.zero_le _, fun _ _ => rfl⟩
  let d : Torus n → ℝ := fun z => infDist z (torusSkeleton n r)
  have dc : Continuous d := continuous_infDist_pt _
  have d0 : ∀ z, 0 ≤ d z := fun _ => infDist_nonneg
  let ε : I × Torus n → Icc (0 : ℝ) (1 / 4) := fun p =>
    ⟨min (p.1 : ℝ) (min (d p.2) (1 / 4)),
      le_min p.1.2.1 (le_min (d0 _) (by norm_num)), (min_le_right _ _).trans (min_le_right _ _)⟩
  have εc : Continuous ε := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).min
      ((dc.comp continuous_snd).min continuous_const)) _
  let h : I × Torus n → Torus n := fun p i => θ (ε p, p.2 i)
  have hc : Continuous h := continuous_pi fun i =>
    θ.continuous.comp (εc.prodMk ((continuous_apply i).comp continuous_snd))
  let τ : I × Torus n → I := fun p =>
    projIcc 0 1 zero_le_one ((p.1 : ℝ) - min (4 * d p.2) 1)
  have τc : Continuous τ := continuous_projIcc.comp
    ((continuous_subtype_val.comp continuous_fst).sub
      ((continuous_const.mul (dc.comp continuous_snd)).min continuous_const))
  let Φ : I × Torus n → Y := fun p => if p.1 = 0 then g p.2 else H p
  have Φc : ContinuousOn Φ ({p | p.1 = 0} ∪ univ ×ˢ torusSkeleton n r) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq continuous_fst continuous_const)
      (isClosed_univ.prod hA)
    · exact (g.continuous.comp continuous_snd).continuousOn.congr fun p hp => ite_eq_left hp
    · refine hH.congr fun p hp => ?_
      by_cases e : p.1 = 0
      · have ep : p = (0, p.2) := Prod.ext e rfl
        refine (ite_eq_left e).trans ?_
        rw [← h0 p.2 hp.2, ← ep]
      · exact ite_eq_right e
  have mem : ∀ p, (τ p, h p) ∈ {p : I × Torus n | p.1 = 0} ∪ univ ×ˢ torusSkeleton n r := by
    intro p
    by_cases e : τ p = 0
    · exact Or.inl e
    refine Or.inr ⟨mem_univ _, ?_⟩
    have pos : min (4 * d p.2) 1 < p.1 := by
      by_contra c
      exact e (projIcc_of_le_left _ (by linarith))
    have small : 4 * d p.2 < 1 := by
      by_contra c
      rw [min_eq_right (not_lt.1 c)] at pos
      exact absurd p.1.2.2 (not_le.2 pos)
    rw [min_eq_left small.le] at pos
    have eε : (ε p : ℝ) = d p.2 := by
      change min (p.1 : ℝ) (min (d p.2) (1 / 4)) = d p.2
      rw [min_eq_left (show d p.2 ≤ 1 / 4 by linarith),
        min_eq_right (show d p.2 ≤ p.1 by linarith [d0 p.2])]
    obtain ⟨w, ⟨S, hS, hw⟩, hd⟩ := hA.isCompact.exists_infDist_eq_dist ne p.2
    refine ⟨S, hS, fun i hi => θnear _ _ ?_⟩
    rw [eε, show d p.2 = dist p.2 w from hd, ← dist_zero_right, ← hw i hi]
    exact dist_le_pi_dist _ _ _
  refine ⟨⟨fun p => Φ (τ p, h p), Φc.comp_continuous (τc.prodMk hc) mem⟩, ?_, ?_⟩
  · intro z
    have eτ : τ (0, z) = 0 := projIcc_of_le_left _ (by
      have : 0 ≤ min (4 * d z) 1 := le_min (by linarith [d0 z]) zero_le_one
      change (0 : ℝ) - min (4 * d z) 1 ≤ 0
      linarith)
    have eh : h (0, z) = z := funext fun i => θzero _ _
      (min_eq_left (le_min (d0 z) (by norm_num)))
    change Φ (τ (0, z), h (0, z)) = g z
    rw [eτ, eh]
    exact ite_eq_left rfl
  · intro t z hz
    have ez : d z = 0 := infDist_zero_of_mem hz
    have eτ : τ (t, z) = t := by
      change projIcc 0 1 zero_le_one ((t : ℝ) - min (4 * d z) 1) = t
      rw [ez, mul_zero, min_eq_left zero_le_one, sub_zero, projIcc_val]
    have eh : h (t, z) = z := funext fun i => θzero _ _ (by
      change min (t : ℝ) (min (d z) (1 / 4)) = 0
      rw [ez, min_eq_left (show (0 : ℝ) ≤ 1 / 4 by norm_num), min_eq_right t.2.1])
    change Φ (τ (t, z), h (t, z)) = H (t, z)
    rw [eτ, eh]
    by_cases e : t = 0
    · subst e
      exact (ite_eq_left rfl).trans (h0 z hz).symm
    · exact ite_eq_right e

def torusLoop {s : ℕ} {X : Type} [TopologicalSpace X] {x : X} (φ : C(Torus s, X))
    (hφ : ∀ w, (∃ j, w j = 0) → φ w = x) : Ω^ (Fin s) X x :=
  ⟨φ.comp (cubeTorus s), fun t ht => by
    obtain ⟨j, hj⟩ := ht
    refine hφ _ ⟨j, ?_⟩
    change ((t j : ℝ) : AddCircle (1 : ℝ)) = 0
    rcases hj with h | h
    · rw [h]
      rfl
    · rw [h]
      exact AddCircle.coe_period 1⟩

def loopClass {N X : Type} [TopologicalSpace X] {x : X} (p : Ω^ N X x) : HomotopyGroup N X x :=
  Quotient.mk _ p

def torusScale {s : ℕ} (J : Finset (Fin s)) (m : ℕ) : C(Torus s, Torus s) :=
  ⟨fun w i => if i ∈ J then m • w i else w i, continuous_pi fun i => by
    split
    · exact (continuous_nsmul m).comp (continuous_apply i)
    · exact continuous_apply i⟩

theorem torusScale_vanishes {s : ℕ} {X : Type} [TopologicalSpace X] {x : X} {φ : C(Torus s, X)}
    (hφ : ∀ w, (∃ j, w j = 0) → φ w = x) (J : Finset (Fin s)) (m : ℕ) :
    ∀ w, (∃ j, w j = 0) → φ.comp (torusScale J m) w = x := by
  rintro w ⟨j, hj⟩
  refine hφ _ ⟨j, ?_⟩
  change (if j ∈ J then m • w j else w j) = 0
  rw [hj, nsmul_zero, ite_self]

theorem class_torusLoop_scale_singleton {s : ℕ} {X : Type} [TopologicalSpace X] {x : X}
    (φ : C(Torus (s + 1), X)) (hφ : ∀ w, (∃ j, w j = 0) → φ w = x) (j : Fin (s + 1)) (m : ℕ) :
    loopClass (torusLoop (φ.comp (torusScale {j} m)) (torusScale_vanishes hφ {j} m)) =
      loopClass (torusLoop φ hφ) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, HomotopyGroup.one_def]
    refine congrArg loopClass (GenLoop.ext _ _ fun t => hφ _ ⟨j, ?_⟩)
    change (if j ∈ ({j} : Finset (Fin (s + 1))) then 0 • cubeTorus (s + 1) t j
      else cubeTorus (s + 1) t j) = 0
    rw [ite_eq_left (Finset.mem_singleton_self j), zero_nsmul]
  | succ m ih =>
    let P := torusLoop (φ.comp (torusScale {j} (m + 1))) (torusScale_vanishes hφ {j} (m + 1))
    let B := torusLoop (φ.comp (torusScale {j} m)) (torusScale_vanishes hφ {j} m)
    let A := torusLoop φ hφ
    have hm : (0 : ℝ) < m + 1 := by positivity
    let ρ : I → ℝ := fun a => if (a : ℝ) ≤ 1 / 2 then 2 * a / (m + 1)
      else 1 / (m + 1) + (2 * a - 1) * m / (m + 1)
    have ρc : Continuous ρ := by
      refine continuous_if_le continuous_subtype_val continuous_const
        (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
        fun a ha => ?_
      rw [ha]
      ring
    have ρ0 : ρ 0 = 0 := by
      change (if (0 : ℝ) ≤ 1 / 2 then 2 * (0 : ℝ) / (m + 1)
        else 1 / (m + 1) + (2 * 0 - 1) * m / (m + 1)) = 0
      rw [ite_eq_left (by norm_num), mul_zero, zero_div]
    have ρ1 : ρ 1 = 1 := by
      change (if (1 : ℝ) ≤ 1 / 2 then 2 * (1 : ℝ) / (m + 1)
        else 1 / (m + 1) + (2 * 1 - 1) * m / (m + 1)) = 1
      rw [ite_eq_right (by norm_num)]
      field_simp
      ring
    have ρmem : ∀ a, ρ a ∈ Icc (0 : ℝ) 1 := by
      intro a
      have a0 := a.2.1
      have a1 := a.2.2
      have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      simp only [ρ]
      split_ifs with h
      · exact ⟨by positivity, (div_le_one hm).2 (by linarith)⟩
      · have h' : (0 : ℝ) ≤ 2 * a - 1 := by linarith
        refine ⟨by positivity, ?_⟩
        rw [← add_div, div_le_one hm]
        nlinarith
    let r : I × I → I := fun p =>
      projIcc 0 1 zero_le_one ((1 - (p.1 : ℝ)) * p.2 + p.1 * ρ p.2)
    have rc : Continuous r := continuous_projIcc.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).mul (ρc.comp continuous_snd)))
    have r0 : ∀ a, r (0, a) = a := fun a => by
      change projIcc 0 1 zero_le_one ((1 - (0 : ℝ)) * a + 0 * ρ a) = a
      rw [sub_zero, one_mul, zero_mul, add_zero, projIcc_val]
    have r1 : ∀ a, r (1, a) = ⟨ρ a, ρmem a⟩ := fun a => by
      change projIcc 0 1 zero_le_one ((1 - (1 : ℝ)) * a + 1 * ρ a) = _
      rw [sub_self, zero_mul, zero_add, one_mul, projIcc_of_mem _ (ρmem a)]
    have rend : ∀ (u a : I), a = 0 ∨ a = 1 → r (u, a) = a := by
      rintro u a (rfl | rfl)
      · change projIcc 0 1 zero_le_one ((1 - (u : ℝ)) * 0 + u * ρ 0) = 0
        rw [ρ0, mul_zero, mul_zero, add_zero]
        exact projIcc_left _
      · change projIcc 0 1 zero_le_one ((1 - (u : ℝ)) * 1 + u * ρ 1) = 1
        simp only [ρ1, mul_one, sub_add_cancel]
        exact projIcc_right _
    have step : GenLoop.Homotopic P (GenLoop.transAt j A B) := by
      refine ⟨{
        toFun := fun w => P (update w.2 j (r (w.1, w.2 j)))
        continuous_toFun := P.1.continuous.comp (continuous_snd.update j
          (rc.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))))
        map_zero_left := fun t => ?_
        map_one_left := fun t => ?_
        prop' := fun u t ht => ?_ }⟩
      · change P (update t j (r (0, t j))) = P t
        rw [r0, update_eq_self]
      · change P (update t j (r (1, t j))) =
          if (t j : ℝ) ≤ 1 / 2 then A (update t j (projIcc 0 1 zero_le_one (2 * t j)))
          else B (update t j (projIcc 0 1 zero_le_one (2 * t j - 1)))
        rw [r1]
        have t0 := (t j).2.1
        have t1 := (t j).2.2
        split_ifs with h
        · refine congrArg φ (funext fun i => ?_)
          change (if i ∈ ({j} : Finset (Fin (s + 1))) then
              (m + 1) • cubeTorus (s + 1) (update t j ⟨ρ (t j), ρmem _⟩) i
              else cubeTorus (s + 1) (update t j ⟨ρ (t j), ρmem _⟩) i) =
            cubeTorus (s + 1) (update t j (projIcc 0 1 zero_le_one (2 * t j))) i
          rcases eq_or_ne i j with rfl | hi
          · rw [ite_eq_left (Finset.mem_singleton_self i)]
            change (m + 1) • (((update t i ⟨ρ (t i), ρmem _⟩ i : I) : ℝ) : AddCircle (1 : ℝ)) =
              (((update t i (projIcc 0 1 zero_le_one (2 * t i)) i : I) : ℝ) : AddCircle (1 : ℝ))
            rw [update_self, update_self,
              projIcc_of_mem _ (⟨by linarith, by linarith⟩ : 2 * (t i : ℝ) ∈ Icc (0 : ℝ) 1),
              ← AddCircle.coe_nsmul]
            refine congrArg (fun v : ℝ => (v : AddCircle (1 : ℝ))) ?_
            change (m + 1) • ρ (t i) = 2 * (t i : ℝ)
            simp only [ρ, ite_eq_left h, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            field_simp
          · rw [ite_eq_right (Finset.notMem_singleton.2 hi)]
            change (((update t j _ i : I) : ℝ) : AddCircle (1 : ℝ)) =
              (((update t j _ i : I) : ℝ) : AddCircle (1 : ℝ))
            rw [update_of_ne hi, update_of_ne hi]
        · refine congrArg φ (funext fun i => ?_)
          change (if i ∈ ({j} : Finset (Fin (s + 1))) then
              (m + 1) • cubeTorus (s + 1) (update t j ⟨ρ (t j), ρmem _⟩) i
              else cubeTorus (s + 1) (update t j ⟨ρ (t j), ρmem _⟩) i) =
            (if i ∈ ({j} : Finset (Fin (s + 1))) then
              m • cubeTorus (s + 1) (update t j (projIcc 0 1 zero_le_one (2 * t j - 1))) i
              else cubeTorus (s + 1) (update t j (projIcc 0 1 zero_le_one (2 * t j - 1))) i)
          rcases eq_or_ne i j with rfl | hi
          · rw [ite_eq_left (Finset.mem_singleton_self i), ite_eq_left (Finset.mem_singleton_self i)]
            change (m + 1) • (((update t i ⟨ρ (t i), ρmem _⟩ i : I) : ℝ) : AddCircle (1 : ℝ)) =
              m • (((update t i (projIcc 0 1 zero_le_one (2 * t i - 1)) i : I) : ℝ) :
                AddCircle (1 : ℝ))
            rw [update_self, update_self,
              projIcc_of_mem _ (⟨by linarith, by linarith⟩ :
                2 * (t i : ℝ) - 1 ∈ Icc (0 : ℝ) 1),
              ← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul]
            have e : (m + 1) • ρ (t i) = 1 + m • (2 * (t i : ℝ) - 1) := by
              simp only [ρ, ite_eq_right h, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
              field_simp
            change (((m + 1) • ρ (t i) : ℝ) : AddCircle (1 : ℝ)) =
              ((m • (2 * (t i : ℝ) - 1) : ℝ) : AddCircle (1 : ℝ))
            rw [e, AddCircle.coe_add, AddCircle.coe_period, zero_add]
          · rw [ite_eq_right (Finset.notMem_singleton.2 hi), ite_eq_right (Finset.notMem_singleton.2 hi)]
            change (((update t j _ i : I) : ℝ) : AddCircle (1 : ℝ)) =
              (((update t j _ i : I) : ℝ) : AddCircle (1 : ℝ))
            rw [update_of_ne hi, update_of_ne hi]
      · change P (update t j (r (u, t j))) = P t
        obtain ⟨k, hk⟩ := ht
        have hP : ∀ v : Fin (s + 1) → I, v k = t k → P v = x := fun v hv =>
          P.2 v ⟨k, by rw [hv]; exact hk⟩
        rw [hP t rfl]
        refine hP _ ?_
        rcases eq_or_ne k j with rfl | h
        · rw [update_self, rend u _ hk]
        · rw [update_of_ne h]
    calc loopClass P = loopClass (GenLoop.transAt j A B) := Quotient.sound step
      _ = loopClass B * loopClass A := HomotopyGroup.mul_spec.symm
      _ = (loopClass A) ^ (m + 1) := by rw [ih, pow_succ]

theorem class_torusLoop_scale {s : ℕ} {X : Type} [TopologicalSpace X] {x : X}
    (φ : C(Torus (s + 1), X)) (hφ : ∀ w, (∃ j, w j = 0) → φ w = x) (J : Finset (Fin (s + 1)))
    (m : ℕ) :
    loopClass (torusLoop (φ.comp (torusScale J m)) (torusScale_vanishes hφ J m)) =
      loopClass (torusLoop φ hφ) ^ (m ^ J.card) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero, pow_one]
    refine congrArg loopClass (GenLoop.ext _ _ fun t => congrArg φ (funext fun i => ?_))
    change (if i ∈ (∅ : Finset (Fin (s + 1))) then m • cubeTorus (s + 1) t i
      else cubeTorus (s + 1) t i) = cubeTorus (s + 1) t i
    simp only [Finset.notMem_empty, ite_false]
  | insert j J hj ih =>
    have e : torusLoop (φ.comp (torusScale (insert j J) m))
          (torusScale_vanishes hφ (insert j J) m) =
        torusLoop ((φ.comp (torusScale J m)).comp (torusScale {j} m))
          (torusScale_vanishes (torusScale_vanishes hφ J m) {j} m) := by
      refine GenLoop.ext _ _ fun t => congrArg φ (funext fun i => ?_)
      change (if i ∈ insert j J then m • cubeTorus (s + 1) t i else cubeTorus (s + 1) t i) =
        if i ∈ J then m • (if i ∈ ({j} : Finset (Fin (s + 1))) then m • cubeTorus (s + 1) t i
          else cubeTorus (s + 1) t i)
        else if i ∈ ({j} : Finset (Fin (s + 1))) then m • cubeTorus (s + 1) t i
          else cubeTorus (s + 1) t i
      rcases eq_or_ne i j with rfl | hi
      · rw [ite_eq_left (Finset.mem_insert_self i J), ite_eq_right hj,
          ite_eq_left (Finset.mem_singleton_self i)]
      · simp only [Finset.mem_insert, Finset.mem_singleton, hi, false_or, ite_false]
    rw [e, class_torusLoop_scale_singleton (φ.comp (torusScale J m)) (torusScale_vanishes hφ J m), ih, ← pow_mul, Finset.card_insert_of_notMem hj,
      pow_succ]

theorem torusExtend_mem_torusSkeleton {s n : ℕ} (e : Fin (s + 1) ↪ Fin n) {w : Torus (s + 1)}
    (h : ∃ j, w j = 0) : torusExtend e w ∈ torusSkeleton n s := by
  obtain ⟨j, hj⟩ := h
  refine ⟨(Finset.univ.erase j).map e, by simp, fun i hi => ?_⟩
  change Function.extend e w 0 i = 0
  by_cases h : ∃ k, e k = i
  · obtain ⟨k, rfl⟩ := h
    rw [e.injective.extend_apply]
    rcases eq_or_ne k j with rfl | hk
    · exact hj
    · exact (hi (Finset.mem_map_of_mem e
        (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩))).elim
  · exact Function.extend_apply' _ _ _ h

theorem exists_torus_compression {n s : ℕ} {X : Type} [TopologicalSpace X] {x : X}
    (hs : s + 1 ≤ n) (g : C(Torus n, X)) (hg : ∀ z ∈ torusSkeleton n s, g z = x)
    (htors : ∀ (e : Fin (s + 1) ↪ Fin n) (a : Ω^ (Fin (s + 1)) X x),
      (∀ t, a t = g (torusExtend e (cubeTorus (s + 1) t))) →
        IsOfFinOrder (loopClass a)) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ g' : C(Torus n, X), g'.Homotopic (g.comp (torusNsmul n m)) ∧
      ∀ z ∈ torusSkeleton n (s + 1), g' z = x := by
  let ι := {S : Finset (Fin n) // S.card = s + 1}
  let e : ι → (Fin (s + 1) ↪ Fin n) := fun S => (S.1.orderEmbOfFin S.2).toEmbedding
  have erange : ∀ S : ι, range (e S) = (S.1 : Set (Fin n)) := fun S =>
    S.1.range_orderEmbOfFin S.2
  have hφ : ∀ (S : ι) w, (∃ j, w j = 0) → g.comp (torusExtend (e S)) w = x := fun S w hw =>
    hg _ (torusExtend_mem_torusSkeleton (e S) hw)
  let a : ι → Ω^ (Fin (s + 1)) X x := fun S => torusLoop _ (hφ S)
  have ha : ∀ S, IsOfFinOrder (loopClass (a S)) := fun S =>
    htors (e S) (a S) fun _ => rfl
  let m := ∏ S : ι, orderOf (loopClass (a S))
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun S _ => (ha S).orderOf_pos.ne'
  refine ⟨m, hm, ?_⟩
  have hK : ∀ S : ι, GenLoop.Homotopic
      (torusLoop ((g.comp (torusExtend (e S))).comp (torusScale Finset.univ m))
        (torusScale_vanishes (hφ S) Finset.univ m)) GenLoop.const := fun S => by
    refine Quotient.exact (s := GenLoop.Homotopic.setoid _ _) ?_
    change loopClass _ = (loopClass GenLoop.const : HomotopyGroup (Fin (s + 1)) X x)
    rw [show (loopClass GenLoop.const : HomotopyGroup (Fin (s + 1)) X x) = 1 from
      HomotopyGroup.one_def.symm,
      class_torusLoop_scale (g.comp (torusExtend (e S))) (hφ S), Finset.card_univ, Fintype.card_fin]
    exact orderOf_dvd_iff_pow_eq_one.1
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ S)).trans (dvd_pow_self _ (Nat.succ_ne_zero s)))
  let K := fun S => Classical.choice (hK S)
  have desc : ∀ S : ι, ∃ G : C(I × Torus (s + 1), X),
      (∀ t y, G (t, cubeTorus (s + 1) y) = K S (t, y)) ∧ ∀ t w, (∃ j, w j = 0) → G (t, w) = x :=
    fun S => exists_torus_descent (K S).toContinuousMap fun t y hy =>
      ((K S).eq_fst t hy).trans ((torusLoop _ (torusScale_vanishes (hφ S) Finset.univ m)).2 y hy)
  choose G hG hG0 using desc
  let F : I × Torus n → X := fun p =>
    if h : ∃ S : ι, ∀ i ∉ S.1, p.2 i = 0 then
      G h.choose (p.1, fun j => p.2 (e h.choose j)) else x
  have out : ∀ A B : ι, A ≠ B → ∃ j, e A j ∉ B.1 := by
    intro A B hAB
    have : ¬ A.1 ⊆ B.1 := fun h =>
      hAB (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [A.2, B.2])))
    obtain ⟨i, hiA, hiB⟩ := Finset.not_subset.1 this
    have : i ∈ range (e A) := by
      rw [erange]
      exact hiA
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, hiB⟩
  have hF : ∀ (S : ι) (t : I) (z : Torus n), (∀ i ∉ S.1, z i = 0) →
      F (t, z) = G S (t, fun j => z (e S j)) := by
    intro S t z hz
    have h : ∃ S : ι, ∀ i ∉ S.1, z i = 0 := ⟨S, hz⟩
    refine (dite_eq_left h).trans ?_
    have hT := h.choose_spec
    generalize h.choose = T at hT ⊢
    rcases eq_or_ne T S with rfl | hne
    · rfl
    obtain ⟨j, hj⟩ := out T S hne
    obtain ⟨k, hk⟩ := out S T hne.symm
    exact (hG0 T t _ ⟨j, hz _ hj⟩).trans (hG0 S t _ ⟨k, hT _ hk⟩).symm
  have cover : torusSkeleton n (s + 1) = ⋃ S : ι, {z | ∀ i ∉ S.1, z i = 0} := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨A, hA, hz⟩
      obtain ⟨B, hAB, hB⟩ := Finset.exists_superset_card_eq (s := A) (n := s + 1) hA
        (by rwa [Fintype.card_fin])
      exact ⟨⟨B, hB⟩, fun i hi => hz i fun h => hi (hAB h)⟩
    · rintro ⟨S, hz⟩
      exact ⟨S.1, S.2.le, hz⟩
  have Fc : ContinuousOn F (univ ×ˢ torusSkeleton n (s + 1)) := by
    rw [cover, prod_iUnion]
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun S => isClosed_univ.prod (isClosed_torusFace _)) fun S => ?_
    refine Continuous.continuousOn ?_ |>.congr fun p hp => hF S p.1 p.2 hp.2
    exact (G S).continuous.comp (continuous_fst.prodMk
      (continuous_pi fun j => (continuous_apply (e S j)).comp continuous_snd))
  have F0 : ∀ z ∈ torusSkeleton n (s + 1), F (0, z) = g.comp (torusNsmul n m) z := by
    intro z hz
    rw [cover, mem_iUnion] at hz
    obtain ⟨S, hz⟩ := hz
    obtain ⟨y, hy⟩ := cubeTorus_surjective (s + 1) fun j => z (e S j)
    rw [hF S 0 z hz, ← hy, hG, (K S).apply_zero]
    refine congrArg g (funext fun i => ?_)
    change Function.extend (e S) (torusScale Finset.univ m (cubeTorus (s + 1) y)) 0 i = m • z i
    by_cases h : ∃ j, e S j = i
    · obtain ⟨j, rfl⟩ := h
      rw [(e S).injective.extend_apply]
      change (if j ∈ Finset.univ then m • cubeTorus (s + 1) y j else cubeTorus (s + 1) y j) = _
      rw [ite_eq_left (Finset.mem_univ j), hy]
    · rw [Function.extend_apply' _ _ _ h]
      have hi : i ∉ S.1 := fun hi => by
        have : i ∈ range (e S) := by
          rw [erange]
          exact hi
        exact h this
      rw [hz i hi, nsmul_zero]
      rfl
  have F1 : ∀ z ∈ torusSkeleton n (s + 1), F (1, z) = x := by
    intro z hz
    rw [cover, mem_iUnion] at hz
    obtain ⟨S, hz⟩ := hz
    obtain ⟨y, hy⟩ := cubeTorus_surjective (s + 1) fun j => z (e S j)
    rw [hF S 1 z hz, ← hy, hG, (K S).apply_one]
    rfl
  obtain ⟨H, H0, H1⟩ := exists_homotopy_extension_torusSkeleton
    (g.comp (torusNsmul n m)) F Fc F0
  let g' : C(Torus n, X) := ⟨fun z => H (1, z),
    H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have path : (g.comp (torusNsmul n m)).Homotopic g' :=
    ⟨{ toContinuousMap := H
       map_zero_left := H0
       map_one_left := fun _ => rfl }⟩
  exact ⟨g', path.symm, fun z hz => (H1 1 z hz).trans (F1 z hz)⟩

theorem exists_nsmul_nullhomotopic {n : ℕ} {X : Type} [TopologicalSpace X] (f : C(Torus n, X))
    (htors : ∀ (s : ℕ) (e : Fin (s + 1) ↪ Fin n) (l : ℕ), l ≠ 0 → ∀ g : C(Torus n, X),
      g.Homotopic (f.comp (torusNsmul n l)) → (∀ z ∈ torusSkeleton n s, g z = f 0) →
      ∀ a : Ω^ (Fin (s + 1)) X (f 0),
        (∀ t, a t = g (torusExtend e (cubeTorus (s + 1) t))) →
          IsOfFinOrder (loopClass a)) :
    ∃ l : ℕ, l ≠ 0 ∧ (f.comp (torusNsmul n l)).Nullhomotopic := by
  have main : ∀ r ≤ n, ∃ l : ℕ, l ≠ 0 ∧ ∃ g : C(Torus n, X),
      g.Homotopic (f.comp (torusNsmul n l)) ∧ ∀ z ∈ torusSkeleton n r, g z = f 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨1, one_ne_zero, f, ?_, ?_⟩
      · have e : f.comp (torusNsmul n 1) = f :=
          ContinuousMap.ext fun z => congrArg f (one_nsmul z)
        rw [e]
      · rintro z ⟨S, hS, hz⟩
        have e : z = 0 := funext fun i => hz i (by
          rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS)]
          exact Finset.notMem_empty i)
        rw [e]
    | succ r ih =>
      intro hr
      obtain ⟨l, hl, g, hgf, hg⟩ := ih (by omega)
      obtain ⟨m, hm, g', hg'g, hg'⟩ :=
        exists_torus_compression hr g hg fun e a ha => htors r e l hl g hgf hg a ha
      refine ⟨l * m, mul_ne_zero hl hm, g', ?_, hg'⟩
      have e : f.comp (torusNsmul n (l * m)) =
          (f.comp (torusNsmul n l)).comp (torusNsmul n m) :=
        ContinuousMap.ext fun z => congrArg f (mul_smul l m z)
      rw [e]
      exact hg'g.trans (hgf.comp (ContinuousMap.Homotopic.refl _))
  obtain ⟨l, hl, g, hg, h⟩ := main n le_rfl
  refine ⟨l, hl, f 0, hg.symm.trans ?_⟩
  have e : g = ContinuousMap.const _ (f 0) := ContinuousMap.ext fun z =>
    h z ⟨Finset.univ, by simp, fun i hi => (hi (Finset.mem_univ i)).elim⟩
  rw [e]

end Novikov.WallSurgery.Tori
