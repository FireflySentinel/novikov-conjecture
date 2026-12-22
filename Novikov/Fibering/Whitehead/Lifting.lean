module

public import Novikov.SerreClass.PathFibration
public import OAI.Topology.HomologySphere.NeighborhoodExtension

@[expose] public section

noncomputable section

open Set Function Topology ContinuousMap
open scoped unitInterval

namespace Novikov.Fibering.Whitehead

open Novikov.Serre OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
  OAI.Topology.HomologySphere

section Append

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

def appendPath (α β : I → Y) (ℓ : ℝ) (t : I) : Y :=
  if (t : ℝ) * (1 + ℓ) ≤ 1 then α (projIcc 0 1 zero_le_one ((t : ℝ) * (1 + ℓ)))
  else β (projIcc 0 1 zero_le_one ((t : ℝ) * (1 + ℓ) - 1))

theorem continuous_appendPath (α β : Z × I → Y) (ℓ : Z → ℝ) (hα : Continuous α)
    (hβ : Continuous β) (hℓ : Continuous ℓ) (h : ∀ z, α (z, 1) = β (z, 0)) :
    Continuous fun q : Z × I =>
      appendPath (fun t => α (q.1, t)) (fun t => β (q.1, t)) (ℓ q.1) q.2 := by
  have m : Continuous fun q : Z × I => (q.2 : ℝ) * (1 + ℓ q.1) :=
    (continuous_subtype_val.comp continuous_snd).mul
      (continuous_const.add (hℓ.comp continuous_fst))
  refine Continuous.if_le (hα.comp (continuous_fst.prodMk (continuous_projIcc.comp m)))
    (hβ.comp (continuous_fst.prodMk (continuous_projIcc.comp (m.sub continuous_const))))
    m continuous_const fun q hq => ?_
  rw [hq, sub_self, projIcc_right, projIcc_left]
  exact h q.1

omit [TopologicalSpace Y] in
theorem appendPath_apply_zero (α β : I → Y) (ℓ : ℝ) : appendPath α β ℓ 0 = α 0 := by
  unfold appendPath
  rw [ite_eq_left (by simp), Set.Icc.coe_zero, zero_mul, projIcc_left]
  rfl

omit [TopologicalSpace Y] in
theorem appendPath_apply_one (α β : I → Y) (h : α 1 = β 0) (ℓ : I) :
    appendPath α β ℓ 1 = β ℓ := by
  unfold appendPath
  rw [Set.Icc.coe_one, one_mul, add_sub_cancel_left, projIcc_val]
  split_ifs with hl
  · have e : (ℓ : ℝ) = 0 := le_antisymm (by linarith) ℓ.2.1
    have e' : ℓ = 0 := Subtype.ext e
    rw [e, add_zero, projIcc_right, e']
    exact h
  · rfl

omit [TopologicalSpace Y] in
theorem appendPath_zero (α β : I → Y) : appendPath α β 0 = α := by
  funext t
  unfold appendPath
  rw [add_zero, mul_one, ite_eq_left t.2.2, projIcc_val]

end Append

section Cone

variable (m : ℕ)

def conePoint (s : SimplexBoundary.boundary m) (ρ : I) : Simplex m :=
  ⟨fun i => (1 - (ρ : ℝ)) * (1 / (m + 1)) + ρ * s.1 i, fun i => by
    have h1 : (0 : ℝ) ≤ 1 - ρ := by linarith [ρ.2.2]
    exact add_nonneg (mul_nonneg h1 (by positivity)) (mul_nonneg ρ.2.1 (s.1.2.1 i)), by
    have h : (∑ i, s.1.1 i) = 1 := s.1.2.2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, show (∑ i, (s.1 i : ℝ)) = 1 from h, nsmul_eq_mul]
    push_cast
    field_simp
    ring⟩

theorem continuous_conePoint :
    Continuous fun q : SimplexBoundary.boundary m × I => conePoint m q.1 q.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have r : Continuous fun q : SimplexBoundary.boundary m × I => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub r).mul continuous_const).add
    (r.mul ((continuous_apply i).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))))

theorem conePoint_one (s : SimplexBoundary.boundary m) : conePoint m s 1 = s.1 := by
  refine Subtype.ext (funext fun i => ?_)
  change (1 - ((1 : I) : ℝ)) * (1 / (m + 1)) + ((1 : I) : ℝ) * s.1.1 i = s.1.1 i
  rw [Set.Icc.coe_one]
  ring

theorem conePoint_zero (s s' : SimplexBoundary.boundary m) :
    conePoint m s 0 = conePoint m s' 0 := by
  refine Subtype.ext (funext fun i => ?_)
  change (1 - ((0 : I) : ℝ)) * (1 / (m + 1)) + ((0 : I) : ℝ) * s.1.1 i =
    (1 - ((0 : I) : ℝ)) * (1 / (m + 1)) + ((0 : I) : ℝ) * s'.1.1 i
  rw [Set.Icc.coe_zero, zero_mul, zero_mul]

theorem conePoint_inj {s s' : SimplexBoundary.boundary m} {ρ ρ' : I}
    (h : conePoint m s ρ = conePoint m s' ρ') : ρ = ρ' ∧ (ρ = 0 ∨ s = s') := by
  have c : ∀ i, (1 - (ρ : ℝ)) * (1 / (m + 1)) + ρ * s.1.1 i =
      (1 - (ρ' : ℝ)) * (1 / (m + 1)) + ρ' * s'.1.1 i := fun i =>
    congrFun (congrArg Subtype.val h) i
  have le : ∀ {s s' : SimplexBoundary.boundary m} {ρ ρ' : I},
      (∀ i, (1 - (ρ : ℝ)) * (1 / (m + 1)) + ρ * s.1.1 i =
        (1 - (ρ' : ℝ)) * (1 / (m + 1)) + ρ' * s'.1.1 i) → (ρ' : ℝ) ≤ ρ := by
    intro s s' ρ ρ' c
    obtain ⟨i, hi⟩ := s'.2
    have hi' : s'.1.1 i = 0 := hi
    have h1 := c i
    rw [hi', mul_zero, add_zero] at h1
    have h2 : 0 ≤ (ρ : ℝ) * s.1.1 i := mul_nonneg ρ.2.1 (s.1.2.1 i)
    have h3 : (0 : ℝ) < 1 / (m + 1) := by positivity
    have h4 : (1 - (ρ : ℝ)) * (1 / (m + 1)) ≤ (1 - (ρ' : ℝ)) * (1 / (m + 1)) := by linarith
    have := le_of_mul_le_mul_right h4 h3
    linarith
  have e : ρ = ρ' := Subtype.ext (le_antisymm (le fun i => (c i).symm) (le c))
  refine ⟨e, or_iff_not_imp_left.mpr fun h0 => ?_⟩
  have pos : (ρ : ℝ) ≠ 0 := fun z => h0 (Subtype.ext z)
  refine Subtype.ext (Subtype.ext (funext fun i => ?_))
  have := c i
  rw [← e] at this
  exact mul_left_cancel₀ pos (add_left_cancel this)

theorem surjective_conePoint (hm : 0 < m) :
    Surjective fun q : SimplexBoundary.boundary m × I => conePoint m q.1 q.2 := by
  intro z
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => z.1 i) Finset.univ_nonempty
  set μ := z.1 j with hμ
  have hsum : (∑ i, z.1 i) = 1 := z.2.2
  have pos : (0 : ℝ) < m + 1 := by positivity
  have μ0 : 0 ≤ μ := z.2.1 j
  have μle : ((m : ℝ) + 1) * μ ≤ 1 := by
    have : (∑ _i : Fin (m + 1), μ) ≤ ∑ i, z.1 i :=
      Finset.sum_le_sum fun i _ => hj i (Finset.mem_univ i)
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hsum, nsmul_eq_mul,
      Nat.cast_add_one] at this
  have r0 : 0 ≤ 1 - ((m : ℝ) + 1) * μ := by linarith
  have r1 : 1 - ((m : ℝ) + 1) * μ ≤ 1 := by
    have := mul_nonneg pos.le μ0
    linarith
  let ρ : I := ⟨1 - ((m : ℝ) + 1) * μ, r0, r1⟩
  by_cases h : 1 - ((m : ℝ) + 1) * μ = 0
  · have all : ∀ i, z.1 i = μ := by
      have tot : (∑ i, (z.1 i - μ)) = 0 := by
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add_one]
        exact h
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sub_nonneg.mpr (hj i (Finset.mem_univ i)))).mp tot i (Finset.mem_univ i)
      linarith
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    let v : Simplex (k + 1) := vertex 0
    have hv : v ∈ SimplexBoundary.boundary (k + 1) := by
      refine ⟨Fin.last (k + 1), ?_⟩
      change (Pi.single (0 : Fin (k + 2)) (1 : ℝ) : Fin (k + 2) → ℝ) (Fin.last (k + 1)) = 0
      exact Pi.single_eq_of_ne (Fin.last_pos.ne') _
    refine ⟨(⟨v, hv⟩, ρ), Subtype.ext (funext fun i => ?_)⟩
    change (1 - (1 - (((k + 1 : ℕ) : ℝ) + 1) * μ)) * (1 / (((k + 1 : ℕ) : ℝ) + 1)) +
      (1 - (((k + 1 : ℕ) : ℝ) + 1) * μ) * v.1 i = z.1 i
    rw [h, all i, zero_mul, add_zero, sub_zero, one_mul]
    have e : (((k + 1 : ℕ) : ℝ) + 1) * μ = 1 := by linarith
    exact (eq_one_div_of_mul_eq_one_right e).symm
  · have rpos : 0 < 1 - ((m : ℝ) + 1) * μ := lt_of_le_of_ne r0 (Ne.symm h)
    let s : Simplex m := ⟨fun i => (z.1 i - μ) / (1 - (m + 1) * μ), fun i =>
      div_nonneg (sub_nonneg.mpr (hj i (Finset.mem_univ i))) r0, by
      change (∑ i, (z.1 i - μ) / (1 - (m + 1) * μ)) = 1
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
      exact mul_inv_cancel₀ rpos.ne'⟩
    have hs : s ∈ SimplexBoundary.boundary m := ⟨j, by
      change (z.1 j - μ) / _ = 0
      rw [← hμ, sub_self, zero_div]⟩
    refine ⟨(⟨s, hs⟩, ρ), Subtype.ext (funext fun i => ?_)⟩
    change (1 - (1 - ((m : ℝ) + 1) * μ)) * (1 / (m + 1)) +
      (1 - ((m : ℝ) + 1) * μ) * ((z.1 i - μ) / (1 - (m + 1) * μ)) = z.1 i
    rw [mul_div_cancel₀ _ rpos.ne', sub_sub_cancel]
    field_simp
    ring

theorem isClosed_boundary : IsClosed (SimplexBoundary.boundary m) := by
  have e : SimplexBoundary.boundary m = ⋃ i : Fin (m + 1), {x : Simplex m | x.1 i = 0} := by
    ext x
    rw [mem_iUnion]
    rfl
  rw [e]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

end Cone

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (i : C(X, Y))

abbrev PathFibre (y : Y) := {w : MappingPathSpace i // pathEnd i w = y}

theorem exists_lift_simplex (m : ℕ)
    (null : ∀ (y : Y) (v : C(SimplexBoundary.boundary m, PathFibre i y)),
      ∃ z, v.Homotopic (ContinuousMap.const _ z))
    (sig : C(Simplex m, Y)) (g : C(SimplexBoundary.boundary m, MappingPathSpace i))
    (hg : ∀ s, pathEnd i (g s) = sig s.1) :
    ∃ G : C(Simplex m, MappingPathSpace i), (∀ z, pathEnd i (G z) = sig z) ∧
      ∀ s : SimplexBoundary.boundary m, G s.1 = g s := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (SimplexBoundary.boundary 0) :=
      ⟨fun s => by
        obtain ⟨j, hj⟩ := s.2
        have h : (∑ k, s.1.1 k) = 1 := s.1.2.2
        rw [Fin.fin_one_eq_zero j] at hj
        rw [Fin.sum_univ_one] at h
        exact zero_ne_one (hj.symm.trans h)⟩
    have : Subsingleton (Simplex 0) := by
      refine ⟨fun a b => Subtype.ext (funext fun k => ?_)⟩
      have ha : (∑ k, a.1 k) = 1 := a.2.2
      have hb : (∑ k, b.1 k) = 1 := b.2.2
      rw [Fin.sum_univ_one] at ha hb
      rw [Fin.fin_one_eq_zero k, ha, hb]
    let z₀ : Simplex 0 := vertex 0
    obtain ⟨w, -⟩ := null (sig z₀) ⟨fun s => isEmptyElim s,
      continuous_of_const fun s => isEmptyElim s⟩
    exact ⟨ContinuousMap.const _ w.1, fun z => w.2.trans (congrArg sig (Subsingleton.elim _ _)),
      fun s => isEmptyElim s⟩
  let κ := conePoint m
  have κc := continuous_conePoint m
  obtain ⟨c, hc⟩ : ∃ c : Simplex m, ∀ s, κ s 0 = c := by
    obtain ⟨q, -⟩ := surjective_conePoint m hm (vertex 0)
    exact ⟨κ q.1 0, fun s => conePoint_zero m s q.1⟩
  let lam : SimplexBoundary.boundary m × I → Y := fun q => sig (κ q.1 q.2)
  have lamc : Continuous lam := sig.continuous.comp κc
  have lam1 : ∀ s, lam (s, 1) = sig s.1 := fun s => congrArg sig (conePoint_one m s)
  have lam0 : ∀ s, lam (s, 0) = sig c := fun s => congrArg sig (hc s)
  let γ : SimplexBoundary.boundary m × I → Y := fun q => (g q.1).1.2 q.2
  have γc : Continuous γ := continuous_eval.comp
    (((continuous_snd.comp (continuous_subtype_val.comp
      (g.continuous.comp continuous_fst)))).prodMk continuous_snd)
  have γ0 : ∀ s, γ (s, 0) = i (g s).1.1 := fun s => (g s).2
  have γ1 : ∀ s, γ (s, 1) = sig s.1 := hg
  let ac : SimplexBoundary.boundary m → X := fun s => (g s).1.1
  have acc : Continuous ac :=
    continuous_fst.comp (continuous_subtype_val.comp g.continuous)
  let back : SimplexBoundary.boundary m × I → Y := fun q => lam (q.1, unitInterval.symm q.2)
  have backc : Continuous back :=
    lamc.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
  have j1 : ∀ s, γ (s, 1) = back (s, 0) := fun s => by
    change γ (s, 1) = lam (s, unitInterval.symm 0)
    rw [unitInterval.symm_zero, γ1, lam1]
  have gb : Continuous fun q : SimplexBoundary.boundary m × I =>
      appendPath (fun t => γ (q.1, t)) (fun t => back (q.1, t)) 1 q.2 :=
    continuous_appendPath γ back (fun _ => 1) γc backc continuous_const j1
  have gbone : ∀ s, appendPath (fun t => γ (s, t)) (fun t => back (s, t)) 1 1 = sig c := by
    intro s
    have h := appendPath_apply_one (fun t => γ (s, t)) (fun t => back (s, t)) (j1 s) 1
    rw [Set.Icc.coe_one] at h
    rw [h]
    change lam (s, unitInterval.symm 1) = sig c
    rw [unitInterval.symm_one, lam0]
  let g₁ : C(SimplexBoundary.boundary m, PathFibre i (sig c)) :=
    ⟨fun s => ⟨⟨(ac s, ⟨fun t => appendPath (fun t => γ (s, t)) (fun t => back (s, t)) 1 t,
        gb.comp (continuous_const.prodMk continuous_id)⟩),
      (appendPath_apply_zero (fun t => γ (s, t)) (fun t => back (s, t)) 1).trans (γ0 s)⟩,
      gbone s⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (acc.prodMk ?_) _) _
      exact ContinuousMap.continuous_of_continuous_uncurry _ gb⟩
  obtain ⟨z, ⟨H⟩⟩ := null (sig c) g₁
  let ha : I × SimplexBoundary.boundary m → X := fun q => (H q).1.1.1
  have hac : Continuous ha := continuous_fst.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp H.continuous))
  let hd : (I × SimplexBoundary.boundary m) × I → Y := fun q => (H q.1).1.1.2 q.2
  have hdc : Continuous hd := continuous_eval.comp
    (((continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (H.continuous.comp continuous_fst))))).prodMk continuous_snd)
  have hd0 : ∀ q, hd (q, 0) = i (ha q) := fun q => (H q).1.2
  have hd1 : ∀ q, hd (q, 1) = sig c := fun q => (H q).2
  let u : I → I := fun ρ => projIcc 0 1 zero_le_one (1 - 2 * (ρ : ℝ))
  let τ : I → I := fun ρ => projIcc 0 1 zero_le_one (2 * (ρ : ℝ) - 1)
  have uc : Continuous u := continuous_projIcc.comp
    (continuous_const.sub (continuous_const.mul continuous_subtype_val))
  have τc : Continuous τ := continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  let W := SimplexBoundary.boundary m × I
  let pin : W × I → Y := fun q =>
    appendPath (fun t => hd ((u q.1.2, q.1.1), t)) (fun t => lam (q.1.1, t)) q.1.2 q.2
  have pinc : Continuous pin := by
    refine continuous_appendPath (Z := W) (fun q => hd ((u q.1.2, q.1.1), q.2))
      (fun q => lam (q.1.1, q.2)) (fun q => q.2) ?_ ?_ (continuous_subtype_val.comp continuous_snd)
      fun q => ?_
    · exact hdc.comp (((uc.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
    · exact lamc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    · rw [hd1, lam0]
  let first : W × I → Y := fun q =>
    appendPath (fun t => γ (q.1.1, t)) (fun t => back (q.1.1, t)) (1 - (τ q.1.2 : ℝ)) q.2
  have firstc : Continuous first := by
    refine continuous_appendPath (Z := W) (fun q => γ (q.1.1, q.2)) (fun q => back (q.1.1, q.2))
      (fun q => 1 - (τ q.2 : ℝ)) ?_ ?_ ?_ fun q => j1 q.1
    · exact γc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    · exact backc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    · exact continuous_const.sub (continuous_subtype_val.comp (τc.comp continuous_snd))
  let fwd : W × I → Y := fun q =>
    lam (q.1.1, projIcc 0 1 zero_le_one ((τ q.1.2 : ℝ) + q.2))
  have fwdc : Continuous fwd := lamc.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_projIcc.comp ((continuous_subtype_val.comp (τc.comp
      (continuous_snd.comp continuous_fst))).add (continuous_subtype_val.comp continuous_snd))))
  have j2 : ∀ q : W, first (q, 1) = fwd (q, 0) := by
    intro q
    have h := appendPath_apply_one (fun t => γ (q.1, t)) (fun t => back (q.1, t)) (j1 q.1)
      (unitInterval.symm (τ q.2))
    rw [unitInterval.coe_symm_eq] at h
    change appendPath _ _ _ 1 = _
    rw [h]
    change lam (q.1, unitInterval.symm (unitInterval.symm (τ q.2))) =
      lam (q.1, projIcc 0 1 zero_le_one ((τ q.2 : ℝ) + ((0 : I) : ℝ)))
    rw [unitInterval.symm_symm, Set.Icc.coe_zero, add_zero, projIcc_val]
  let pout : W × I → Y := fun q =>
    appendPath (fun t => first (q.1, t)) (fun t => fwd (q.1, t)) ((q.1.2 : ℝ) - τ q.1.2) q.2
  have poutc : Continuous pout :=
    continuous_appendPath (Z := W) first fwd (fun q => (q.2 : ℝ) - τ q.2) firstc fwdc
      ((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp (τc.comp continuous_snd))) j2
  let path : W × I → Y := fun q => if (q.1.2 : ℝ) ≤ 1 / 2 then pin q else pout q
  have mid : ∀ q : W × I, (q.1.2 : ℝ) = 1 / 2 → pin q = pout q := by
    rintro ⟨⟨s, ρ⟩, t⟩ (h : (ρ : ℝ) = 1 / 2)
    have hu : u ρ = 0 := by
      change projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * (ρ : ℝ)) = 0
      rw [h, show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, projIcc_left]
      rfl
    have hτ : τ ρ = 0 := by
      change projIcc (0 : ℝ) 1 zero_le_one (2 * (ρ : ℝ) - 1) = 0
      rw [h, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
      rfl
    have e1 : (fun t => hd ((u ρ, s), t)) = fun t => first ((s, ρ), t) := by
      funext t
      change (H (u ρ, s)).1.1.2 t = appendPath _ _ (1 - (τ ρ : ℝ)) t
      rw [hu, hτ, H.apply_zero, Set.Icc.coe_zero, sub_zero]
      rfl
    have e2 : (fun t => lam (s, t)) = fun t => fwd ((s, ρ), t) := by
      funext t
      change lam (s, t) = lam (s, projIcc 0 1 zero_le_one ((τ ρ : ℝ) + t))
      rw [hτ, Set.Icc.coe_zero, zero_add, projIcc_val]
    change appendPath (fun t => hd ((u ρ, s), t)) (fun t => lam (s, t)) ρ t =
      appendPath (fun t => first ((s, ρ), t)) (fun t => fwd ((s, ρ), t)) ((ρ : ℝ) - τ ρ) t
    rw [e1, e2, hτ, Set.Icc.coe_zero, sub_zero]
  have pathc : Continuous path :=
    Continuous.if_le pinc poutc (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
      continuous_const mid
  let pt : W → X := fun q => if (q.2 : ℝ) ≤ 1 / 2 then ha (u q.2, q.1) else ac q.1
  have ptc : Continuous pt := by
    refine Continuous.if_le (hac.comp ((uc.comp continuous_snd).prodMk continuous_fst))
      (acc.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
      continuous_const fun q h => ?_
    have hu : u q.2 = 0 := by
      change projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * (q.2 : ℝ)) = 0
      rw [h, show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, projIcc_left]
      rfl
    change (H (u q.2, q.1)).1.1.1 = ac q.1
    rw [hu, H.apply_zero]
    rfl
  have start : ∀ q : W, path (q, 0) = i (pt q) := by
    intro q
    simp only [path, pt]
    split_ifs
    · exact (appendPath_apply_zero _ _ _).trans (hd0 _)
    · exact (appendPath_apply_zero _ _ _).trans ((appendPath_apply_zero _ _ _).trans (γ0 _))
  have finish : ∀ q : W, path (q, 1) = sig (κ q.1 q.2) := by
    rintro ⟨s, ρ⟩
    simp only [path]
    split_ifs with h
    · exact appendPath_apply_one (fun t => hd ((u ρ, s), t)) (fun t => lam (s, t))
        (by rw [hd1, lam0]) ρ
    · have h1 : (τ ρ : ℝ) = 2 * ρ - 1 := by
        change ((projIcc (0 : ℝ) 1 zero_le_one (2 * (ρ : ℝ) - 1)) : ℝ) = _
        rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [ρ.2.2]⟩]
      have d0 : 0 ≤ (ρ : ℝ) - τ ρ := by
        rw [h1]
        linarith [ρ.2.2]
      have d1 : (ρ : ℝ) - τ ρ ≤ 1 := by linarith [ρ.2.2, (τ ρ).2.1]
      have h2 := appendPath_apply_one (fun t => first ((s, ρ), t)) (fun t => fwd ((s, ρ), t))
        (j2 (s, ρ)) ⟨(ρ : ℝ) - τ ρ, d0, d1⟩
      refine h2.trans ?_
      change lam (s, projIcc 0 1 zero_le_one ((τ ρ : ℝ) + (ρ - τ ρ))) = lam (s, ρ)
      rw [add_sub_cancel, projIcc_val]
  let G₀ : C(W, MappingPathSpace i) :=
    ⟨fun q => ⟨(pt q, ⟨fun t => path (q, t), pathc.comp (continuous_const.prodMk continuous_id)⟩),
      start q⟩, by
      refine Continuous.subtype_mk (ptc.prodMk ?_) _
      exact ContinuousMap.continuous_of_continuous_uncurry _ pathc⟩
  have G₀ext : ∀ q q' : W, pt q = pt q' → (∀ t, path (q, t) = path (q', t)) → G₀ q = G₀ q' :=
    fun q q' h1 h2 => Subtype.ext (Prod.ext h1 (ContinuousMap.ext h2))
  have G₀zero : ∀ s s' : SimplexBoundary.boundary m, G₀ (s, 0) = G₀ (s', 0) := by
    intro s s'
    have h0 : ((0 : I) : ℝ) ≤ 1 / 2 := by
      rw [Set.Icc.coe_zero]
      norm_num
    have hu : u 0 = 1 := by
      change projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * ((0 : I) : ℝ)) = 1
      rw [Set.Icc.coe_zero, mul_zero, sub_zero, projIcc_right]
      rfl
    have val : ∀ s : SimplexBoundary.boundary m, pt (s, 0) = z.1.1.1 ∧
        ∀ t, path ((s, 0), t) = z.1.1.2 t := by
      intro s
      refine ⟨?_, fun t => ?_⟩
      · change (if ((0 : I) : ℝ) ≤ 1 / 2 then (H (u 0, s)).1.1.1 else ac s) = _
        rw [ite_eq_left h0, hu, H.apply_one]
        rfl
      · change (if ((0 : I) : ℝ) ≤ 1 / 2
            then appendPath (fun t => hd ((u 0, s), t)) (fun t => lam (s, t)) ((0 : I) : ℝ) t
            else pout ((s, 0), t)) = _
        rw [ite_eq_left h0, Set.Icc.coe_zero, appendPath_zero]
        change (H (u 0, s)).1.1.2 t = _
        rw [hu, H.apply_one]
        rfl
    exact G₀ext _ _ ((val s).1.trans (val s').1.symm) fun t =>
      ((val s).2 t).trans ((val s').2 t).symm
  have : CompactSpace (SimplexBoundary.boundary m) :=
    isCompact_iff_compactSpace.mp (isClosed_boundary m).isCompact
  have quot : IsQuotientMap fun q : W => κ q.1 q.2 :=
    IsClosedMap.isQuotientMap κc.isClosedMap κc (surjective_conePoint m hm)
  let k : C(W, Simplex m) := ⟨fun q => κ q.1 q.2, κc⟩
  have quot' : IsQuotientMap k := quot
  have fac : Function.FactorsThrough G₀ k := by
    rintro ⟨s, ρ⟩ ⟨s', ρ'⟩ h
    obtain ⟨rfl, h0 | rfl⟩ := conePoint_inj m h
    · subst h0
      exact G₀zero s s'
    · rfl
  let G := quot'.lift G₀ fac
  have Gk : ∀ q : W, G (κ q.1 q.2) = G₀ q := fun q =>
    DFunLike.congr_fun (quot'.lift_comp G₀ fac) q
  refine ⟨G, fun y => ?_, fun s => ?_⟩
  · obtain ⟨q, rfl⟩ := surjective_conePoint m hm y
    change pathEnd i (G (κ q.1 q.2)) = sig (κ q.1 q.2)
    rw [Gk]
    exact finish q
  · have e : s.1 = κ s 1 := (conePoint_one m s).symm
    have h1 : ¬((1 : I) : ℝ) ≤ 1 / 2 := by
      rw [Set.Icc.coe_one]
      norm_num
    have hτ : τ 1 = 1 := by
      change projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1
      rw [Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
      rfl
    rw [e, show G (κ s 1) = G₀ (s, 1) from Gk (s, 1)]
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
    · exact ite_eq_right h1
    · change path ((s, 1), t) = γ (s, t)
      change (if ((1 : I) : ℝ) ≤ 1 / 2 then pin ((s, 1), t) else pout ((s, 1), t)) = _
      rw [ite_eq_right h1]
      change appendPath (fun t => first ((s, 1), t)) (fun t => fwd ((s, 1), t))
        (((1 : I) : ℝ) - τ 1) t = _
      rw [hτ, sub_self, appendPath_zero]
      change appendPath (fun t => γ (s, t)) (fun t => back (s, t)) (1 - (τ 1 : ℝ)) t = _
      rw [hτ, Set.Icc.coe_one, sub_self, appendPath_zero]

theorem exists_lift_faceUnion
    (null : ∀ (y : Y) (m : ℕ) (v : C(SimplexBoundary.boundary m, PathFibre i y)),
      ∃ z, v.Homotopic (ContinuousMap.const _ z))
    {n : ℕ} {B : Set (Simplex n)} (hB : SimplexFace.IsFaceUnion B) (β : C(B, Y)) :
    ∃ a : C(B, X), (i.comp a).Homotopic β := by
  classical
  let supp : Simplex n → Finset (Fin (n + 1)) := fun x => Finset.univ.filter fun j => x.1 j ≠ 0
  let S : ℕ → Set (Simplex n) := fun d => {x | x ∈ B ∧ (supp x).card ≤ d}
  have closedB : IsClosed B := by
    have e : B = ⋃ f : SimplexFace.Faces (B := B), range (SimplexFace.inclusion f.2.1) := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun f => f.2.2)
      obtain ⟨k, f, hf, hfB⟩ := hB x hx
      exact mem_iUnion.mpr ⟨⟨⟨k, Nat.lt_succ_of_le (SimplexFace.dim_le f)⟩, f, hfB⟩, hf⟩
    rw [e]
    exact isClosed_iUnion_of_finite fun f =>
      (isCompact_range (map_continuous (SimplexFace.inclusion f.2.1))).isClosed
  have closedSupp : ∀ d, IsClosed {x : Simplex n | (supp x).card ≤ d} := by
    intro d
    have e : {x : Simplex n | (supp x).card ≤ d} =
        ⋃ T ∈ {T : Finset (Fin (n + 1)) | T.card ≤ d}, {x : Simplex n | ∀ j ∉ T, x.1 j = 0} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · exact fun h => ⟨supp x, h, fun j hj => by
          by_contra hne
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)⟩
      · rintro ⟨T, hT, h⟩
        refine le_trans (Finset.card_le_card fun j hj => ?_) hT
        by_contra hn
        exact (Finset.mem_filter.mp hj).2 (h j hn)
    rw [e]
    refine (Set.toFinite _).isClosed_biUnion fun T _ => ?_
    have e' : {x : Simplex n | ∀ j ∉ T, x.1 j = 0} =
        ⋂ j, {x : Simplex n | j ∉ T → x.1 j = 0} := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq]
    rw [e']
    refine isClosed_iInter fun j => ?_
    by_cases hj : j ∈ T
    · simp [hj]
    · simpa [hj] using isClosed_eq ((continuous_apply j).comp continuous_subtype_val)
        (continuous_const (y := (0 : ℝ)))
  have compactS : ∀ d, IsCompact (S d) := fun d =>
    (closedB.inter (closedSupp d)).isCompact
  have suppinc : ∀ {k : ℕ} (f : SimplexFace.IndexMap k n) (z : Simplex k),
      supp (SimplexFace.inclusion f z) =
        (Finset.univ.filter fun j => z.1 j ≠ 0).map f.toEmbedding := by
    intro k f z
    ext j
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h
      by_cases hj : j ∈ range f
      · obtain ⟨a, rfl⟩ := hj
        exact ⟨a, fun h' => h ((SimplexFace.inclusion_apply f z a).trans h'), rfl⟩
      · exact absurd (SimplexFace.inclusion_zero f z hj) h
    · rintro ⟨a, h, rfl⟩
      exact fun h' => h ((SimplexFace.inclusion_apply f z a).symm.trans h')
  have main : ∀ d, ∃ G : C(S d, MappingPathSpace i), ∀ x : S d,
      pathEnd i (G x) = β ⟨x.1, x.2.1⟩ := by
    intro d
    induction d with
    | zero =>
      have : IsEmpty (S 0) := ⟨fun x => by
        have h : supp x.1 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp x.2.2)
        have z : ∀ j, x.1.1 j = 0 := fun j => by
          by_contra hne
          exact Finset.notMem_empty j (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have s : (∑ j, x.1.1 j) = 1 := x.1.2.2
        rw [Finset.sum_eq_zero fun j _ => z j] at s
        exact zero_ne_one s⟩
      exact ⟨⟨fun x => isEmptyElim x, continuous_of_const fun x => isEmptyElim x⟩,
        fun x => isEmptyElim x⟩
    | succ d ih =>
      obtain ⟨G, hG⟩ := ih
      let F := {f : SimplexFace.IndexMap d n // SimplexFace.ContainedIn (B := B) f}
      have : Finite (SimplexFace.IndexMap d n) :=
        Finite.of_injective (fun f : SimplexFace.IndexMap d n => ⇑f) DFunLike.coe_injective
      have bd : ∀ (f : F) (s : SimplexBoundary.boundary d),
          SimplexFace.inclusion f.1 s.1 ∈ S d := by
        intro f s
        refine ⟨f.2 (mem_range_self _), ?_⟩
        rw [suppinc, Finset.card_map]
        obtain ⟨j, hj⟩ := s.2
        have sub : (Finset.univ.filter fun k => s.1.1 k ≠ 0) ⊆ Finset.univ.erase j := by
          intro k hk
          refine Finset.mem_erase.mpr ⟨fun e => ?_, Finset.mem_univ _⟩
          subst e
          exact (Finset.mem_filter.mp hk).2 hj
        refine le_trans (Finset.card_le_card sub) ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have ext : ∀ f : F, ∃ Gf : C(Simplex d, MappingPathSpace i),
          (∀ z, pathEnd i (Gf z) = β ⟨SimplexFace.inclusion f.1 z, f.2 (mem_range_self _)⟩) ∧
          ∀ s : SimplexBoundary.boundary d,
            Gf s.1 = G ⟨SimplexFace.inclusion f.1 s.1, bd f s⟩ := by
        intro f
        let sig : C(Simplex d, Y) := β.comp (SimplexFace.restrictInclusion f.1 f.2)
        let g : C(SimplexBoundary.boundary d, MappingPathSpace i) :=
          G.comp ⟨fun s => ⟨SimplexFace.inclusion f.1 s.1, bd f s⟩,
            ((map_continuous (SimplexFace.inclusion f.1)).comp
              continuous_subtype_val).subtype_mk _⟩
        exact exists_lift_simplex i d (fun y => null y d) sig g fun s => hG _
      choose Gf Gfend Gfbd using ext
      have sub : S d ⊆ S (d + 1) := fun x hx => ⟨hx.1, hx.2.trans (Nat.le_succ d)⟩
      have face : ∀ (f : F) (z : Simplex d), SimplexFace.inclusion f.1 z ∈ S (d + 1) := by
        intro f z
        refine ⟨f.2 (mem_range_self _), ?_⟩
        rw [suppinc, Finset.card_map]
        refine le_trans (Finset.card_le_univ _) ?_
        rw [Fintype.card_fin]
      let q₀ : C(S d ⊕ (Σ _ : F, Simplex d), S (d + 1)) :=
        ⟨Sum.elim (fun x => ⟨x.1, sub x.2⟩) (fun w => ⟨SimplexFace.inclusion w.1.1 w.2,
          face w.1 w.2⟩), by
          refine Continuous.sumElim (continuous_subtype_val.subtype_mk _) (continuous_sigma
            fun f => ?_)
          exact (map_continuous (SimplexFace.inclusion f.1)).subtype_mk _⟩
      let G₀ : C(S d ⊕ (Σ _ : F, Simplex d), MappingPathSpace i) :=
        ⟨Sum.elim G (fun w => Gf w.1 w.2), Continuous.sumElim G.continuous
          (continuous_sigma fun f => (Gf f).continuous)⟩
      have surj : Surjective q₀ := by
        rintro ⟨x, hxB, hx⟩
        by_cases h : (supp x).card ≤ d
        · exact ⟨Sum.inl ⟨x, hxB, h⟩, rfl⟩
        have card : (supp x).card = d + 1 := by omega
        obtain ⟨k, e, z, hz, hint⟩ := SimplexFace.exists_interior_face x
        have full : (Finset.univ.filter fun j => z.1 j ≠ 0) = Finset.univ :=
          Finset.filter_true_of_mem fun j _ hj => hint ⟨j, hj⟩
        have se : supp x = Finset.univ.map e.toEmbedding := by rw [hz, suppinc, full]
        have kd : k = d := by
          rw [se, Finset.card_map, Finset.card_univ, Fintype.card_fin] at card
          omega
        subst kd
        have he : SimplexFace.ContainedIn (B := B) e := by
          obtain ⟨l, f, ⟨w, hw⟩, hfB⟩ := hB x hxB
          refine Subset.trans ?_ hfB
          rintro _ ⟨v, rfl⟩
          have er : ∀ a, e a ∈ range f := by
            intro a
            by_contra hn
            have m : e a ∈ supp x := by
              rw [se]
              exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩
            exact (Finset.mem_filter.mp m).2 (hw ▸ SimplexFace.inclusion_zero f w hn)
          choose t ht using er
          have tm : StrictMono t := fun a b hab => f.lt_iff_lt.mp (by
            rw [ht, ht]
            exact e.strictMono hab)
          let t' : SimplexFace.IndexMap k l := OrderEmbedding.ofStrictMono t tm
          have comp : t'.trans f = e := DFunLike.ext _ _ fun a => ht a
          refine ⟨SimplexFace.inclusion t' v, ?_⟩
          rw [← comp]
          exact DFunLike.congr_fun (SimplexFace.inclusion_comp t' f) v
        exact ⟨Sum.inr ⟨⟨e, he⟩, z⟩, Subtype.ext hz.symm⟩
      have : CompactSpace (S d) := isCompact_iff_compactSpace.mp (compactS d)
      have quot : IsQuotientMap q₀ :=
        IsClosedMap.isQuotientMap q₀.continuous.isClosedMap q₀.continuous surj
      have inner : ∀ (f : F) (z : Simplex d) (x : S d), x.1 = SimplexFace.inclusion f.1 z →
          Gf f z = G x := by
        intro f z x h
        have hz : z ∈ SimplexBoundary.boundary d := by
          by_contra hn
          have full : (Finset.univ.filter fun j => z.1 j ≠ 0) = Finset.univ :=
            Finset.filter_true_of_mem fun j _ hj => hn ⟨j, hj⟩
          have c := x.2.2
          rw [h, suppinc, full, Finset.card_map, Finset.card_univ, Fintype.card_fin] at c
          omega
        rw [Gfbd f ⟨z, hz⟩]
        exact congrArg G (Subtype.ext h.symm)
      have fac : Function.FactorsThrough G₀ q₀ := by
        rintro (x | ⟨f, z⟩) (x' | ⟨f', z'⟩) h
        · exact congrArg G (Subtype.ext (congrArg (fun w : S (d + 1) => w.1) h))
        · exact (inner f' z' x (congrArg (fun w : S (d + 1) => w.1) h)).symm
        · exact inner f z x' (congrArg (fun w : S (d + 1) => w.1) h).symm
        · have hv : SimplexFace.inclusion f.1 z = SimplexFace.inclusion f'.1 z' :=
            congrArg (fun w : S (d + 1) => w.1) h
          by_cases hz : z ∈ SimplexBoundary.boundary d
          · have m := bd f ⟨z, hz⟩
            exact (inner f z ⟨_, m⟩ rfl).trans (inner f' z' ⟨_, m⟩ hv).symm
          by_cases hz' : z' ∈ SimplexBoundary.boundary d
          · have m := bd f' ⟨z', hz'⟩
            exact (inner f z ⟨_, m⟩ hv.symm).trans (inner f' z' ⟨_, m⟩ rfl).symm
          have r := SimplexFace.range_eq_of_interior f.1 f'.1 z z' hz hz' hv
          obtain rfl : f = f' := Subtype.ext (SimplexFace.eq_of_range_eq _ _ r)
          obtain rfl : z = z' := by
            refine Subtype.ext (funext fun a => ?_)
            have := congrArg (fun w : Simplex n => w.1 (f.1 a)) hv
            exact (SimplexFace.inclusion_apply f.1 z a).symm.trans
              (this.trans (SimplexFace.inclusion_apply f.1 z' a))
          rfl
      refine ⟨quot.lift G₀ fac, fun x => ?_⟩
      obtain ⟨w, rfl⟩ := surj x
      have e : quot.lift G₀ fac (q₀ w) = G₀ w := DFunLike.congr_fun (quot.lift_comp G₀ fac) w
      rw [e]
      rcases w with x | ⟨f, z⟩
      · exact hG x
      · exact Gfend f z
  obtain ⟨G, hG⟩ := main (n + 1)
  have all : ∀ x : B, x.1 ∈ S (n + 1) := fun x =>
    ⟨x.2, (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)⟩
  let G' : C(B, MappingPathSpace i) :=
    G.comp ⟨fun x => ⟨x.1, all x⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨(pathRetraction i).comp G', ⟨⟨⟨fun q => (G' q.2).1.2 q.1, continuous_eval.comp
    (((continuous_snd.comp (continuous_subtype_val.comp
      (G'.continuous.comp continuous_snd)))).prodMk continuous_fst)⟩,
    fun b => (G' b).2, fun b => hG _⟩⟩⟩

end Novikov.Fibering.Whitehead
