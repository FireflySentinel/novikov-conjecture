module

public import Novikov.SerreClass.Based
public import Mathlib.Topology.Homotopy.HomotopyGroup

@[expose] public section

noncomputable section

open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

universe u

variable {R : Type} [CommRing R]

variable {X : Type u} [TopologicalSpace X]

def freeCoordinates {n : ℕ} (z : Fin n → unitInterval) : Finset (Fin n) :=
  open Classical in Finset.univ.filter fun i => z i ≠ 0 ∧ z i ≠ 1

theorem mem_freeCoordinates {n : ℕ} {z : Fin n → unitInterval} {i : Fin n} :
    i ∈ freeCoordinates z ↔ z i ≠ 0 ∧ z i ≠ 1 := by
  classical
  simp [freeCoordinates]

def Skeletal (x : X) (m : ℕ) {n : ℕ} (u : Cube X n) : Prop :=
  ∀ z : Fin n → unitInterval, (freeCoordinates z).card < m → u z = x

theorem Skeletal.face {x : X} {m n : ℕ} {u : Cube X (n + 1)} (h : Skeletal x m u)
    (i : Fin (n + 1)) (ε : Bool) : Skeletal x m (face i ε u) := by
  intro z hz
  refine h _ (lt_of_le_of_lt ?_ hz)
  refine le_trans (Finset.card_le_card (t := (freeCoordinates z).image i.succAbove) fun k hk => ?_)
    Finset.card_image_le
  rw [mem_freeCoordinates, faceInclusion_apply] at hk
  induction k using Fin.succAboveCases i with
  | x =>
    rw [Fin.insertNth_apply_same] at hk
    cases ε
    · exact absurd rfl hk.1
    · exact absurd rfl hk.2
  | p k =>
    rw [Fin.insertNth_apply_succAbove] at hk
    exact Finset.mem_image_of_mem _ (mem_freeCoordinates.mpr hk)

theorem Skeletal.degen {x : X} {m n : ℕ} {u : Cube X n} (h : Skeletal x m u) :
    Skeletal x m (degen u) := by
  intro z hz
  refine h _ (lt_of_le_of_lt ?_ hz)
  refine Finset.card_le_card_of_injOn Fin.castSucc (fun k hk => ?_)
    (Fin.castSucc_injective n).injOn
  rw [Finset.mem_coe, mem_freeCoordinates] at hk ⊢
  exact hk

theorem exists_compression (x : X) {n : ℕ}
    (H : C((Fin (n + 1) → unitInterval) × (Fin 1 → unitInterval), X))
    (hb : ∀ a, a ∈ Cube.boundary (Fin (n + 1)) → H (a, fun _ => 1) = x)
    [Subsingleton (π_ (n + 1) X x)] :
    ∃ H' : C((Fin (n + 1) → unitInterval) × (Fin 1 → unitInterval), X),
      (∀ a, H' (a, fun _ => 0) = H (a, fun _ => 0)) ∧
      (∀ i ε a t, H' (faceInclusion i ε a, t) = H (faceInclusion i ε a, t)) ∧
      ∀ a, H' (a, fun _ => 1) = x := by
  classical
  let v : GenLoop (Fin (n + 1)) X x := ⟨topCube H, fun a ha => hb a ha⟩
  have hv : GenLoop.Homotopic v GenLoop.const :=
    Quotient.exact (s := GenLoop.Homotopic.setoid (Fin (n + 1)) x)
      (Subsingleton.elim (α := π_ (n + 1) X x) _ _)
  obtain ⟨K⟩ := hv
  let tl : (Fin (n + 2) → unitInterval) → (Fin (n + 1) → unitInterval) := Fin.tail
  have tlc : Continuous tl := continuous_pi fun i => continuous_apply i.succ
  let pair : (Fin (n + 2) → unitInterval) →
      (Fin (n + 1) → unitInterval) × (Fin 1 → unitInterval) := fun z => (tl z, fun _ => z 0)
  have pairc : Continuous pair := tlc.prodMk (continuous_pi fun _ => continuous_apply 0)
  let g : (Fin 1 → unitInterval) × (Fin (n + 2) → unitInterval) → X := fun w =>
    if w.2 0 = 1 then K (w.1 0, tl w.2) else H (pair w.2)
  have g1 : ∀ w : (Fin 1 → unitInterval) × (Fin (n + 2) → unitInterval), w.2 0 = 1 →
      g w = K (w.1 0, tl w.2) := fun w h => ite_eq_left h
  have gH : ∀ w : (Fin 1 → unitInterval) × (Fin (n + 2) → unitInterval),
      (w.1 = 0 ∨ w.2 0 = 0 ∨ tl w.2 ∈ Cube.boundary (Fin (n + 1))) → g w = H (pair w.2) := by
    intro w h
    by_cases h1 : w.2 0 = 1
    · have e : pair w.2 = (tl w.2, fun _ => 1) := Prod.ext rfl (funext fun _ => h1)
      rw [g1 w h1, e]
      rcases h with h | h | h
      · rw [h]
        exact K.apply_zero _
      · rw [h1] at h
        exact absurd h one_ne_zero
      · exact (K.eq_fst _ h).trans rfl
    · exact ite_eq_right h1
  let S1 : Set ((Fin 1 → unitInterval) × (Fin (n + 2) → unitInterval)) := {w | w.2 0 = 1}
  let S2 : Set ((Fin 1 → unitInterval) × (Fin (n + 2) → unitInterval)) :=
    {w | w.1 = 0} ∪ {w | w.2 0 = 0} ∪ ⋃ i : Fin (n + 1), {w | w.2 i.succ = 0 ∨ w.2 i.succ = 1}
  have c2 : ∀ (j : Fin (n + 2)) (c : unitInterval),
      IsClosed {w : (Fin 1 → unitInterval) × (Fin (n + 2) → unitInterval) | w.2 j = c} :=
    fun j c => isClosed_eq ((continuous_apply j).comp continuous_snd) continuous_const
  have S1c : IsClosed S1 := c2 0 1
  have S2c : IsClosed S2 := ((isClosed_eq continuous_fst continuous_const).union (c2 0 0)).union
    (isClosed_iUnion_of_finite fun i => (c2 _ _).union (c2 _ _))
  have k1 : ContinuousOn g S1 := by
    have c : Continuous fun w : (Fin 1 → unitInterval) × (Fin (n + 2) → unitInterval) =>
        K (w.1 0, tl w.2) := K.continuous.comp
      (((continuous_apply 0).comp continuous_fst).prodMk (tlc.comp continuous_snd))
    exact c.continuousOn.congr fun w hw => g1 w hw
  have k2 : ContinuousOn g S2 := by
    refine (H.continuous.comp (pairc.comp continuous_snd)).continuousOn.congr fun w hw => ?_
    refine gH w ?_
    rcases hw with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact Or.inr (Or.inr ⟨i, hi⟩)
  have sub : boxSet 1 (n + 2) ⊆ S1 ∪ S2 := by
    rintro w (h | ⟨j, hj⟩)
    · exact Or.inr (Or.inl (Or.inl h))
    · induction j using Fin.cases with
      | zero =>
        rcases hj with h | h
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inl h
      | succ j => exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩))
  have gc : ContinuousOn g (boxSet 1 (n + 2)) := (k1.union_of_isClosed k2 S1c S2c).mono sub
  obtain ⟨ρ, r1, r2⟩ := exists_boxRetraction 1 (n + 2)
  let E : C((Fin 1 → unitInterval) × (Fin (n + 2) → unitInterval), X) :=
    ⟨fun w => g (ρ w), gc.comp_continuous ρ.continuous r1⟩
  let j : C((Fin (n + 1) → unitInterval) × (Fin 1 → unitInterval),
      (Fin 1 → unitInterval) × (Fin (n + 2) → unitInterval)) :=
    ⟨fun q => (fun _ => 1, Fin.cons (q.2 0) q.1), continuous_const.prodMk (by
      refine continuous_pi fun i => ?_
      induction i using Fin.cases with
      | zero =>
        change Continuous fun q : (Fin (n + 1) → unitInterval) × (Fin 1 → unitInterval) => q.2 0
        exact (continuous_apply 0).comp continuous_snd
      | succ i =>
        change Continuous fun q : (Fin (n + 1) → unitInterval) × (Fin 1 → unitInterval) => q.1 i
        exact (continuous_apply i).comp continuous_fst)⟩
  have ev : ∀ (a : Fin (n + 1) → unitInterval) (t : Fin 1 → unitInterval),
      (t 0 = 0 ∨ t 0 = 1 ∨ a ∈ Cube.boundary (Fin (n + 1))) → E (j (a, t)) = g (j (a, t)) := by
    intro a t h
    have mem : j (a, t) ∈ boxSet 1 (n + 2) := by
      rcases h with h | h | ⟨i, hi⟩
      · exact Or.inr ⟨0, Or.inl h⟩
      · exact Or.inr ⟨0, Or.inr h⟩
      · exact Or.inr ⟨i.succ, hi⟩
    change g (ρ (j (a, t))) = _
    rw [r2 _ mem]
  have pj : ∀ (a : Fin (n + 1) → unitInterval) (t : Fin 1 → unitInterval),
      pair (j (a, t)).2 = (a, t) := by
    intro a t
    refine Prod.ext (funext fun _ => rfl) (funext fun i => ?_)
    obtain rfl : i = 0 := Fin.ext (by omega)
    rfl
  refine ⟨E.comp j, fun a => ?_, fun i ε a t => ?_, fun a => ?_⟩
  · change E (j (a, fun _ => 0)) = H (a, fun _ => 0)
    rw [ev _ _ (Or.inl rfl), gH _ (Or.inr (Or.inl rfl)), pj]
  · change E (j (faceInclusion i ε a, t)) = H (faceInclusion i ε a, t)
    have mem : faceInclusion i ε a ∈ Cube.boundary (Fin (n + 1)) := by
      refine ⟨i, ?_⟩
      rw [faceInclusion_apply, Fin.insertNth_apply_same]
      cases ε
      · exact Or.inl rfl
      · exact Or.inr rfl
    have mem' : tl (j (faceInclusion i ε a, t)).2 ∈ Cube.boundary (Fin (n + 1)) := mem
    rw [ev _ _ (Or.inr (Or.inr mem)), gH _ (Or.inr (Or.inr mem')), pj]
  · change E (j (a, fun _ => 1)) = x
    rw [ev _ _ (Or.inr (Or.inl rfl)), g1 _ rfl]
    change K (1, a) = x
    rw [K.apply_one]
    rfl

def skeletalReduction [PathConnectedSpace X] (x : X) (m : ℕ)
    (h : ∀ d, d + 1 < m → Subsingleton (π_ (d + 1) X x)) : Reduction X where
  P _ u := Skeletal x m u
  face h i ε := h.face i ε
  degen h := h.degen
  point u := by
    let γ := PathConnectedSpace.somePath (u fun i => i.elim0) x
    refine ⟨γ.toContinuousMap.comp ⟨fun z => z.2 0, (continuous_apply 0).comp continuous_snd⟩,
      fun a => γ.source.trans (congrArg u (funext fun i => i.elim0)), fun _ _ => γ.target⟩
  compress {n} H hf := by
    have onface : ∀ a ∈ Cube.boundary (Fin (n + 1)), (freeCoordinates a).card < m →
        H (a, fun _ => 1) = x := by
      rintro a ⟨i, hi⟩ hc
      obtain ⟨ε, hε⟩ : ∃ ε : Bool, a i = endPoint ε := by
        rcases hi with e | e
        · exact ⟨false, e⟩
        · exact ⟨true, e⟩
      have e := faceInclusion_removeNth i ε a hε
      have := hf i ε (i.removeNth a) (by
        refine lt_of_le_of_lt ?_ hc
        refine Finset.card_le_card_of_injOn i.succAbove (fun k hk => ?_)
          Fin.succAbove_right_injective.injOn
        rw [Finset.mem_coe, mem_freeCoordinates] at hk ⊢
        exact hk)
      change H (faceInclusion i ε (i.removeNth a), fun _ => 1) = x at this
      rwa [e] at this
    by_cases hn : n + 1 < m
    · have := h n hn
      have hb : ∀ a, a ∈ Cube.boundary (Fin (n + 1)) → H (a, fun _ => 1) = x := by
        intro a ha
        refine onface a ha ?_
        have le : (freeCoordinates a).card ≤ n + 1 := by
          refine le_trans (Finset.card_le_univ _) ?_
          rw [Fintype.card_fin]
        omega
      obtain ⟨H', h0, hf', h1⟩ := exists_compression x H hb
      exact ⟨H', h0, hf', fun a _ => h1 a⟩
    · refine ⟨H, fun _ => rfl, fun _ _ _ _ => rfl, fun a ha => ?_⟩
      refine onface a ?_ ha
      by_contra hb
      have : freeCoordinates a = Finset.univ := by
        refine Finset.eq_univ_iff_forall.mpr fun i => mem_freeCoordinates.mpr ⟨fun e => ?_,
          fun e => ?_⟩
        · exact hb ⟨i, Or.inl e⟩
        · exact hb ⟨i, Or.inr e⟩
      rw [this, Finset.card_univ, Fintype.card_fin] at ha
      exact hn ha

theorem exists_boundary_of_connected [PathConnectedSpace X] (x : X) (m : ℕ)
    (h : ∀ d, d + 1 < m → Subsingleton (π_ (d + 1) X x)) (i : ℕ) (hi : i + 1 < m)
    (z : NChains R X (i + 1)) (hz : boundary R X i z = 0) :
    ∃ b : NChains R X (i + 2), boundary R X (i + 1) b = z := by
  obtain ⟨r, P, h1, _, _, h4⟩ := (skeletalReduction x m h).exists_retraction (R := R)
  have zero : (skeletalReduction x m h).chains R (i + 1) = ⊥ := by
    refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨u, hu, rfl⟩
    change (cube u : NChains R X (i + 1)) = 0
    have e : u = degen (ContinuousMap.const (Fin i → unitInterval) x) := by
      refine ContinuousMap.ext fun t => hu t (lt_of_le_of_lt ?_ hi)
      refine le_trans (Finset.card_le_univ _) ?_
      rw [Fintype.card_fin]
    rw [e, cube_degen]
  have rz : r (i + 1) z = 0 := by
    have := h1 (i + 1) z
    rwa [zero, Submodule.mem_bot] at this
  exact ⟨P (i + 1) z, by rw [h4, rz, hz, map_zero, sub_zero, sub_zero]⟩

end Novikov.Serre
