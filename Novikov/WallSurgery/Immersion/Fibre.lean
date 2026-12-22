module

public import Novikov.SerreClass.Fibration
public import Novikov.SerreClass.HomotopyMap

@[expose] public section

noncomputable section

open Set Function Topology Novikov.Serre
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

def pathPullbackProj (p : C(E, B)) (γ : C(I, B)) : C({x : I × E // p x.2 = γ x.1}, I) :=
  ⟨fun x => x.1.1, continuous_fst.comp continuous_subtype_val⟩

theorem isSerreFibration_pathPullbackProj {p : C(E, B)} (hp : IsSerreFibration p) (γ : C(I, B)) :
    IsSerreFibration (pathPullbackProj p γ) := by
  intro n g H h
  have hg : Continuous fun x => (g x).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp g.continuous)
  obtain ⟨G, hG, hG0⟩ := hp n ⟨_, hg⟩ (γ.comp H) fun x =>
    (congrArg γ (h x)).trans (g x).2.symm
  refine ⟨⟨fun z => ⟨(H z, G z), hG z⟩,
    (H.continuous.prodMk G.continuous).subtype_mk _⟩, fun _ => rfl, fun x => ?_⟩
  exact Subtype.ext (Prod.ext (h x) (hG0 x))

def fibreIncl (q : C(E, I)) (t : I) : C({e : E // q e = t}, E) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable {q : C(E, I)} {t : I}

private def toward (q : C(E, I)) (t : I) {X : Type*} [TopologicalSpace X] (α : C(X, E)) :
    C((Fin 1 → I) × X, I) :=
  ⟨fun z => segment (q (α z.2)) t (z.1 0),
    continuous_segment.comp (((q.continuous.comp (α.continuous.comp continuous_snd))).prodMk
      (continuous_const.prodMk ((continuous_apply 0).comp continuous_fst)))⟩

theorem exists_joined_fibre (hq : IsSerreFibration q) (e : E) :
    ∃ x : {e : E // q e = t}, Joined x.1 e := by
  let α : C(Fin 0 → I, E) := ContinuousMap.const _ e
  obtain ⟨h, h1, h2⟩ := hq.lift_box 1 0 (toward q t α) (fun _ => e) continuousOn_const
    (by
      rintro z (hz | ⟨j, -⟩)
      · change q e = segment (q e) t (z.1 0)
        rw [hz, Pi.zero_apply, segment_zero]
      · exact j.elim0)
  have h1' : q (h (fun _ => 1, default)) = t := (h1 _).trans (segment_one _ _)
  refine ⟨⟨_, h1'⟩, Joined.symm ⟨⟨⟨fun u => h (fun _ => u, default),
    h.continuous.comp ((continuous_pi fun _ => continuous_id).prodMk continuous_const)⟩,
    h2 _ (Or.inl rfl), rfl⟩⟩⟩

theorem joined_fibre_of_joined (hq : IsSerreFibration q) {x y : {e : E // q e = t}}
    (hxy : Joined x.1 y.1) : Joined x y := by
  obtain ⟨γ⟩ := hxy
  let α : C(Fin 1 → I, E) := ⟨fun s => γ (s 0), γ.continuous.comp (continuous_apply 0)⟩
  have hend : ∀ s : Fin 1 → I, (∃ j, s j = 0 ∨ s j = 1) → q (α s) = t := by
    rintro s ⟨j, hj⟩
    rw [Subsingleton.elim j 0] at hj
    rcases hj with hj | hj
    · change q (γ (s 0)) = t
      rw [hj, γ.source]
      exact x.2
    · change q (γ (s 0)) = t
      rw [hj, γ.target]
      exact y.2
  obtain ⟨h, h1, h2⟩ := hq.lift_box 1 1 (toward q t α) (fun z => α z.2)
    (α.continuous.comp continuous_snd).continuousOn
    (by
      rintro z (hz | hz)
      · change q (α z.2) = segment (q (α z.2)) t (z.1 0)
        rw [hz, Pi.zero_apply, segment_zero]
      · change q (α z.2) = segment (q (α z.2)) t (z.1 0)
        rw [hend _ hz, segment_self])
  have hmem : ∀ s : I, q (h (fun _ => 1, fun _ => s)) = t := fun s =>
    (h1 _).trans (segment_one _ _)
  refine ⟨⟨⟨fun s => ⟨h (fun _ => 1, fun _ => s), hmem s⟩, (h.continuous.comp
    (continuous_const.prodMk (continuous_pi fun _ => continuous_id))).subtype_mk _⟩, ?_, ?_⟩⟩
  · refine Subtype.ext ?_
    change h (fun _ => 1, fun _ => 0) = x.1
    rw [h2 _ (Or.inr ⟨0, Or.inl rfl⟩)]
    exact γ.source
  · refine Subtype.ext ?_
    change h (fun _ => 1, fun _ => 1) = y.1
    rw [h2 _ (Or.inr ⟨0, Or.inr rfl⟩)]
    exact γ.target

theorem surjective_homotopyGroup_fibreIncl (hq : IsSerreFibration q) (m : ℕ)
    (x : {e : E // q e = t}) :
    Surjective (homotopyGroupMapFun (fibreIncl q t) x :
      π_ (m + 1) {e : E // q e = t} x → π_ (m + 1) E x.1) := by
  intro a
  induction a using Quotient.inductionOn with
  | h α =>
    have hbd : ∀ s ∈ Cube.boundary (Fin (m + 1)), q (α.1 s) = t := fun s hs => by
      rw [α.2 s hs]
      exact x.2
    obtain ⟨h, h1, h2⟩ := hq.lift_box 1 (m + 1) (toward q t α.1) (fun z => α.1 z.2)
      (α.1.continuous.comp continuous_snd).continuousOn
      (by
        rintro z (hz | hz)
        · change q (α.1 z.2) = segment (q (α.1 z.2)) t (z.1 0)
          rw [hz, Pi.zero_apply, segment_zero]
        · change q (α.1 z.2) = segment (q (α.1 z.2)) t (z.1 0)
          rw [hbd _ hz, segment_self])
    have hmem : ∀ s, q (h (fun _ => 1, s)) = t := fun s => (h1 _).trans (segment_one _ _)
    let β : C(Fin (m + 1) → I, {e : E // q e = t}) :=
      ⟨fun s => ⟨h (fun _ => 1, s), hmem s⟩,
        (h.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    have hβ : β ∈ GenLoop (Fin (m + 1)) {e : E // q e = t} x := fun s hs =>
      Subtype.ext ((h2 (fun _ => 1, s) (Or.inr hs)).trans (α.2 s hs))
    refine ⟨⟦⟨β, hβ⟩⟧, Quotient.sound (GenLoop.Homotopic.symm ?_)⟩
    refine ⟨{ toFun := fun w => h (fun _ => w.1, w.2)
              continuous_toFun := h.continuous.comp ((continuous_pi fun _ =>
                continuous_fst).prodMk continuous_snd)
              map_zero_left := fun s => h2 _ (Or.inl rfl)
              map_one_left := fun _ => rfl
              prop' := fun u s hs => h2 (fun _ => u, s) (Or.inr hs) }⟩

theorem injective_homotopyGroup_fibreIncl (hq : IsSerreFibration q) (m : ℕ)
    (x : {e : E // q e = t}) :
    Injective (homotopyGroupMapFun (fibreIncl q t) x :
      π_ (m + 1) {e : E // q e = t} x → π_ (m + 1) E x.1) := by
  intro a b
  induction a, b using Quotient.inductionOn₂ with
  | h α β =>
    intro hab
    obtain ⟨H⟩ := Quotient.exact hab
    let A : C(Fin (m + 2) → I, E) :=
      ⟨fun s => H (s 0, Fin.tail s), H.continuous.comp ((continuous_apply 0).prodMk
        (continuous_pi fun i => continuous_apply i.succ))⟩
    have htail : ∀ s : Fin (m + 2) → I, (∃ j, s j = 0 ∨ s j = 1) → q (A s) = t := by
      rintro s ⟨j, hj⟩
      induction j using Fin.cases with
      | zero =>
        rcases hj with hj | hj
        · have : A s = (α.1 (Fin.tail s)).1 :=
            (congrArg (fun v => H (v, Fin.tail s)) hj).trans (H.apply_zero _)
          rw [this]
          exact (α.1 _).2
        · have : A s = (β.1 (Fin.tail s)).1 :=
            (congrArg (fun v => H (v, Fin.tail s)) hj).trans (H.apply_one _)
          rw [this]
          exact (β.1 _).2
      | succ i =>
        have hb : Fin.tail s ∈ Cube.boundary (Fin (m + 1)) := ⟨i, hj⟩
        have : A s = x.1 := (H.eq_fst (s 0) hb).trans (congrArg Subtype.val (α.2 _ hb))
        rw [this]
        exact x.2
    obtain ⟨h, h1, h2⟩ := hq.lift_box 1 (m + 2) (toward q t A) (fun z => A z.2)
      (A.continuous.comp continuous_snd).continuousOn
      (by
        rintro z (hz | hz)
        · change q (A z.2) = segment (q (A z.2)) t (z.1 0)
          rw [hz, Pi.zero_apply, segment_zero]
        · change q (A z.2) = segment (q (A z.2)) t (z.1 0)
          rw [htail _ hz, segment_self])
    have hmem : ∀ s, q (h (fun _ => 1, s)) = t := fun s => (h1 _).trans (segment_one _ _)
    have hcons : Continuous fun w : I × (Fin (m + 1) → I) =>
        (Fin.cons w.1 w.2 : Fin (m + 2) → I) := by
      refine continuous_pi fun i => ?_
      induction i using Fin.cases with
      | zero => exact continuous_fst
      | succ i => exact (continuous_apply i).comp continuous_snd
    have hfix : ∀ (v : I) (s : Fin (m + 1) → I),
        (∃ j, (Fin.cons v s : Fin (m + 2) → I) j = 0 ∨ (Fin.cons v s : Fin (m + 2) → I) j = 1) →
          h (fun _ => 1, Fin.cons v s) = H (v, s) := by
      intro v s hv
      refine (h2 _ (Or.inr hv)).trans ?_
      change H ((Fin.cons v s : Fin (m + 2) → I) 0, Fin.tail (Fin.cons v s : Fin (m + 2) → I)) = _
      rw [Fin.cons_zero, Fin.tail_cons]
    refine Quotient.sound ⟨{ toFun := fun w => ⟨h (fun _ => 1, Fin.cons w.1 w.2), hmem _⟩
                             continuous_toFun := (h.continuous.comp
                               (continuous_const.prodMk hcons)).subtype_mk _
                             map_zero_left := fun s => ?_
                             map_one_left := fun s => ?_
                             prop' := fun v s hs => ?_ }⟩
    · exact Subtype.ext ((hfix 0 s ⟨0, Or.inl rfl⟩).trans (H.apply_zero s))
    · exact Subtype.ext ((hfix 1 s ⟨0, Or.inr rfl⟩).trans (H.apply_one s))
    · obtain ⟨i, hi⟩ := id hs
      refine Subtype.ext ((hfix v s ⟨i.succ, by simpa using hi⟩).trans ?_)
      exact H.eq_fst v hs

end Novikov.WallSurgery
