module

public import Novikov.WallSurgery.Immersion.Fibre
public import Novikov.WallSurgery.Immersion.Smale.Spaces

@[expose] public section

noncomputable section

open Set Function Topology Novikov.Serre Novikov.WallSurgery.Smale
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {m : ℕ}

def Transports {x x' : X} (γ : Path x x') (α : GenLoop (Fin (m + 1)) X x)
    (β : GenLoop (Fin (m + 1)) X x') : Prop :=
  ∃ H : C(I × (Fin (m + 1) → I), X), (∀ c, H (0, c) = α.1 c) ∧ (∀ c, H (1, c) = β.1 c) ∧
    ∀ u, ∀ c ∈ Cube.boundary (Fin (m + 1)), H (u, c) = γ u

theorem exists_transports {x x' : X} (γ : Path x x') (α : GenLoop (Fin (m + 1)) X x) :
    ∃ β : GenLoop (Fin (m + 1)) X x', Transports γ α β := by
  classical
  obtain ⟨ρ, h1, h2⟩ := exists_boxRetraction 1 (m + 1)
  set g : (Fin 1 → I) × (Fin (m + 1) → I) → X := fun z =>
    if z.1 = 0 then α.1 z.2 else γ (z.1 0) with hg
  have hA : IsClosed {z : (Fin 1 → I) × (Fin (m + 1) → I) | z.1 = 0} :=
    isClosed_eq continuous_fst continuous_const
  have hB : IsClosed {z : (Fin 1 → I) × (Fin (m + 1) → I) |
      ∃ j, z.2 j = 0 ∨ z.2 j = 1} := by
    have e : {z : (Fin 1 → I) × (Fin (m + 1) → I) | ∃ j, z.2 j = 0 ∨ z.2 j = 1} =
        ⋃ j, ({z : (Fin 1 → I) × (Fin (m + 1) → I) | z.2 j = 0} ∪ {z | z.2 j = 1}) := by
      ext z
      simp [mem_iUnion]
    rw [e]
    exact isClosed_iUnion_of_finite fun j =>
      (isClosed_eq ((continuous_apply j).comp continuous_snd) continuous_const).union
        (isClosed_eq ((continuous_apply j).comp continuous_snd) continuous_const)
  have hgc : ContinuousOn g (boxSet 1 (m + 1)) := by
    refine ContinuousOn.union_of_isClosed (s := {z : (Fin 1 → I) × (Fin (m + 1) → I) | z.1 = 0})
      (t := {z : (Fin 1 → I) × (Fin (m + 1) → I) | ∃ j, z.2 j = 0 ∨ z.2 j = 1}) ?_ ?_ hA hB
    · exact (α.1.continuous.comp continuous_snd).continuousOn.congr fun z hz => ite_eq_left hz
    · refine (γ.continuous.comp ((continuous_apply 0).comp continuous_fst)).continuousOn.congr
        fun z hz => ?_
      by_cases h0 : z.1 = 0
      · change g z = γ (z.1 0)
        rw [hg]
        simp only [ite_eq_left h0]
        rw [α.2 z.2 hz, h0, Pi.zero_apply, γ.source]
      · exact ite_eq_right h0
  set H : C((Fin 1 → I) × (Fin (m + 1) → I), X) :=
    ⟨fun z => g (ρ z), hgc.comp_continuous ρ.continuous h1⟩ with hH
  have hHg : ∀ z ∈ boxSet 1 (m + 1), H z = g z := fun z hz => by
    change g (ρ z) = g z
    rw [h2 z hz]
  have hc : Continuous fun w : I × (Fin (m + 1) → I) => ((fun _ : Fin 1 => w.1), w.2) :=
    (continuous_pi fun _ => continuous_fst).prodMk continuous_snd
  have hside : ∀ u : I, ∀ c ∈ Cube.boundary (Fin (m + 1)), H (fun _ => u, c) = γ u := by
    intro u c hc'
    rw [hHg (fun _ => u, c) (Or.inr hc')]
    change (if (fun _ : Fin 1 => u) = 0 then α.1 c else γ u) = γ u
    split_ifs with h
    · have hu : u = 0 := congrFun h 0
      rw [α.2 c hc', hu, γ.source]
    · rfl
  have hβ : (H.comp ⟨fun c => (fun _ => 1, c), continuous_const.prodMk continuous_id⟩) ∈
      GenLoop (Fin (m + 1)) X x' := fun c hc' => (hside 1 c hc').trans γ.target
  refine ⟨⟨_, hβ⟩, H.comp ⟨_, hc⟩, fun c => ?_, fun _ => rfl, hside⟩
  change H (fun _ => 0, c) = α.1 c
  rw [hHg (fun _ => 0, c) (Or.inl rfl)]
  exact ite_eq_left rfl

theorem Transports.symm {x x' : X} {γ : Path x x'} {α : GenLoop (Fin (m + 1)) X x}
    {β : GenLoop (Fin (m + 1)) X x'} (h : Transports γ α β) : Transports γ.symm β α := by
  obtain ⟨H, h0, h1, hb⟩ := h
  refine ⟨H.comp ⟨fun w => (unitInterval.symm w.1, w.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩,
    fun c => ?_, fun c => ?_, fun u c hc => hb _ c hc⟩
  · change H (unitInterval.symm 0, c) = β.1 c
    rw [unitInterval.symm_zero]
    exact h1 c
  · change H (unitInterval.symm 1, c) = α.1 c
    rw [unitInterval.symm_one]
    exact h0 c

theorem Transports.map {x x' : X} {γ : Path x x'} {α : GenLoop (Fin (m + 1)) X x}
    {β : GenLoop (Fin (m + 1)) X x'} (h : Transports γ α β) (f : C(X, Y)) :
    Transports (γ.map f.continuous) (genLoopMap f x α) (genLoopMap f x' β) := by
  obtain ⟨H, h0, h1, hb⟩ := h
  exact ⟨f.comp H, fun c => congrArg f (h0 c), fun c => congrArg f (h1 c),
    fun u c hc => congrArg f (hb u c hc)⟩

theorem Transports.homotopic {x x' : X} {γ : Path x x'} {α α' : GenLoop (Fin (m + 1)) X x}
    {β β' : GenLoop (Fin (m + 1)) X x'} (h : Transports γ α β) (h' : Transports γ α' β')
    (e : GenLoop.Homotopic α α') : GenLoop.Homotopic β β' := by
  classical
  obtain ⟨H, h0, h1, hb⟩ := h
  obtain ⟨H', h0', h1', hb'⟩ := h'
  obtain ⟨K⟩ := e
  obtain ⟨ρ, r1, r2⟩ := exists_boxRetraction 1 (m + 2)
  have htail : Continuous fun z : (Fin 1 → I) × (Fin (m + 2) → I) => Fin.tail z.2 :=
    continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
  have hs : Continuous fun z : (Fin 1 → I) × (Fin (m + 2) → I) => z.2 0 :=
    (continuous_apply 0).comp continuous_snd
  have hu : Continuous fun z : (Fin 1 → I) × (Fin (m + 2) → I) => z.1 0 :=
    (continuous_apply 0).comp continuous_fst
  set g : (Fin 1 → I) × (Fin (m + 2) → I) → X := fun z =>
    if z.1 = 0 then K (z.2 0, Fin.tail z.2)
    else if z.2 0 = 0 then H (z.1 0, Fin.tail z.2)
    else if z.2 0 = 1 then H' (z.1 0, Fin.tail z.2) else γ (z.1 0) with hg
  set A : Set ((Fin 1 → I) × (Fin (m + 2) → I)) := {z | z.1 = 0} with hA
  set B : Set ((Fin 1 → I) × (Fin (m + 2) → I)) := {z | z.2 0 = 0} with hB
  set C' : Set ((Fin 1 → I) × (Fin (m + 2) → I)) := {z | z.2 0 = 1} with hC
  set D : Set ((Fin 1 → I) × (Fin (m + 2) → I)) :=
    {z | Fin.tail z.2 ∈ Cube.boundary (Fin (m + 1))} with hD
  have hAc : IsClosed A := isClosed_eq continuous_fst continuous_const
  have hBc : IsClosed B := isClosed_eq hs continuous_const
  have hCc : IsClosed C' := isClosed_eq hs continuous_const
  have hDc : IsClosed D := by
    have e : D = ⋃ j : Fin (m + 1), ({z | Fin.tail z.2 j = 0} ∪ {z | Fin.tail z.2 j = 1}) := by
      ext z
      simp [hD, Cube.boundary, mem_iUnion]
    rw [e]
    exact isClosed_iUnion_of_finite fun j =>
      (isClosed_eq ((continuous_apply j).comp htail) continuous_const).union
        (isClosed_eq ((continuous_apply j).comp htail) continuous_const)
  have hK0 : ∀ c, K (0, c) = α.1 c := fun c => K.apply_zero c
  have hK1 : ∀ c, K (1, c) = α'.1 c := fun c => K.apply_one c
  have hKb : ∀ s, ∀ c ∈ Cube.boundary (Fin (m + 1)), K (s, c) = x := fun s c hc =>
    (K.eq_fst s hc).trans (α.2 c hc)
  have gA : EqOn g (fun z => K (z.2 0, Fin.tail z.2)) A := fun z hz => ite_eq_left hz
  have gB : EqOn g (fun z => H (z.1 0, Fin.tail z.2)) B := by
    intro z hz
    have hz' : z.2 0 = 0 := hz
    by_cases h : z.1 = 0
    · simp only [hg, ite_eq_left h, hz']
      rw [hK0, h, Pi.zero_apply, h0]
    · simp only [hg, ite_eq_right h, ite_eq_left hz']
  have gC : EqOn g (fun z => H' (z.1 0, Fin.tail z.2)) C' := by
    intro z hz
    have hz' : z.2 0 = 1 := hz
    have hne : z.2 0 ≠ 0 := by
      rw [hz']
      exact one_ne_zero
    by_cases h : z.1 = 0
    · simp only [hg, ite_eq_left h, hz']
      rw [hK1, h, Pi.zero_apply, h0']
    · simp only [hg, ite_eq_right h, ite_eq_right hne, ite_eq_left hz']
  have gD : EqOn g (fun z => γ (z.1 0)) D := by
    intro z hz
    have hz' : Fin.tail z.2 ∈ Cube.boundary (Fin (m + 1)) := hz
    by_cases h : z.1 = 0
    · simp only [hg, ite_eq_left h]
      rw [hKb _ _ hz', h, Pi.zero_apply, γ.source]
    · simp only [hg, ite_eq_right h]
      split_ifs
      · exact hb _ _ hz'
      · exact hb' _ _ hz'
      · rfl
  have cA : ContinuousOn g A := (K.continuous.comp (hs.prodMk htail)).continuousOn.congr gA
  have cB : ContinuousOn g B := (H.continuous.comp (hu.prodMk htail)).continuousOn.congr gB
  have cC : ContinuousOn g C' := (H'.continuous.comp (hu.prodMk htail)).continuousOn.congr gC
  have cD : ContinuousOn g D := (γ.continuous.comp hu).continuousOn.congr gD
  have hbox : boxSet 1 (m + 2) ⊆ A ∪ (B ∪ C' ∪ D) := by
    rintro z (hz | ⟨j, hj⟩)
    · exact Or.inl hz
    refine Or.inr ?_
    induction j using Fin.cases with
    | zero =>
      rcases hj with hj | hj
      · exact Or.inl (Or.inl hj)
      · exact Or.inl (Or.inr hj)
    | succ i => exact Or.inr ⟨i, hj⟩
  have hgc : ContinuousOn g (boxSet 1 (m + 2)) :=
    (cA.union_of_isClosed (((cB.union_of_isClosed cC hBc hCc).union_of_isClosed cD
      (hBc.union hCc) hDc)) hAc ((hBc.union hCc).union hDc)).mono hbox
  set G : C((Fin 1 → I) × (Fin (m + 2) → I), X) :=
    ⟨fun z => g (ρ z), hgc.comp_continuous ρ.continuous r1⟩ with hG
  have hGg : ∀ z ∈ boxSet 1 (m + 2), G z = g z := fun z hz => by
    change g (ρ z) = g z
    rw [r2 z hz]
  have hcons : Continuous fun w : I × (Fin (m + 1) → I) =>
      (Fin.cons w.1 w.2 : Fin (m + 2) → I) := by
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd
  have hmem : ∀ (s : I) (c : Fin (m + 1) → I), (s = 0 ∨ s = 1 ∨ c ∈ Cube.boundary (Fin (m + 1))) →
      ((fun _ : Fin 1 => (1 : I)), (Fin.cons s c : Fin (m + 2) → I)) ∈ boxSet 1 (m + 2) := by
    rintro s c (h | h | ⟨j, hj⟩)
    · exact Or.inr ⟨0, Or.inl h⟩
    · exact Or.inr ⟨0, Or.inr h⟩
    · exact Or.inr ⟨j.succ, by simpa using hj⟩
  have h10 : (fun _ : Fin 1 => (1 : I)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  refine ⟨{ toFun := fun w => G (fun _ => 1, Fin.cons w.1 w.2)
            continuous_toFun := G.continuous.comp (continuous_const.prodMk hcons)
            map_zero_left := fun c => ?_
            map_one_left := fun c => ?_
            prop' := fun s c hc => ?_ }⟩
  · change G (fun _ => 1, Fin.cons 0 c) = β.1 c
    rw [hGg _ (hmem 0 c (Or.inl rfl)), gB (show ((fun _ => 1, Fin.cons 0 c) : (Fin 1 → I) × (Fin (m + 2) → I)) ∈ B from
      Fin.cons_zero (α := fun _ => I) 0 c)]
    change H (1, Fin.tail (Fin.cons (0 : I) c : Fin (m + 2) → I)) = β.1 c
    rw [Fin.tail_cons, h1]
  · change G (fun _ => 1, Fin.cons 1 c) = β'.1 c
    rw [hGg _ (hmem 1 c (Or.inr (Or.inl rfl))), gC (show ((fun _ => 1, Fin.cons 1 c) : (Fin 1 → I) × (Fin (m + 2) → I)) ∈ C' from
      Fin.cons_zero (α := fun _ => I) 1 c)]
    change H' (1, Fin.tail (Fin.cons (1 : I) c : Fin (m + 2) → I)) = β'.1 c
    rw [Fin.tail_cons, h1']
  · change G (fun _ => 1, Fin.cons s c) = β.1 c
    have hcD : ((fun _ : Fin 1 => (1 : I)), (Fin.cons s c : Fin (m + 2) → I)) ∈ D := by
      change Fin.tail (Fin.cons s c : Fin (m + 2) → I) ∈ Cube.boundary (Fin (m + 1))
      rwa [Fin.tail_cons]
    rw [hGg _ (hmem s c (Or.inr (Or.inr hc))), gD hcD, β.2 c hc]
    exact γ.target

theorem bijective_homotopyGroup_of_joined (f : C(X, Y)) {x x' : X} (h : Joined x x')
    (hf : Bijective (homotopyGroupMapFun f x : π_ (m + 1) X x → π_ (m + 1) Y (f x))) :
    Bijective (homotopyGroupMapFun f x' : π_ (m + 1) X x' → π_ (m + 1) Y (f x')) := by
  obtain ⟨γ⟩ := h
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · induction a, b using Quotient.inductionOn₂ with
    | h α β =>
      obtain ⟨α₀, hα⟩ := exists_transports γ.symm α
      obtain ⟨β₀, hβ⟩ := exists_transports γ.symm β
      have h0 : GenLoop.Homotopic (genLoopMap f x α₀) (genLoopMap f x β₀) :=
        (hα.map f).homotopic (hβ.map f) (Quotient.exact hab)
      have h1 : GenLoop.Homotopic α₀ β₀ := Quotient.exact (hf.1 (a₁ := ⟦α₀⟧) (a₂ := ⟦β₀⟧)
        (Quotient.sound h0))
      have hα' : Transports γ α₀ α := by simpa using hα.symm
      have hβ' : Transports γ β₀ β := by simpa using hβ.symm
      exact Quotient.sound (hα'.homotopic hβ' h1)
  · induction b using Quotient.inductionOn with
    | h β =>
      obtain ⟨β₀, hβ⟩ := exists_transports (γ.map f.continuous).symm β
      obtain ⟨a, ha⟩ := hf.2 ⟦β₀⟧
      induction a using Quotient.inductionOn with
      | h α₀ =>
        obtain ⟨α, hα⟩ := exists_transports γ α₀
        have hβ' : Transports (γ.map f.continuous) β₀ β := by simpa using hβ.symm
        exact ⟨⟦α⟧, Quotient.sound ((hα.map f).homotopic hβ' (Quotient.exact ha))⟩

end Novikov.WallSurgery
