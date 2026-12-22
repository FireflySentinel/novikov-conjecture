module

public import Novikov.SerreClass.PathFibration

@[expose] public section

noncomputable section

open Set ContinuousMap
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

universe u

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {e : E}

theorem IsSerreFibration.exact_total (hp : IsSerreFibration p) (n : ℕ) (a : π_ (n + 1) E e)
    (ha : homotopyGroupMap p e n a = 1) :
    ∃ b : π_ (n + 1) (Fibre p e) (fibreBase p e),
      homotopyGroupMap (fibreInclusion p e) (fibreBase p e) n b = a := by
  induction a using Quotient.inductionOn with
  | h γ =>
    have hγ : GenLoop.Homotopic (genLoopMap p e γ) GenLoop.const := Quotient.exact ha
    obtain ⟨H⟩ := hγ
    let f : C((Fin 1 → I) × (Fin (n + 1) → I), B) :=
      ⟨fun z => H (z.1 0, z.2), H.continuous.comp
        (((continuous_apply 0).comp continuous_fst).prodMk continuous_snd)⟩
    let g : (Fin 1 → I) × (Fin (n + 1) → I) → E := fun z => if z.1 = 0 then γ.1 z.2 else e
    have side : ∀ z : (Fin 1 → I) × (Fin (n + 1) → I),
        (∃ j, z.2 j = 0 ∨ z.2 j = 1) → g z = e := by
      intro z hz
      change ite _ _ _ = _
      split_ifs
      · exact γ.2 _ hz
      · rfl
    have gc : ContinuousOn g (boxSet 1 (n + 1)) := by
      have c1 : IsClosed {z : (Fin 1 → I) × (Fin (n + 1) → I) | z.1 = 0} :=
        isClosed_eq continuous_fst continuous_const
      have c2 : ∀ j : Fin (n + 1),
          IsClosed {z : (Fin 1 → I) × (Fin (n + 1) → I) | z.2 j = 0 ∨ z.2 j = 1} := fun j =>
        (isClosed_eq ((continuous_apply j).comp continuous_snd) continuous_const).union
          (isClosed_eq ((continuous_apply j).comp continuous_snd) continuous_const)
      have k1 : ContinuousOn g {z | z.1 = 0} :=
        (γ.1.continuous.comp continuous_snd).continuousOn.congr fun z hz => ite_eq_left hz
      have k2 : ContinuousOn g (⋃ j : Fin (n + 1), {z | z.2 j = 0 ∨ z.2 j = 1}) :=
        (locallyFinite_of_finite _).continuousOn_iUnion c2 fun j =>
          (continuousOn_const (c := e)).congr fun z hz => side z ⟨j, hz⟩
      refine (k1.union_of_isClosed k2 c1 (isClosed_iUnion_of_finite c2)).mono ?_
      rintro z (h | ⟨j, hj⟩)
      · exact Or.inl h
      · exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
    have bdry : ∀ (s : I) (t : Fin (n + 1) → I), t ∈ Cube.boundary (Fin (n + 1)) →
        H (s, t) = p e := fun s t ht => by
      rw [H.eq_fst _ ht]
      exact congrArg p (γ.2 _ ht)
    have gp : ∀ z ∈ boxSet 1 (n + 1), p (g z) = f z := by
      intro z hz
      by_cases h : z.1 = 0
      · have h0 : z.1 0 = 0 := by rw [h]; rfl
        change p (ite _ _ _) = H (z.1 0, z.2)
        rw [ite_eq_left h, h0, H.apply_zero]
        rfl
      · have hz' : z.2 ∈ Cube.boundary (Fin (n + 1)) := hz.resolve_left h
        rw [side z hz']
        exact (bdry _ _ hz').symm
    obtain ⟨h, h1, h2⟩ := hp.lift_box 1 (n + 1) f g gc gp
    let move : C(I × (Fin (n + 1) → I), (Fin 1 → I) × (Fin (n + 1) → I)) :=
      ⟨fun q => (fun _ => q.1, q.2),
        (continuous_pi fun _ => continuous_fst).prodMk continuous_snd⟩
    have hside : ∀ (s : I) (t : Fin (n + 1) → I), t ∈ Cube.boundary (Fin (n + 1)) →
        h (move (s, t)) = e := fun s t ht => by
      have hb : ∃ j, t j = 0 ∨ t j = 1 := ht
      rw [h2 _ (Or.inr hb)]
      exact side _ hb
    have fib : ∀ t, p (h (move (1, t))) = p e := by
      intro t
      rw [h1]
      change H (1, t) = p e
      rw [H.apply_one]
      rfl
    let δ : GenLoop (Fin (n + 1)) (Fibre p e) (fibreBase p e) :=
      ⟨⟨fun t => ⟨h (move (1, t)), fib t⟩, (h.continuous.comp (move.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
        fun t ht => Subtype.ext (hside 1 t ht)⟩
    refine ⟨⟦δ⟧, Quotient.sound (Nonempty.intro ?_ : GenLoop.Homotopic
      (genLoopMap (fibreInclusion p e) (fibreBase p e) δ) γ)⟩
    refine ContinuousMap.HomotopyRel.symm
      { toFun := fun q => h (move q)
        continuous_toFun := h.continuous.comp move.continuous
        map_zero_left := fun t => ?_
        map_one_left := fun t => rfl
        prop' := fun s t ht => (hside s t ht).trans (γ.2 t ht).symm }
    have mem : move (0, t) ∈ boxSet 1 (n + 1) := Or.inl rfl
    change h (move (0, t)) = γ.1 t
    rw [h2 _ mem]
    exact ite_eq_left rfl

end Novikov.Serre
