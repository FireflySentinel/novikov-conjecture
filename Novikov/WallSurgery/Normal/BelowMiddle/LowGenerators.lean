module

public import Novikov.WallSurgery.Normal.BelowMiddle.LowData
public import Novikov.WallSurgery.Normal.BelowMiddle.LowFinite

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module OAI.Topology.VanKampen
open scoped unitInterval

namespace Novikov.WallSurgery.Normal

universe u v

open Novikov.TopologicalMicrobundle

variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X] [CompactSpace M]
  [CompactSpace X]

omit [CompactSpace M] in
theorem exists_sphereGenerators_zero (hX : IsEuclideanNeighborhoodRetract X) (φ : C(M, X)) :
    ∃ (n : ℕ) (α : Fin n → SphereDatum φ 0), IsSphereGenerating φ α := by
  obtain ⟨n, y, hy⟩ := exists_joined_representatives hX
  refine ⟨n, fun j => datumZero φ (y j), fun Z _ i Φ _ _ htriv q hq β => ?_⟩
  obtain rfl : q = 0 := Nat.le_zero.1 hq
  obtain ⟨j, hj⟩ := hy (β.disc centerZero)
  obtain ⟨z, hz⟩ := (SphereDatum.isTrivial_zero_iff _).1 (htriv j)
  have hz' : Joined (Φ z) (y j) := hz
  exact (SphereDatum.isTrivial_zero_iff β).2 ⟨z, hz'.trans hj⟩

omit [CompactSpace X] in
theorem Quotient_map_trans {Z : Type*} [TopologicalSpace Z] {a b c : Z}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) (f : C(Z, X)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_trans, Path.map_trans]

omit [CompactSpace X] in
theorem Quotient_map_symm {Z : Type*} [TopologicalSpace Z] {a b : Z}
    (p : Path.Homotopic.Quotient a b) (f : C(Z, X)) : p.symm.map f = (p.map f).symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => rfl

theorem exists_sphereGenerators_one (hM : IsEuclideanNeighborhoodRetract M)
    (hX : IsEuclideanNeighborhoodRetract X) (φ : C(M, X)) (h : IsConnectedBelowMap 1 φ) :
    ∃ (n : ℕ) (α : Fin n → SphereDatum φ 1), IsSphereGenerating φ α := by
  classical
  obtain ⟨nm, m, hm⟩ := exists_joined_representatives hM
  choose S hSf hScl using fun a : Fin nm => (loops_finite_of_enr hX (φ (m a))).2
  have hγ : ∀ a (g : S a), ∃ γ : Path (φ (m a)) (φ (m a)),
      toLoop (Path.Homotopic.Quotient.mk γ) = g.1 := fun a g => by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (ofLoop g.1)
    exact ⟨γ, by rw [hγ]; rfl⟩
  choose γ hγ using hγ
  let P := {w : Fin nm × Fin nm // Joined (φ (m w.1)) (φ (m w.2))}
  have : ∀ a, Finite (S a) := fun a => (hSf a).to_subtype
  let d : P ⊕ (Σ a : Fin nm, S a) → SphereDatum φ 1 :=
    Sum.elim (fun w => datumOne (m w.1.1) (m w.1.2) w.2.somePath)
      (fun s => datumOne (m s.1) (m s.1) (γ s.1 s.2))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (P ⊕ (Σ a : Fin nm, S a))
  refine ⟨n, fun j => d (e.symm j), fun Z _ i Φ hΦ hi htriv q hq β => ?_⟩
  subst hΦ
  have htriv' : ∀ w, ((d w).push i Φ rfl).IsTrivial := fun w => by
    have h' : ((d (e.symm (e w))).push i Φ rfl).IsTrivial := htriv (e w)
    rwa [e.symm_apply_apply] at h'
  have hX0 : ∀ x : X, ∃ m0, Joined (Φ (i m0)) x := fun x =>
    (SphereDatum.isTrivial_zero_iff _).1 (h 0 one_pos (datumZero _ x))
  have hZ0 : ∀ z : Z, ∃ a, Joined (i (m a)) z := fun z => by
    obtain ⟨m0, h0⟩ := (SphereDatum.isTrivial_zero_iff _).1 (hi 0 one_pos (datumZero i z))
    obtain ⟨a, ha⟩ := hm m0
    exact ⟨a, (ha.map i.continuous).trans h0⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq with rfl | rfl
  · obtain ⟨m0, h0⟩ := hX0 (β.disc centerZero)
    exact (SphereDatum.isTrivial_zero_iff β).2 ⟨i m0, h0⟩
  let Lifts (z z' : Z) : Prop := ∀ q : Path.Homotopic.Quotient (Φ z) (Φ z'),
    ∃ p : Path.Homotopic.Quotient z z', p.map Φ = q
  have conj : ∀ a a' z z', Lifts a a' → Joined a z → Joined a' z' → Lifts z z' := by
    rintro a a' z z' hL ⟨u⟩ ⟨v⟩ q
    obtain ⟨p, hp⟩ := hL (((Path.Homotopic.Quotient.mk u).map Φ).trans
      (q.trans ((Path.Homotopic.Quotient.mk v).map Φ).symm))
    refine ⟨(Path.Homotopic.Quotient.mk u).symm.trans (p.trans (Path.Homotopic.Quotient.mk v)), ?_⟩
    rw [Quotient_map_trans, Quotient_map_trans, Quotient_map_symm, hp]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have main : ∀ a b, Lifts (i (m a)) (i (m b)) := by
    intro a b q
    have hj : Joined (Φ (i (m a))) (Φ (i (m b))) := by
      induction q using Path.Homotopic.Quotient.ind with | mk q => exact ⟨q⟩
    obtain ⟨p0, hp0⟩ := exists_lift_of_isTrivial_datumOne (htriv' (Sum.inl ⟨(a, b), hj⟩))
    have hp0' : (Path.Homotopic.Quotient.mk p0).map Φ =
        Path.Homotopic.Quotient.mk hj.somePath := Path.Homotopic.Quotient.eq.2 hp0
    let F : Loops Z (i (m a)) →* Loops X (Φ (i (m a))) :=
      MonoidHom.op (FundamentalGroup.map Φ (i (m a)))
    have hF : F.range = ⊤ := by
      refine eq_top_iff.2 ((hScl a).ge.trans ((Subgroup.closure_le _).2 fun g hg => ?_))
      obtain ⟨pg, hpg⟩ := exists_lift_of_isTrivial_datumOne (htriv' (Sum.inr ⟨a, ⟨g, hg⟩⟩))
      refine ⟨toLoop (Path.Homotopic.Quotient.mk pg), ?_⟩
      refine Eq.trans ?_ (hγ a ⟨g, hg⟩)
      exact congrArg toLoop (Path.Homotopic.Quotient.eq.2 hpg)
    obtain ⟨w, hw⟩ : toLoop (q.trans (Path.Homotopic.Quotient.mk hj.somePath).symm) ∈ F.range :=
      hF ▸ Subgroup.mem_top _
    have hw' : (ofLoop w).map Φ = q.trans (Path.Homotopic.Quotient.mk hj.somePath).symm :=
      congrArg ofLoop hw
    refine ⟨(ofLoop w).trans (Path.Homotopic.Quotient.mk p0), ?_⟩
    rw [Quotient_map_trans, hw', hp0', Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  refine (SphereDatum.isTrivial_one_iff β).2 ?_
  obtain ⟨a, ha⟩ := hZ0 (β.sphere minusOne)
  obtain ⟨b, hb⟩ := hZ0 (β.sphere plusOne)
  obtain ⟨p, hp⟩ := conj _ _ _ _ (main a b) ha hb (Path.Homotopic.Quotient.mk β.discPath)
  obtain ⟨p', rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  exact ⟨p', Path.Homotopic.Quotient.exact hp⟩

end Novikov.WallSurgery.Normal
