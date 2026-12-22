module

public import Novikov.WallSurgery.Normal.BelowMiddle.Homotopy
public import Novikov.WallSurgery.Normal.BelowMiddle.Gluing
public import Novikov.WallSurgery.Odd.Homotopy
public import Novikov.WallSurgery.Odd.StablyBasedStabilizeCover

@[expose] public section

noncomputable section

open Set Function Topology unitInterval ContinuousMap

namespace Novikov.WallSurgery.Odd.Stabilize

open Novikov.WallSurgery.Normal

universe u

theorem exists_homotopyEquiv_of_deforms {X : Type u} [TopologicalSpace X] {S T U : Set X}
    (hTS : T ⊆ S) (d : Deforms S T U) : ∃ e : T ≃ₕ S, ∀ t, (e.toFun t : X) = t := by
  obtain ⟨H, h0, h1, hfix, -⟩ := d
  let i : C(T, S) := ⟨Set.inclusion hTS, continuous_inclusion hTS⟩
  let r : C(S, T) := ⟨fun x => ⟨(H (1, x) : X), h1 x⟩,
    (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have ri : r.comp i = ContinuousMap.id T := ContinuousMap.ext fun t =>
    Subtype.ext (show (H (1, i t) : X) = t from congrArg Subtype.val (hfix 1 (i t) t.2))
  refine ⟨⟨i, r, by rw [ri], ?_⟩, fun _ => rfl⟩
  exact (show (ContinuousMap.id S).Homotopic (i.comp r) from
    ⟨⟨H, h0, fun _ => rfl⟩⟩).symm

theorem exists_homotopyEquiv_of_range {X A : Type u} [TopologicalSpace X] [TopologicalSpace A]
    [T2Space X] [CompactSpace A] (α : C(A, X)) (hα : Injective α) {S U : Set X}
    (hαS : range α ⊆ S) (d : Deforms S (range α) U) :
    ∃ e : A ≃ₕ S, ∀ a, (e.toFun a : X) = α a := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_deforms hαS d
  exact ⟨(α.continuous.isClosedEmbedding hα).isEmbedding.toHomeomorph.toHomotopyEquiv.trans e,
    fun _ => he _⟩

theorem isConnectedMap_of_decomposition {X A B Q : Type u} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q] [T2Space X] [CompactSpace A]
    [CompactSpace B] [CompactSpace Q] (α : C(A, X)) (β : C(B, X)) (au : C(Q, A)) (bl : C(Q, B))
    {O P : Set X} (hO : IsOpen O) (hP : IsOpen P) (hOP : O ∪ P = univ) (hαO : range α ⊆ O)
    (hβP : range β ⊆ P) (hα : Injective α) (hβ : Injective β) (hau : Injective au) (meet : ∀ q, α (au q) = β (bl q)) (dO : Deforms O (range α) univ)
    (dP : Deforms P (range β) O) (dC : Deforms (range β ∩ O) (range fun q => α (au q)) univ)
    {k : ℕ} (h : IsConnectedMap k bl) : IsConnectedMap k α := by
  obtain ⟨eA, hA⟩ := exists_homotopyEquiv_of_range α hα hαO dO
  obtain ⟨eB, hB⟩ := exists_homotopyEquiv_of_range β hβ hβP dP
  have dOP : Deforms (O ∩ P) (range β ∩ O) univ := by
    obtain ⟨H, h0, h1, hfix, hU⟩ := dP
    let H' : C(I × (O ∩ P : Set X), (O ∩ P : Set X)) :=
      ⟨fun z => ⟨(H (z.1, ⟨z.2.1, z.2.2.2⟩) : X), hU z.1 ⟨z.2.1, z.2.2.2⟩ z.2.2.1,
          (H (z.1, ⟨z.2.1, z.2.2.2⟩)).2⟩,
        (continuous_subtype_val.comp (H.continuous.comp (continuous_fst.prodMk
          ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))).subtype_mk _⟩
    exact ⟨H', fun x => Subtype.ext
        (show (H (0, ⟨x.1, x.2.2⟩) : X) = x from congrArg Subtype.val (h0 ⟨x.1, x.2.2⟩)),
      fun x => ⟨h1 ⟨x.1, x.2.2⟩, hU 1 ⟨x.1, x.2.2⟩ x.2.1⟩,
      fun θ x hx => Subtype.ext (show (H (θ, ⟨x.1, x.2.2⟩) : X) = x from
        congrArg Subtype.val (hfix θ ⟨x.1, x.2.2⟩ hx.1)),
      fun _ _ _ => mem_univ _⟩
  obtain ⟨e₁, h₁⟩ := exists_homotopyEquiv_of_deforms
    (show range β ∩ O ⊆ O ∩ P from subset_inter inter_subset_right (inter_subset_left.trans hβP))
    dOP
  obtain ⟨e₂, h₂⟩ := exists_homotopyEquiv_of_range (α.comp au) (hα.comp hau)
    (show range (α.comp au) ⊆ range β ∩ O from range_subset_iff.2 fun q =>
      ⟨⟨bl q, (meet q).symm⟩, hαO (mem_range_self (au q))⟩) dC
  let eQ := e₂.trans e₁
  let ι : C((O ∩ P : Set X), P) := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  have square : ι.comp eQ.toFun = eB.toFun.comp bl := ContinuousMap.ext fun q =>
    Subtype.ext (((h₁ (e₂.toFun q)).trans (h₂ q)).trans ((meet q).trans (hB (bl q)).symm))
  have hj : IsConnectedMap k (ι.comp eQ.toFun) := by
    rw [square]
    exact isConnectedMap_comp h (isConnectedMap_of_homotopyEquiv eB k)
  have hι : IsConnectedMap k ι :=
    isConnectedMap_congr ((ContinuousMap.Homotopic.refl ι).comp eQ.right_inv)
      (isConnectedMap_comp (j := eQ.invFun) (Φ := ι.comp eQ.toFun)
        (isConnectedMap_of_homotopyEquiv eQ.symm k) hj)
  have e : (⟨Subtype.val, continuous_subtype_val⟩ : C(O, X)).comp eA.toFun = α :=
    ContinuousMap.ext hA
  rw [← e]
  exact isConnectedMap_comp (isConnectedMap_of_homotopyEquiv eA k)
    (isConnectedMap_val_of_union hO hP hOP k hι)

end Novikov.WallSurgery.Odd.Stabilize
