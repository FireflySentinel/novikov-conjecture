module

public import Novikov.WallSurgery.Odd.FingerStraight
public import Novikov.WallSurgery.Odd.FingerTransport
public import Novikov.WallSurgery.Odd.FingerShrink
public import Novikov.WallSurgery.Odd.FingerTubes
public import Novikov.WallSurgery.Odd.FingerRelations
public import Novikov.WallSurgery.Odd.TrackDefs

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite
open Novikov.Wall
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open scoped Matrix unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

theorem eq_self_of_coverIsotopy_fixed {M : Type u} [TopologicalSpace M] {φ : C(M, Y)}
    (h : I → M → M) (Γ : C(I × Cover U φ, Cover U φ)) (hΓ : ∀ t y, (Γ (t, y)).1.1 = h t y.1.1)
    (hΓ0 : ∀ y, Γ (0, y) = y) (y : Cover U φ) (hy : ∀ t, h t y.1.1 = y.1.1) (t : I) :
    Γ (t, y) = y := by
  have base : ∀ s, (Γ (s, y)).1.1 = y.1.1 := fun s => (hΓ s y).trans (hy s)
  have c : Continuous fun s => (Γ (s, y)).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp
      (Γ.continuous.comp (continuous_id.prodMk continuous_const)))
  have key : (fun s => (Γ (s, y)).1.2) = fun _ => y.1.2 := by
    refine U.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq c continuous_const
      (funext fun s => ?_) 0 (congrArg (fun q : Cover U φ => q.1.2) (hΓ0 y))
    change U.proj (Γ (s, y)).1.2 = U.proj y.1.2
    rw [← (Γ (s, y)).2, base s]
    exact y.2
  exact Subtype.ext (Prod.ext (base t) (congrFun key t))

end Novikov.WallSurgery.Odd

namespace Novikov.WallSurgery.Odd

universe u v

theorem exists_fingerMove_tubes {π : Type} [CommGroup π] {Y : Type v} [TopologicalSpace Y]
    [T2Space Y] {A : Set Y} {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
    {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hk : 2 ≤ k)
    (P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z) (hP : IsConnectedMap k P.map)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f) (i j : ι) (a : π) (ε : ℤˣ) :
    ∃ (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g), coreClass g = coreClass f ∧
      hg.relations = hf.relations.comap (mulVecRight
        (upperGL (single i j (OrientedGroupRing.toGroupRing.symm
            (MonoidAlgebra.single a (ε : ℤ)) : OrientedGroupRing (1 : π →* ℤˣ))
          - sign k • (single i j (OrientedGroupRing.toGroupRing.symm
            (MonoidAlgebra.single a (ε : ℤ)) : OrientedGroupRing (1 : π →* ℤˣ)))ᴴ)).val) := by
  obtain ⟨ℓ, m, hF⟩ := exists_fingerFrame hk ε
  obtain ⟨e', he'1, he'⟩ := hF.base
  obtain ⟨h, Γ, r, hr, hs, hb, hc, hbij, h0, hi, hΓ, hΓ0, heq, ⟨O, hO, hcore, hnear, hfix⟩,
    hgerm⟩ := exists_finger_straighten hk P hP f hf i j a m ℓ hF.det
  obtain ⟨H, hH, hHΓ, hclass, hrel⟩ :=
    exists_transportedTubes P f hf h Γ hs hb hc hbij hi hΓ hΓ0 heq
  have still : ∀ y : Cover U P.map, y.1.1 ∈ O → Γ (1, y) = y := fun y hy =>
    eq_self_of_coverIsotopy_fixed h Γ hΓ hΓ0 y (fun t => hfix t _ hy) 1
  have thick : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin (k + 1))),
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
        (f i (capSphere' false x, v)).1.1 ∈ O := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x hx => ?_
    have c : Continuous fun q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin k) =>
        (f i (capSphere' false q.2, q.1)).1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp ((f i).continuous.comp
        (((contMDiff_capSphere' false).continuous.comp continuous_snd).prodMk continuous_fst)))
    exact c.continuousAt.preimage_mem_nhds
      (hO.mem_nhds (hnear x (mem_closedBall_zero_iff.1 hx)))
  obtain ⟨r₂, hr₂, hball⟩ := Metric.eventually_nhds_iff.1 thick
  have straight : IsStraightened f H i j a ℓ m (min r r₂) := by
    refine ⟨lt_min hr hr₂, fun x v hx hv => ?_, fun l hl s => ?_, fun x v hx hv => ?_⟩
    · rw [hHΓ]
      exact hgerm x v (hx.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))
    · rw [hHΓ]
      exact still _ (hcore l hl s)
    · rw [hHΓ]
      refine still _ (hball ?_ x (mem_closedBall_zero_iff.2 hx))
      rw [dist_zero_right]
      exact hv.trans_le (min_le_right _ _)
  obtain ⟨x1, z1, s1, κ, ho, hp⟩ := exists_fingerParameters hk hf hH straight
  obtain ⟨G, hG, hGH, off, inner, outer⟩ := exists_fingerTubes hf hH straight hp
  have D : IsFingerData f H i j a ℓ m (min r r₂) x1 z1 s1 κ e' :=
    ⟨hf, hH, straight, ho, hp, he'1, he', hF.mbase⟩
  have E : IsFingerTubes P f H G i j a ℓ m s1 κ x1 z1 := ⟨hG, off, inner, outer⟩
  refine ⟨G, hG, hGH.trans hclass, Submodule.ext fun x => ?_⟩
  rw [Submodule.mem_comap, mulVecRight_apply, ← hrel]
  exact relations_fingerTubes hk D E hF x

end Novikov.WallSurgery.Odd
