module

public import Novikov.WallSurgery.Tori.Normal.FrameVanishing
public import Novikov.WallSurgery.Tori.Normal.CollapseDegree
public import Novikov.SerreClass.KMain
public import Novikov.HomotopySphere.Framed.Obstruction.Gauss

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval Matrix Novikov.PontryaginDef
open Novikov.HomotopySphere
open scoped Topology Topology.Homotopy

namespace Novikov.WallSurgery.Tori

theorem cubeCollapse_surjective (N : ℕ) [NeZero N] : Surjective (cubeCollapse N) := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact ⟨0, cubeCollapse_boundary ⟨0, Or.inl rfl⟩⟩
  | coe v =>
    refine ⟨cubeEmbedding N v, ?_⟩
    change extend (cubeEmbedding N) (fun x => (x : OnePoint (Fin N → ℝ)))
      (fun _ => OnePoint.infty) (cubeEmbedding N v) = v
    exact (isOpenEmbedding_cubeEmbedding N).injective.extend_apply _ _ v

theorem cube_interior_or_boundary {N : ℕ} (t : Fin N → I) :
    (∃ v, cubeEmbedding N v = t) ∨ t ∈ Cube.boundary (Fin N) := by
  by_cases inner : ∀ i, (t i : ℝ) ∈ Ioo (0 : ℝ) 1
  · have : ∀ i, ∃ u, unitInterval.sigmoid u = t i := fun i => by
      have h : t i ∈ range unitInterval.sigmoid := by
        rw [unitInterval.range_sigmoid]
        exact inner i
      exact h
    choose u hu using this
    exact Or.inl ⟨u, funext hu⟩
  · obtain ⟨i, hi⟩ := not_forall.1 inner
    refine Or.inr ⟨i, ?_⟩
    rcases (t i).2.1.eq_or_lt with h0 | h0
    · exact Or.inl (Subtype.ext h0.symm)
    rcases (t i).2.2.eq_or_lt with h1 | h1
    · exact Or.inr (Subtype.ext h1)
    exact (hi ⟨h0, h1⟩).elim

theorem exists_descent_cubeCollapse {N : ℕ} [NeZero N] {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {y : Y} (F : C(Fin N → I, Y)) (hF : ∀ t ∈ Cube.boundary (Fin N), F t = y) :
    ∃ G : C(OnePoint (Fin N → ℝ), Y), ∀ t, G (cubeCollapse N t) = F t := by
  have q : IsQuotientMap (cubeCollapse N) :=
    (cubeCollapse N).continuous.isClosedMap.isQuotientMap (cubeCollapse N).continuous
      (cubeCollapse_surjective N)
  have inner : ∀ v, cubeCollapse N (cubeEmbedding N v) = (v : OnePoint (Fin N → ℝ)) := by
    intro v
    change extend (cubeEmbedding N) (fun x => (x : OnePoint (Fin N → ℝ)))
      (fun _ => OnePoint.infty) (cubeEmbedding N v) = v
    exact (isOpenEmbedding_cubeEmbedding N).injective.extend_apply _ _ v
  have fib : ∀ t t', cubeCollapse N t = cubeCollapse N t' → F t = F t' := by
    intro t t' h
    rcases cube_interior_or_boundary t with ⟨v, rfl⟩ | b <;>
      rcases cube_interior_or_boundary t' with ⟨v', rfl⟩ | b'
    · rw [inner, inner] at h
      rw [OnePoint.coe_injective h]
    · rw [inner, cubeCollapse_boundary b'] at h
      exact (OnePoint.coe_ne_infty _ h).elim
    · rw [inner, cubeCollapse_boundary b] at h
      exact (OnePoint.infty_ne_coe _ h).elim
    · rw [hF _ b, hF _ b']
  let G : OnePoint (Fin N → ℝ) → Y := fun z => F (surjInv (cubeCollapse_surjective N) z)
  have hG : ∀ t, G (cubeCollapse N t) = F t := fun t =>
    fib _ _ (surjInv_eq (cubeCollapse_surjective N) _)
  exact ⟨⟨G, q.continuous_iff.2 (F.continuous.congr fun t => (hG t).symm)⟩, hG⟩

theorem exists_torusCollapse (N : ℕ) :
    ∃ c : C(Torus N, OnePoint (Fin N → ℝ)), ∀ t, c (cubeTorus N t) = cubeCollapse N t := by
  obtain ⟨G, hG, -⟩ := exists_torus_descent (Y := Unit) (x := (OnePoint.infty : OnePoint (Fin N → ℝ)))
    ((cubeCollapse N).comp ContinuousMap.snd) fun _ t ht => cubeCollapse_boundary ht
  exact ⟨G.comp ((ContinuousMap.const _ ()).prodMk (ContinuousMap.id _)), fun t => hG () t⟩

theorem isOfFinOrder_torusLoop_of_frameVanishing {m K d s : ℕ} (hd : m = K + d)
    (hK : s + 1 + 1 < K) (hd' : s + 1 + 1 < d) {x : NormalGrass m K}
    (Q : C(Torus (s + 1), NormalGrass m K)) (hQ : ∀ w, (∃ j, w j = 0) → Q w = x)
    (hv : FrameVanishing d Q) : IsOfFinOrder (loopClass (torusLoop Q hQ)) := by
  have K0 : 0 < K := by omega
  have x0 : Q 0 = x := hQ 0 ⟨0, rfl⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have double := class_torusLoop_scale Q hQ Finset.univ 2
    have two : 2 ^ (Finset.univ : Finset (Fin (0 + 1))).card = 2 := by simp
    rw [two] at double
    obtain ⟨L, hL⟩ := exists_planeForget_lift_double K0 Q
    have : SimplyConnectedSpace (OrientedPlane m K) :=
      simplyConnectedSpace_orientedPlane m K d K0 (by omega) (by omega)
    have wedge : ∀ w : Torus 1, (∃ j, w j = 0) → L w = L 0 := by
      rintro w ⟨j, hj⟩
      have e : w = 0 := funext fun i => by
        rw [Subsingleton.elim i j]
        exact hj
      rw [e]
    have : Subsingleton (π_ 1 (OrientedPlane m K) (L 0)) :=
      (HomotopyGroup.pi1EquivFundamentalGroup (X := OrientedPlane m K) (x := L 0)).subsingleton
    have base : planeForget m K (L 0) = x := by
      rw [hL, smul_zero, x0]
    subst base
    have triv : loopClass (torusLoop L wedge) = 1 := Subsingleton.elim (α := π_ 1 _ (L 0)) _ _
    have image : Novikov.Serre.homotopyGroupMap (planeForget m K) (L 0) 0
        (loopClass (torusLoop L wedge)) =
        loopClass (torusLoop (Q.comp (torusScale Finset.univ 2))
          (torusScale_vanishes hQ Finset.univ 2)) := by
      refine congrArg loopClass (GenLoop.ext _ _ fun t => ?_)
      change planeForget m K (L (cubeTorus 1 t)) = Q (torusScale Finset.univ 2 (cubeTorus 1 t))
      rw [hL]
      refine congrArg Q (funext fun i => ?_)
      exact (ite_eq_left (Finset.mem_univ i)).symm
    rw [triv, map_one] at image
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩
    rw [← double]
    exact image.symm
  · have hN : 2 ≤ s + 1 := by omega
    obtain ⟨β, hβ⟩ := exists_descent_cubeCollapse (N := s + 1) (y := x)
      (Q.comp (cubeTorus (s + 1))) fun t ht => (torusLoop Q hQ).2 t ht
    obtain ⟨c, hc⟩ := exists_torusCollapse (s + 1)
    have factor : Q = β.comp c := by
      ext1 z
      obtain ⟨t, rfl⟩ := cubeTorus_surjective (s + 1) z
      change _ = β (c (cubeTorus (s + 1) t))
      rw [hc, hβ]
      rfl
    obtain ⟨L, hL⟩ := exists_planeForget_lift_sphere K0 hN β
    have lifted : (planeForget m K).comp (L.comp c) = Q := by
      rw [factor]
      exact ContinuousMap.ext fun z => hL (c z)
    subst hd
    have vanish := (frameVanishing_planeForget_iff (d := d) rfl (L.comp c)).1 (lifted ▸ hv)
    have finite : IsOfFinOrder (sphereClass L) := by
      refine isOfFinOrder_of_pontryagin_eq_zero hN hK hd' L fun j hj z hz hn => ?_
      have inj : Injective (rationalCohomologyMap (TopCat.ofHom c) (s + 1)) := by
        obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by omega⟩
        exact injective_cohomology_collapse c hc
      have inj' : ∀ q, q = s + 1 → Injective (rationalCohomologyMap (TopCat.ofHom c) q) :=
        fun q e => e ▸ inj
      refine inj' _ hj ?_
      rw [map_zero, ← Novikov.Serre.cohomologyMap_comp]
      exact vanish j z hz hn
    have base : planeForget (K + d) K (L OnePoint.infty) = x := by
      rw [hL, ← cubeCollapse_boundary (n := s + 1) (y := 0) ⟨0, Or.inl rfl⟩, hβ]
      exact (torusLoop Q hQ).2 0 ⟨0, Or.inl rfl⟩
    subst base
    have image : Novikov.Serre.homotopyGroupMap (planeForget (K + d) K) (L OnePoint.infty) s
        (sphereClass L) = loopClass (torusLoop Q hQ) := by
      refine congrArg loopClass (GenLoop.ext _ _ fun t => ?_)
      change planeForget (K + d) K (L (cubeCollapse (s + 1) t)) = Q (cubeTorus (s + 1) t)
      rw [hL, hβ]
      rfl
    rw [← image]
    exact MonoidHom.isOfFinOrder _ finite

end Novikov.WallSurgery.Tori
