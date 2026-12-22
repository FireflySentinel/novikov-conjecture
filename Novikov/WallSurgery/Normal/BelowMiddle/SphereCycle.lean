module

public import Novikov.WallSurgery.Normal.BelowMiddle.Loops
public import Novikov.WallSurgery.Normal.BelowMiddle.Cubical
public import Novikov.WallSurgery.Normal.BelowMiddle.Rel
public import Novikov.WallSurgery.Odd.RelativeHurewicz

@[expose] public section

noncomputable section

open Set Function Metric Topology CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Topology.HomotopyGroup
open Novikov.Serre Novikov.Fibering.Whitehead
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Normal

open Novikov.SmoothCobordism (HandleSphere)

universe u

theorem exists_sphere_cycle {F : Type} [TopologicalSpace F] [PathConnectedSpace F] (n : ℕ) (x : F)
    (sc : 1 ≤ n → SimplyConnectedSpace F)
    (acyc : ∀ k < n, ∀ w : NChains ℤ F (k + 1), boundary ℤ F k w = 0 →
      ∃ v, boundary ℤ F (k + 1) v = w)
    (z : NChains ℤ F (n + 1)) (hz : boundary ℤ F n z = 0) :
    ∃ (G : C(HandleSphere (n + 2), F)) (κ : NChains ℤ (HandleSphere (n + 2)) (n + 1))
      (e : NChains ℤ F (n + 2)), boundary ℤ _ n κ = 0 ∧
        z = pushChains G (n + 1) κ + boundary ℤ F (n + 1) e := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨l, e, he⟩ := exists_loop_homologous x z hz
    obtain ⟨col, p₀, hb, hs, hi⟩ := Novikov.HomotopySphere.EvenSurgery.exists_simplex_collapse 0
    obtain ⟨d, hd⟩ := Novikov.HomotopySphere.EvenSurgery.exists_simplex_cube_homeomorph 1
    have hq : IsQuotientMap col := col.continuous.isClosedMap.isQuotientMap col.continuous hs
    let g : C(Simplex 1, F) := ⟨fun y => l (d y 0),
      l.continuous.comp ((continuous_apply 0).comp d.continuous)⟩
    have gb : ∀ y ∈ SimplexBoundary.boundary 1, g y = x := by
      intro y hy
      obtain ⟨j, hj⟩ := (hd y).1 hy
      rw [Subsingleton.elim j 0] at hj
      rcases hj with h | h
      · change l (d y 0) = x
        rw [h, l.source]
      · change l (d y 0) = x
        rw [h, l.target]
    have fac : FactorsThrough g col := fun a b hab => by
      rcases hi a b hab with h | ⟨ha, hb'⟩
      · rw [h]
      · rw [gb a ha, gb b hb']
    let G : C(HandleSphere 2, F) := hq.lift g fac
    have hG : G.comp col = g := hq.lift_comp _ fac
    let w : Cube (HandleSphere 2) 1 := col.comp ⟨d.symm, d.symm.continuous⟩
    have wend : ∀ (ε : Bool) v, face 0 ε w v = p₀ := by
      intro ε v
      refine hb _ ((hd _).2 ⟨0, ?_⟩)
      change d (d.symm (faceInclusion 0 ε v)) 0 = 0 ∨ d (d.symm (faceInclusion 0 ε v)) 0 = 1
      rw [d.apply_symm_apply, faceInclusion_apply, Fin.insertNth_apply_same]
      cases ε
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine ⟨G, cube w, e, ?_, ?_⟩
    · have f : face 0 false w = face 0 true w :=
        ContinuousMap.ext fun v => (wend false v).trans (wend true v).symm
      rw [boundary_cube, cubeBoundary_eq_sum, Fin.sum_univ_one, f, sub_self, smul_zero]
    · rw [he, pushChains_cube]
      refine congrArg (fun y => cube y + boundary ℤ F 1 e) (ContinuousMap.ext fun v => ?_)
      change l (v 0) = G (col (d.symm v))
      refine Eq.trans ?_ (DFunLike.congr_fun hG (d.symm v)).symm
      change _ = l (d (d.symm v) 0)
      rw [d.apply_symm_apply]
  · have := sc hn
    have hH : ∀ i, 0 < i → i < n + 1 → Subsingleton (Homology ℤ F i) := by
      intro i h0 hi
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact subsingleton_homology_of_cubicalBoundary k (acyc k (by omega))
    have vanish := Novikov.HomotopySphere.EvenSurgery.vanishes_of_homology_lt x (n + 1) hH
    have null : ∀ m ≤ n + 1, ∀ v : C(SimplexBoundary.boundary m, F),
        ∃ w, v.Homotopic (ContinuousMap.const _ w) := by
      intro m hm v
      obtain ⟨H⟩ := Hurewicz.SimplexHomotopies.exists_of_vanishes (x := x) (p := fun i => i < m)
        (n := m) (fun i _ hi => vanish i (by omega)) (fun _ _ hi => by omega)
      exact ⟨x, homotopic_const_boundary x m H v⟩
    have tz : Chains.boundary ℤ n (theta F (n + 1) z) = 0 := by
      rw [boundary_theta, hz, map_zero]
    have zc : theta F (n + 1) z ∈ (singularComplex ℤ F).cycles (n + 1) :=
      ((singularComplex ℤ F).mem_cycles_succ n _).2 tz
    obtain ⟨g, w, -, hg⟩ := Novikov.WallSurgery.Odd.exists_sphere_map_of_boundary_null hn null
      ((singularComplex ℤ F).cycleClass _ zc)
    obtain ⟨s₀, hs₀, rfl⟩ := (singularComplex ℤ (HandleSphere (n + 2))).exists_representative
      (n + 1) w
    obtain ⟨s, hs, e⟩ : ∃ (s : Chains ℤ (HandleSphere (n + 2)) (n + 1))
        (hs : s ∈ (singularComplex ℤ (HandleSphere (n + 2))).cycles (n + 1)),
        (singularComplex ℤ (HandleSphere (n + 2))).cycleClass s hs =
          (singularComplex ℤ (HandleSphere (n + 2))).cycleClass s₀ hs₀ := ⟨s₀, hs₀, rfl⟩
    rw [← e] at hg
    have ds : Chains.boundary ℤ n s = 0 :=
      ((singularComplex ℤ (HandleSphere (n + 2))).mem_cycles_succ n _).1 hs
    obtain ⟨κ, hκ, b, hb⟩ := exists_theta_eq n s ds
    have h₁ : (inducedMap ℤ g).homologyMap (n + 1)
        ((singularComplex ℤ (HandleSphere (n + 2))).cycleClass s hs) =
        (singularComplex ℤ F).cycleClass _ zc := hg
    replace h₁ := ((inducedMap ℤ g).homologyMap_cycleClass hs).symm.trans h₁
    have gs : push ℤ g (n + 1) s ∈ (singularComplex ℤ F).cycles (n + 1) :=
      ((singularComplex ℤ F).mem_cycles_succ n _).2 (by
        change Chains.boundary ℤ n (push ℤ g (n + 1) s) = 0
        rw [← push_boundary, ds, map_zero])
    have h₂ := (singularComplex ℤ F).cycleClass_eq_zero_iff (x := push ℤ g (n + 1) s -
      theta F (n + 1) z) (Submodule.sub_mem _ gs zc)
    obtain ⟨b₀, hb₀⟩ := h₂.1 (by
      refine (map_sub ((singularComplex ℤ F).quotientMap (n + 1)) ⟨_, gs⟩ ⟨_, zc⟩).trans ?_
      exact sub_eq_zero.2 h₁)
    obtain ⟨b', hb'⟩ : ∃ b' : Chains ℤ F (n + 2), Chains.boundary ℤ (n + 1) b' =
        push ℤ g (n + 1) s - theta F (n + 1) z := ⟨b₀, hb₀⟩
    have diff : theta F (n + 1) (z - pushChains g (n + 1) κ) =
        Chains.boundary ℤ (n + 1) (-(b' + push ℤ g (n + 2) b)) := by
      rw [map_sub, ← push_theta, hb, map_add, push_boundary, map_neg, map_add, hb']
      abel
    have cyc : boundary ℤ F n (z - pushChains g (n + 1) κ) = 0 := by
      have e : boundary ℤ F n (pushChains g (n + 1) κ) =
          pushChains g n (boundary ℤ _ n κ) := LinearMap.congr_fun (boundary_pushChains g n) κ
      rw [map_sub, hz, e, hκ, map_zero, sub_zero]
    obtain ⟨e, he⟩ := exists_boundary_of_theta n _ cyc _ diff
    exact ⟨g, κ, e, hκ, by rw [← he]; abel⟩

end Novikov.WallSurgery.Normal
