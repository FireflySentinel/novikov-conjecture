module

public import Novikov.WallSurgery.Normal.BelowMiddle.Defs
public import Novikov.WallSurgery.Normal.BelowMiddle.LowFinite
public import Novikov.WallSurgery.Normal.OpenCover

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped unitInterval

namespace Novikov.WallSurgery.Normal

universe u v w

open Novikov.TopologicalMicrobundle Novikov.Fibering.SimplyConnected
open OAI.Topology.VanKampen (Loops toLoop ofLoop)
open SmoothCobordism (HandleSphere)

section Data

variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X] {φ : C(M, X)}

theorem exists_joined_image_of_isConnectedBelowMap {q : ℕ} (h : IsConnectedBelowMap q φ)
    (hq : 0 < q) (x : X) : ∃ m, Joined (φ m) x := by
  have empty : IsEmpty (HandleSphere 0) := ⟨fun z => by
    have hz := mem_sphere_zero_iff_norm.1 z.2
    rw [Subsingleton.elim z.1 0, norm_zero] at hz
    exact zero_ne_one hz⟩
  let α : SphereDatum φ 0 :=
    { sphere := ⟨fun z => isEmptyElim z, continuous_of_discreteTopology⟩
      disc := ContinuousMap.const _ x
      disc_sphere := fun z => isEmptyElim z }
  obtain ⟨g, -, ⟨H⟩⟩ := h 0 hq α
  let o : closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  exact ⟨g o, ⟨{ toFun := fun t => H (t, o)
                 continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
                 source' := H.apply_zero _
                 target' := H.apply_one _ }⟩⟩

theorem surjective_push_of_isConnectedBelowMap_two (h : IsConnectedBelowMap 2 φ) (a : M) :
    Surjective (push φ a) := by
  intro g
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (ofLoop g)
  obtain ⟨e, he⟩ := exists_cube_ball_homeomorph 1
  have hbd (z : HandleSphere 1) : e.symm (sphereToBall z) 0 = 0 ∨
      e.symm (sphereToBall z) 0 = 1 := by
    obtain ⟨j, hj⟩ := (he (e.symm (sphereToBall z))).1 (by
      rw [e.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 z.2)
    rwa [Subsingleton.elim j 0] at hj
  have hend (t : I) (ht : t = 0 ∨ t = 1) : (e fun _ => t).1 ∈
      sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    mem_sphere_zero_iff_norm.2 ((he _).2 ⟨0, ht⟩)
  let α : SphereDatum φ 1 :=
    { sphere := ContinuousMap.const _ a
      disc := ⟨fun x => p (e.symm x 0),
        p.continuous.comp ((continuous_apply 0).comp e.symm.continuous)⟩
      disc_sphere := fun z => by
        change p (e.symm (sphereToBall z) 0) = φ a
        rcases hbd z with h | h
        · rw [h, p.source]
        · rw [h, p.target] }
  obtain ⟨k, hk, ⟨H⟩⟩ := h 1 one_lt_two α
  have hc : Continuous fun t : I => e fun _ => t :=
    e.continuous.comp (continuous_pi fun _ => continuous_id)
  let γ : Path a a :=
    { toFun := fun t => k (e fun _ => t)
      continuous_toFun := k.continuous.comp hc
      source' := hk ⟨_, hend 0 (Or.inl rfl)⟩
      target' := hk ⟨_, hend 1 (Or.inr rfl)⟩ }
  have hγ : (γ.map φ.continuous).Homotopic p := by
    refine ⟨⟨⟨⟨fun w => H (w.1, e fun _ => w.2),
      H.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))⟩,
      fun t => H.apply_zero _, fun t => ?_⟩, fun s t ht => ?_⟩⟩
    · refine (H.apply_one _).trans ?_
      change p (e.symm (e fun _ => t) 0) = p t
      rw [e.symm_apply_apply]
    · rcases ht with rfl | rfl
      · exact H.eq_fst s ⟨⟨_, hend 0 (Or.inl rfl)⟩, rfl⟩
      · exact H.eq_fst s ⟨⟨_, hend 1 (Or.inr rfl)⟩, rfl⟩
  refine ⟨toLoop (Path.Homotopic.Quotient.mk γ), ?_⟩
  have key : Path.Homotopic.Quotient.mk (γ.map φ.continuous) = ofLoop g :=
    (Path.Homotopic.Quotient.eq.2 hγ).trans hp
  exact congrArg toLoop key

theorem exists_loopDatum {a : M} (l : Path a a)
    (F : (l.map φ.continuous).Homotopy (Path.refl (φ a))) :
    ∃ α : SphereDatum φ 2, ∀ (Z : Type w) [TopologicalSpace Z] (i : C(M, Z)) (Φ : C(Z, X))
      (h : Φ.comp i = φ), (α.push i Φ h).IsTrivial →
        (l.map i.continuous).Homotopic (Path.refl (i a)) := by
  classical
  obtain ⟨e, he⟩ := exists_cube_ball_homeomorph 2
  let c (j : Fin 2) : HandleSphere 2 → I := fun z => e.symm (sphereToBall z) j
  have hc (j) : Continuous (c j) := (continuous_apply j).comp
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hbd (z : HandleSphere 2) : c 0 z = 0 ∨ c 0 z = 1 ∨ c 1 z = 0 ∨ c 1 z = 1 := by
    obtain ⟨j, hj⟩ := (he (e.symm (sphereToBall z))).1 (by
      rw [e.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 z.2)
    fin_cases j
    · rcases hj with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr hj)
  have hf : Continuous fun z => if c 0 z = 0 then l (c 1 z) else a := by
    refine continuous_if (fun z hz => ?_) (l.continuous.comp (hc 1)).continuousOn
      continuousOn_const
    have h0 : c 0 z = 0 :=
      (isClosed_eq (hc 0) continuous_const).closure_subset (frontier_subset_closure hz)
    have h1 : c 0 z = 1 ∨ c 1 z = 0 ∨ c 1 z = 1 := by
      have hcl : IsClosed {y | c 0 y = 1 ∨ c 1 y = 0 ∨ c 1 y = 1} :=
        (isClosed_eq (hc 0) continuous_const).union
          ((isClosed_eq (hc 1) continuous_const).union (isClosed_eq (hc 1) continuous_const))
      rw [frontier_eq_closure_inter_closure] at hz
      exact closure_minimal (fun y hy => (hbd y).resolve_left hy) hcl hz.2
    rcases h1 with h | h | h
    · exact absurd (h0.symm.trans h) zero_ne_one
    · rw [h, l.source]
    · rw [h, l.target]
  let f : C(HandleSphere 2, M) := ⟨_, hf⟩
  let D : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X) :=
    ⟨fun x => F (e.symm x 0, e.symm x 1), F.continuous.comp
      (((continuous_apply 0).comp e.symm.continuous).prodMk
        ((continuous_apply 1).comp e.symm.continuous))⟩
  have hD (z) : D (sphereToBall z) = φ (f z) := by
    change F (c 0 z, c 1 z) = φ (if c 0 z = 0 then l (c 1 z) else a)
    split_ifs with h
    · rw [h]
      exact F.apply_zero _
    · rcases (hbd z).resolve_left h with h | h | h
      · rw [h]
        exact F.apply_one _
      · rw [h]
        exact F.source _
      · rw [h]
        exact F.target _
  refine ⟨⟨f, D, hD⟩, fun Z _ i Φ _ => ?_⟩
  rintro ⟨g, hg, -⟩
  let Q : I × I → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun w => e ![w.1, w.2]
  have hQ : Continuous Q := by
    refine e.continuous.comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  have val (s t : I) (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) :
      g (Q (s, t)) = i (if s = 0 then l t else a) := by
    have hn : (Q (s, t)).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      refine mem_sphere_zero_iff_norm.2 ((he _).2 ?_)
      rcases h with h | h | h | h
      · exact ⟨0, Or.inl h⟩
      · exact ⟨0, Or.inr h⟩
      · exact ⟨1, Or.inl h⟩
      · exact ⟨1, Or.inr h⟩
    have h' := hg ⟨_, hn⟩
    change g (Q (s, t)) = i (if c 0 ⟨_, hn⟩ = 0 then l (c 1 ⟨_, hn⟩) else a) at h'
    have e0 : c 0 ⟨_, hn⟩ = s := by
      change e.symm (e ![s, t]) 0 = s
      rw [e.symm_apply_apply]
      rfl
    have e1 : c 1 ⟨_, hn⟩ = t := by
      change e.symm (e ![s, t]) 1 = t
      rw [e.symm_apply_apply]
      rfl
    rwa [e0, e1] at h'
  have side (s t : I) (ht : t = 0 ∨ t = 1) : g (Q (s, t)) = i a := by
    rw [val s t (Or.inr (Or.inr ht))]
    refine congrArg i ?_
    split_ifs
    · rcases ht with rfl | rfl
      · exact l.source
      · exact l.target
    · rfl
  refine ⟨⟨⟨⟨fun w => g (Q w), g.continuous.comp hQ⟩, fun t => ?_, fun t => ?_⟩,
    fun s t ht => ?_⟩⟩
  · refine (val 0 t (Or.inl rfl)).trans ?_
    rw [ite_eq_left rfl]
    rfl
  · refine (val 1 t (Or.inr (Or.inl rfl))).trans ?_
    rw [ite_eq_right one_ne_zero]
    rfl
  · rcases ht with rfl | rfl
    · exact (side s 0 (Or.inl rfl)).trans (congrArg i l.source).symm
    · exact (side s 1 (Or.inr rfl)).trans (congrArg i l.target).symm

end Data

variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X] [CompactSpace M]
  [CompactSpace X]

theorem exists_isKernelGenerating (hM : IsEuclideanNeighborhoodRetract M)
    (hX : IsEuclideanNeighborhoodRetract X) (φ : C(M, X)) (h : IsConnectedBelowMap 2 φ) :
    ∃ (n : ℕ) (α : Fin n → SphereDatum φ 2), IsKernelGenerating φ α := by
  obtain ⟨k, y, hy⟩ := exists_joined_representatives hM
  have ker (j : Fin k) : (push φ (y j)).ker.IsFinitelyNormallyGenerated := by
    have := (loops_finite_of_enr hX (φ (y j))).1
    obtain ⟨s, hs, hcl⟩ := (loops_finite_of_enr hM (y j)).2
    exact isFinitelyNormallyGenerated_ker _ (surjective_push_of_isConnectedBelowMap_two h (y j))
      hs hcl
  choose T hT hTc using ker
  have hfin (j : Fin k) : Finite (T j) := (hT j).to_subtype
  choose l hl using fun t : Σ j, T j =>
    Path.Homotopic.Quotient.mk_surjective (ofLoop (t.2 : Loops M (y t.1)))
  have hlt (t : Σ j, T j) : toLoop (Path.Homotopic.Quotient.mk (l t)) = t.2.1 := by
    rw [hl]
    rfl
  have null (t : Σ j, T j) : ((l t).map φ.continuous).Homotopic (Path.refl (φ (y t.1))) := by
    have mem : t.2.1 ∈ (push φ (y t.1)).ker := by
      rw [← hTc]
      exact Subgroup.subset_normalClosure t.2.2
    rw [MonoidHom.mem_ker, ← hlt] at mem
    exact Path.Homotopic.Quotient.eq.1 (congrArg ofLoop mem)
  choose A hA using fun t : Σ j, T j =>
    exists_loopDatum.{u, v, u} (φ := φ) (l t) (null t).some
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ j, T j)
  refine ⟨n, fun m => A (e.symm m), fun Z _ i Φ hΦ hi hα x => ?_⟩
  have htriv (t) : ((A t).push i Φ hΦ).IsTrivial := by
    have h' : ((A (e.symm (e t))).push i Φ hΦ).IsTrivial := hα (e t)
    rwa [e.symm_apply_apply] at h'
  have nulli (t) := hA t Z i Φ hΦ (htriv t)
  subst hΦ
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  obtain rfl : g = FundamentalGroup.fromPath (.mk γ) := by
    rw [hγ]
  have hγ0 : Path.Homotopic.Quotient.mk (γ.map Φ.continuous) =
      Path.Homotopic.Quotient.refl (Φ x) := congrArg FundamentalGroup.toPath hg
  obtain ⟨m, hm⟩ := exists_joined_image_of_isConnectedBelowMap hi two_pos x
  obtain ⟨j, hj⟩ := hy m
  obtain ⟨δ⟩ : Joined (i (y j)) x := (hj.map i.continuous).trans hm
  obtain ⟨μ, hμ⟩ := surjective_push_of_isConnectedBelowMap_two hi (y j)
    (toLoop (Path.Homotopic.Quotient.mk (δ.trans (γ.trans δ.symm))))
  obtain ⟨ν, hν⟩ := Path.Homotopic.Quotient.mk_surjective (ofLoop μ)
  obtain rfl : μ = toLoop (Path.Homotopic.Quotient.mk ν) := by
    rw [hν]
    rfl
  have hν' : Path.Homotopic.Quotient.mk (ν.map i.continuous) =
      Path.Homotopic.Quotient.mk (δ.trans (γ.trans δ.symm)) := congrArg ofLoop hμ
  have hmem : toLoop (Path.Homotopic.Quotient.mk ν) ∈ (push (Φ.comp i) (y j)).ker := by
    have e1 : Path.Homotopic.Quotient.mk (ν.map (Φ.comp i).continuous) =
        Path.Homotopic.Quotient.refl (Φ (i (y j))) := by
      change (Path.Homotopic.Quotient.mk (ν.map i.continuous)).map Φ = _
      rw [hν', ← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.map_trans, ← Path.map_symm,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, hγ0, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_symm]
    exact congrArg toLoop e1
  have hle : (push (Φ.comp i) (y j)).ker ≤ (push i (y j)).ker := by
    rw [← hTc]
    refine Subgroup.normalClosure_le_normal fun s hs => ?_
    have e1 : Path.Homotopic.Quotient.mk ((l ⟨j, s, hs⟩).map i.continuous) =
        Path.Homotopic.Quotient.refl (i (y j)) :=
      Path.Homotopic.Quotient.eq.2 (nulli ⟨j, s, hs⟩)
    have e2 : toLoop (Path.Homotopic.Quotient.mk (l ⟨j, s, hs⟩)) = s := hlt ⟨j, s, hs⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, ← e2]
    exact congrArg toLoop e1
  have h1 : Path.Homotopic.Quotient.mk (ν.map i.continuous) =
      Path.Homotopic.Quotient.refl (i (y j)) := congrArg ofLoop (hle hmem)
  rw [hν', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm] at h1
  have h2 := congrArg (fun q => (Path.Homotopic.Quotient.mk δ).symm.trans
    (q.trans (Path.Homotopic.Quotient.mk δ))) h1
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at h2
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h2
  exact congrArg FundamentalGroup.fromPath h2

end Novikov.WallSurgery.Normal
