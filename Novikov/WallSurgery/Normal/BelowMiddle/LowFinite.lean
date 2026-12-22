module

public import Novikov.Microbundle.Basic
public import Novikov.Fibering.SimplyConnected.Finite

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace OAI.Topology.VanKampen

namespace Novikov.WallSurgery.Normal

universe u v

open Novikov.TopologicalMicrobundle Novikov.Fibering.SimplyConnected

theorem isFinitelyPresented_of_retract {G : Type u} {H : Type v} [Group G] [Group H]
    [Group.IsFinitelyPresented G] (ψ : G →* H) (σ : H →* G) (h : ∀ x, ψ (σ x) = x) {s : Set G}
    (hs : s.Finite) (hcl : Subgroup.closure s = ⊤) : Group.IsFinitelyPresented H := by
  refine Group.IsFinitelyPresented.of_surjective ψ (fun x => ⟨σ x, h x⟩) ?_
  refine ⟨(fun g => g * (σ (ψ g))⁻¹) '' s, hs.image _, ?_⟩
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) fun γ hγ => ?_
  · rintro _ ⟨g, -, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  · set N := Subgroup.normalClosure ((fun g => g * (σ (ψ g))⁻¹) '' s) with hN
    have e : (QuotientGroup.mk' N).comp (σ.comp ψ) = QuotientGroup.mk' N := by
      refine MonoidHom.eq_of_eqOn_dense hcl fun g hg => ?_
      change QuotientGroup.mk' N (σ (ψ g)) = QuotientGroup.mk' N g
      refine (QuotientGroup.eq.2 ?_).symm
      have h1 : g * (σ (ψ g))⁻¹ ∈ N := Subgroup.subset_normalClosure ⟨g, hg, rfl⟩
      have h2 := (inferInstance : N.Normal).conj_mem _ h1 g⁻¹
      have e1 : g⁻¹ * (g * (σ (ψ g))⁻¹) * g⁻¹⁻¹ = (σ (ψ g))⁻¹ * g := by group
      rw [e1] at h2
      have h3 := N.inv_mem h2
      simpa using h3
    have h1 := DFunLike.congr_fun e γ
    rw [MonoidHom.mem_ker] at hγ
    change QuotientGroup.mk' N (σ (ψ γ)) = QuotientGroup.mk' N γ at h1
    rw [hγ, map_one, map_one] at h1
    exact (QuotientGroup.eq_one_iff γ).1 h1.symm

variable {X : Type u} [TopologicalSpace X] [CompactSpace X]

theorem exists_joined_representatives (hX : IsEuclideanNeighborhoodRetract X) :
    ∃ (n : ℕ) (y : Fin n → X), ∀ x, ∃ j, Joined (y j) x := by
  obtain ⟨N, V, hV, i, r, hr⟩ := hX
  have := hV.locallyPathConnectedSpace
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => i ⁻¹' pathComponent (i x))
    (fun x => (IsOpen.pathComponent (i x)).preimage i.continuous)
    (fun x _ => mem_iUnion.2 ⟨x, mem_pathComponent_self (i x)⟩)
  refine ⟨t.card, fun j => (t.equivFin.symm j).1, fun x => ?_⟩
  obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  refine ⟨t.equivFin ⟨y, hy⟩, ?_⟩
  change Joined (t.equivFin.symm (t.equivFin ⟨y, hy⟩)).1 x
  rw [Equiv.symm_apply_apply]
  have h' : Joined (i y) (i x) := h
  exact ⟨(h'.somePath.map r.continuous).cast (hr y).symm (hr x).symm⟩

theorem loops_finite_of_enr (hX : IsEuclideanNeighborhoodRetract X) (x0 : X) :
    Group.IsFinitelyPresented (Loops X x0) ∧
      ∃ s : Set (Loops X x0), s.Finite ∧ Subgroup.closure s = ⊤ := by
  classical
  obtain ⟨N, V, hV, i, r, hr⟩ := hX
  have := hV.locallyPathConnectedSpace
  set K : Set X := i ⁻¹' pathComponent (i x0) with hK
  have hKc : IsClopen K := (IsClopen.pathComponent (i x0)).preimage i.continuous
  have hx0K : x0 ∈ K := mem_pathComponent_self (i x0)
  set V0 : Set (Fin N → ℝ) := Subtype.val '' pathComponent (i x0) with hV0
  have hV0o : IsOpen V0 := hV.isOpenMap_subtype_val _ (IsOpen.pathComponent (i x0))
  have hsub : V0 ⊆ V := by
    rintro _ ⟨v, -, rfl⟩
    exact v.2
  have hmemK : ∀ x ∈ K, (i x).1 ∈ V0 := fun x hx => mem_image_of_mem _ hx
  have hb0 : (i x0).1 ∈ V0 := hmemK x0 hx0K
  let b0 : V0 := ⟨(i x0).1, hb0⟩
  have : PathConnectedSpace V0 := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_pathComponent.image continuous_subtype_val)
  let val : X → Fin N → ℝ := fun x => if x ∈ K then (i x).1 else b0.1
  have hval : ∀ x, val x ∈ V0 := fun x => by
    by_cases hx : x ∈ K
    · simp only [val, ite_eq_left hx]
      exact hmemK x hx
    · simp only [val, ite_eq_right hx]
      exact hb0
  have hvalc : Continuous val := by
    refine continuous_if (fun a ha => ?_) (continuous_subtype_val.comp i.continuous).continuousOn
      continuous_const.continuousOn
    exact absurd (show a ∈ frontier K from ha) (by rw [hKc.frontier_eq]; exact notMem_empty a)
  let g : C(X, V0) := ⟨fun x => ⟨val x, hval x⟩, hvalc.subtype_mk _⟩
  let rr : C(V0, X) := ⟨fun y => r ⟨y.1, hsub y.2⟩,
    r.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hrg : ∀ x ∈ K, rr (g x) = x := fun x hx => by
    have e : (⟨val x, hsub (hval x)⟩ : V) = i x := Subtype.ext (by simp only [val, ite_eq_left hx])
    exact (congrArg r e).trans (hr x)
  set B : Set V0 := range g with hB
  have hBc : IsCompact B := isCompact_range g.continuous
  have hg0 : g x0 = b0 := Subtype.ext (by
    change val x0 = (i x0).1
    simp only [val, ite_eq_left hx0K])
  have hb0B : b0 ∈ B := ⟨x0, hg0⟩
  let gB : C(X, B) := ⟨fun x => ⟨g x, mem_range_self x⟩, g.continuous.subtype_mk _⟩
  have hgB : gB x0 = ⟨b0, hb0B⟩ := Subtype.ext hg0
  have hrr : rr b0 = x0 := by
    rw [← hg0]
    exact hrg x0 hx0K
  have hnice : Nice (univ : Set V0) := by
    refine ⟨dense_univ, fun y U hU => ?_⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV0o y.1 y.2
    have hρ : 0 < min ε δ := lt_min hε hδ
    have hin : ball y.1 (min ε δ) ⊆ V0 := (ball_subset_ball (min_le_right _ _)).trans hδV
    let e : ball y (min ε δ) ≃ₜ ball y.1 (min ε δ) :=
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z.1, hin z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have : ContractibleSpace (ball y.1 (min ε δ)) :=
      (convex_ball _ _).contractibleSpace ⟨y.1, mem_ball_self hρ⟩
    have : ContractibleSpace (ball y (min ε δ)) := e.contractibleSpace
    refine ⟨ball y (min ε δ), ball_mem_nhds _ hρ,
      (ball_subset_ball (min_le_left _ _)).trans hεU, this, fun a ha b hb => ?_⟩
    rw [inter_univ] at ha hb ⊢
    exact joinedIn_iff_joined ha hb |>.2 (PathConnectedSpace.joined _ _)
  obtain ⟨Γ, _, _, s, φ, W, hs, hcl, -, hW⟩ :=
    exists_edgeGroup hnice isPathConnected_univ hBc (mem_univ b0) hb0B
  let ψ : Γ →* Loops X x0 := (MonoidHom.op (FundamentalGroup.mapOfEq rr hrr)).comp φ
  let σ : Loops X x0 →* Γ := W.comp (MonoidHom.op (FundamentalGroup.mapOfEq gB hgB))
  have hψσ : ∀ γ, ψ (σ γ) = γ := by
    intro γ
    obtain ⟨p, hp⟩ : ∃ p : Path x0 x0, γ = toLoop (Path.Homotopic.Quotient.mk p) := by
      obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (ofLoop γ)
      exact ⟨p, by rw [hp]; rfl⟩
    have hpK : ∀ t, p t ∈ K := fun t => by
      have h : Joined x0 (p t) := ⟨(p.truncate 0 t).cast (by
        rw [min_eq_left t.2.1, p.extend_zero]) (p.extend_apply t.2).symm⟩
      exact Joined.trans (show Joined (i x0) (i x0) from Joined.refl _) (h.map i.continuous)
    have h1 : MonoidHom.op (FundamentalGroup.mapOfEq gB hgB) γ =
        toLoop (Path.Homotopic.Quotient.mk ((p.map gB.continuous).cast hgB.symm hgB.symm)) := by
      rw [hp]
      change MulOpposite.op (FundamentalGroup.mapOfEq gB hgB (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk p))) = _
      rw [FundamentalGroup.mapOfEq_apply]
      rfl
    have h2 : φ (σ γ) = toLoop (Path.Homotopic.Quotient.mk
        (((p.map gB.continuous).cast hgB.symm hgB.symm).map continuous_subtype_val)) := by
      change φ (W (MonoidHom.op (FundamentalGroup.mapOfEq gB hgB) γ)) = _
      rw [hW, h1]
      rfl
    change MulOpposite.op (FundamentalGroup.mapOfEq rr hrr (MulOpposite.unop (φ (σ γ)))) = γ
    rw [h2]
    change MulOpposite.op (FundamentalGroup.mapOfEq rr hrr (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (((p.map gB.continuous).cast hgB.symm hgB.symm).map
        continuous_subtype_val)))) = γ
    rw [FundamentalGroup.mapOfEq_apply, hp]
    refine congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) ?_
    change Path.Homotopic.Quotient.mk ((((((p.map gB.continuous).cast hgB.symm hgB.symm).map
      continuous_subtype_val).map rr.continuous).cast hrr.symm hrr.symm)) =
      Path.Homotopic.Quotient.mk p
    refine congrArg _ (Path.ext (funext fun t => ?_))
    exact hrg (p t) (hpK t)
  have hfp := isFinitelyPresented_of_retract ψ σ hψσ hs hcl
  refine ⟨hfp, ψ '' s, hs.image ψ, ?_⟩
  rw [← MonoidHom.map_closure, hcl, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
  exact fun γ => ⟨σ γ, hψσ γ⟩

end Novikov.WallSurgery.Normal
