module

public import Novikov.WallSurgery.Normal.ImmersionClass
public import Novikov.WallSurgery.Normal.CanSurger
public import Novikov.WallSurgery.Normal.BelowMiddle.Step
public import Novikov.WallSurgery.Normal.BelowMiddle.Low
public import Novikov.WallSurgery.Normal.BelowMiddle.Higher

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Normal

universe u v

open Novikov.TopologicalMicrobundle Novikov.Fibering.Finiteness

theorem injective_fundamentalGroup_of_isConnectedMap {M : Type u} {X : Type v}
    [TopologicalSpace M] [TopologicalSpace X] {φ : C(M, X)} (hφ : IsConnectedMap 2 φ) (x : M) :
    Injective (FundamentalGroup.map φ x) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  have hnull : (γ.map φ.continuous).Homotopic (Path.refl (φ x)) := by
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [Path.Homotopic.Quotient.mk_map, hγ]
    exact congrArg FundamentalGroup.toPath hg
  obtain ⟨F⟩ := hnull
  obtain ⟨e, he⟩ := exists_cube_ball_homeomorph 2
  have hsph (z : SmoothCobordism.HandleSphere 2) :
      ∃ i, e.symm (sphereToBall z) i = 0 ∨ e.symm (sphereToBall z) i = 1 := by
    refine (he _).1 ?_
    rw [e.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 z.2
  have hcube : Continuous fun z : SmoothCobordism.HandleSphere 2 => e.symm (sphereToBall z) :=
    e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have side (w : Fin 2 → I) (hw : ∃ i, w i = 0 ∨ w i = 1) (h0 : w 0 ≠ 0) :
      F (w 0, w 1) = φ x := by
    obtain ⟨i, hi⟩ := hw
    fin_cases i
    · rcases hi with hi | hi
      · exact absurd hi h0
      · change w 0 = 1 at hi
        rw [hi]
        exact F.apply_one _
    · rcases hi with hi | hi <;> change w 1 = _ at hi <;> rw [hi]
      · exact F.source _
      · exact F.target _
  classical
  let s : SmoothCobordism.HandleSphere 2 → M := fun z =>
    if e.symm (sphereToBall z) 0 = 0 then γ (e.symm (sphereToBall z) 1) else x
  have hs : Continuous s := by
    refine continuous_if (fun z hz => ?_) ?_ continuous_const.continuousOn
    · have h0 : e.symm (sphereToBall z) 0 = 0 ∧
          (e.symm (sphereToBall z) 1 = 0 ∨ e.symm (sphereToBall z) 1 = 1) := by
        have hcl : IsClosed {z : SmoothCobordism.HandleSphere 2 |
            e.symm (sphereToBall z) 0 = 0} :=
          isClosed_eq ((continuous_apply 0).comp hcube) continuous_const
        have h1 : e.symm (sphereToBall z) 0 = 0 := hcl.frontier_subset hz
        refine ⟨h1, ?_⟩
        by_contra hc
        push Not at hc
        have hopen : IsOpen {z : SmoothCobordism.HandleSphere 2 |
            e.symm (sphereToBall z) 1 ≠ 0 ∧ e.symm (sphereToBall z) 1 ≠ 1} :=
          (isOpen_ne_fun ((continuous_apply 1).comp hcube) continuous_const).inter
            (isOpen_ne_fun ((continuous_apply 1).comp hcube) continuous_const)
        have hsub : {z : SmoothCobordism.HandleSphere 2 |
              e.symm (sphereToBall z) 1 ≠ 0 ∧ e.symm (sphereToBall z) 1 ≠ 1} ⊆
            {z | e.symm (sphereToBall z) 0 = 0 ∨ e.symm (sphereToBall z) 0 = 1} := by
          intro y hy
          obtain ⟨i, hi⟩ := hsph y
          fin_cases i
          · exact hi
          · exact (hi.elim hy.1 hy.2).elim
        have hA : IsOpen {z : SmoothCobordism.HandleSphere 2 |
            (e.symm (sphereToBall z) 1 ≠ 0 ∧ e.symm (sphereToBall z) 1 ≠ 1) ∧
              e.symm (sphereToBall z) 0 ≠ 1} :=
          hopen.inter (isOpen_ne_fun ((continuous_apply 0).comp hcube) continuous_const)
        have hz1 : e.symm (sphereToBall z) 0 ≠ 1 := by
          rw [h1]
          exact zero_ne_one
        refine hz.2 (interior_maximal (fun y hy => ?_) hA ⟨hc, hz1⟩)
        exact (hsub hy.1).resolve_right hy.2
      rcases h0.2 with h | h
      · rw [h]
        exact γ.source
      · rw [h]
        exact γ.target
    · exact (γ.continuous.comp ((continuous_apply 1).comp hcube)).continuousOn
  let δ : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X) :=
    ⟨fun y => F (e.symm y 0, e.symm y 1), F.continuous.comp
      (((continuous_apply 0).comp e.symm.continuous).prodMk
        ((continuous_apply 1).comp e.symm.continuous))⟩
  have hδ (z : SmoothCobordism.HandleSphere 2) : δ (sphereToBall z) = φ (s z) := by
    change F (e.symm (sphereToBall z) 0, e.symm (sphereToBall z) 1) = φ (s z)
    by_cases h0 : e.symm (sphereToBall z) 0 = 0
    · rw [show s z = γ (e.symm (sphereToBall z) 1) from ite_eq_left h0, h0]
      exact F.apply_zero _
    · rw [show s z = x from ite_eq_right h0]
      exact side _ (hsph z) h0
  obtain ⟨h, hh, -⟩ := hφ 2 le_rfl ⟨⟨s, hs⟩, δ, hδ⟩
  have value (w : Fin 2 → I) (hw : ∃ i, w i = 0 ∨ w i = 1) :
      h (e w) = if w 0 = 0 then γ (w 1) else x := by
    have h1 : ‖(e w).1‖ = 1 := (he w).2 hw
    have h2 := hh ⟨(e w).1, mem_sphere_zero_iff_norm.2 h1⟩
    change h (e w) = if e.symm (e w) 0 = 0 then γ (e.symm (e w) 1) else x at h2
    rwa [e.symm_apply_apply] at h2
  have pair (a b : I) : Continuous fun p : I × I => (![p.1, p.2] : Fin 2 → I) :=
    continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
  have htriv : γ.Homotopic (Path.refl x) := by
    refine ⟨⟨⟨⟨fun p => h (e ![p.1, p.2]), h.continuous.comp (e.continuous.comp (pair 0 0))⟩,
      fun t => ?_, fun t => ?_⟩, fun a t ht => ?_⟩⟩
    · change h (e ![0, t]) = γ t
      rw [value _ ⟨0, Or.inl rfl⟩]
      exact ite_eq_left rfl
    · change h (e ![1, t]) = x
      rw [value _ ⟨0, Or.inr rfl⟩]
      exact ite_eq_right one_ne_zero
    · rcases ht with rfl | ht
      · change h (e ![a, 0]) = γ 0
        rw [value _ ⟨1, Or.inl rfl⟩, γ.source]
        change (if a = 0 then γ 0 else x) = x
        rw [γ.source, ite_self]
      · rw [mem_singleton_iff] at ht
        subst ht
        change h (e ![a, 1]) = γ 1
        rw [value _ ⟨1, Or.inr rfl⟩, γ.target]
        change (if a = 0 then γ 1 else x) = x
        rw [γ.target, ite_self]
  have h1 : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.refl x :=
    Path.Homotopic.Quotient.eq.2 htriv
  rw [hγ] at h1
  exact congrArg FundamentalGroup.fromPath h1

theorem IsConnectedBelowMap.of_comp {M Z : Type u} {X : Type v} [TopologicalSpace M]
    [TopologicalSpace Z] [TopologicalSpace X] {i : C(M, Z)} {Φ : C(Z, X)} {q : ℕ}
    (hi : IsConnectedBelowMap q i) (h : IsConnectedBelowMap q (Φ.comp i)) :
    IsConnectedBelowMap q Φ := by
  intro r hr β
  obtain ⟨γ, hγ⟩ := exists_homotopic_push (j := i) (Φ := Φ) (q := r)
    (fun s hs => hi s (by omega)) β
  obtain ⟨g, hg, H⟩ := h r hr γ
  have t : (γ.push i Φ rfl).IsTrivial := by
    refine ⟨i.comp g, fun z => congrArg i (hg z), ?_⟩
    exact H
  exact t.of_homotopic hγ

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k : ℕ}

theorem exists_normalBordant_of_generating (Q : NormalMap.{u} ξ (k + 1)) {q : ℕ}
    (hq : 2 * q ≤ k + 1) {n : ℕ} (α : Fin n → SphereDatum Q.map q)
    (hα : IsSphereGenerating Q.map α) :
    ∃ Q' : NormalMap.{u} ξ (k + 1), NormalBordant Q Q' ∧ IsConnectedMap q Q'.map := by
  obtain ⟨Q', hQ, Z, _, i, j, Φ, h, hj, ci, cj, killed⟩ := exists_normalBordant_of_killing Q hq α
  exact ⟨Q', hQ, hj ▸ isConnectedMap_comp cj (hα Z i Φ h ci killed)⟩

theorem exists_normalBordant_injective [T2Space X] [CompactSpace X]
    (hX : IsEuclideanNeighborhoodRetract X) (Q : NormalMap.{u} ξ (k + 1)) {q : ℕ} (h2 : 2 ≤ q)
    (hq : 2 * q ≤ k + 1) (hQ : IsConnectedBelowMap q Q.map) :
    ∃ Q' : NormalMap.{u} ξ (k + 1), NormalBordant Q Q' ∧ IsConnectedBelowMap q Q'.map ∧
      ∀ x, Injective (FundamentalGroup.map Q'.map x) := by
  rcases h2.eq_or_lt with rfl | h3
  · have hM := isEuclideanNeighborhoodRetract_compactManifold_halfSpace Q.manifold
    obtain ⟨n, α, hα⟩ := exists_isKernelGenerating hM hX Q.map hQ
    obtain ⟨Q', hb, Z, _, i, j, Φ, h, hj, ci, cj, killed⟩ :=
      exists_normalBordant_of_killing Q hq α
    have hΦ : IsConnectedBelowMap 2 Φ := ci.of_comp (h.symm ▸ hQ)
    have cjb : IsConnectedBelowMap 2 j := fun r hr β => cj r (by omega) β
    refine ⟨Q', hb, hj ▸ cjb.comp hΦ, fun x => ?_⟩
    have h₁ := hα Z i Φ h ci killed (j x)
    have h₂ := injective_fundamentalGroup_of_isConnectedMap cj x
    have e : ∀ (f : C(Q'.manifold, X)), Φ.comp j = f → Injective (FundamentalGroup.map f x) := by
      rintro f rfl a b hab
      have key (g : FundamentalGroup Q'.manifold x) : FundamentalGroup.map (Φ.comp j) x g =
          FundamentalGroup.map Φ (j x) (FundamentalGroup.map j x g) := by
        obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
        have eg : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
          (congrArg FundamentalGroup.fromPath hp).symm
        rw [eg]
        rfl
      rw [key, key] at hab
      exact h₂ (h₁ hab)
    exact e _ hj
  · exact ⟨Q, NormalBordant.self Q, hQ, fun x =>
      injective_fundamentalGroup_of_isConnectedMap (fun r hr α => hQ r (by omega) α) x⟩

theorem exists_normalBordant_step [T2Space X] [CompactSpace X]
    (hX : IsEuclideanNeighborhoodRetract X) (Q : NormalMap.{u} ξ (k + 1)) {q : ℕ}
    (hq : 2 * q ≤ k + 1) (hQ : IsConnectedBelowMap q Q.map) :
    ∃ Q' : NormalMap.{u} ξ (k + 1), NormalBordant Q Q' ∧ IsConnectedMap q Q'.map := by
  have hM := isEuclideanNeighborhoodRetract_compactManifold_halfSpace Q.manifold
  match q, hq, hQ with
  | 0, hq, _ =>
    obtain ⟨n, α, hα⟩ := exists_isSphereGenerating_zero hX Q.map
    exact exists_normalBordant_of_generating Q hq α hα
  | 1, hq, hQ =>
    obtain ⟨n, α, hα⟩ := exists_isSphereGenerating_one hM hX Q.map hQ
    exact exists_normalBordant_of_generating Q hq α hα
  | q + 2, hq, hQ =>
    obtain ⟨R, hb, hR, hinj⟩ := exists_normalBordant_injective hX Q (by omega) hq hQ
    have hM' := isEuclideanNeighborhoodRetract_compactManifold_halfSpace R.manifold
    obtain ⟨n, α, hα⟩ := exists_isSphereGenerating_of_two_le hM' hX R.map (by omega) hR hinj
    obtain ⟨Q', hb', hc⟩ := exists_normalBordant_of_generating R hq α hα
    exact ⟨Q', hb.trans hb', hc⟩

theorem exists_normalBordant_isConnectedMap [T2Space X] [CWComplex (univ : Set X)]
    [RelCWComplex.Finite (univ : Set X)] (P : NormalMap.{u} ξ (k + 1)) {d : ℕ}
    (hd : 2 * d ≤ k + 1) :
    ∃ P' : NormalMap.{u} ξ (k + 1), NormalBordant P P' ∧ IsConnectedMap d P'.map := by
  have hX := isEuclideanNeighborhoodRetract_of_finite_cwComplex X
  have : CompactSpace X := compactSpace_of_finite_cwComplex X
  have below : ∀ q ≤ d, ∃ Q : NormalMap.{u} ξ (k + 1), NormalBordant P Q ∧
      IsConnectedBelowMap q Q.map := by
    intro q
    induction q with
    | zero => exact fun _ => ⟨P, NormalBordant.self P, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
    | succ q ih =>
      intro hq
      obtain ⟨Q, hb, hQ⟩ := ih (by omega)
      obtain ⟨Q', hb', hc⟩ := exists_normalBordant_step hX Q (by omega) hQ
      exact ⟨Q', hb.trans hb', fun r hr α => hc r (by omega) α⟩
  obtain ⟨Q, hb, hQ⟩ := below d le_rfl
  obtain ⟨Q', hb', hc⟩ := exists_normalBordant_step hX Q hd hQ
  exact ⟨Q', hb.trans hb', hc⟩

end Novikov.WallSurgery.Normal
