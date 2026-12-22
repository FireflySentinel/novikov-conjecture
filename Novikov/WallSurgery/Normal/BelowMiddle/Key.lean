module

public import Novikov.WallSurgery.Normal.BelowMiddle.Generators
public import Novikov.WallSurgery.Normal.BelowMiddle.ENR

@[expose] public section

noncomputable section

open Set Function Metric Topology CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Topology.HomotopyGroup
open Novikov.Serre Novikov.Fibering.Whitehead Novikov.Fibering.Finiteness
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Normal

open Novikov.TopologicalMicrobundle
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Even (UniversalCover Cover)

theorem isConnectedMap_of_cover {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {π : Type}
    [Group π] (U : UniversalCover π B) (g : C(A, B)) (k : ℕ)
    (h : IsConnectedMap k (Cover.map U g)) : IsConnectedMap k g := by
  intro r hr α
  have hp : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  let c : closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨e₀, he₀⟩ := U.isQuotientCoveringMap.surjective (α.disc c)
  have shrink : ∀ q : I × closedBall (0 : EuclideanSpace ℝ (Fin r)) 1,
      (q.1 : ℝ) • q.2.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 := fun q => by
    have h₁ : ‖q.2.1‖ ≤ 1 := mem_closedBall_zero_iff.1 q.2.2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg q.1.2.1]
    calc (q.1 : ℝ) * ‖q.2.1‖ ≤ 1 * 1 := mul_le_mul q.1.2.2 h₁ (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have cs : Continuous fun q : I × closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 =>
      (q.1 : ℝ) • q.2.1 :=
    (continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)
  let H : C(I × closedBall (0 : EuclideanSpace ℝ (Fin r)) 1, B) :=
    α.disc.comp ⟨fun q => ⟨_, shrink q⟩, cs.subtype_mk shrink⟩
  have H0 : ∀ v, H (0, v) = U.proj (ContinuousMap.const _ e₀ v) := fun v => by
    refine Eq.trans (congrArg α.disc (Subtype.ext ?_)) he₀.symm
    change ((0 : I) : ℝ) • v.1 = 0
    rw [Set.Icc.coe_zero, zero_smul]
  let G := hp.liftHomotopy H (ContinuousMap.const _ e₀) H0
  let d : C(closedBall (0 : EuclideanSpace ℝ (Fin r)) 1, U.space) :=
    G.comp ⟨fun v => (1, v), continuous_const.prodMk continuous_id⟩
  have pd : ∀ v, U.proj (d v) = α.disc v := fun v => by
    refine (congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e₀) H0) (1, v)).trans
      (congrArg α.disc (Subtype.ext ?_))
    change ((1 : I) : ℝ) • v.1 = v.1
    rw [Set.Icc.coe_one, one_smul]
  have stb : Continuous (sphereToBall (q := r)) := continuous_subtype_val.subtype_mk _
  let s : C(HandleSphere r, Cover U g) :=
    ⟨fun z => ⟨(α.sphere z, d (sphereToBall z)), (α.disc_sphere z).symm.trans (pd _).symm⟩,
      (α.sphere.continuous.prodMk (d.continuous.comp stb)).subtype_mk _⟩
  obtain ⟨k₀, hk, ⟨K⟩⟩ := h r hr
    { sphere := s, disc := d, disc_sphere := fun _ => rfl }
  refine ⟨(Cover.base U g).comp k₀, fun z => congrArg (Cover.base U g) (hk z), ?_⟩
  have e₁ : U.proj.comp ((Cover.map U g).comp k₀) = g.comp ((Cover.base U g).comp k₀) :=
    ContinuousMap.ext fun v => (k₀ v).2.symm
  have e₂ : U.proj.comp d = α.disc := ContinuousMap.ext pd
  exact e₁ ▸ e₂ ▸ ⟨K.compContinuousMap U.proj⟩

def pullbackUniversalCover {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {π : Type}
    [Group π] (U : UniversalCover π B) (g : C(A, B)) [SimplyConnectedSpace (Cover U g)] :
    UniversalCover π A where
  space := Cover U g
  proj := Cover.base U g
  isQuotientCoveringMap := by
    obtain ⟨q, hq, hqc⟩ := isQuotientCoveringMap_pull U.isQuotientCoveringMap g
    have e : q = (Cover.base U g : C(Pull g U.proj, A)) := ContinuousMap.ext hq
    exact e ▸ hqc

theorem surjective_homology_lift {M D X : Type} [TopologicalSpace M] [TopologicalSpace D]
    [TopologicalSpace X] [CompactSpace M] [T2Space M] {π : Type} [Group π]
    (U : UniversalCover π X) (φ : C(M, X)) (Φ : C(D, X)) (a : C(M, D))
    [SimplyConnectedSpace (Cover U Φ)] (at_ : C(Cover U φ, Cover U Φ))
    (hat : ∀ p, (at_ p).1 = (a p.1.1, p.1.2)) (n : ℕ) (ha : IsConnectedMap (n + 1) a)
    (eqv : ∀ m, Φ (a m) = φ m) (k : ℕ) (hk : k ≤ n + 1) :
    Surjective (Homology.map ℤ at_ k) := by
  let V := pullbackUniversalCover U Φ
  let ψ : C(Cover V a, Cover U Φ) := Cover.map V a
  have s : Surjective (Homology.map ℤ ψ k) := surjective_homology_cover V a n ha k hk
  let G : C(Cover V a, M × U.space) :=
    (Cover.base V a).prodMk ((Cover.map U Φ).comp (Cover.map V a))
  have hov : ∀ p : Cover V a, φ (G p).1 = U.proj (G p).2 := fun p => by
    have e₁ : a p.1.1 = Cover.base U Φ (Cover.map V a p) := p.2
    have e₂ : Φ (Cover.base U Φ (Cover.map V a p)) =
        U.proj (Cover.map U Φ (Cover.map V a p)) := (Cover.map V a p).2
    change φ p.1.1 = U.proj (Cover.map U Φ (Cover.map V a p))
    rw [← eqv, e₁]
    exact e₂
  let back : C(Cover V a, Cover U φ) := ⟨fun p => ⟨G p, hov p⟩, G.continuous.subtype_mk hov⟩
  have c : ψ = at_.comp back := by
    refine ContinuousMap.ext fun p => ?_
    change ψ p = at_ (back p)
    refine Subtype.ext (Eq.trans ?_ (hat (back p)).symm)
    exact Prod.ext p.2.symm rfl
  rw [c, Homology.map_comp] at s
  exact Surjective.of_comp s

theorem exists_isSphereGenerating_of_pathConnected {M X : Type} [TopologicalSpace M]
    [TopologicalSpace X] [CompactSpace M] [T2Space M] [CompactSpace X] [T2Space X]
    [PathConnectedSpace M] [PathConnectedSpace X]
    (hM : IsEuclideanNeighborhoodRetract M) (hX : IsEuclideanNeighborhoodRetract X)
    (φ : C(M, X)) (n : ℕ) (hφ : IsConnectedMap (n + 1) φ)
    (hinj : ∀ x, Injective (FundamentalGroup.map φ x)) :
    ∃ (N : ℕ) (α : Fin N → SphereDatum φ (n + 2)),
      ∀ (D : Type) [TopologicalSpace D] (a : C(M, D)) (Φ : C(D, X)) (h : Φ.comp a = φ),
        IsConnectedMap (n + 1) a → (∀ j, ((α j).push a Φ h).IsTrivial) →
          IsConnectedMap (n + 2) Φ := by
  obtain ⟨π, _, ⟨U⟩⟩ := exists_universalCover_of_isEuclideanNeighborhoodRetract hX
  obtain ⟨N, β, κ, c, hc, gens⟩ := exists_coneGenerators hM hX φ n hφ hinj U
  let α : Fin N → SphereDatum φ (n + 2) := fun j =>
    { sphere := (Cover.base U φ).comp (β j).sphere
      disc := U.proj.comp (β j).disc
      disc_sphere := fun z =>
        (congrArg U.proj ((β j).disc_sphere z)).trans ((β j).sphere z).2.symm }
  refine ⟨N, α, fun D _ a Φ h ha triv => ?_⟩
  have ha1 : IsConnectedMap 1 a := fun q hq => ha q (by omega)
  have hφ1 : IsConnectedMap 1 φ := fun q hq => hφ q (by omega)
  have hp : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  have : PathConnectedSpace D := by
    obtain ⟨m⟩ := (inferInstance : Nonempty M)
    refine ⟨⟨a m⟩, fun d d' => ?_⟩
    obtain ⟨m₁, h₁⟩ := joined_of_isConnectedMap ha1 d
    obtain ⟨m₂, h₂⟩ := joined_of_isConnectedMap ha1 d'
    exact h₁.symm.trans (((PathConnectedSpace.joined m₁ m₂).map a.continuous).trans h₂)
  have hΦ := injective_fundamentalGroup_of_comp h ha1 hinj
  have := pathConnectedSpace_cover_of_isConnectedMap U φ hφ1
  have : SimplyConnectedSpace (Cover U φ) := simplyConnectedSpace_cover_of_injective U φ hinj
  have eqv : ∀ m, Φ (a m) = φ m := DFunLike.congr_fun h
  let at_ : C(Cover U φ, Cover U Φ) :=
    ⟨fun p => ⟨(a p.1.1, p.1.2), (eqv _).trans p.2⟩,
      (((a.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _)⟩
  have : PathConnectedSpace (Cover U Φ) := by
    obtain ⟨p₀⟩ := (inferInstance : Nonempty (Cover U φ))
    have key : ∀ y : Cover U Φ, Joined (at_ p₀) y := by
      intro y
      obtain ⟨m, hm⟩ := joined_of_isConnectedMap ha1 y.1.1
      let ε := hm.somePath.symm
      have s : (ε.map Φ.continuous) 0 = U.proj y.1.2 := (ε.map Φ.continuous).source.trans y.2
      let Γ := hp.liftPath (ε.map Φ.continuous).toContinuousMap y.1.2 s
      have pΓ : ∀ t, U.proj (Γ t) = Φ (ε t) := fun t =>
        congrFun (hp.liftPath_lifts (ε.map Φ.continuous).toContinuousMap y.1.2 s) t
      have e : φ m = U.proj (Γ 1) := by
        rw [pΓ, ε.target, eqv]
      let q : Path y (at_ ⟨(m, Γ 1), e⟩) :=
        { toFun := fun t => ⟨(ε t, Γ t), (pΓ t).symm⟩
          continuous_toFun := (ε.continuous.prodMk Γ.continuous).subtype_mk _
          source' := Subtype.ext (Prod.ext ε.source (hp.liftPath_zero _ _ s))
          target' := Subtype.ext (Prod.ext ε.target rfl) }
      exact ((PathConnectedSpace.joined p₀ _).map at_.continuous).trans ⟨q.symm⟩
    exact ⟨⟨at_ p₀⟩, fun y y' => (key y).symm.trans (key y')⟩
  have : SimplyConnectedSpace (Cover U Φ) := simplyConnectedSpace_cover_of_injective U Φ hΦ
  let f := Cover.map U φ
  let F := Cover.map U Φ
  have Fa : F.comp at_ = f := rfl
  have surjf : ∀ k ≤ n + 1, Surjective (Homology.map ℤ f k) := fun k hk =>
    surjective_homology_cover U φ n hφ k hk
  have injf : ∀ k < n + 1, Injective (Homology.map ℤ f k) := by
    intro k hk
    refine (injective_iff_map_eq_zero (Homology.map ℤ f k)).2 fun x hx => ?_
    exact homology_injective_of_connectedMap U φ n hφ k hk x hx
  have surja : ∀ k ≤ n + 1, Surjective (Homology.map ℤ at_ k) := fun k hk =>
    surjective_homology_lift U φ Φ a at_ (fun _ => rfl) n ha eqv k hk
  have csurj : ∀ w : NChains ℤ (Cover U Φ) (n + 1), Serre.boundary ℤ (Cover U Φ) n w = 0 →
      ∃ x e, Serre.boundary ℤ (Cover U φ) n x = 0 ∧
        pushChains at_ (n + 1) x = w + Serre.boundary ℤ (Cover U Φ) (n + 1) e := by
    intro w dw
    have tw : theta (Cover U Φ) (n + 1) w ∈ (singularComplex ℤ (Cover U Φ)).cycles (n + 1) :=
      ((singularComplex ℤ _).mem_cycles_succ n _).2 (by
        change Chains.boundary ℤ n (theta _ (n + 1) w) = 0
        rw [boundary_theta, dw, map_zero])
    obtain ⟨x, hx, b, e⟩ := exists_cycle_of_surjective_map at_ (n + 1) (surja _ le_rfl) _ tw
    have dx : Chains.boundary ℤ n x = 0 := ((singularComplex ℤ _).mem_cycles_succ n _).1 hx
    obtain ⟨x', dx', a₀, ha₀⟩ := exists_theta_eq n x dx
    have cyc : Serre.boundary ℤ (Cover U Φ) n (pushChains at_ (n + 1) x' - w) = 0 := by
      have d : Serre.boundary ℤ (Cover U Φ) n (pushChains at_ (n + 1) x') =
          pushChains at_ n (Serre.boundary ℤ _ n x') :=
        LinearMap.congr_fun (boundary_pushChains at_ n) x'
      rw [map_sub, d, dx', dw, map_zero, sub_zero]
    obtain ⟨e', he⟩ := exists_boundary_of_theta n _ cyc (b + push ℤ at_ (n + 2) a₀) (by
      rw [map_sub, ← push_theta, ha₀, map_add, e, push_boundary, map_add]
      abel)
    exact ⟨x', e', dx', by rw [← he, add_sub_cancel]⟩
  have kill : ∀ j, (pushChains at_ (n + 1) (pushChains (β j).sphere (n + 1) (κ j)),
      -pushChains (β j).disc (n + 2) (c j)) ∈ coneBoundaries F n := by
    intro j
    obtain ⟨k, hk, ⟨K⟩⟩ := triv j
    let H' : C(I × closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X) :=
      ⟨fun q => K (unitInterval.symm q.1, q.2), K.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
    have H0 : ∀ v, H' (0, v) = U.proj ((β j).disc v) := fun v => by
      change K (unitInterval.symm 0, v) = _
      rw [unitInterval.symm_zero, K.apply_one]
      rfl
    let G := hp.liftHomotopy H' (β j).disc H0
    have pG : ∀ q, U.proj (G q) = H' q := fun q =>
      congrFun (hp.liftHomotopy_lifts H' (β j).disc H0) q
    have G0 : ∀ v, G (0, v) = (β j).disc v := fun v => hp.liftHomotopy_zero H' (β j).disc H0 v
    have hover : ∀ v, Φ (k v) = U.proj (G (1, v)) := fun v => by
      rw [pG]
      change _ = K (unitInterval.symm 1, v)
      rw [unitInterval.symm_one, K.apply_zero]
      rfl
    have gconst : ∀ t (z : HandleSphere (n + 2)),
        G (t, sphereToBall z) = (β j).disc (sphereToBall z) := by
      intro t z
      have e : (fun t => G (t, sphereToBall z)) = fun _ => (β j).disc (sphereToBall z) := by
        refine hp.eq_of_comp_eq (G.continuous.comp (continuous_id.prodMk continuous_const))
          continuous_const (funext fun t => ?_) 0 (G0 _)
        change U.proj (G (t, sphereToBall z)) = U.proj ((β j).disc (sphereToBall z))
        rw [pG]
        change K (unitInterval.symm t, sphereToBall z) = _
        rw [K.eq_snd (unitInterval.symm t) ⟨z, rfl⟩]
        rfl
      exact congrFun e t
    let lift : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, Cover U Φ) :=
      ⟨fun v => ⟨(k v, G (1, v)), hover v⟩,
        (k.continuous.prodMk (G.continuous.comp
          (continuous_const.prodMk continuous_id))).subtype_mk _⟩
    have ls : lift.comp (sphereInclusion (n + 2)) = at_.comp (β j).sphere := by
      refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext (hk z) ?_)
      exact (gconst 1 z).trans ((β j).disc_sphere z)
    let Ks : C(I × HandleSphere (n + 2), Cover U Φ) :=
      (at_.comp (β j).sphere).comp ⟨Prod.snd, continuous_snd⟩
    let L : C(I × closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, U.space) :=
      G.comp ⟨fun q => (unitInterval.symm q.1, q.2),
        (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
    have KL : ∀ t z, F (Ks (t, z)) = L (t, sphereInclusion (n + 2) z) := fun t z =>
      ((β j).disc_sphere z).symm.trans (gconst _ z).symm
    have X₁ := coneBoundaries_of_homotopy (sphereInclusion (n + 2)) F (κ j) (c j) (hc j).1
      (hc j).2 Ks L KL
    have X₂ := coneBoundaries_of_extends (sphereInclusion (n + 2)) F (κ j) (c j) (hc j).2 lift
    have K0 : homotopyStart Ks = at_.comp (β j).sphere := rfl
    have K1 : homotopyEnd Ks = at_.comp (β j).sphere := rfl
    have L0 : homotopyStart L = F.comp lift := by
      refine ContinuousMap.ext fun v => ?_
      change G (unitInterval.symm 0, v) = G (1, v)
      rw [unitInterval.symm_zero]
    have L1 : homotopyEnd L = (β j).disc := by
      refine ContinuousMap.ext fun v => ?_
      change G (unitInterval.symm 1, v) = _
      rw [unitInterval.symm_one, G0]
    rw [K0, K1, L0, L1, sub_self] at X₁
    rw [ls] at X₂
    have e : (pushChains at_ (n + 1) (pushChains (β j).sphere (n + 1) (κ j)),
        -pushChains (β j).disc (n + 2) (c j)) =
        (pushChains (at_.comp (β j).sphere) (n + 1) (κ j),
          -pushChains (F.comp lift) (n + 2) (c j)) -
        (0, -pushChains (F.comp lift) (n + 2) (c j) + pushChains (β j).disc (n + 2) (c j)) := by
      refine Prod.ext ?_ ?_
      · change _ = _ - 0
        rw [sub_zero, pushChains_comp, LinearMap.comp_apply]
      · exact (show ∀ u v : NChains ℤ U.space (n + 2), -u = -v - (-v + u) from
          fun u v => by abel) _ _
    rw [e]
    exact Submodule.sub_mem _ X₂ X₁
  have acyc : ∀ (m : NChains ℤ (Cover U Φ) (n + 1)) (z : NChains ℤ U.space (n + 2)),
      Serre.boundary ℤ (Cover U Φ) n m = 0 →
      pushChains F (n + 1) m + Serre.boundary ℤ U.space (n + 1) z = 0 →
      (m, z) ∈ coneBoundaries F n := by
    intro m z dm cyc
    obtain ⟨m', e, dm', he⟩ := csurj m dm
    have pF : ∀ k (w : NChains ℤ (Cover U φ) k),
        pushChains F k (pushChains at_ k w) = pushChains f k w := fun k w => by
      rw [← LinearMap.comp_apply, ← pushChains_comp, Fa]
    let z' := z - pushChains F (n + 2) e
    have cyc' : pushChains f (n + 1) m' + Serre.boundary ℤ U.space (n + 1) z' = 0 := by
      have d : Serre.boundary ℤ U.space (n + 1) (pushChains F (n + 2) e) =
          pushChains F (n + 1) (Serre.boundary ℤ (Cover U Φ) (n + 1) e) :=
        LinearMap.congr_fun (boundary_pushChains F (n + 1)) e
      rw [← pF, he, map_add, map_sub, d, ← cyc]
      abel
    have main : (pushChains at_ (n + 1) m', z') ∈ coneBoundaries F n := by
      let good : Submodule ℤ (NChains ℤ (Cover U φ) (n + 1) × NChains ℤ U.space (n + 2)) :=
        (coneBoundaries F n).comap ((pushChains at_ (n + 1)).prodMap LinearMap.id)
      have le : Submodule.span ℤ (range fun p : π × Fin N =>
          (pushChains (LefschetzDuality.translate π p.1) (n + 1)
              (pushChains (β p.2).sphere (n + 1) (κ p.2)),
            -pushChains (LefschetzDuality.translate π p.1) (n + 2)
              (pushChains (β p.2).disc (n + 2) (c p.2)))) ⊔ coneBoundaries f n ≤ good := by
        refine sup_le (Submodule.span_le.2 (range_subset_iff.2 fun p => ?_)) fun v hv => ?_
        · let τ : C(Cover U Φ, Cover U Φ) :=
            ⟨fun y => ⟨(y.1.1, p.1 • y.1.2), y.2.trans (U.proj_smul _ _).symm⟩,
              ((continuous_fst.comp continuous_subtype_val).prodMk
                ((continuous_const_smul p.1).comp
                  (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
          have comm : F.comp τ = (LefschetzDuality.translate π p.1 : C(U.space, U.space)).comp F :=
            rfl
          have h' := coneBoundaries_map τ (LefschetzDuality.translate π p.1) comm (kill p.2)
          have e₁ : pushChains at_ (n + 1) (pushChains
              (LefschetzDuality.translate π p.1 : C(Cover U φ, Cover U φ)) (n + 1)
                (pushChains (β p.2).sphere (n + 1) (κ p.2))) =
              pushChains τ (n + 1) (pushChains at_ (n + 1)
                (pushChains (β p.2).sphere (n + 1) (κ p.2))) := by
            have c' : at_.comp (LefschetzDuality.translate π p.1) = τ.comp at_ := rfl
            rw [← LinearMap.comp_apply, ← pushChains_comp, c', pushChains_comp,
              LinearMap.comp_apply]
          change (_, _) ∈ coneBoundaries F n
          rw [map_neg] at h'
          exact e₁ ▸ h'
        · have c' : F.comp at_ = (ContinuousMap.id U.space).comp f := rfl
          exact coneBoundaries_map at_ (ContinuousMap.id U.space) c' hv |> fun h' => by
            change (_, _) ∈ coneBoundaries F n
            rw [pushChains_id] at h'
            exact h'
      exact le (gens m' z' dm' cyc')
    have bd : (-Serre.boundary ℤ (Cover U Φ) (n + 1) e, pushChains F (n + 2) e) ∈
        coneBoundaries F n := by
      refine mem_coneBoundaries.2 ⟨e, 0, rfl, ?_⟩
      rw [map_zero, add_zero]
    have s : (m, z) = (pushChains at_ (n + 1) m', z') +
        (-Serre.boundary ℤ (Cover U Φ) (n + 1) e, pushChains F (n + 2) e) := by
      refine Prod.ext ?_ (sub_add_cancel _ _).symm
      change m = _ + -_
      rw [he, add_neg_cancel_right]
    rw [s]
    exact Submodule.add_mem _ main bd
  have surjF : ∀ k ≤ n + 2, Surjective (Homology.map ℤ F k) := by
    intro k hk
    rcases Nat.lt_or_ge k (n + 2) with hk' | hk'
    · have s := surjf k (by omega)
      rw [← Fa, Homology.map_comp] at s
      exact Surjective.of_comp s
    obtain rfl : k = n + 2 := by omega
    intro y
    obtain ⟨z, hz, rfl⟩ : ∃ (z : Chains ℤ U.space (n + 2))
        (hz : z ∈ (singularComplex ℤ U.space).cycles (n + 2)),
        (singularComplex ℤ U.space).cycleClass z hz = y :=
      (singularComplex ℤ U.space).exists_representative (n + 2) y
    have dz : Chains.boundary ℤ (n + 1) z = 0 :=
      ((singularComplex ℤ _).mem_cycles_succ (n + 1) _).1 hz
    obtain ⟨z', dz', b, hb⟩ := exists_theta_eq (n + 1) z dz
    obtain ⟨u, v, h₁, h₂⟩ := mem_coneBoundaries.1
      (acyc 0 z' (map_zero _) (by rw [map_zero, zero_add, dz']))
    have du : Chains.boundary ℤ (n + 1) (theta (Cover U Φ) (n + 2) u) = 0 := by
      rw [boundary_theta, neg_eq_zero.1 h₁, map_zero]
    have uc : theta (Cover U Φ) (n + 2) u ∈ (singularComplex ℤ (Cover U Φ)).cycles (n + 2) :=
      ((singularComplex ℤ _).mem_cycles_succ (n + 1) _).2 du
    refine ⟨(singularComplex ℤ _).cycleClass _ uc, ?_⟩
    have Fu := push_mem_cycles F (n + 2) _ uc
    refine ((inducedMap ℤ F).homologyMap_cycleClass uc).trans ?_
    have z0 : (singularComplex ℤ U.space).cycleClass (push ℤ F (n + 2)
        (theta (Cover U Φ) (n + 2) u) - z) (Submodule.sub_mem _ Fu hz) = 0 := by
      refine ((singularComplex ℤ U.space).cycleClass_eq_zero_iff _).2
        ⟨b - theta U.space (n + 3) v, ?_⟩
      change Chains.boundary ℤ (n + 2) (b - theta U.space (n + 3) v) =
        push ℤ F (n + 2) (theta (Cover U Φ) (n + 2) u) - z
      have e : theta U.space (n + 2) z' = push ℤ F (n + 2) (theta (Cover U Φ) (n + 2) u) +
          Chains.boundary ℤ (n + 2) (theta U.space (n + 3) v) := by
        rw [← h₂, map_add, ← push_theta, boundary_theta]
      rw [map_sub]
      rw [hb, ← sub_eq_iff_eq_add] at e
      rw [← e]
      abel
    exact sub_eq_zero.1 ((map_sub ((singularComplex ℤ U.space).quotientMap (n + 2))
      ⟨_, Fu⟩ ⟨_, hz⟩).symm.trans z0)
  have injF : ∀ k < n + 2, Injective (Homology.map ℤ F k) := by
    intro k hk
    refine (injective_iff_map_eq_zero (Homology.map ℤ F k)).2 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ : ∃ (x : Chains ℤ (Cover U Φ) k)
        (hx : x ∈ (singularComplex ℤ (Cover U Φ)).cycles k),
        (singularComplex ℤ (Cover U Φ)).cycleClass x hx = y :=
      (singularComplex ℤ (Cover U Φ)).exists_representative k y
    have Fx := push_mem_cycles F k x hx
    have z0 : (singularComplex ℤ U.space).cycleClass (push ℤ F k x) Fx = 0 :=
      ((inducedMap ℤ F).homologyMap_cycleClass hx).symm.trans hy
    obtain ⟨b, hb⟩ : ∃ b : Chains ℤ U.space (k + 1), Chains.boundary ℤ k b = push ℤ F k x :=
      ((singularComplex ℤ U.space).cycleClass_eq_zero_iff _).1 z0
    suffices ∃ w : Chains ℤ (Cover U Φ) (k + 1), Chains.boundary ℤ k w = x by
      obtain ⟨w, hw⟩ := this
      exact ((singularComplex ℤ _).cycleClass_eq_zero_iff _).2 ⟨w, hw⟩
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · obtain ⟨x', hx', b', e⟩ := exists_cycle_of_surjective_map at_ k (surja k (by omega)) x hx
      have fx' : push ℤ f k x' = Chains.boundary ℤ k (b + push ℤ F (k + 1) b') := by
        have c' : push ℤ f k x' = push ℤ F k (push ℤ at_ k x') := by
          rw [push_comp, Fa]
        rw [c', e, map_add, map_add, hb, push_boundary]
      obtain ⟨d, hd⟩ := exists_boundary_of_injective_map f k (injf k hk') x' hx' _ fx'
      refine ⟨push ℤ at_ (k + 1) d - b', ?_⟩
      rw [map_sub, ← push_boundary, ← hd, e, add_sub_cancel_right]
    obtain rfl : k = n + 1 := by omega
    have dx : Chains.boundary ℤ n x = 0 := ((singularComplex ℤ _).mem_cycles_succ n _).1 hx
    obtain ⟨x', dx', b', e⟩ := exists_theta_eq n x dx
    have Fc : Serre.boundary ℤ U.space n (pushChains F (n + 1) x') = 0 := by
      have d : Serre.boundary ℤ U.space n (pushChains F (n + 1) x') =
          pushChains F n (Serre.boundary ℤ _ n x') :=
        LinearMap.congr_fun (boundary_pushChains F n) x'
      rw [d, dx', map_zero]
    obtain ⟨y, hy'⟩ := exists_boundary_of_theta n _ Fc (b + push ℤ F (n + 2) b') (by
      rw [← push_theta, e, map_add, map_add, hb, push_boundary])
    obtain ⟨u, v, h₁, -⟩ := mem_coneBoundaries.1
      (acyc x' (-y) dx' (by rw [hy', map_neg, add_neg_cancel]))
    refine ⟨-theta (Cover U Φ) (n + 2) u - b', ?_⟩
    rw [map_sub, map_neg, boundary_theta, ← map_neg, h₁, e, add_sub_cancel_right]
  exact isConnectedMap_of_cover U Φ (n + 2) (isConnectedMap_of_homology F (n + 2) injF surjF)

end Novikov.WallSurgery.Normal
