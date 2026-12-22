module

public import Novikov.WallSurgery.Normal.BelowMiddle.Relative
public import Novikov.WallSurgery.Normal.BelowMiddle.Connectivity
public import Novikov.Fibering.Finiteness.Cone
public import Novikov.Fibering.Finiteness.Homology
public import Novikov.Fibering.Finiteness.Model

@[expose] public section

noncomputable section

open Set Function Metric Topology CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Topology.HomotopyGroup
open Novikov.Serre Novikov.Fibering.Whitehead Novikov.Fibering.Finiteness
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Normal

open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Even (UniversalCover Cover)

universe u

theorem push_mem_cycles {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (g : C(A, B))
    (k : ℕ) (x : Chains ℤ A k) (hx : x ∈ (singularComplex ℤ A).cycles k) :
    push ℤ g k x ∈ (singularComplex ℤ B).cycles k := by
  cases k with
  | zero => exact (singularComplex ℤ B).mem_cycles_zero _
  | succ k =>
    have d : Chains.boundary ℤ k x = 0 := ((singularComplex ℤ A).mem_cycles_succ k _).1 hx
    refine ((singularComplex ℤ B).mem_cycles_succ k _).2 ?_
    change Chains.boundary ℤ k (push ℤ g (k + 1) x) = 0
    rw [← push_boundary, d, map_zero]

theorem surjective_homology_cover {π : Type} [Group π] {M Y : Type u} [TopologicalSpace M]
    [TopologicalSpace Y] [CompactSpace M] [T2Space M] (U : UniversalCover π Y) (φ : C(M, Y))
    (j : ℕ) (hφ : IsConnectedMap (j + 1) φ) (n : ℕ) (hn : n ≤ j + 1) :
    Surjective (Homology.map ℤ (Cover.map U φ) n) := by
  have : Nonempty (Cover U φ) := by
    obtain ⟨e₀⟩ : Nonempty U.space := inferInstance
    obtain ⟨m, -⟩ := joined_of_isConnectedMap hφ (U.proj e₀)
    obtain ⟨p, hp⟩ := joined_of_isConnectedMap hφ (U.proj e₀)
    obtain ⟨γ⟩ := hp
    obtain ⟨e, he⟩ := U.isQuotientCoveringMap.surjective (φ p)
    exact ⟨⟨(p, e), he.symm⟩⟩
  let f := Cover.map U φ
  let e : C(Cover U φ, C(M, I) → I) :=
    ⟨fun a g => g (Cover.base U φ a), continuous_pi fun g =>
      g.continuous.comp (Cover.base U φ).continuous⟩
  let ι := f.prodMk e
  have inj : Injective ι := by
    intro a b hab
    refine Subtype.ext (Prod.ext ?_ (congrArg Prod.fst hab))
    by_contra hne
    obtain ⟨g, g0, g1, g01⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := a.1.1)) (isClosed_singleton (x := b.1.1))
      (disjoint_singleton.mpr hne)
    have := congrFun (congrArg Prod.snd hab) ⟨fun m => ⟨g m, g01 m⟩, g.continuous.subtype_mk _⟩
    have v : g a.1.1 = g b.1.1 := congrArg Subtype.val this
    rw [g0 rfl, g1 rfl] at v
    exact zero_ne_one v
  have null : ∀ k ≤ j + 1, ∀ (y : U.space × (C(M, I) → I))
      (v : C(SimplexBoundary.boundary k, PathFibre ι y)),
      ∃ w, v.Homotopic (ContinuousMap.const _ w) := fun k hk y v =>
    null_of_relative_lift f e k (fun a D hD => exists_relative_lift U φ hφ hk a D hD) y v
  obtain ⟨S⟩ := nonempty_compression inj (j + 1) null n hn
  let B := U.space × (C(M, I) → I)
  let s : C(U.space, B) :=
    ⟨fun y => (y, fun _ => 0), continuous_id.prodMk continuous_const⟩
  let pr : C(B, U.space) := ⟨Prod.fst, continuous_fst⟩
  let E := MappingPathSpace ι
  have ends : (pathEnd ι).Homotopic (ι.comp (pathRetraction ι)) := by
    have h := (ContinuousMap.Homotopic.refl (pathEnd ι)).comp ⟨pathShrink ι⟩
    rw [ContinuousMap.comp_id] at h
    exact h.symm
  intro y
  obtain ⟨z, hz, rfl⟩ : ∃ (z : Chains ℤ U.space n)
      (hz : z ∈ (singularComplex ℤ U.space).cycles n),
      (singularComplex ℤ U.space).cycleClass z hz = y :=
    (singularComplex ℤ U.space).exists_representative n y
  let T : ∀ k, Chains ℤ B k →ₗ[ℤ] Chains ℤ E k := fun k =>
    linearExtend fun τ => generator (S.lift k τ)
  have Tgen : ∀ k (τ : C(Simplex k, B)), T k (generator τ) = generator (S.lift k τ) :=
    fun k τ => linearExtend_generator _ _
  have Tz : T n (push ℤ s n z) ∈ (singularComplex ℤ E).cycles n := by
    cases n with
    | zero => exact (singularComplex ℤ E).mem_cycles_zero _
    | succ k =>
      refine ((singularComplex ℤ E).mem_cycles_succ k _).2 ?_
      have comm : (Chains.boundary ℤ k).comp (T (k + 1)) =
          (T k).comp (Chains.boundary ℤ k) := by
        refine hom_ext fun τ => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, Tgen, boundary_generator,
          boundary_generator, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, Tgen, S.face k le_rfl]
      have dz : Chains.boundary ℤ k z = 0 :=
        ((singularComplex ℤ U.space).mem_cycles_succ k _).1 hz
      change Chains.boundary ℤ k (T (k + 1) (push ℤ s (k + 1) z)) = 0
      refine (LinearMap.congr_fun comm _).trans ?_
      rw [LinearMap.comp_apply, ← push_boundary, dz, map_zero, map_zero]
  have back : push ℤ (pathEnd ι) n (T n (push ℤ s n z)) = push ℤ s n z := by
    have h : (push ℤ (pathEnd ι) n).comp (T n) = LinearMap.id := by
      refine hom_ext fun τ => ?_
      rw [LinearMap.comp_apply, Tgen, push_generator, LinearMap.id_apply]
      exact congrArg _ (ContinuousMap.ext fun x => S.ends n le_rfl τ x)
    exact LinearMap.congr_fun h _
  let w := (singularComplex ℤ E).cycleClass _ Tz
  refine ⟨Homology.map ℤ (pathRetraction ι) n w, ?_⟩
  have zs : push ℤ s n z ∈ (singularComplex ℤ B).cycles n := push_mem_cycles s n z hz
  have c₁ : Homology.map ℤ (pathEnd ι) n w = (singularComplex ℤ B).cycleClass _ zs := by
    refine ((inducedMap ℤ (pathEnd ι)).homologyMap_cycleClass Tz).trans ?_
    exact congrArg ((singularComplex ℤ B).quotientMap n) (Subtype.ext back)
  have c₂ : Homology.map ℤ pr n ((singularComplex ℤ B).cycleClass _ zs) =
      (singularComplex ℤ U.space).cycleClass z hz := by
    refine ((inducedMap ℤ pr).homologyMap_cycleClass zs).trans ?_
    refine congrArg ((singularComplex ℤ U.space).quotientMap n) (Subtype.ext ?_)
    change push ℤ pr n (push ℤ s n z) = z
    rw [push_comp]
    exact push_id ℤ n z
  have ef : f = pr.comp ι := rfl
  change Homology.map ℤ f n _ = _
  rw [ef, Homology.map_comp, LinearMap.comp_apply]
  have h : Homology.map ℤ ι n (Homology.map ℤ (pathRetraction ι) n w) =
      Homology.map ℤ (pathEnd ι) n w := by
    rw [Homology.map_eq_of_homotopic ℤ ends, Homology.map_comp, LinearMap.comp_apply]
  rw [h, c₁, c₂]

section Chain

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (g : C(A, B)) (k : ℕ)

theorem exists_cycle_of_surjective_map (h : Surjective (Homology.map ℤ g k)) (y : Chains ℤ B k)
    (hy : y ∈ (singularComplex ℤ B).cycles k) :
    ∃ x : Chains ℤ A k, x ∈ (singularComplex ℤ A).cycles k ∧ ∃ b : Chains ℤ B (k + 1),
      push ℤ g k x = y + Chains.boundary ℤ k b := by
  obtain ⟨w, hw⟩ := h ((singularComplex ℤ B).cycleClass y hy)
  obtain ⟨x, hx, rfl⟩ : ∃ (x : Chains ℤ A k) (hx : x ∈ (singularComplex ℤ A).cycles k),
      (singularComplex ℤ A).cycleClass x hx = w :=
    (singularComplex ℤ A).exists_representative k w
  have gx : push ℤ g k x ∈ (singularComplex ℤ B).cycles k := push_mem_cycles g k x hx
  have e : (singularComplex ℤ B).cycleClass _ gx = (singularComplex ℤ B).cycleClass y hy :=
    ((inducedMap ℤ g).homologyMap_cycleClass hx).symm.trans hw
  have z : (singularComplex ℤ B).cycleClass (push ℤ g k x - y)
      (Submodule.sub_mem _ gx hy) = 0 :=
    (map_sub ((singularComplex ℤ B).quotientMap k) ⟨_, gx⟩ ⟨_, hy⟩).trans (sub_eq_zero.2 e)
  obtain ⟨b, hb⟩ := ((singularComplex ℤ B).cycleClass_eq_zero_iff _).1 z
  replace hb : Chains.boundary ℤ k b = push ℤ g k x - y := hb
  exact ⟨x, hx, b, by rw [hb, add_sub_cancel]⟩

theorem exists_boundary_of_injective_map (h : Injective (Homology.map ℤ g k)) (x : Chains ℤ A k)
    (hx : x ∈ (singularComplex ℤ A).cycles k) (b : Chains ℤ B (k + 1))
    (hb : push ℤ g k x = Chains.boundary ℤ k b) :
    ∃ c : Chains ℤ A (k + 1), x = Chains.boundary ℤ k c := by
  have gx : push ℤ g k x ∈ (singularComplex ℤ B).cycles k := push_mem_cycles g k x hx
  have z : Homology.map ℤ g k ((singularComplex ℤ A).cycleClass x hx) = 0 := by
    refine ((inducedMap ℤ g).homologyMap_cycleClass hx).trans ?_
    exact ((singularComplex ℤ B).cycleClass_eq_zero_iff _).2 ⟨b, hb.symm⟩
  obtain ⟨c, hc⟩ := ((singularComplex ℤ A).cycleClass_eq_zero_iff _).1
    (h (z.trans (map_zero _).symm))
  exact ⟨c, hc.symm⟩

end Chain

theorem exists_theta_cone {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    (n : ℕ) (m : Chains ℤ A (n + 1)) (x : Chains ℤ B (n + 2))
    (hm : Chains.boundary ℤ n m = 0)
    (hx : push ℤ f (n + 1) m + Chains.boundary ℤ (n + 1) x = 0) :
    ∃ (m' : NChains ℤ A (n + 1)) (z : NChains ℤ B (n + 2)) (a : Chains ℤ A (n + 2))
      (b : Chains ℤ B (n + 3)), Serre.boundary ℤ A n m' = 0 ∧
      pushChains f (n + 1) m' + Serre.boundary ℤ B (n + 1) z = 0 ∧
      theta A (n + 1) m' = m - Chains.boundary ℤ (n + 1) a ∧
      theta B (n + 2) z = x + push ℤ f (n + 2) a + Chains.boundary ℤ (n + 2) b := by
  obtain ⟨m', dm, a₀, ha⟩ := exists_theta_eq n m hm
  have push_boundary' : ∀ (k : ℕ) (c : Chains ℤ A (k + 1)),
      Chains.boundary ℤ k (push ℤ f (k + 1) c) = push ℤ f k (Chains.boundary ℤ k c) :=
    fun k c => (push_boundary ℤ f k c).symm
  have dx : Chains.boundary ℤ (n + 1) x = -push ℤ f (n + 1) m := eq_neg_of_add_eq_zero_right hx
  have fm : Serre.boundary ℤ B n (pushChains f (n + 1) m') = 0 := by
    have e : Serre.boundary ℤ B n (pushChains f (n + 1) m') =
        pushChains f n (Serre.boundary ℤ A n m') := LinearMap.congr_fun (boundary_pushChains f n) m'
    rw [e, dm, map_zero]
  obtain ⟨w, hw⟩ := exists_boundary_of_theta n _ fm (push ℤ f (n + 2) a₀ - x) (by
    rw [← push_theta, ha, map_add, map_sub, push_boundary', dx, sub_neg_eq_add]
    exact add_comm _ _)
  let y := theta B (n + 2) (-w) - (x - push ℤ f (n + 2) a₀)
  have dy : Chains.boundary ℤ (n + 1) y = 0 := by
    have e : Chains.boundary ℤ (n + 1) (theta B (n + 2) (-w)) =
        -(push ℤ f (n + 1) m + Chains.boundary ℤ (n + 1) (push ℤ f (n + 2) a₀)) := by
      rw [boundary_theta, map_neg, ← hw, map_neg, ← push_theta, ha, map_add, push_boundary']
    rw [map_sub, map_sub, e, dx]
    abel
  obtain ⟨y', dy', b₁, hb⟩ := exists_theta_eq (n + 1) y dy
  refine ⟨m', -w - y', -a₀, -b₁, dm, ?_, ?_, ?_⟩
  · rw [map_sub, map_neg, dy', sub_zero, ← hw, add_neg_cancel]
  · rw [map_neg, sub_neg_eq_add, ha]
  · rw [map_sub, hb]
    simp only [y, map_neg]
    abel

theorem exists_coneGenerators {M X : Type} [TopologicalSpace M] [TopologicalSpace X]
    [CompactSpace M] [T2Space M] [CompactSpace X] [T2Space X] [PathConnectedSpace M]
    [PathConnectedSpace X] (hM : IsEuclideanNeighborhoodRetract M)
    (hX : IsEuclideanNeighborhoodRetract X) (φ : C(M, X)) (n : ℕ)
    (hφ : IsConnectedMap (n + 1) φ) (hinj : ∀ x, Injective (FundamentalGroup.map φ x))
    {π : Type} [Group π] (U : UniversalCover π X) :
    ∃ (N : ℕ) (α : Fin N → SphereDatum (Cover.map U φ) (n + 2))
      (κ : Fin N → NChains ℤ (HandleSphere (n + 2)) (n + 1))
      (c : Fin N → NChains ℤ (closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) (n + 2)),
      (∀ j, Serre.boundary ℤ _ n (κ j) = 0 ∧
        Serre.boundary ℤ _ (n + 1) (c j) = pushChains (sphereInclusion (n + 2)) (n + 1) (κ j)) ∧
      ∀ (m : NChains ℤ (Cover U φ) (n + 1)) (z : NChains ℤ U.space (n + 2)),
        Serre.boundary ℤ _ n m = 0 →
        pushChains (Cover.map U φ) (n + 1) m + Serre.boundary ℤ _ (n + 1) z = 0 →
        (m, z) ∈ Submodule.span ℤ (range fun p : π × Fin N =>
          (pushChains (LefschetzDuality.translate π p.1 : C(Cover U φ, Cover U φ)) (n + 1)
              (pushChains (α p.2).sphere (n + 1) (κ p.2)),
            -pushChains (LefschetzDuality.translate π p.1 : C(U.space, U.space)) (n + 2)
              (pushChains (α p.2).disc (n + 2) (c p.2)))) ⊔
          coneBoundaries (Cover.map U φ) n := by
  have h1 : IsConnectedMap 1 φ := fun q hq => hφ q (by omega)
  have := pathConnectedSpace_cover_of_isConnectedMap U φ h1
  have : SimplyConnectedSpace (Cover U φ) := simplyConnectedSpace_cover_of_injective U φ hinj
  let f := Cover.map U φ
  have hb : IsQuotientCoveringMap (Cover.base U φ) π := by
    obtain ⟨q, hq, hqc⟩ := isQuotientCoveringMap_pull U.isQuotientCoveringMap φ
    have e : q = (Cover.base U φ : C(Pull φ U.proj, M)) := ContinuousMap.ext hq
    exact e ▸ hqc
  have inj : ∀ k < n + 1, Injective (Homology.map ℤ f k) := by
    intro k hk
    refine (injective_iff_map_eq_zero (Homology.map ℤ f k)).2 fun x hx => ?_
    exact homology_injective_of_connectedMap U φ n hφ k hk x hx
  have surj : ∀ k ≤ n + 1, Surjective (Homology.map ℤ f k) := fun k hk =>
    surjective_homology_cover U φ n hφ k hk
  have h₁ : ∀ g : π, MapsTo (LefschetzDuality.translate π g) (univ : Set (Cover U φ)) univ :=
    fun _ _ _ => mem_univ _
  have h₂ : ∀ g : π, MapsTo (LefschetzDuality.translate π g) (univ : Set U.space) univ := fun _ _ _ => mem_univ _
  let F := coverCx (univ : Set (Cover U φ)) h₁
  let G := coverCx (univ : Set U.space) h₂
  let a : Cx.Hom F G := coverMap h₁ h₂ f (fun _ _ => rfl) fun _ _ => mem_univ _
  have : ∀ k, Module.Projective (MonoidAlgebra ℤ π) (F.X k) :=
    projective_coverCx_univ hb.isCancelSMul h₁
  have : ∀ k, Module.Projective (MonoidAlgebra ℤ π) (G.X k) :=
    projective_coverCx_univ U.isQuotientCoveringMap.isCancelSMul h₂
  have dom : Cx.IsDominated (Cx.cone a) :=
    Cx.isDominated_cone a (isDominated_coverCx hb (isBoxDominated_of_compactSpace hM) h₁)
      (isDominated_coverCx U.isQuotientCoveringMap (isBoxDominated_of_compactSpace hX) h₂)
  let raw₁ : ∀ k, F.X k → Chains ℤ (Cover U φ) k := fun k y =>
    ofCover (π := π) (E := Cover U φ) k y.1
  let raw₂ : ∀ k, G.X k → Chains ℤ U.space k := fun k y =>
    ofCover (π := π) (E := U.space) k y.1
  let mk₁ : ∀ k, Chains ℤ (Cover U φ) k → F.X k := fun k y =>
    ⟨toCover (π := π) k y, mem_supportedIn_univ _⟩
  let mk₂ : ∀ k, Chains ℤ U.space k → G.X k := fun k y =>
    ⟨toCover (π := π) k y, mem_supportedIn_univ _⟩
  have ext₁ : ∀ k (y y' : F.X k), raw₁ k y = raw₁ k y' → y = y' := fun k y y' h =>
    Subtype.ext ((ofCover k).injective h)
  have ext₂ : ∀ k (y y' : G.X k), raw₂ k y = raw₂ k y' → y = y' := fun k y y' h =>
    Subtype.ext ((ofCover k).injective h)
  have low : ∀ r < n + 2, (Cx.cone a).cyc r ≤ LinearMap.range ((Cx.cone a).d r) := by
    intro r hr y hy
    cases r with
    | zero =>
      obtain ⟨u, y⟩ := y
      change G.X 0 at y
      obtain ⟨x, -, b, hx⟩ := exists_cycle_of_surjective_map f 0 (surj 0 (by omega)) (raw₂ 0 y)
        ((singularComplex ℤ U.space).mem_cycles_zero _)
      let w : F.X 0 × G.X 1 := (mk₁ 0 x, mk₂ 1 (-b))
      refine ⟨w, Prod.ext (Subsingleton.elim (α := PUnit) _ _) (ext₂ 0 _ _ ?_)⟩
      change push ℤ f 0 x + Chains.boundary ℤ 0 (-b) = raw₂ 0 y
      rw [hx, map_neg, add_neg_cancel_right]
    | succ k =>
      obtain ⟨m, x⟩ := y
      change F.X k at m
      change G.X (k + 1) at x
      have hy' : (Cx.cone a).d k (m, x) = 0 := hy
      have mc : raw₁ k m ∈ (singularComplex ℤ (Cover U φ)).cycles k ∧
          push ℤ f k (raw₁ k m) + Chains.boundary ℤ k (raw₂ (k + 1) x) = 0 := by
        cases k with
        | zero =>
          refine ⟨(singularComplex ℤ _).mem_cycles_zero _, ?_⟩
          exact congrArg (raw₂ 0) (congrArg Prod.snd hy')
        | succ k =>
          refine ⟨((singularComplex ℤ _).mem_cycles_succ k _).2 ?_, ?_⟩
          · have h := congrArg (raw₁ k) (congrArg Prod.fst hy')
            change -Chains.boundary ℤ k (raw₁ (k + 1) m) = 0 at h
            exact neg_eq_zero.1 h
          · exact congrArg (raw₂ (k + 1)) (congrArg Prod.snd hy')
      obtain ⟨c, hc⟩ := exists_boundary_of_injective_map f k (inj k (by omega)) _ mc.1
        (-raw₂ (k + 1) x) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left mc.2)
      have cyc : raw₂ (k + 1) x + push ℤ f (k + 1) c ∈
          (singularComplex ℤ U.space).cycles (k + 1) := by
        refine ((singularComplex ℤ _).mem_cycles_succ k _).2 ?_
        change Chains.boundary ℤ k (raw₂ (k + 1) x + push ℤ f (k + 1) c) = 0
        rw [map_add, ← push_boundary, ← hc, add_comm]
        exact mc.2
      obtain ⟨x', hx', b, e⟩ := exists_cycle_of_surjective_map f (k + 1)
        (surj (k + 1) (by omega)) _ cyc
      have dx' : Chains.boundary ℤ k x' = 0 :=
        ((singularComplex ℤ _).mem_cycles_succ k _).1 hx'
      let w : F.X (k + 1) × G.X (k + 2) := (mk₁ (k + 1) (x' - c), mk₂ (k + 2) (-b))
      refine ⟨w, Prod.ext (ext₁ k _ _ ?_) (ext₂ (k + 1) _ _ ?_)⟩
      · change -Chains.boundary ℤ k (x' - c) = raw₁ k m
        rw [map_sub, dx', ← hc, zero_sub, neg_neg]
      · change push ℤ f (k + 1) (x' - c) + Chains.boundary ℤ (k + 1) (-b) = raw₂ (k + 1) x
        rw [map_sub, e, map_neg]
        abel
  have fin := Cx.finite_homology_of_isDominated (Cx.cone a) dom low
  obtain ⟨N, gen, hgen⟩ := Module.Finite.exists_fin (R := MonoidAlgebra ℤ π)
    (M := (Cx.cone a).Homology (n + 2))
  choose g hg using fun j => Submodule.Quotient.mk_surjective _ (gen j)
  let gm : Fin N → Chains ℤ (Cover U φ) (n + 1) := fun j => raw₁ (n + 1) (g j).1.1
  let gx : Fin N → Chains ℤ U.space (n + 2) := fun j => raw₂ (n + 2) (g j).1.2
  have gc : ∀ j, Chains.boundary ℤ n (gm j) = 0 ∧
      push ℤ f (n + 1) (gm j) + Chains.boundary ℤ (n + 1) (gx j) = 0 := by
    intro j
    have h : (Cx.cone a).d (n + 1) (g j).1 = 0 := (g j).2
    constructor
    · have h' := congrArg (raw₁ n) (congrArg Prod.fst h)
      change -Chains.boundary ℤ n (gm j) = 0 at h'
      exact neg_eq_zero.1 h'
    · exact congrArg (raw₂ (n + 1)) (congrArg Prod.snd h)
  choose m' z' a' b' dm cone' tm tz using fun j =>
    exists_theta_cone f n (gm j) (gx j) (gc j).1 (gc j).2
  have rinj : ∀ k < n, ∀ w : NChains ℤ (Cover U φ) (k + 1), Serre.boundary ℤ _ k w = 0 →
      ∀ b, pushChains f (k + 1) w = Serre.boundary ℤ U.space (k + 1) b →
        ∃ c, Serre.boundary ℤ _ (k + 1) c = w := by
    intro k hk w dw b hwb
    have tc : theta (Cover U φ) (k + 1) w ∈ (singularComplex ℤ (Cover U φ)).cycles (k + 1) :=
      ((singularComplex ℤ _).mem_cycles_succ k _).2 (by
        change Chains.boundary ℤ k (theta _ (k + 1) w) = 0
        rw [boundary_theta, dw, map_zero])
    obtain ⟨c, hc⟩ := exists_boundary_of_injective_map f (k + 1) (inj (k + 1) (by omega)) _ tc
      (theta U.space (k + 2) b) (by rw [push_theta, hwb, boundary_theta])
    obtain ⟨c', hc'⟩ := exists_boundary_of_theta k w dw c hc
    exact ⟨c', hc'.symm⟩
  have rsurj : ∀ k < n, ∀ y : NChains ℤ U.space (k + 2), Serre.boundary ℤ _ (k + 1) y = 0 →
      ∃ x e, Serre.boundary ℤ (Cover U φ) (k + 1) x = 0 ∧
        Serre.boundary ℤ U.space (k + 2) e = y - pushChains f (k + 2) x := by
    intro k hk y dy
    have ty : theta U.space (k + 2) y ∈ (singularComplex ℤ U.space).cycles (k + 2) :=
      ((singularComplex ℤ _).mem_cycles_succ (k + 1) _).2 (by
        change Chains.boundary ℤ (k + 1) (theta _ (k + 2) y) = 0
        rw [boundary_theta, dy, map_zero])
    obtain ⟨x, hx, b, e⟩ := exists_cycle_of_surjective_map f (k + 2)
      (surj (k + 2) (by omega)) _ ty
    have dx : Chains.boundary ℤ (k + 1) x = 0 :=
      ((singularComplex ℤ _).mem_cycles_succ (k + 1) _).1 hx
    obtain ⟨x', dx', a₀, ha⟩ := exists_theta_eq (k + 1) x dx
    have cyc : Serre.boundary ℤ U.space (k + 1) (y - pushChains f (k + 2) x') = 0 := by
      have d : Serre.boundary ℤ U.space (k + 1) (pushChains f (k + 2) x') =
          pushChains f (k + 1) (Serre.boundary ℤ _ (k + 1) x') :=
        LinearMap.congr_fun (boundary_pushChains f (k + 1)) x'
      rw [map_sub, dy, d, dx', map_zero, sub_zero]
    obtain ⟨e', he⟩ := exists_boundary_of_theta (k + 1) _ cyc
      (-(b + push ℤ f (k + 3) a₀)) (by
        rw [map_sub, ← push_theta, ha, map_add, e, push_boundary, map_neg, map_add]
        abel)
    exact ⟨x', e', dx', he.symm⟩
  choose α κ c hκ hc hcone using fun j =>
    exists_sphereDatum_of_coneCycle f n rinj rsurj (m' j) (z' j) (dm j) (cone' j)
  refine ⟨N, α, κ, c, fun j => ⟨hκ j, hc j⟩, fun m z hm hz => ?_⟩
  let V := fun p : π × Fin N =>
    (pushChains (LefschetzDuality.translate π p.1 : C(Cover U φ, Cover U φ)) (n + 1)
        (pushChains (α p.2).sphere (n + 1) (κ p.2)),
      -pushChains (LefschetzDuality.translate π p.1 : C(U.space, U.space)) (n + 2)
        (pushChains (α p.2).disc (n + 2) (c p.2)))
  let W := fun p : π × Fin N =>
    (pushChains (LefschetzDuality.translate π p.1 : C(Cover U φ, Cover U φ)) (n + 1) (m' p.2),
      pushChains (LefschetzDuality.translate π p.1 : C(U.space, U.space)) (n + 2) (z' p.2))
  have eq : ∀ p : π, f.comp (LefschetzDuality.translate π p : C(Cover U φ, Cover U φ)) =
      (LefschetzDuality.translate π p : C(U.space, U.space)).comp f := fun _ =>
    ContinuousMap.ext fun _ => rfl
  have WV : ∀ p, W p ∈ Submodule.span ℤ (range V) ⊔ coneBoundaries f n := by
    intro p
    have h := coneBoundaries_map (LefschetzDuality.translate π p.1 : C(Cover U φ, Cover U φ))
      (LefschetzDuality.translate π p.1 : C(U.space, U.space)) (eq p.1).symm.symm (hcone p.2)
    have e : W p = V p +
        (pushChains (LefschetzDuality.translate π p.1 : C(Cover U φ, Cover U φ)) (n + 1)
          (m' p.2 - pushChains (α p.2).sphere (n + 1) (κ p.2)),
          pushChains (LefschetzDuality.translate π p.1 : C(U.space, U.space)) (n + 2)
            (z' p.2 + pushChains (α p.2).disc (n + 2) (c p.2))) := by
      refine Prod.ext ?_ ?_
      · simp only [W, V, Prod.fst_add, map_sub]
        abel
      · simp only [W, V, Prod.snd_add, map_add]
        abel
    rw [e]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨p, rfl⟩) h
  have pb : ∀ (k : ℕ) (x : NChains ℤ (Cover U φ) (k + 1)),
      Serre.boundary ℤ U.space k (pushChains f (k + 1) x) = pushChains f k (Serre.boundary ℤ _ k x) :=
    fun k x => LinearMap.congr_fun (boundary_pushChains f k) x
  have cycW : ∀ p, Serre.boundary ℤ _ n (W p).1 = 0 ∧
      pushChains f (n + 1) (W p).1 + Serre.boundary ℤ _ (n + 1) (W p).2 = 0 := by
    intro p
    constructor
    · have d : Serre.boundary ℤ _ n (W p).1 = pushChains (LefschetzDuality.translate π p.1 :
          C(Cover U φ, Cover U φ)) n (Serre.boundary ℤ _ n (m' p.2)) :=
        LinearMap.congr_fun (boundary_pushChains _ n) (m' p.2)
      rw [d, dm, map_zero]
    · have d : Serre.boundary ℤ _ (n + 1) (W p).2 = pushChains (LefschetzDuality.translate π p.1 :
          C(U.space, U.space)) (n + 1) (Serre.boundary ℤ _ (n + 1) (z' p.2)) :=
        LinearMap.congr_fun (boundary_pushChains _ (n + 1)) (z' p.2)
      have e : pushChains f (n + 1) (W p).1 = pushChains (LefschetzDuality.translate π p.1 :
          C(U.space, U.space)) (n + 1) (pushChains f (n + 1) (m' p.2)) := by
        change pushChains f (n + 1) (pushChains _ (n + 1) (m' p.2)) = _
        rw [← LinearMap.comp_apply, ← pushChains_comp, eq, pushChains_comp, LinearMap.comp_apply]
      rw [d, e, ← map_add, cone', map_zero]
  have tm1 : Chains.boundary ℤ n (theta (Cover U φ) (n + 1) m) = 0 := by
    rw [boundary_theta, hm, map_zero]
  have tz1 : push ℤ f (n + 1) (theta (Cover U φ) (n + 1) m) +
      Chains.boundary ℤ (n + 1) (theta U.space (n + 2) z) = 0 := by
    rw [push_theta, boundary_theta, ← map_add, hz, map_zero]
  let y : (Cx.cone a).X (n + 2) :=
    (mk₁ (n + 1) (theta (Cover U φ) (n + 1) m), mk₂ (n + 2) (theta U.space (n + 2) z))
  have yc : y ∈ (Cx.cone a).cyc (n + 2) := by
    change (Cx.cone a).d (n + 1) y = 0
    refine Prod.ext (ext₁ n _ _ ?_) (ext₂ (n + 1) _ _ ?_)
    · change -Chains.boundary ℤ n (theta (Cover U φ) (n + 1) m) = 0
      rw [tm1, neg_zero]
    · exact tz1
  have gens : ∀ q : (Cx.cone a).Homology (n + 2),
      q ∈ Submodule.span (MonoidAlgebra ℤ π) (range gen) := fun q => by
    rw [hgen]
    exact Submodule.mem_top
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (gens (Submodule.Quotient.mk ⟨y, yc⟩))
  have rel : Submodule.Quotient.mk (p := (LinearMap.range ((Cx.cone a).d (n + 2))).comap
      ((Cx.cone a).cyc (n + 2)).subtype) (∑ j, l j • g j) =
      Submodule.Quotient.mk ⟨y, yc⟩ := by
    rw [← hl, ← Submodule.mkQ_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul _ (l j) (g j)).trans (by
      rw [Submodule.mkQ_apply, hg])
  obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).1 rel.symm
  replace hw : (Cx.cone a).d (n + 2) w = y - ∑ j, l j • (g j).1 := by
    refine hw.trans ?_
    rw [map_sub, map_sum]
    rfl
  let good : AddSubgroup ((Cx.cone a).X (n + 2)) :=
    { carrier := {v | ∃ (mq : NChains ℤ (Cover U φ) (n + 1)) (zq : NChains ℤ U.space (n + 2))
        (a₀ : Chains ℤ (Cover U φ) (n + 2)) (b₀ : Chains ℤ U.space (n + 3)),
        (mq, zq) ∈ Submodule.span ℤ (range W) ∧
          raw₁ (n + 1) v.1 = theta _ (n + 1) mq - Chains.boundary ℤ (n + 1) a₀ ∧
          raw₂ (n + 2) v.2 = theta _ (n + 2) zq + push ℤ f (n + 2) a₀ +
            Chains.boundary ℤ (n + 2) b₀}
      add_mem' := by
        rintro v v' ⟨mq, zq, a₀, b₀, h, e₁, e₂⟩ ⟨mq', zq', a₁, b₁, h', e₁', e₂'⟩
        refine ⟨mq + mq', zq + zq', a₀ + a₁, b₀ + b₁, Submodule.add_mem _ h h', ?_, ?_⟩
        · change raw₁ (n + 1) v.1 + raw₁ (n + 1) v'.1 = _
          rw [e₁, e₁', map_add, map_add]
          abel
        · change raw₂ (n + 2) v.2 + raw₂ (n + 2) v'.2 = _
          rw [e₂, e₂', map_add, map_add, map_add]
          abel
      zero_mem' := by
        refine ⟨0, 0, 0, 0, Submodule.zero_mem _, ?_, ?_⟩
        · change (0 : Chains ℤ (Cover U φ) (n + 1)) = _
          rw [map_zero, map_zero, sub_zero]
        · change (0 : Chains ℤ U.space (n + 2)) = _
          rw [map_zero, map_zero, map_zero, add_zero, add_zero]
      neg_mem' := by
        rintro v ⟨mq, zq, a₀, b₀, h, e₁, e₂⟩
        refine ⟨-mq, -zq, -a₀, -b₀, Submodule.neg_mem _ h, ?_, ?_⟩
        · change -raw₁ (n + 1) v.1 = _
          rw [e₁, map_neg, map_neg]
          abel
        · change -raw₂ (n + 2) v.2 = _
          rw [e₂, map_neg, map_neg, map_neg]
          abel }
  have single : ∀ (p : π) j,
      (MonoidAlgebra.single p (1 : ℤ)) • (g j).1 ∈ good := by
    intro p j
    refine ⟨(W (p, j)).1, (W (p, j)).2,
      -push ℤ (LefschetzDuality.translate π p) (n + 2) (a' j),
      -push ℤ (LefschetzDuality.translate π p) (n + 3) (b' j),
      Submodule.subset_span ⟨(p, j), rfl⟩, ?_, ?_⟩
    · have e : raw₁ (n + 1) ((MonoidAlgebra.single p (1 : ℤ)) • (g j).1).1 =
          push ℤ (LefschetzDuality.translate π p) (n + 1) (gm j) := by
        refine (ofCover_single_smul (n + 1) p 1 _).trans ?_
        rw [one_smul]
      rw [e]
      change _ = theta _ (n + 1) (pushChains _ (n + 1) (m' j)) - _
      rw [← push_theta, tm, map_sub, push_boundary, map_neg]
      exact ((sub_neg_eq_add _ _).trans (sub_add_cancel _ _)).symm
    · have e : raw₂ (n + 2) ((MonoidAlgebra.single p (1 : ℤ)) • (g j).1).2 =
          push ℤ (LefschetzDuality.translate π p) (n + 2) (gx j) := by
        refine (ofCover_single_smul (n + 2) p 1 _).trans ?_
        rw [one_smul]
      have nat : push ℤ f (n + 2) (push ℤ (LefschetzDuality.translate π p) (n + 2) (a' j)) =
          push ℤ (LefschetzDuality.translate π p) (n + 2) (push ℤ f (n + 2) (a' j)) := by
        rw [push_comp, push_comp, eq]
      rw [e]
      change _ = theta _ (n + 2) (pushChains _ (n + 2) (z' j)) + _ + _
      rw [← push_theta, tz, map_add, map_add, push_boundary, map_neg, map_neg, nat]
      have cancel : ∀ u v w : Chains ℤ U.space (n + 2), u = u + v + w + -v + -w :=
        fun _ _ _ => by abel
      exact cancel _ _ _
  have all : ∀ (r : MonoidAlgebra ℤ π) j, r • (g j).1 ∈ good := by
    intro r j
    induction r using MonoidAlgebra.induction_linear with
    | zero => rw [zero_smul]; exact good.zero_mem
    | add r r' h h' => rw [add_smul]; exact good.add_mem h h'
    | single p k =>
      have e : MonoidAlgebra.single p k = k • MonoidAlgebra.single p (1 : ℤ) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [e, smul_assoc]
      exact good.zsmul_mem (single p j) k
  obtain ⟨mq, zq, a₀, b₀, hq, e₁, e₂⟩ :=
    good.sum_mem (t := Finset.univ) fun j _ => all (l j) j
  have span : (mq, zq) ∈ Submodule.span ℤ (range V) ⊔ coneBoundaries f n :=
    Submodule.span_le.2 (range_subset_iff.2 WV) hq
  have cyc : Serre.boundary ℤ _ n mq = 0 ∧
      pushChains f (n + 1) mq + Serre.boundary ℤ _ (n + 1) zq = 0 := by
    let Z : Submodule ℤ (NChains ℤ (Cover U φ) (n + 1) × NChains ℤ U.space (n + 2)) :=
      LinearMap.ker ((Serre.boundary ℤ _ n).comp (LinearMap.fst ℤ _ _)) ⊓
        LinearMap.ker ((pushChains f (n + 1)).coprod (Serre.boundary ℤ _ (n + 1)))
    have h : (mq, zq) ∈ Z :=
      Submodule.span_le.2 (range_subset_iff.2 fun p =>
        Submodule.mem_inf.2 ⟨(cycW p).1, (cycW p).2⟩) hq
    exact ⟨h.1, h.2⟩
  have diff : (m - mq, z - zq) ∈ coneBoundaries f n := by
    obtain ⟨w₁, w₂⟩ := w
    change F.X (n + 2) at w₁
    change G.X (n + 3) at w₂
    have d₁ := congrArg (raw₁ (n + 1)) (congrArg Prod.fst hw)
    have d₂ := congrArg (raw₂ (n + 2)) (congrArg Prod.snd hw)
    change -Chains.boundary ℤ (n + 1) (raw₁ (n + 2) w₁) =
      theta _ (n + 1) m - raw₁ (n + 1) (∑ j, l j • (g j).1).1 at d₁
    change push ℤ f (n + 2) (raw₁ (n + 2) w₁) + Chains.boundary ℤ (n + 2) (raw₂ (n + 3) w₂) =
      theta _ (n + 2) z - raw₂ (n + 2) (∑ j, l j • (g j).1).2 at d₂
    rw [e₁] at d₁
    rw [e₂] at d₂
    refine mem_coneBoundaries_of_theta f n _ _ (by rw [map_sub, hm, cyc.1, sub_zero]) (by
        rw [map_sub, map_sub, sub_add_sub_comm, hz, cyc.2, sub_zero])
      (raw₁ (n + 2) w₁ + a₀) (raw₂ (n + 3) w₂ + b₀) ?_ ?_
    · rw [map_sub, map_add, neg_add, d₁]
      abel
    · rw [map_sub, map_add, map_add]
      rw [← sub_eq_zero] at d₂ ⊢
      rw [← neg_eq_zero, ← d₂]
      abel
  have e : (m, z) = (mq, zq) + (m - mq, z - zq) :=
    Prod.ext (add_sub_cancel _ _).symm (add_sub_cancel _ _).symm
  rw [e]
  exact Submodule.add_mem _ span (Submodule.mem_sup_right diff)

end Novikov.WallSurgery.Normal
