module

public import Novikov.WallSurgery.Odd.RelativeInjective
public import Novikov.WallSurgery.Odd.SphereObstruction
public import Novikov.WallSurgery.Odd.FibreNull
public import Novikov.WallSurgery.Odd.SphereData

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Topology.HomotopyGroup
open scoped unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.Serre Novikov.Fibering.Whitehead
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass)

universe u v

section Injective

variable {π : Type} [Group π] {M : Type u} {Y : Type v} [TopologicalSpace M] [TopologicalSpace Y]
  [T2Space Y] [Small.{0} Y] [CompactSpace M] [T2Space M] [Small.{0} M] (U : UniversalCover π Y)
  (φ : C(M, Y))

theorem sphereDatum_homotopic_of_surjective {j : ℕ} (hj : 1 ≤ j)
    (hφ : IsConnectedMap (j + 1) φ)
    (surj : Surjective (Homology.map ℤ (Cover.map U φ) (j + 1 + 1)))
    (a₁ a₂ : C(HandleSphere (j + 1 + 1), Cover U φ))
    (h : (sphereImage a₁ : Homology ℤ (Cover U φ) (j + 1)) = sphereImage a₂)
    (β γ : SphereDatum φ (j + 1 + 1)) (hβ : ∀ z, β.sphere z = (a₁ z).1.1)
    (hγ : ∀ z, γ.sphere z = (a₂ z).1.1) : β.Homotopic γ := by
  obtain ⟨e₁⟩ : Nonempty U.space := inferInstance
  let f := Cover.map U φ
  let up : C(U.space, ULift.{u} U.space) := ⟨ULift.up, continuous_uliftUp⟩
  let e₀ : ULift.{u} U.space := up e₁
  have : SimplyConnectedSpace (ULift.{u} U.space) :=
    Homeomorph.ulift.toHomotopyEquiv.simplyConnectedSpace
  have hcov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  have : CompactSpace (HandleSphere (j + 1 + 1)) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : PathConnectedSpace (HandleSphere (j + 1 + 1)) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < j + 1 + 1)) 0 zero_le_one)
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1).locallyPathConnectedSpace
  have stb : Continuous (sphereToBall (q := j + 1 + 1)) := continuous_subtype_val.subtype_mk _
  let st : C(HandleSphere (j + 1 + 1), closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1) :=
    ⟨sphereToBall, stb⟩
  have lift : ∀ (a : C(HandleSphere (j + 1 + 1), Cover U φ)) (δ : SphereDatum φ (j + 1 + 1)),
      (∀ z, δ.sphere z = (a z).1.1) →
      ∃ D : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1, U.space),
        (∀ x, U.proj (D x) = δ.disc x) ∧ ∀ z, D (sphereToBall z) = f (a z) := by
    intro a δ hδ
    have h₀ : U.proj (f (a (basePoint (j + 1)))) = δ.disc (st (basePoint (j + 1))) := by
      change _ = δ.disc (sphereToBall (basePoint (j + 1)))
      rw [δ.disc_sphere, hδ]
      exact (a (basePoint (j + 1))).2.symm
    obtain ⟨D, ⟨hD₀, hD⟩, -⟩ := hcov.existsUnique_continuousMap_lifts δ.disc
      (st (basePoint (j + 1))) (f (a (basePoint (j + 1)))) h₀
    refine ⟨D, congrFun hD, ?_⟩
    have e : (fun z => D (st z)) = fun z => f (a z) := by
      refine hcov.eq_of_comp_eq (D.continuous.comp st.continuous)
        (f.continuous.comp a.continuous) (funext fun z => ?_) (basePoint (j + 1)) hD₀
      change U.proj (D (st z)) = U.proj (f (a z))
      rw [show U.proj (D (st z)) = δ.disc (st z) from congrFun hD _]
      change δ.disc (sphereToBall z) = _
      rw [δ.disc_sphere, hδ]
      exact (a z).2
    exact congrFun e
  obtain ⟨D₁, hD₁, hs₁⟩ := lift a₁ β hβ
  obtain ⟨D₂, hD₂, hs₂⟩ := lift a₂ γ hγ
  let e : C(Cover U φ, ULift.{v} C(M, I) → I) :=
    ⟨fun a k => k.down (Cover.base U φ a), continuous_pi fun k =>
      k.down.continuous.comp (Cover.base U φ).continuous⟩
  let dn : C(ULift.{u} U.space, U.space) := ⟨ULift.down, continuous_uliftDown⟩
  let ι := (up.comp f).prodMk e
  let g : C(ULift.{u} U.space × (ULift.{v} C(M, I) → I), ULift.{u} U.space) := ContinuousMap.fst
  have hg : ∀ a, g (ι a) = up.comp f a := fun _ => rfl
  have inj : Injective ι := by
    intro a b hab
    refine Subtype.ext (Prod.ext ?_ (congrArg (fun q => q.1.down) hab))
    by_contra hne
    obtain ⟨k, k0, k1, k01⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := a.1.1)) (isClosed_singleton (x := b.1.1))
      (disjoint_singleton.mpr hne)
    have := congrFun (congrArg Prod.snd hab)
      ⟨⟨fun m => ⟨k m, k01 m⟩, k.continuous.subtype_mk _⟩⟩
    have v : k a.1.1 = k b.1.1 := congrArg Subtype.val this
    rw [k0 rfl, k1 rfl] at v
    exact zero_ne_one v
  have : Nonempty (Cover U φ) := ⟨a₁ (basePoint (j + 1))⟩
  have null : ∀ m ≤ j + 1, ∀ (y : ULift.{u} U.space × (ULift.{v} C(M, I) → I))
      (v : C(SimplexBoundary.boundary m, PathFibre ι y)),
      ∃ w, v.Homotopic (ContinuousMap.const _ w) := by
    intro m hm y v
    refine null_of_relative_lift (up.comp f) e m (fun a D hD => ?_) y v
    obtain ⟨k, hs, ⟨H⟩⟩ := exists_relative_lift U φ hφ hm a (dn.comp D)
      fun s => congrArg ULift.down (hD s)
    exact ⟨k, hs, ⟨⟨⟨⟨fun q => ULift.up (H q), continuous_uliftUp.comp H.continuous⟩,
      fun x => congrArg ULift.up (H.apply_zero x),
      fun x => congrArg ULift.up (H.apply_one x)⟩,
      fun t x hx => congrArg ULift.up (H.eq_fst t hx)⟩⟩⟩
  obtain ⟨S⟩ := nonempty_compression inj (j + 1) null (j + 1) le_rfl
  have section_over : ∀ (a : C(HandleSphere (j + 1 + 1), Cover U φ))
      (D : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1, U.space)),
      (∀ z, D (sphereToBall z) = f (a z)) →
      ∃ (τ : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1,
          ULift.{u} U.space × (ULift.{v} C(M, I) → I)))
        (p : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 × I, ULift.{u} U.space)),
        τ.comp st = ι.comp a ∧ (∀ x, p (x, 0) = g (τ x)) ∧ (∀ x, p (x, 1) = e₀) ∧
          (∀ x x' (u : I), 1 / 2 ≤ (u : ℝ) → p (x, u) = p (x', u)) ∧
          ∀ (x : closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1) (t : I)
            (hb : (1 - (t : ℝ)) • x.1 ∈
              closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1),
            p (x, projIcc 0 1 zero_le_one ((t : ℝ) / 2)) = up (D ⟨(1 - (t : ℝ)) • x.1, hb⟩) := by
    intro a D hD
    obtain ⟨τ, p, h₁, h₂, h₃, h₄, h₅⟩ := exists_section_over_ball (up.comp f) e e₀ j a (up.comp D)
      fun z => congrArg up (hD z)
    exact ⟨τ, p, ContinuousMap.ext h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨τ₁, p₁, hτ₁, hp₁, hq₁, hm₁, hr₁⟩ := section_over a₁ D₁ hs₁
  obtain ⟨τ₂, p₂, hτ₂, hp₂, hq₂, hm₂, hr₂⟩ := section_over a₂ D₂ hs₂
  have sectionG : ∀ (a : C(HandleSphere (j + 1 + 1), Cover U φ))
      (τ : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1,
        ULift.{u} U.space × (ULift.{v} C(M, I) → I)))
      (p : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 × I, ULift.{u} U.space)),
      τ.comp st = ι.comp a → (∀ x, p (x, 0) = g (τ x)) → (∀ x, p (x, 1) = e₀) →
      ∃ G : C(HandleSphere (j + 1 + 1), HFibre (up.comp f) e₀),
        (∀ z, (G z).1.1.1 = a z) ∧
        (∀ z (t : I), (G z).1.1.2 t =
          p (sphereToBall z, projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1))) ∧
        ∀ c : Chains ℤ (HandleSphere (j + 1 + 1)) (j + 1),
          ∀ b : Chains ℤ (closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1) (j + 1 + 1),
          Chains.boundary ℤ (j + 1) b = push ℤ st (j + 1) c →
          ∀ h0 : ∀ x, p (x, 0) = g (τ x), ∀ h1 : ∀ x, p (x, 1) = e₀,
          fibreChain hg S τ p h0 h1 le_rfl (Chains.boundary ℤ (j + 1) b) =
            push ℤ G (j + 1) c := by
    intro a τ p hτ h0 h1
    have hτz : ∀ z, τ (st z) = ι (a z) := fun z => DFunLike.congr_fun hτ z
    have hstart : ∀ z, p (st z, 0) = up.comp f (a z) := fun z => by
      rw [h0, hτz, hg]
    let k : C(HandleSphere (j + 1 + 1) × I, ULift.{u} U.space) :=
      ⟨fun q => up.comp f (a q.1), (up.comp f).continuous.comp (a.continuous.comp continuous_fst)⟩
    let l : C(HandleSphere (j + 1 + 1) × I, ULift.{u} U.space) :=
      p.comp (st.prodMap (ContinuousMap.id I))
    have hkl : ∀ z, k (z, 1) = l (z, 0) := fun z => (hstart z).symm
    let P := (glue k l hkl).curry
    have P0 : ∀ z, P z 0 = up.comp f (a z) := fun z => by
      change glue k l hkl (z, 0) = _
      rw [glue_zero]
      rfl
    have P1 : ∀ z, P z 1 = e₀ := fun z => by
      change glue k l hkl (z, 1) = _
      rw [glue_one]
      exact h1 _
    let G : C(HandleSphere (j + 1 + 1), HFibre (up.comp f) e₀) :=
      ⟨fun z => ⟨⟨(a z, P z), P0 z⟩, P1 z⟩,
        ((a.continuous.prodMk P.continuous).subtype_mk _).subtype_mk _⟩
    have hP : ∀ z (t : I), P z t =
        p (st z, projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) := fun z t =>
      glue_const_left (b := l) k (fun x _ => (hstart x).symm) hkl z t
    refine ⟨G, fun _ => rfl, hP, fun c b hb h0' h1' => ?_⟩
    rw [hb, ← fibreChain_comp]
    have key : ∀ (s₀ : C(HandleSphere (j + 1 + 1),
        ULift.{u} U.space × (ULift.{v} C(M, I) → I)))
        (q : C(HandleSphere (j + 1 + 1) × I, ULift.{u} U.space))
        (q0 : ∀ x, q (x, 0) = g (s₀ x)) (q1 : ∀ x, q (x, 1) = e₀), s₀ = ι.comp a → q = l →
        fibreChain hg S s₀ q q0 q1 le_rfl c = push ℤ G (j + 1) c := by
      intro s₀ q q0 q1 hs₀ hq
      subst hs₀ hq
      refine fibreChain_of_base hg S _ q0 q1 G (fun z hz => ?_) le_rfl c
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_)))
      · change z.1.2.1.1 = a z.1.1
        rw [hz]
        rfl
      · change glue (pathMap ι g (ι.comp a)) (sectionMap ι (ι.comp a) l)
          (joinPaths ι g (ι.comp a) l q0) (z, t) = glue k l hkl (z.1.1, t)
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · rw [glue_of_le _ t ht, glue_of_le _ t ht]
          change g (z.1.2.1.2 _) = up.comp f (a z.1.1)
          rw [hz]
          rfl
        · rw [glue_of_lt _ t ht, glue_of_lt _ t ht]
          rfl
    exact key _ _ _ _ hτ rfl
  obtain ⟨G₁, hG₁a, hG₁p, hG₁⟩ := sectionG a₁ τ₁ p₁ hτ₁ hp₁ hq₁
  obtain ⟨G₂, hG₂a, hG₂p, hG₂⟩ := sectionG a₂ τ₂ p₂ hτ₂ hp₂ hq₂
  obtain ⟨z₀, hz₀, hclass⟩ : ∃ (z₀ : Chains ℤ (HandleSphere (j + 1 + 1)) (j + 1))
      (hz₀ : z₀ ∈ (singularComplex ℤ (HandleSphere (j + 1 + 1))).cycles (j + 1)),
      (singularComplex ℤ (HandleSphere (j + 1 + 1))).cycleClass z₀ hz₀ = sphereClass (j + 1) :=
    (singularComplex ℤ (HandleSphere (j + 1 + 1))).exists_representative (j + 1) _
  have sphere : ∀ {Z : Type max u v} [TopologicalSpace Z] (F : C(HandleSphere (j + 1 + 1), Z)),
      (sphereImage F : Homology ℤ Z (j + 1)) = (singularComplex ℤ Z).cycleClass
        (push ℤ F (j + 1) z₀) ((inducedMap ℤ F).maps_cycles hz₀) := by
    intro Z _ F
    change (inducedMap ℤ F).homologyMap (j + 1) (sphereClass (j + 1)) = _
    rw [← hclass]
    exact (inducedMap ℤ F).homologyMap_cycleClass hz₀
  obtain ⟨b, hb⟩ : ∃ b : Chains ℤ (closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1)
      (j + 1 + 1), Chains.boundary ℤ (j + 1) b = push ℤ st (j + 1) z₀ := by
    have hsub : Subsingleton (Homology ℤ
        (closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1) (j + 1)) :=
      subsingleton_of_contractible ℤ j
    exact (OAI.Topology.SingularHomology.Complex.subsingleton_homology_iff _ _).1 hsub
      ((inducedMap ℤ st).maps_cycles hz₀)
  obtain ⟨d, hd⟩ : ∃ d : Chains ℤ (Cover U φ) (j + 1 + 1),
      Chains.boundary ℤ (j + 1) d = push ℤ a₁ (j + 1) z₀ - push ℤ a₂ (j + 1) z₀ := by
    have h0 : (singularComplex ℤ (Cover U φ)).quotientMap (j + 1)
        (⟨_, (inducedMap ℤ a₁).maps_cycles hz₀⟩ - ⟨_, (inducedMap ℤ a₂).maps_cycles hz₀⟩) = 0 := by
      rw [map_sub]
      refine sub_eq_zero.2 ((sphere a₁).symm.trans (h.trans (sphere a₂)))
    exact (Submodule.Quotient.mk_eq_zero _).1 h0
  set c := push ℤ τ₁ (j + 1 + 1) b - push ℤ τ₂ (j + 1 + 1) b - push ℤ ι (j + 1 + 1) d with hc
  have hcomp : ∀ (τ : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1,
      ULift.{u} U.space × (ULift.{v} C(M, I) → I)))
      (a : C(HandleSphere (j + 1 + 1), Cover U φ)), τ.comp st = ι.comp a →
      Chains.boundary ℤ (j + 1) (push ℤ τ (j + 1 + 1) b) =
        push ℤ ι (j + 1) (push ℤ a (j + 1) z₀) := by
    intro τ a hτ
    rw [← push_boundary, hb, push_comp, push_comp, hτ]
  have hcyc : Chains.boundary ℤ (j + 1) c = 0 := by
    rw [hc, map_sub, map_sub, hcomp τ₁ a₁ hτ₁, hcomp τ₂ a₂ hτ₂, ← push_boundary ℤ ι, hd,
      map_sub, sub_self]
  have gcyc : push ℤ g (j + 1 + 1) c ∈
      (singularComplex ℤ (ULift.{u} U.space)).cycles (j + 1 + 1) := by
    refine ((singularComplex ℤ (ULift.{u} U.space)).mem_cycles_succ (j + 1) _).2 ?_
    change Chains.boundary ℤ (j + 1) (push ℤ g (j + 1 + 1) c) = 0
    rw [← push_boundary, hcyc, map_zero]
  have surj' : Surjective (Homology.map ℤ (up.comp f) (j + 1 + 1)) := by
    have hdn : up.comp dn = ContinuousMap.id _ := ContinuousMap.ext fun _ => rfl
    intro y
    obtain ⟨x, hx⟩ := surj (Homology.map ℤ dn (j + 1 + 1) y)
    refine ⟨x, (LinearMap.congr_fun (Homology.map_comp ℤ f up (j + 1 + 1)) x).trans ?_⟩
    change Homology.map ℤ up (j + 1 + 1) (Homology.map ℤ f (j + 1 + 1) x) = y
    rw [hx]
    refine (LinearMap.congr_fun (Homology.map_comp ℤ dn up (j + 1 + 1)) y).symm.trans ?_
    rw [hdn]
    exact LinearMap.congr_fun (Homology.map_id ℤ _ (j + 1 + 1)) y
  obtain ⟨y, hy⟩ := surj' ((singularComplex ℤ (ULift.{u} U.space)).cycleClass _ gcyc)
  obtain ⟨yc, hyc, rfl⟩ := (singularComplex ℤ (Cover U φ)).exists_representative (j + 1 + 1) y
  have ycyc : Chains.boundary ℤ (j + 1) yc = 0 :=
    ((singularComplex ℤ (Cover U φ)).mem_cycles_succ (j + 1) _).1 hyc
  have diff : ∃ q : Chains ℤ (ULift.{u} U.space × (ULift.{v} C(M, I) → I)) (j + 1 + 1 + 1),
      Chains.boundary ℤ (j + 1 + 1) q = c - push ℤ ι (j + 1 + 1) yc := by
    have hcy : c - push ℤ ι (j + 1 + 1) yc ∈
        (singularComplex ℤ (ULift.{u} U.space × (ULift.{v} C(M, I) → I))).cycles (j + 1 + 1) := by
      refine ((singularComplex ℤ _).mem_cycles_succ (j + 1) _).2 ?_
      change Chains.boundary ℤ (j + 1) (c - push ℤ ι (j + 1 + 1) yc) = 0
      rw [map_sub, hcyc, zero_sub, neg_eq_zero]
      exact (push_boundary ℤ ι (j + 1) yc).symm.trans (by rw [ycyc, map_zero])
    let s : C(ULift.{u} U.space, ULift.{u} U.space × (ULift.{v} C(M, I) → I)) :=
      (ContinuousMap.id _).prodMk (ContinuousMap.const _ fun _ => 0)
    have hsg : (s.comp g).Homotopic (ContinuousMap.id _) := by
      refine ⟨⟨⟨fun q => (q.2.1, fun k => ⟨(q.1 : ℝ) * (q.2.2 k : ℝ),
        mul_nonneg q.1.2.1 (q.2.2 k).2.1,
        by nlinarith [q.1.2.1, q.1.2.2, (q.2.2 k).2.1, (q.2.2 k).2.2]⟩), ?_⟩, fun x => ?_, fun x => ?_⟩⟩
      · refine (continuous_fst.comp continuous_snd).prodMk (continuous_pi fun k => ?_)
        exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp ((continuous_apply k).comp
            (continuous_snd.comp continuous_snd)))) _
      · refine Prod.ext rfl (funext fun k => Subtype.ext ?_)
        change ((0 : I) : ℝ) * (x.2 k : ℝ) = 0
        rw [Set.Icc.coe_zero, zero_mul]
      · refine Prod.ext rfl (funext fun k => Subtype.ext ?_)
        change ((1 : I) : ℝ) * (x.2 k : ℝ) = x.2 k
        rw [Set.Icc.coe_one, one_mul]
    have hgs : g.comp s = ContinuousMap.id _ := ContinuousMap.ext fun _ => rfl
    have inj' : Injective (Homology.map ℤ g (j + 1 + 1)) :=
      (Homology.quasiIso_of_homotopy_inverse ℤ g s hsg (hgs ▸ ContinuousMap.Homotopic.refl _)
        (j + 1 + 1)).injective
    have h0 : (singularComplex ℤ (ULift.{u} U.space × (ULift.{v} C(M, I) → I))).cycleClass
        _ hcy = 0 := by
      refine inj' (Eq.trans ?_ (map_zero _).symm)
      refine ((inducedMap ℤ g).homologyMap_cycleClass hcy).trans ?_
      rw [(singularComplex ℤ (ULift.{u} U.space)).cycleClass_eq_zero_iff]
      have h1 : (singularComplex ℤ (ULift.{u} U.space)).quotientMap (j + 1 + 1)
          (⟨_, gcyc⟩ - ⟨_, (inducedMap ℤ (up.comp f)).maps_cycles hyc⟩) = 0 := by
        rw [map_sub]
        refine sub_eq_zero.2 (hy.symm.trans ?_)
        exact (inducedMap ℤ (up.comp f)).homologyMap_cycleClass hyc
      obtain ⟨q, hq⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
      refine ⟨q, hq.trans ?_⟩
      change push ℤ g (j + 1 + 1) c - push ℤ (up.comp f) (j + 1 + 1) yc =
        push ℤ g (j + 1 + 1) (c - push ℤ ι (j + 1 + 1) yc)
      rw [map_sub (push ℤ g (j + 1 + 1)) c]
      exact congrArg (fun y => push ℤ g (j + 1 + 1) c - y)
        (OAI.Topology.SingularHomology.push_comp ℤ ι g (j + 1 + 1) yc).symm
    exact ((singularComplex ℤ _).cycleClass_eq_zero_iff _).1 h0
  obtain ⟨q, hq⟩ := diff
  have overB : ∀ τ : C(Simplex (j + 1 + 1), ULift.{u} U.space × (ULift.{v} C(M, I) → I)),
      ∃ p : C(Simplex (j + 1 + 1) × I, ULift.{u} U.space), (∀ x, p (x, 0) = g (τ x)) ∧
        ∀ x, p (x, 1) = e₀ := fun τ => exists_section (g.comp τ) e₀
  choose p hp0 hp1 using overB
  let Θ : Chains ℤ (ULift.{u} U.space × (ULift.{v} C(M, I) → I)) (j + 1 + 1) →ₗ[ℤ]
      Homology ℤ (HFibre (up.comp f) e₀) (j + 1) :=
    linearExtend fun τ => fibreClass hg S τ (p τ) (hp0 τ) (hp1 τ) le_rfl
      (generator (ContinuousMap.id (Simplex (j + 1 + 1))))
  have natural : ∀ {X : Type} [TopologicalSpace X]
      (τ : C(X, ULift.{u} U.space × (ULift.{v} C(M, I) → I))) (r : C(X × I, ULift.{u} U.space))
      (r0 : ∀ x, r (x, 0) = g (τ x)) (r1 : ∀ x, r (x, 1) = e₀) (c₁ : Chains ℤ X (j + 1 + 1)),
      Θ (push ℤ τ (j + 1 + 1) c₁) = fibreClass hg S τ r r0 r1 le_rfl c₁ := by
    intro X _ τ r r0 r1 c₁
    refine LinearMap.congr_fun (show Θ.comp (push ℤ τ (j + 1 + 1)) =
      fibreClass hg S τ r r0 r1 le_rfl from hom_ext fun s => ?_) c₁
    rw [LinearMap.comp_apply, push_generator]
    simp only [Θ, linearExtend_generator]
    rw [fibreClass_independent hg S (τ.comp s) (p (τ.comp s))
      (r.comp (s.prodMap (ContinuousMap.id I))) (hp0 _) (hp1 _) (fun x => r0 (s x))
      (fun x => r1 (s x)) le_rfl]
    refine congrArg ((singularComplex ℤ (HFibre (up.comp f) e₀)).quotientMap (j + 1))
      (Subtype.ext ?_)
    change fibreChain hg S (τ.comp s) (r.comp (s.prodMap (ContinuousMap.id I)))
      (fun x => r0 (s x)) (fun x => r1 (s x)) le_rfl
        (Chains.boundary ℤ (j + 1) (generator (ContinuousMap.id (Simplex (j + 1 + 1))))) =
      fibreChain hg S τ r r0 r1 le_rfl (Chains.boundary ℤ (j + 1) (generator s))
    rw [fibreChain_comp, push_boundary, push_generator, ContinuousMap.comp_id]
  have Θbase : ∀ c₁ : Chains ℤ (Cover U φ) (j + 1 + 1), Θ (push ℤ ι (j + 1 + 1) c₁) = 0 := by
    intro c₁
    refine LinearMap.congr_fun (show Θ.comp (push ℤ ι (j + 1 + 1)) = 0 from
      hom_ext fun s => ?_) c₁
    rw [LinearMap.comp_apply, LinearMap.zero_apply, push_generator]
    simp only [Θ, linearExtend_generator]
    obtain ⟨r, r0, r1⟩ := exists_section (g.comp (ι.comp s)) e₀
    rw [fibreClass_independent hg S (ι.comp s) (p (ι.comp s)) r (hp0 _) (hp1 _) r0 r1
      (le_refl (j + 1)), fibreClass_eq]
    refine ((singularComplex ℤ (HFibre (up.comp f) e₀)).cycleClass_eq_zero_iff _).2 ?_
    let k : C(Simplex (j + 1 + 1) × I, ULift.{u} U.space) :=
      ⟨fun y => up.comp f (s y.1), (up.comp f).continuous.comp (s.continuous.comp continuous_fst)⟩
    have hk : ∀ x, k (x, 1) = r (x, 0) := fun x => (r0 x).symm
    let P := (glue k r hk).curry
    have P0 : ∀ x, P x 0 = up.comp f (s x) := fun x => glue_zero (h := hk) x
    have P1 : ∀ x, P x 1 = e₀ := fun x => (glue_one (h := hk) x).trans (r1 _)
    let Q : C(Simplex (j + 1 + 1), HFibre (up.comp f) e₀) :=
      ⟨fun x => ⟨⟨(s x, P x), P0 x⟩, P1 x⟩,
        ((s.continuous.prodMk P.continuous).subtype_mk _).subtype_mk _⟩
    have e₁ : fibreChain hg S (ι.comp s) r r0 r1 le_rfl
        (Chains.boundary ℤ (j + 1) (generator (ContinuousMap.id (Simplex (j + 1 + 1))))) =
        push ℤ Q (j + 1) (Chains.boundary ℤ (j + 1)
          (generator (ContinuousMap.id (Simplex (j + 1 + 1))))) := by
      refine fibreChain_of_base hg S r r0 r1 Q (fun z hz => ?_) le_rfl _
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_)))
      · change z.1.2.1.1 = s z.1.1
        rw [hz]
        rfl
      · change glue (pathMap ι g (ι.comp s)) (sectionMap ι (ι.comp s) r)
          (joinPaths ι g (ι.comp s) r r0) (z, t) = glue k r hk (z.1.1, t)
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · rw [glue_of_le _ t ht, glue_of_le _ t ht]
          change g (z.1.2.1.2 _) = up.comp f (s z.1.1)
          rw [hz]
          rfl
        · rw [glue_of_lt _ t ht, glue_of_lt _ t ht]
          rfl
    exact ⟨push ℤ Q (j + 1 + 1) (generator (ContinuousMap.id (Simplex (j + 1 + 1)))),
      (e₁.trans (push_boundary ℤ Q (j + 1) _)).symm⟩
  have Θboundary : ∀ c₁, Θ (Chains.boundary ℤ (j + 1 + 1) c₁) = 0 := by
    intro c₁
    refine LinearMap.congr_fun (show Θ.comp (Chains.boundary ℤ (j + 1 + 1)) = 0 from
      hom_ext fun s => ?_) c₁
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    have e₁ : Chains.boundary ℤ (j + 1 + 1) (generator s) =
        push ℤ s (j + 1 + 1) (Chains.boundary ℤ (j + 1 + 1)
          (generator (ContinuousMap.id (Simplex (j + 1 + 1 + 1))))) := by
      rw [push_boundary, push_generator, ContinuousMap.comp_id]
    obtain ⟨r, r0, r1⟩ := exists_section (g.comp s) e₀
    rw [e₁, natural s r r0 r1, fibreClass_eq]
    refine ((singularComplex ℤ (HFibre (up.comp f) e₀)).cycleClass_eq_zero_iff _).2 ?_
    have h0 : Chains.boundary ℤ (j + 1) (Chains.boundary ℤ (j + 1 + 1)
        (generator (ContinuousMap.id (Simplex (j + 1 + 1 + 1))))) = 0 :=
      (singularComplex ℤ (Simplex (j + 1 + 1 + 1))).d_sq (j + 1) _
    rw [h0, map_zero]
    exact Submodule.zero_mem _
  have Θτ : ∀ (a : C(HandleSphere (j + 1 + 1), Cover U φ))
      (τ : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1,
        ULift.{u} U.space × (ULift.{v} C(M, I) → I)))
      (r : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 × I, ULift.{u} U.space))
      (r0 : ∀ x, r (x, 0) = g (τ x)) (r1 : ∀ x, r (x, 1) = e₀)
      (G : C(HandleSphere (j + 1 + 1), HFibre (up.comp f) e₀)),
      fibreChain hg S τ r r0 r1 le_rfl (Chains.boundary ℤ (j + 1) b) = push ℤ G (j + 1) z₀ →
      Θ (push ℤ τ (j + 1 + 1) b) = sphereImage G := by
    intro a τ r r0 r1 G hG
    rw [natural τ r r0 r1, fibreClass_eq, sphere G]
    exact congrArg ((singularComplex ℤ (HFibre (up.comp f) e₀)).quotientMap (j + 1))
      (Subtype.ext hG)
  have images : (sphereImage G₁ : Homology ℤ (HFibre (up.comp f) e₀) (j + 1)) = sphereImage G₂ := by
    have h₁ := Θτ a₁ τ₁ p₁ hp₁ hq₁ G₁ (hG₁ z₀ b hb hp₁ hq₁)
    have h₂ := Θτ a₂ τ₂ p₂ hp₂ hq₂ G₂ (hG₂ z₀ b hb hp₂ hq₂)
    have h₃ := Θboundary q
    rw [hq, map_sub, Θbase yc, sub_zero, hc, map_sub, map_sub, Θbase d, sub_zero, h₁, h₂] at h₃
    exact sub_eq_zero.1 h₃
  have nullF : ∀ m ≤ j + 1, ∀ v : C(SimplexBoundary.boundary m, HFibre (up.comp f) e₀),
      ∃ w, v.Homotopic (ContinuousMap.const _ w) := by
    intro m hm
    refine boundary_null_fibre (up.comp f) e₀ (G₁ (basePoint (j + 1))) m fun a D hD => ?_
    obtain ⟨k, hk, ⟨K⟩⟩ := exists_relative_lift U φ hφ hm a (dn.comp D)
      fun s => congrArg ULift.down (hD s)
    exact ⟨k, hk, ⟨⟨⟨⟨fun q => ULift.up (K q), continuous_uliftUp.comp K.continuous⟩,
      fun x => congrArg ULift.up (K.apply_zero x),
      fun x => congrArg ULift.up (K.apply_one x)⟩,
      fun t x hx => congrArg ULift.up (K.eq_fst t hx)⟩⟩⟩
  have : Small.{0} (HFibre (up.comp f) e₀) := by
    have := (small_paths_universalCover U).1
    have := (small_paths_universalCover U).2
    have : Small.{0} (ULift.{u} U.space) := small_of_injective ULift.down_injective
    have : Small.{0} C(I, ULift.{u} U.space) := small_of_injective
      (f := fun γ : C(I, ULift.{u} U.space) => dn.comp γ) fun γ δ h => ContinuousMap.ext fun t =>
        ULift.down_injective (DFunLike.congr_fun h t)
    have : Small.{0} (Cover U φ) := small_of_injective
      (f := fun a : Cover U φ => (a.1 : M × U.space)) fun _ _ h => Subtype.ext h
    exact small_of_injective (f := fun q : HFibre (up.comp f) e₀ => q.1.1) fun _ _ h =>
      Subtype.ext (Subtype.ext h)
  obtain ⟨H⟩ := homotopic_of_sphereImage_eq_of_boundary_null hj nullF G₁ G₂ images
  let S := HandleSphere (j + 1 + 1)
  let half : C((S × I) × I, I) :=
    ⟨fun q => projIcc 0 1 zero_le_one
      ((1 - (q.2 : ℝ)) * ((q.1.2 : ℝ) / 2) + q.2 * (2 * (q.1.2 : ℝ) - 1)), by
      have h₁ : Continuous fun q : (S × I) × I => (q.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      have h₂ : Continuous fun q : (S × I) × I => (q.1.2 : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
      exact continuous_projIcc.comp (((continuous_const.sub h₁).mul (h₂.div_const 2)).add
        (h₁.mul ((continuous_const.mul h₂).sub continuous_const)))⟩
  let side : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 × I, ULift.{u} U.space) →
      C((S × I) × I, ULift.{u} U.space) := fun p =>
    p.comp ⟨fun q => (st q.1.1, half q),
      (st.continuous.comp (continuous_fst.comp continuous_fst)).prodMk half.continuous⟩
  let flip : C((S × I) × I, (S × I) × I) :=
    ⟨fun q => (q.1, unitInterval.symm q.2),
      continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)⟩
  let mid : C((S × I) × I, ULift.{u} U.space) :=
    ⟨fun q => (H (q.2, q.1.1)).1.1.2 q.1.2, by
      have h : Continuous fun q : (S × I) × I => (H (q.2, q.1.1)).1.1.2 :=
        continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
          (H.continuous.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))))
      exact continuous_eval.comp (h.prodMk (continuous_snd.comp continuous_fst))⟩
  have half1 : ∀ (z : S) (t : I),
      half ((z, t), 1) = projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) := by
    intro z t
    change projIcc 0 1 zero_le_one
      ((1 - ((1 : I) : ℝ)) * ((t : ℝ) / 2) + ((1 : I) : ℝ) * (2 * (t : ℝ) - 1)) = _
    rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  have half0 : ∀ (z : S) (t : I),
      half ((z, t), 0) = projIcc 0 1 zero_le_one ((t : ℝ) / 2) := by
    intro z t
    change projIcc 0 1 zero_le_one
      ((1 - ((0 : I) : ℝ)) * ((t : ℝ) / 2) + ((0 : I) : ℝ) * (2 * (t : ℝ) - 1)) = _
    rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
  have halfstart : ∀ (z : S) (l : I), half ((z, 0), l) = 0 := by
    intro z l
    change projIcc 0 1 zero_le_one
      ((1 - (l : ℝ)) * (((0 : I) : ℝ) / 2) + l * (2 * ((0 : I) : ℝ) - 1)) = 0
    rw [projIcc_of_le_left zero_le_one]
    · rfl
    · rw [Set.Icc.coe_zero]
      linarith [l.2.1]
  have halfend : ∀ (z : S) (l : I), 1 / 2 ≤ (half ((z, 1), l) : ℝ) ∧
      ∀ z' : S, half ((z', 1), l) = half ((z, 1), l) := by
    intro z l
    refine ⟨?_, fun _ => rfl⟩
    have h : (1 - (l : ℝ)) * (((1 : I) : ℝ) / 2) + l * (2 * ((1 : I) : ℝ) - 1) =
        (1 + (l : ℝ)) / 2 := by
      rw [Set.Icc.coe_one]
      ring
    change 1 / 2 ≤ ((projIcc (0 : ℝ) 1 zero_le_one
      ((1 - (l : ℝ)) * (((1 : I) : ℝ) / 2) + l * (2 * ((1 : I) : ℝ) - 1)) : I) : ℝ)
    rw [h, projIcc_of_mem zero_le_one ⟨by linarith [l.2.1], by linarith [l.2.2]⟩]
    change 1 / 2 ≤ (1 + (l : ℝ)) / 2
    linarith [l.2.1]
  have j₁ : ∀ y, mid (y, 1) = (side p₂).comp flip (y, 0) := by
    intro y
    obtain ⟨z, t⟩ := y
    change (H (1, z)).1.1.2 t = p₂ (st z, half ((z, t), unitInterval.symm 0))
    rw [H.apply_one, unitInterval.symm_zero, half1]
    exact hG₂p z t
  have j₀ : ∀ y, side p₁ (y, 1) = glue mid ((side p₂).comp flip) j₁ (y, 0) := by
    intro y
    obtain ⟨z, t⟩ := y
    rw [glue_zero]
    change p₁ (st z, half ((z, t), 1)) = (H (0, z)).1.1.2 t
    rw [H.apply_zero, half1]
    exact (hG₁p z t).symm
  let Hs := glue (side p₁) (glue mid ((side p₂).comp flip) j₁) j₀
  let A₂ : C(S × I, Cover U φ) :=
    ⟨fun q => (H (q.2, q.1)).1.1.1, continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp (H.continuous.comp (continuous_snd.prodMk continuous_fst))))⟩
  let A₁ : C(S × I, Cover U φ) := a₁.comp ⟨Prod.fst, continuous_fst⟩
  let A₃ : C(S × I, Cover U φ) := a₂.comp ⟨Prod.fst, continuous_fst⟩
  have k₁ : ∀ z, A₂ (z, 1) = A₃ (z, 0) := fun z => by
    change (H (1, z)).1.1.1 = a₂ z
    rw [H.apply_one]
    exact hG₂a z
  have k₀ : ∀ z, A₁ (z, 1) = glue A₂ A₃ k₁ (z, 0) := fun z => by
    rw [glue_zero]
    change a₁ z = (H (0, z)).1.1.1
    rw [H.apply_zero]
    exact (hG₁a z).symm
  let As := glue A₁ (glue A₂ A₃ k₁) k₀
  have start : ∀ (z : S) (l : I), Hs ((z, 0), l) = up.comp f (As (z, l)) := by
    intro z l
    have s₁ : ∀ (p : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 × I,
        ULift.{u} U.space)) (a : C(S, Cover U φ)),
        (∀ x, p (st x, 0) = up.comp f (a x)) → ∀ l', p (st z, half ((z, 0), l')) =
          up.comp f (a z) := fun p a h l' => by
      rw [halfstart]
      exact h z
    have h₁ : ∀ x, p₁ (st x, 0) = up.comp f (a₁ x) := fun x => by
      rw [hp₁, show τ₁ (st x) = ι (a₁ x) from DFunLike.congr_fun hτ₁ x, hg]
    have h₂ : ∀ x, p₂ (st x, 0) = up.comp f (a₂ x) := fun x => by
      rw [hp₂, show τ₂ (st x) = ι (a₂ x) from DFunLike.congr_fun hτ₂ x, hg]
    by_cases hl : (l : ℝ) ≤ 1 / 2
    · change glue (side p₁) _ j₀ ((z, 0), l) = up.comp f (glue A₁ _ k₀ (z, l))
      rw [glue_of_le _ l hl, glue_of_le _ l hl]
      exact s₁ p₁ a₁ h₁ _
    change glue (side p₁) _ j₀ ((z, 0), l) = up.comp f (glue A₁ _ k₀ (z, l))
    rw [glue_of_lt _ l hl, glue_of_lt _ l hl]
    set l' := projIcc (0 : ℝ) 1 zero_le_one (2 * (l : ℝ) - 1)
    by_cases hl' : (l' : ℝ) ≤ 1 / 2
    · rw [glue_of_le _ l' hl', glue_of_le _ l' hl']
      exact (H (_, z)).1.2
    · rw [glue_of_lt _ l' hl', glue_of_lt _ l' hl']
      exact s₁ p₂ a₂ h₂ _
  have finish : ∀ (z z' : S) (l : I), Hs ((z, 1), l) = Hs ((z', 1), l) := by
    intro z z' l
    have s₁ : ∀ (p : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 × I,
        ULift.{u} U.space)),
        (∀ x x' (u : I), 1 / 2 ≤ (u : ℝ) → p (x, u) = p (x', u)) → ∀ l',
          p (st z, half ((z, 1), l')) = p (st z', half ((z', 1), l')) := fun p h l' => by
      rw [(halfend z l').2 z']
      exact h _ _ _ (halfend z l').1
    by_cases hl : (l : ℝ) ≤ 1 / 2
    · change glue (side p₁) _ j₀ ((z, 1), l) = glue (side p₁) _ j₀ ((z', 1), l)
      rw [glue_of_le _ l hl, glue_of_le _ l hl]
      exact s₁ p₁ hm₁ _
    change glue (side p₁) _ j₀ ((z, 1), l) = glue (side p₁) _ j₀ ((z', 1), l)
    rw [glue_of_lt _ l hl, glue_of_lt _ l hl]
    set l' := projIcc (0 : ℝ) 1 zero_le_one (2 * (l : ℝ) - 1)
    by_cases hl' : (l' : ℝ) ≤ 1 / 2
    · rw [glue_of_le _ l' hl', glue_of_le _ l' hl']
      exact (H (_, z)).2.trans (H (_, z')).2.symm
    · rw [glue_of_lt _ l' hl', glue_of_lt _ l' hl']
      exact s₁ p₂ hm₂ _
  refine sphereDatum_homotopic_of_paths U φ β γ As (dn.comp Hs)
    (fun z l => congrArg ULift.down (start z l))
    (fun z z' l => congrArg ULift.down (finish z z' l))
    (fun z => ?_) (fun z => ?_) (fun z t hb => ?_) fun z t hb => ?_
  · rw [show As (z, 0) = a₁ z from glue_zero (h := k₀) z, hβ]
  · rw [show As (z, 1) = a₂ z from
      (glue_one (h := k₀) z).trans (glue_one (h := k₁) z), hγ]
  · refine Eq.trans (congrArg (fun y : ULift.{u} U.space => U.proj y.down) ?_) (hD₁ _)
    refine (glue_zero (h := j₀) (z, t)).trans ?_
    change p₁ (st z, half ((z, t), 0)) = _
    rw [half0]
    exact hr₁ (st z) t hb
  · refine Eq.trans (congrArg (fun y : ULift.{u} U.space => U.proj y.down) ?_) (hD₂ _)
    refine (glue_one (h := j₀) (z, t)).trans ((glue_one (h := j₁) (z, t)).trans ?_)
    change p₂ (st z, half ((z, t), unitInterval.symm 1)) = _
    rw [unitInterval.symm_one, half0]
    exact hr₂ (st z) t hb

end Injective

end Novikov.WallSurgery.Odd
