module

public import Novikov.WallSurgery.Odd.StablyBased
public import Novikov.WallSurgery.Odd.SphereSurgery
public import Novikov.SmoothCobordism.Slide.InversePairs
public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Slide.Elimination
public import Novikov.SmoothCobordism.Slide.PathConnected
public import Novikov.SmoothCobordism.Slide.CoverHomology
public import Novikov.SmoothCobordism.Fundamental.Represents
public import Novikov.Fibering.CircleCover
public import Novikov.Fibering.Whitehead.Connected
public import Novikov.WhiteheadGroup.BassHellerSwan
public import Novikov.WallSurgery.Odd.LagrangianEvenSphereCover
public import Novikov.WallSurgery.Odd.StablyBasedTrace
public import Novikov.WallSurgery.Odd.StablyBasedStabilizeStep
public import Novikov.WallSurgery.Odd.StablyBasedStabilizeCompose
public import Novikov.WallSurgery.Odd.StablyBasedStabilizeConnected
public import Novikov.WallSurgery.Realization.TrivialSpheres
public import Novikov.WallSurgery.Realization.Reverse
public import Novikov.WallSurgery.Normal.Complete
public import Novikov.WallSurgery.Normal.Compose
public import Novikov.WallSurgery.Normal.BelowMiddle.Trace
public import Novikov.WallSurgery.Normal.BelowMiddle.Connectivity

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite ContinuousMap
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality OAI.Topology.HomotopyGroup
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery)

universe u v

theorem asAlgebraHom_eq_sum {G M : Type*} [Group G] [AddCommGroup M] (ρ : Representation ℤ G M)
    (a : MonoidAlgebra ℤ G) (x : M) :
    ρ.asAlgebraHom a x = a.coeff.sum fun g n => n • ρ g x := by
  rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]

theorem joined_of_isConnectedMap_one {M : Type u} {X : Type v} [TopologicalSpace M]
    [TopologicalSpace X] {g : C(M, X)} (hg : IsConnectedMap 1 g) (a b : M)
    (γ : Path (g a) (g b)) : Joined a b := by
  classical
  have unit : ∀ z : SmoothCobordism.HandleSphere 1, z.1 0 = 1 ∨ z.1 0 = -1 := by
    intro z
    have h : ‖z.1‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.1 z.2, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one] at h
    exact sq_eq_one_iff.1 h
  have cz : Continuous fun z : SmoothCobordism.HandleSphere 1 => z.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val
  have clopen : IsClopen {z : SmoothCobordism.HandleSphere 1 | z.1 0 = 1} := by
    refine ⟨isClosed_eq cz continuous_const, ?_⟩
    have e : {z : SmoothCobordism.HandleSphere 1 | z.1 0 = 1} =
        {z : SmoothCobordism.HandleSphere 1 | 0 < z.1 0} := by
      ext z
      rcases unit z with h | h <;> norm_num [h]
    rw [e]
    exact isOpen_lt continuous_const cz
  let s : C(SmoothCobordism.HandleSphere 1, M) :=
    ⟨fun z => if z.1 0 = 1 then b else a,
      continuous_if (fun z hz => by
        rw [clopen.frontier_eq] at hz
        exact hz.elim) continuousOn_const continuousOn_const⟩
  let disc : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, X) :=
    ⟨fun v => γ (projIcc 0 1 zero_le_one ((v.1 0 + 1) / 2)),
      γ.continuous.comp (continuous_projIcc.comp
        ((((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val).add
          continuous_const).div_const 2))⟩
  have bd : ∀ z, disc (sphereToBall z) = g (s z) := by
    intro z
    change γ (projIcc 0 1 zero_le_one ((z.1 0 + 1) / 2)) = g (if z.1 0 = 1 then b else a)
    rcases unit z with h | h
    · rw [ite_eq_left h, h, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, projIcc_right]
      exact γ.target
    · have h' : z.1 0 ≠ 1 := by
        rw [h]
        norm_num
      rw [ite_eq_right h', h, show ((-1 : ℝ) + 1) / 2 = 0 by norm_num, projIcc_left]
      exact γ.source
  obtain ⟨h, hs, -⟩ := hg 1 le_rfl ⟨s, disc, bd⟩
  have nrm : ∀ t : ℝ, |t| = 1 → EuclideanSpace.single (0 : Fin 1) t ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun t ht => by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, ht]
  let zp : SmoothCobordism.HandleSphere 1 := ⟨_, nrm 1 abs_one⟩
  let zm : SmoothCobordism.HandleSphere 1 := ⟨_, nrm (-1) (by rw [abs_neg, abs_one])⟩
  have hp : h (sphereToBall zp) = b := by
    refine (hs zp).trans (ite_eq_left ?_)
    change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
    simp
  have hm : h (sphereToBall zm) = a := by
    refine (hs zm).trans (ite_eq_right ?_)
    change (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) 0 ≠ 1
    norm_num
  have : PathConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall _ _).isPathConnected (Metric.nonempty_closedBall.2 zero_le_one))
  have j := (PathConnectedSpace.joined (sphereToBall zm) (sphereToBall zp)).map h.continuous
  rwa [hm, hp] at j

theorem exists_trivial_disc_tube {n k : ℕ} (V : CompactManifold.{u} (manifoldModel n)) [Nonempty V]
    (hn : n = k + 1 + k) {X : Type v} [TopologicalSpace X] (ξ : ProjectionBundle X) (φ : C(V, X))
    (s : ℕ) (F : StableFraming (manifoldModel n) (ξ.pullback φ) s) :
    ∃ (T : SurgeryTube V (k + 1) k) (α : SphereDatum φ (k + 1))
      (h : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, V)),
      InImmersionClass F α T.toFun ∧ ∀ z, h (sphereToBall z) = T.toFun (z, 0) := by
  subst hn
  obtain ⟨T, h, -, hh, hF⟩ :=
    Novikov.WallSurgery.Realization.exists_trivial_spheres.{u, v} (p := k) (m := k) V 1
  let sph : C(SmoothCobordism.HandleSphere (k + 1), V) :=
    ⟨fun z => (T 0).toFun (z, 0),
      (T 0).isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const)⟩
  let α : SphereDatum φ (k + 1) := ⟨sph, φ.comp (h 0), fun z => congrArg φ (hh 0 z)⟩
  refine ⟨T 0, α, h 0, ⟨(T 0).isSmoothOpenEmbedding.isLocalDiffeomorph, α, ?_, fun _ => rfl,
    hF 0 X ξ φ s F⟩, hh 0⟩
  exact ⟨sph.comp ContinuousMap.snd, α.disc.comp ContinuousMap.snd, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ z => α.disc_sphere z⟩

theorem homotopic_id_of_squash {k : ℕ} {Q W : Type u} [TopologicalSpace Q] [CompactSpace Q]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) Q] [TopologicalSpace W] [T2Space W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
    {κ : Q × unitInterval → W} (hc : Continuous κ) (hi : Injective κ)
    (hκ : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt (SmoothCobordism.cobordismModel (k + 1))
        (SmoothCobordism.cobordismModel (k + 1)) ∞ κ p)
    (r : C(W, W)) (rκ : ∀ p, r (κ p) = κ (p.1, squashTime p.2)) (ro : ∀ w ∉ range κ, r w = w) :
    (ContinuousMap.id W).Homotopic r := by
  obtain ⟨H, H1, H2⟩ := Stabilize.exists_collarHomotopy hc hi hκ
    ⟨squashTime, continuous_squashTime⟩ (squashTime_of_ge (by norm_num))
  have coe : ∀ θ t : I, (Stabilize.shiftI ⟨squashTime, continuous_squashTime⟩ (θ, t) : ℝ) =
      (1 - (θ : ℝ)) * t + θ * squashTime t := fun _ _ => rfl
  refine ⟨⟨H, fun w => ?_, fun w => ?_⟩⟩
  · by_cases hw : w ∈ range κ
    · obtain ⟨p, rfl⟩ := hw
      refine (H1 0 p).trans (congrArg κ (Prod.ext rfl (Subtype.ext ?_)))
      rw [coe, Set.Icc.coe_zero]
      ring
    · exact H2 0 w hw
  · by_cases hw : w ∈ range κ
    · obtain ⟨p, rfl⟩ := hw
      have e1 : Stabilize.shiftI ⟨squashTime, continuous_squashTime⟩ (1, p.2) = squashTime p.2 :=
        Subtype.ext (by
          rw [coe, Set.Icc.coe_one]
          ring)
      exact (H1 1 p).trans ((congrArg (fun s => κ (p.1, s)) e1).trans (rκ p).symm)
    · exact (H2 1 w hw).trans (ro w hw).symm

section MiddleHandles

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_normalBordism_of_isStablyBased (hk : 2 ≤ k)
    (P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hQ : IsConnectedMap k Q.map) {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B}
    (G : NormalBordism P.toNormalMap Q.toNormalMap c)
    (hG : IsConnectedMap (k + 1) G.map) (x : c.total) {t : ℕ}
    (h : IsStablyBased x (k + 1) (t + 2)) :
    ∃ (B' : CompactManifold.{u} (closedModel (2 * k)))
      (c' : RelativeCobordism P.manifold Q.manifold B')
      (G' : NormalBordism P.toNormalMap Q.toNormalMap c') (_ : IsConnectedMap (k + 1) G'.map)
      (x' : c'.total), IsStablyBased x' (k + 1) t := by
  obtain ⟨e₀⟩ : Nonempty U.space := inferInstance
  have neQ : Nonempty Q.manifold := by
    have h0 : IsEmpty (SmoothCobordism.HandleSphere 0) := inferInstance
    let α : SphereDatum Q.map 0 :=
      { sphere := ⟨fun x => (h0.false x).elim, continuous_of_const fun x => (h0.false x).elim⟩
        disc := ContinuousMap.const _ (U.proj e₀)
        disc_sphere := fun x => (h0.false x).elim }
    obtain ⟨l, -⟩ := hQ 0 (Nat.zero_le _) α
    exact ⟨l ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨T, α, h₀, hT, hh⟩ := exists_trivial_disc_tube (k := k) Q.manifold (by omega) ξ Q.map
    Q.stab Q.framing
  obtain ⟨j, V', φ', F', B₁, sur, c₁, τ, G₁, -⟩ :=
    exists_surgery_of_inImmersionClass (k := 2 * k) Q.toNormalMap α T hT
  obtain ⟨C₁⟩ := Realization.nonempty_composition c c₁
  obtain ⟨G'', r₁, r₁κ, r₁o, hG''⟩ := G.exists_composite G₁ C₁
  obtain ⟨C₂⟩ := Realization.nonempty_composition C₁.d c₁.reverse
  obtain ⟨G', r₂, r₂κ, r₂o, hG'⟩ := G''.exists_composite G₁.reverse C₂
  obtain ⟨α₁, β₁, O₁, P₁, hO₁, hP₁, hOP₁, hαO₁, hβP₁, α₁i, β₁i, un₁, low₁, up₁, meet₁, inter₁,
    dO₁, dP₁, dC₁, e₁, he₁, hα₁⟩ := Stabilize.exists_decomposition C₁
  obtain ⟨α₂, β₂, O₂, P₂, hO₂, hP₂, hOP₂, hαO₂, hβP₂, α₂i, β₂i, un₂, low₂, -, meet₂, inter₂,
    dO₂, dP₂, dC₂, e₂, he₂, hα₂⟩ := Stabilize.exists_decomposition C₂
  obtain ⟨ret, hret⟩ := exists_retraction_surgeryTrace τ h₀ hh
  have con₁ : IsConnectedMap k α₁ :=
    Stabilize.isConnectedMap_of_decomposition α₁ β₁ (upperMap c) (lowerMap c₁) hO₁ hP₁ hOP₁ hαO₁
      hβP₁ α₁i β₁i c.upper_isSmoothEmbedding.isEmbedding.injective
      meet₁ dO₁ dP₁ dC₁
      (fun q hq => τ.isConnectedBelowMap_lower q (Nat.lt_succ_of_le hq))
  have con₂ : IsConnectedMap k α₂ :=
    Stabilize.isConnectedMap_of_decomposition α₂ β₂ (upperMap C₁.d) (upperMap c₁) hO₂ hP₂ hOP₂
      hαO₂ hβP₂ α₂i β₂i C₁.d.upper_isSmoothEmbedding.isEmbedding.injective
      meet₂ dO₂ dP₂ dC₂ τ.isConnectedMap_upper
  set ι : C(c.total, C₂.d.total) := α₂.comp α₁ with hι
  have conι : IsConnectedMap k ι := isConnectedMap_comp con₁ con₂
  have sq₁ := homotopic_id_of_squash C₁.continuous₁ C₁.injective₁ C₁.local₁ r₁ r₁κ r₁o
  have sq₂ := homotopic_id_of_squash C₂.continuous₁ C₂.injective₁ C₂.local₁ r₂ r₂κ r₂o
  have m₁ : (G''.map.comp α₁).Homotopic G.map := by
    have e : G''.map.comp α₁ = G.map.comp (r₁.comp e₁) := ContinuousMap.ext fun y => by
      obtain ⟨h, eq⟩ := hα₁ y
      change G''.map (α₁ y) = G.map (r₁ (e₁ y))
      rw [eq, hG'']
    rw [e]
    exact (ContinuousMap.Homotopic.refl G.map).comp (sq₁.symm.comp he₁.symm)
  have m₂ : (G'.map.comp α₂).Homotopic G''.map := by
    have e : G'.map.comp α₂ = G''.map.comp (r₂.comp e₂) := ContinuousMap.ext fun y => by
      obtain ⟨h, eq⟩ := hα₂ y
      change G'.map (α₂ y) = G''.map (r₂ (e₂ y))
      rw [eq, hG']
    rw [e]
    exact (ContinuousMap.Homotopic.refl G''.map).comp (sq₂.symm.comp he₂.symm)
  have mι : (G'.map.comp ι).Homotopic G.map :=
    (m₂.comp (ContinuousMap.Homotopic.refl α₁)).trans m₁
  have conG : IsConnectedMap (k + 1) (G'.map.comp ι) := isConnectedMap_congr mι.symm hG
  have conG' : IsConnectedMap (k + 1) G'.map := by
    intro q hq β
    obtain ⟨γ, hγ⟩ := exists_homotopic_push_of_pred (j := ι) (Φ := G'.map) (q := q)
      (fun p hp => conι p (by omega)) β
    obtain ⟨l, hl, ⟨H⟩⟩ := conG q hq γ
    refine SphereDatum.IsTrivial.of_homotopic hγ ⟨ι.comp l, fun x => ?_, ⟨H⟩⟩
    change ι (l (sphereToBall x)) = ι (γ.sphere x)
    rw [hl]
  have pcY : PathConnectedSpace Y := by
    refine ⟨⟨U.proj e₀⟩, fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := U.isQuotientCoveringMap.surjective a
    obtain ⟨b', rfl⟩ := U.isQuotientCoveringMap.surjective b
    exact (PathConnectedSpace.joined a' b').map U.isQuotientCoveringMap.continuous
  have pc : PathConnectedSpace c.total := by
    refine ⟨⟨x⟩, fun a b => ?_⟩
    obtain ⟨γ⟩ := PathConnectedSpace.joined (G.map a) (G.map b)
    exact joined_of_isConnectedMap_one (g := G.map) (fun q hq => hG q (by omega)) a b γ
  have pc' : PathConnectedSpace C₂.d.total := by
    refine ⟨⟨ι x⟩, fun a b => ?_⟩
    obtain ⟨a', ha⟩ := joined_of_isConnectedMap conι a
    obtain ⟨b', hb⟩ := joined_of_isConnectedMap conι b
    exact ha.symm.trans (((PathConnectedSpace.joined a' b').map ι.continuous).trans hb)
  set x' : C₂.d.total := ι x with hx'
  refine ⟨B, C₂.d, G', conG', x', ?_⟩
  set Γ := FundamentalGroup C₂.d.total x' with hΓ
  have cov : IsQuotientCoveringMap (SmoothCobordism.Slide.Inverse.coverProj C₂.d x') Γ :=
    Novikov.Fibering.isQuotientCoveringMap_pathCover (x₀ := x')
  have : SimplyConnectedSpace (Novikov.Fibering.PathCover x') :=
    Novikov.Fibering.simplyConnectedSpace_pathCover
  have : LocallyPathConnectedSpace (Novikov.Fibering.PathCover x') :=
    SmoothCobordism.Slide.locallyPathConnectedSpace_of_isLocalHomeomorph cov.isCoveringMap.isLocalHomeomorph
  have : Nonempty C₁.d.total := ⟨α₁ x⟩
  have : Nonempty c.total := ⟨x⟩
  have base : ∀ (Ea : Type u) [TopologicalSpace Ea] [MulAction Γ Ea] [ContinuousConstSMul Γ Ea]
      [SimplyConnectedSpace Ea] [LocallyPathConnectedSpace Ea] (pa : C(Ea, c.total)),
      IsQuotientCoveringMap pa Γ →
      ∀ hA : ∀ g : Γ, MapsTo (Stabilize.smulC (E := Ea) Γ g) (pa ⁻¹' range c.lower)
        (pa ⁻¹' range c.lower),
      Stabilize.StablyBasedOn Γ (pa ⁻¹' range c.lower) hA (k + 1) (t + 2) := by
    intro Ea _ _ _ _ _ pa hpa hA
    have hp₀ : IsQuotientCoveringMap (SmoothCobordism.Slide.Inverse.coverProj c x)
        (FundamentalGroup c.total x) := Novikov.Fibering.isQuotientCoveringMap_pathCover (x₀ := x)
    have : SimplyConnectedSpace (Novikov.Fibering.PathCover x) :=
      Novikov.Fibering.simplyConnectedSpace_pathCover
    have : LocallyPathConnectedSpace (Novikov.Fibering.PathCover x) :=
      SmoothCobordism.Slide.locallyPathConnectedSpace_of_isLocalHomeomorph hp₀.isCoveringMap.isLocalHomeomorph
    obtain ⟨F, ψ, hF, hFg⟩ := Stabilize.exists_coverEquiv
      (SmoothCobordism.Slide.Inverse.coverProj c x) pa hp₀ hpa
    have mD : ∀ g : FundamentalGroup c.total x, MapsTo
        (Stabilize.smulC (E := Novikov.Fibering.PathCover x) (FundamentalGroup c.total x) g)
        (SmoothCobordism.Slide.Inverse.coverProj c x ⁻¹' range c.lower)
        (SmoothCobordism.Slide.Inverse.coverProj c x ⁻¹' range c.lower) := fun _ _ he => he
    have h₀ : Stabilize.StablyBasedOn (FundamentalGroup c.total x)
        (SmoothCobordism.Slide.Inverse.coverProj c x ⁻¹' range c.lower) mD (k + 1) (t + 2) := by
      obtain ⟨r, e, v, hv⟩ := h
      refine ⟨r, e, v, ?_⟩
      have eq : (fun a : Fin r → MonoidAlgebra ℤ (FundamentalGroup c.total x) =>
          (∑ i, (Stabilize.deckRep (FundamentalGroup c.total x) _ mD (k + 1)).asAlgebraHom (a i)
            (e i), ∑ i, a i • v i)) = fun a =>
          (SmoothCobordism.Slide.coverCombination (range c.lower) (k + 1) a e, ∑ i, a i • v i) := by
        funext a
        refine Prod.ext ?_ rfl
        change (∑ i, (Stabilize.deckRep (FundamentalGroup c.total x) _ mD (k + 1)).asAlgebraHom
          (a i) (e i)) = SmoothCobordism.Slide.coverCombination (range c.lower) (k + 1) a e
        exact Finset.sum_congr rfl fun i _ => asAlgebraHom_eq_sum _ _ _
      rw [eq]
      exact hv
    refine Stabilize.stablyBasedOn_transport F ψ hFg ?_ mD hA h₀
    ext y
    change pa (F y) ∈ range c.lower ↔ _
    rw [hF]
    rfl
  have first : ∀ (Ea : Type u) [TopologicalSpace Ea] [MulAction Γ Ea] [ContinuousConstSMul Γ Ea]
      [SimplyConnectedSpace Ea] [LocallyPathConnectedSpace Ea] (pa : C(Ea, C₁.d.total)),
      IsQuotientCoveringMap pa Γ →
      ∀ hA : ∀ g : Γ, MapsTo (Stabilize.smulC (E := Ea) Γ g) (pa ⁻¹' range C₁.d.lower)
        (pa ⁻¹' range C₁.d.lower),
      Stabilize.StablyBasedOn Γ (pa ⁻¹' range C₁.d.lower) hA (k + 1) (t + 1) := by
    intro Ea _ _ _ _ _ pa hpa hA
    have img : α₁ '' range c.lower = range C₁.d.lower := by
      rw [← range_comp]
      exact congrArg range (funext low₁)
    have mL : ∀ g : Γ, MapsTo (Stabilize.smulC (E := Ea) Γ g) (pa ⁻¹' (α₁ '' range c.lower))
        (pa ⁻¹' (α₁ '' range c.lower)) := by
      rw [img]
      exact hA
    refine Stabilize.stablyBasedOn_congr (congrArg (fun S => pa ⁻¹' S) img) mL hA ?_
    exact Stabilize.stablyBasedOn_step pa hpa α₁ β₁ (upperMap c) (lowerMap c₁) hO₁ hP₁ hOP₁ hαO₁
      hβP₁ α₁i β₁i un₁ meet₁ inter₁ dO₁ dP₁ dC₁ ((upperMap c).comp ret)
      (fun q => congrArg c.upper (hret q)) (range c.lower) k (t + 1)
      (fun E' _ _ _ p' hp' =>
        subsingleton_relativeHomology_surgeryTrace_lower τ p' hp' 1 (by omega))
      (fun E' _ _ _ p' hp' hm' => exists_basis_relativeHomology_surgeryTrace_lower τ p' hp' hm')
      (fun Ea' _ _ _ _ _ pa' hpa' hA' => base Ea' pa' hpa' hA') mL
  have img : α₂ '' range C₁.d.lower = range C₂.d.lower := by
    rw [← range_comp]
    exact congrArg range (funext low₂)
  have mC : ∀ g : Γ, MapsTo (Stabilize.smulC (E := Novikov.Fibering.PathCover x') Γ g)
      (SmoothCobordism.Slide.Inverse.coverProj C₂.d x' ⁻¹' range C₂.d.lower)
      (SmoothCobordism.Slide.Inverse.coverProj C₂.d x' ⁻¹' range C₂.d.lower) := fun _ _ he => he
  have mL : ∀ g : Γ, MapsTo (Stabilize.smulC (E := Novikov.Fibering.PathCover x') Γ g)
      (SmoothCobordism.Slide.Inverse.coverProj C₂.d x' ⁻¹' (α₂ '' range C₁.d.lower))
      (SmoothCobordism.Slide.Inverse.coverProj C₂.d x' ⁻¹' (α₂ '' range C₁.d.lower)) := by
    rw [img]
    exact mC
  have last : Stabilize.StablyBasedOn Γ
      (SmoothCobordism.Slide.Inverse.coverProj C₂.d x' ⁻¹' range C₂.d.lower) mC (k + 1) t := by
    refine Stabilize.stablyBasedOn_congr
      (congrArg (fun S => SmoothCobordism.Slide.Inverse.coverProj C₂.d x' ⁻¹' S) img) mL mC ?_
    exact Stabilize.stablyBasedOn_step _ cov α₂ β₂ (upperMap C₁.d) (upperMap c₁) hO₂ hP₂ hOP₂
      hαO₂ hβP₂ α₂i β₂i un₂ meet₂ inter₂ dO₂ dP₂ dC₂ β₁ up₁ (range C₁.d.lower) k t
      (fun E' _ _ _ p' hp' =>
        subsingleton_relativeHomology_surgeryTrace_upper τ p' hp' 1 (by omega))
      (fun E' _ _ _ p' hp' hm' => exists_basis_relativeHomology_surgeryTrace_upper τ p' hp' hm')
      (fun Ea _ _ _ _ _ pa hpa hA => first Ea pa hpa hA) mL
  obtain ⟨r, e, v, hv⟩ := last
  refine ⟨r, e, v, ?_⟩
  have eq : (fun a : Fin r → MonoidAlgebra ℤ Γ =>
      (∑ i, (Stabilize.deckRep Γ _ mC (k + 1)).asAlgebraHom (a i) (e i), ∑ i, a i • v i)) =
      fun a => (SmoothCobordism.Slide.coverCombination (range C₂.d.lower) (k + 1) a e,
        ∑ i, a i • v i) := by
    funext a
    refine Prod.ext ?_ rfl
    change (∑ i, (Stabilize.deckRep Γ _ mC (k + 1)).asAlgebraHom (a i) (e i)) =
      SmoothCobordism.Slide.coverCombination (range C₂.d.lower) (k + 1) a e
    exact Finset.sum_congr rfl fun i _ => asAlgebraHom_eq_sum _ _ _
  rw [eq] at hv
  exact hv

end MiddleHandles

end Novikov.WallSurgery.Odd
