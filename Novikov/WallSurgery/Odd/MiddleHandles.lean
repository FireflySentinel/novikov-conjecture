module

public import Novikov.WallSurgery.Odd.MiddleConnectivity
public import Novikov.WallSurgery.Odd.StablyBasedExistence
public import Novikov.WallSurgery.Odd.StablyBasedCancel
public import Novikov.WallSurgery.Odd.StablyBasedSurgery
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

section MiddleHandles

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem connected_bordism (hk : 2 ≤ k)
    (P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (hQ : IsConnectedMap k Q.map) {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B}
    (G : NormalBordism P.toNormalMap Q.toNormalMap c)
    (hG : IsConnectedMap (k + 1) G.map) :
    ConnectedSpace c.total ∧
    (∀ x : P.manifold, Bijective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ x)) ∧
    (∀ x : Q.manifold, Bijective (FundamentalGroup.map
      ⟨c.upper, c.upper_isSmoothEmbedding.contMDiff.continuous⟩ x)) ∧
    (∀ x : c.total, Subsingleton (WhiteheadGroup (FundamentalGroup c.total x))) ∧
    ∀ x : c.total, ∀ i ≤ k,
      Subsingleton (Relative.Homology ℤ
        (SmoothCobordism.Slide.Inverse.coverProj c x ⁻¹' range c.lower) i) ∧
      Subsingleton (Relative.Homology ℤ
        (SmoothCobordism.Slide.Inverse.coverProj c x ⁻¹' range c.upper) i) := by
  have hG₂ : IsConnectedMap 2 G.map := fun q hq => hG q (by omega)
  have : SimplyConnectedSpace (Cover U G.map) :=
    simplyConnectedSpace_cover_of_isConnectedMap U G.map le_rfl hG₂
  have baseCov := Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base U G.map
  have : PathConnectedSpace c.total := baseCov.surjective.pathConnectedSpace
    (Cover.base U G.map).continuous
  have side : ∀ {M : Type u} [TopologicalSpace M] (ι : C(M, c.total)) (φ : C(M, Y)),
      IsEmbedding ι → (∀ x, G.map (ι x) = φ x) → IsConnectedMap k φ →
      (∀ x : M, Bijective (FundamentalGroup.map ι x)) ∧
      ∀ x : c.total, ∀ i ≤ k, Subsingleton (Relative.Homology ℤ
        (SmoothCobordism.Slide.Inverse.coverProj c x ⁻¹' range ι) i) := by
    intro M _ ι φ hι hφ hc
    obtain rfl : φ = G.map.comp ι := ContinuousMap.ext fun x => (hφ x).symm
    have hc₂ : IsConnectedMap 2 (G.map.comp ι) := fun q hq => hc q (by omega)
    refine ⟨fun x => ?_, fun x i hi => ?_⟩
    · have hP := bijective_fundamentalGroup_map_of_isConnectedMap U (G.map.comp ι) hc₂ x
      have hN := bijective_fundamentalGroup_map_of_isConnectedMap U G.map hG₂ (ι x)
      have comp : ∀ a, FundamentalGroup.map (G.map.comp ι) x a =
          FundamentalGroup.map G.map (ι x) (FundamentalGroup.map ι x a) := by
        intro a
        obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
        obtain rfl : a = FundamentalGroup.fromPath (.mk γ) := by
          rw [hγ]
        rfl
      refine ⟨fun a b h => hP.1 ?_, fun b => ?_⟩
      · rw [comp, comp, h]
      · obtain ⟨a, ha⟩ := hP.2 (FundamentalGroup.map G.map (ι x) b)
        exact ⟨a, hN.1 ((comp a).symm.trans ha)⟩
    · have : SimplyConnectedSpace (Novikov.Fibering.PathCover x) :=
        Novikov.Fibering.simplyConnectedSpace_pathCover
      have cov : IsCoveringMap (SmoothCobordism.Slide.Inverse.coverProj c x) :=
        (Novikov.Fibering.isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
      have : LocallyPathConnectedSpace c.total := inferInstance
      have : LocallyPathConnectedSpace (Novikov.Fibering.PathCover x) :=
        SmoothCobordism.Slide.locallyPathConnectedSpace_of_isLocalHomeomorph
          cov.isLocalHomeomorph
      have : Nonempty M := by
        have : SimplyConnectedSpace (Cover U (G.map.comp ι)) :=
          simplyConnectedSpace_cover_of_isConnectedMap U _ le_rfl hc₂
        obtain ⟨y⟩ : Nonempty (Cover U (G.map.comp ι)) := inferInstance
        exact ⟨y.1.1⟩
      obtain ⟨m⟩ := this
      obtain ⟨a, ha⟩ := (Novikov.Fibering.isQuotientCoveringMap_pathCover (x₀ := x)).surjective
        (ι m)
      refine subsingleton_relative_of_relative_lift
        (SmoothCobordism.Slide.Inverse.coverProj c x ⁻¹' range ι) ⟨a, m, ha.symm⟩ k
        (fun j hj b D hD => ?_) i hi
      exact exists_relative_lift_preimage U (SmoothCobordism.Slide.Inverse.coverProj c x) cov ι hι
        G.map hG hc hj b D hD
  have low := side ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ P.map
    c.lower_isSmoothEmbedding.isEmbedding G.map_lower hP
  have upp := side ⟨c.upper, c.upper_isSmoothEmbedding.contMDiff.continuous⟩ Q.map
    c.upper_isSmoothEmbedding.isEmbedding G.map_upper hQ
  refine ⟨inferInstance, low.1, upp.1, fun x => ?_,
    fun x i hi => ⟨low.2 x i hi, upp.2 x i hi⟩⟩
  obtain ⟨y, hy⟩ := baseCov.surjective x
  let a : Multiplicative (Fin d → ℤ) ≃* FundamentalGroup c.total x :=
    (MulEquiv.inv' (Multiplicative (Fin d → ℤ))).trans
      (baseCov.fundamentalGroupEquiv ⟨y, hy⟩).symm
  let : CommGroup (FundamentalGroup c.total x) :=
    { (inferInstance : Group (FundamentalGroup c.total x)) with
      mul_comm := fun b b' => by
        have h := congrArg a (mul_comm (a.symm b) (a.symm b'))
        simpa only [map_mul, MulEquiv.apply_symm_apply] using h }
  have kill : ∀ b : WhiteheadGroup (FundamentalGroup c.total x), b = 0 := fun b => by
    have h₁ : WhiteheadGroup.map a.toMonoidHom (WhiteheadGroup.map a.symm.toMonoidHom b) = b := by
      rw [WhiteheadGroup.map_map, show a.toMonoidHom.comp a.symm.toMonoidHom = MonoidHom.id _ from
        MonoidHom.ext fun y => a.apply_symm_apply y, WhiteheadGroup.map_id]
    rw [← h₁, WhiteheadGroup.freeAbelian_eq_zero d (WhiteheadGroup.map a.symm.toMonoidHom b),
      map_zero]
  exact ⟨fun b b' => (kill b).trans (kill b').symm⟩

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_two_index_bordism (hk : 2 ≤ k)
    (P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (hQ : IsConnectedMap k Q.map) {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B}
    (G : NormalBordism P.toNormalMap Q.toNormalMap c)
    (hG : IsConnectedMap (k + 1) G.map) :
    ∃ (f : c.MorseFunction) (η : f.GradientLikeField), η.IsOrdered ∧
      ∀ l, l ≠ k + 1 → l ≠ k + 1 + 1 → η.criticalOfIndex l = ∅ := by
  obtain ⟨_, hπ, hπ', -, hrel⟩ := connected_bordism hk P Q hP hQ G hG
  have : PathConnectedSpace c.total := SmoothCobordism.RelativeCobordism.pathConnectedSpace_total
  obtain ⟨x⟩ : Nonempty c.total := PathConnectedSpace.nonempty
  have : SimplyConnectedSpace (Novikov.Fibering.PathCover x) :=
    Novikov.Fibering.simplyConnectedSpace_pathCover
  exact SmoothCobordism.RelativeCobordism.exists_two_index_of_homology
    (c := c) (by omega) hπ hπ' (SmoothCobordism.Slide.Inverse.coverProj c x)
    (Novikov.Fibering.isQuotientCoveringMap_pathCover (x₀ := x)) (s := k + 1) (by omega)
    (by omega) (fun i hi => (hrel x i (by omega)).1) fun i hi => (hrel x i (by omega)).2

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_middle_handles (hk : 3 ≤ k)
    (P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (hQ : IsConnectedMap k Q.map) {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B}
    (G : NormalBordism P.toNormalMap Q.toNormalMap c)
    (hG : IsConnectedMap (k + 1) G.map) :
    ∃ (B' : CompactManifold.{u} (closedModel (2 * k)))
      (c' : RelativeCobordism P.manifold Q.manifold B')
      (G' : NormalBordism P.toNormalMap Q.toNormalMap c') (_ : IsConnectedMap (k + 1) G'.map)
      (f : c'.MorseFunction) (η : f.GradientLikeField),
        η.IsOrdered ∧ ∀ l, l ≠ k + 1 → η.criticalOfIndex l = ∅ := by
  have stabilize : ∀ t (B₁ : CompactManifold.{u} (closedModel (2 * k)))
      (c₁ : RelativeCobordism P.manifold Q.manifold B₁)
      (G₁ : NormalBordism P.toNormalMap Q.toNormalMap c₁), IsConnectedMap (k + 1) G₁.map →
      ∀ x : c₁.total, IsStablyBased x (k + 1) (2 * t) →
      ∃ (B' : CompactManifold.{u} (closedModel (2 * k)))
        (c' : RelativeCobordism P.manifold Q.manifold B')
        (G' : NormalBordism P.toNormalMap Q.toNormalMap c') (_ : IsConnectedMap (k + 1) G'.map)
        (x' : c'.total), IsStablyBased x' (k + 1) 0 := by
    intro t
    induction t with
    | zero => exact fun B₁ c₁ G₁ h₁ x h => ⟨B₁, c₁, G₁, h₁, x, h⟩
    | succ t ih =>
      intro B₁ c₁ G₁ h₁ x h
      obtain ⟨B₂, c₂, G₂, h₂, x₂, hx₂⟩ :=
        exists_normalBordism_of_isStablyBased (by omega) P Q hQ G₁ h₁ x (t := 2 * t) h
      exact ih B₂ c₂ G₂ h₂ x₂ hx₂
  obtain ⟨f, η, hη, honly⟩ := exists_two_index_bordism (by omega) P Q hP hQ G hG
  obtain ⟨_, -, -, -, hrel⟩ := connected_bordism (by omega) P Q hP hQ G hG
  have : PathConnectedSpace c.total := SmoothCobordism.RelativeCobordism.pathConnectedSpace_total
  obtain ⟨x⟩ : Nonempty c.total := PathConnectedSpace.nonempty
  obtain ⟨t, ht⟩ := exists_isStablyBased (c := c) (by omega) η hη (s := k + 1) (by omega)
    (by omega) honly x fun i hi => (hrel x i (by omega)).2
  obtain ⟨B', c', G', hG', x', hfree⟩ := stabilize t B c G hG x ht
  obtain ⟨f', η', hη', honly'⟩ := exists_two_index_bordism (by omega) P Q hP hQ G' hG'
  obtain ⟨_, -, hπ₁', hwh, hrel'⟩ := connected_bordism (by omega) P Q hP hQ G' hG'
  obtain ⟨g, θ, hθ, hind⟩ := exists_criticalOfIndex_eq_empty_of_isStablyBased (c := c')
    (by omega) hπ₁' hwh η' hη' (s := k + 1) (by omega) (by omega) honly' x'
    (fun i hi => (hrel' x' i (by omega)).2) hfree
  exact ⟨B', c', G', hG', g, θ, hθ, hind⟩

end MiddleHandles

end Novikov.WallSurgery.Odd
