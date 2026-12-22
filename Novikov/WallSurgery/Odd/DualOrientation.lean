module

public import Novikov.WallSurgery.Odd.DualBelt
public import Novikov.WallSurgery.Odd.Defs
public import Novikov.WallSurgery.Odd.Relations
public import Novikov.WallSurgery.Odd.DualTransport
public import Novikov.WallSurgery.Odd.DualSignBelt

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair FramingExtendsIn sphereSign)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery
  HandleSphere openUnitBall)

universe u

section DualOrientation

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem tubeSign_old (hk : 2 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    {P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z}
    {T : SurgeryTube P.manifold (k + 1) k} {s : Surgery T Q.manifold}
    {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B} (τ : SurgeryTrace T s c)
    (G : NormalBordism P.toNormalMap Q.toNormalMap c) (g : FramedTube U P.map k)
    (hg : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) g)
    (hmem : ∀ p, (g p).1.1 ∈ T.complement) (g' : FramedTube U Q.map k)
    (hg' : ∀ p, (g' p).1.1 = s.old ⟨(g p).1.1, hmem p⟩) (x : HandleSphere (k + 1)) :
    tubeSign Q.degreeOne.orientation (oddCoordinates k) g' x = 1 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let J := manifoldModel (2 * k + 1)
  let I₀ := tubeModel (k + 1) k
  let f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → P.manifold :=
    fun p => (g p).1.1
  have hf : ContMDiff I₀ J ∞ f := hg.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  let fC : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → T.complement :=
    fun p => ⟨f p, hmem p⟩
  have hfC : ContMDiff I₀ J ∞ fC := fun p =>
    (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 (hf p)
  have hold : ContMDiff J J ∞ s.old := s.old_isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  set p₀ : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) := (x, 0) with hp₀
  set y := fC p₀ with hy
  have hyi : J.IsInteriorPoint y.1 := hg.isInteriorPoint p₀
  have hx' : (g' p₀).1.1 = s.old y := hg' p₀
  have key := orientation_sign_surgery (by omega : 1 ≤ k) hX τ G y hyi (g p₀) rfl (g' p₀) hx'
  set Ds : (Fin (2 * k + 1) → ℝ) →L[ℝ] (Fin (2 * k + 1) → ℝ) := mfderiv J J s.old y with hDs
  set Dg : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
      (Fin (2 * k + 1) → ℝ) := mfderiv I₀ J f p₀ with hDg
  have chain : mfderiv I₀ J (fun p => (g' p).1.1) p₀ =
      (show EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
        (Fin (2 * k + 1) → ℝ) from Ds.comp Dg) := by
    have e₁ : (fun p => (g' p).1.1) = s.old ∘ fC := funext fun p => hg' p
    have e₂ : mfderiv I₀ J (s.old ∘ fC) p₀ =
        (mfderiv J J s.old y).comp (mfderiv I₀ J fC p₀) :=
      mfderiv_comp (I' := J) p₀ (hold.mdifferentiableAt hn) (hfC.mdifferentiableAt hn)
    have e₃ : mfderiv I₀ J ((Subtype.val : T.complement → P.manifold) ∘ fC) p₀ =
        (mfderiv J J (Subtype.val : T.complement → P.manifold) y).comp (mfderiv I₀ J fC p₀) :=
      mfderiv_comp (I' := J) p₀
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt hn) (hfC.mdifferentiableAt hn)
    rw [mfderiv_opens_val] at e₃
    have e₄ : mfderiv I₀ J fC p₀ = mfderiv I₀ J f p₀ := e₃.symm
    rw [e₁, e₂, e₄]
    rfl
  let split : (Fin (k + (k + 1)) → ℝ) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) :=
    LinearEquiv.ofLinearMap (tubeSplit k)
      { toFun := fun q => Fin.append (fun i => q.1 i) (fun i => q.2 i)
        map_add' := fun q q' => funext fun i => by
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp [Fin.append_left]
          · simp [Fin.append_right]
        map_smul' := fun r q => funext fun i => by
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp [Fin.append_left]
          · simp [Fin.append_right] }
      (LinearMap.ext fun q => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
        · change Fin.append (fun i => q.1 i) (fun i => q.2 i) (Fin.castAdd (k + 1) i) = q.1 i
          rw [Fin.append_left]
        · change Fin.append (fun i => q.1 i) (fun i => q.2 i) (Fin.natAdd k i) = q.2 i
          rw [Fin.append_right])
      (LinearMap.ext fun v => funext fun i => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · change Fin.append (fun j => v (Fin.castAdd (k + 1) j)) (fun j => v (Fin.natAdd k j))
            (Fin.castAdd (k + 1) j) = v (Fin.castAdd (k + 1) j)
          rw [Fin.append_left]
        · change Fin.append (fun j => v (Fin.castAdd (k + 1) j)) (fun j => v (Fin.natAdd k j))
            (Fin.natAdd k j) = v (Fin.natAdd k j)
          rw [Fin.append_right])
  let Θ : (Fin (2 * k + 1) → ℝ) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) :=
    (oddCoordinates k).symm.toLinearEquiv.trans split
  have hP : (P.degreeOne.orientation.sign (g p₀) : ℤ) * sphereSign k x *
      (SignType.sign (LinearMap.det (Θ.toLinearMap ∘ₗ Dg.toLinearMap)) : ℤ) = 1 :=
    hg.tubeSign_eq x
  change (Q.degreeOne.orientation.sign (g' p₀) : ℤ) * sphereSign k x *
    (SignType.sign (LinearMap.det (Θ.toLinearMap ∘ₗ
      (show EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
        (Fin (2 * k + 1) → ℝ) from
          mfderiv I₀ J (fun p => (g' p).1.1) p₀).toLinearMap)) : ℤ) = 1
  rw [chain]
  have e : Θ.toLinearMap ∘ₗ (Ds.comp Dg).toLinearMap =
      (Θ.toLinearMap ∘ₗ Ds.toLinearMap ∘ₗ Θ.symm.toLinearMap) ∘ₗ
        (Θ.toLinearMap ∘ₗ Dg.toLinearMap) := by
    refine LinearMap.ext fun v => ?_
    change Θ (Ds (Dg v)) = Θ (Ds (Θ.symm (Θ (Dg v))))
    rw [Θ.symm_apply_apply]
  have dC : LinearMap.det (Θ.toLinearMap ∘ₗ Ds.toLinearMap ∘ₗ Θ.symm.toLinearMap) =
      LinearMap.det Ds.toLinearMap := LinearMap.det_conj _ _
  rw [e, LinearMap.det_comp, dC, sign_mul, SignType.coe_mul, ← hP, ← key]
  ring


omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem tubeSign_belt (hk : 2 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    {P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z}
    {T : SurgeryTube P.manifold (k + 1) k} {s : Surgery T Q.manifold}
    {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B} (τ : SurgeryTrace T s c)
    (G : NormalBordism P.toNormalMap Q.toNormalMap c) {a : ℝ} (ha : 0 < a)
    (R : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (f : FramedTube U P.map k)
    (hf : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) f)
    (h0 : ∀ p, (f p).1.1 =
      T.toFun (p.1, R (Novikov.HomotopySphere.OddSurgery.Representation.fibreScale a p.2)))
    (g' : FramedTube U Q.map k)
    (hg' : ∀ p, (g' p).1.1 = s.new (beltMap k ha R p)) (x : HandleSphere (k + 1)) :
    tubeSign Q.degreeOne.orientation (oddCoordinates k) g' x = 1 :=
  tubeSign_dual_belt hk hX τ G ha R f hf h0 g' hg' x

end DualOrientation

end Novikov.WallSurgery.Odd
