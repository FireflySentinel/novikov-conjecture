module

public import Novikov.WallSurgery.Tori.InteriorPasteFrame
public import Novikov.WallSurgery.Tori.InteriorPasteGlue
public import Novikov.WallSurgery.Normal.Complete
public import Novikov.WallSurgery.Realization.ComposeCobordism

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel SurgeryTube
  Surgery RelativeCobordism)
open _root_.Novikov.WallSurgery.Normal

universe u v

theorem exists_pasteInward {N q r : ℕ} {V V' W V₁ : CompactManifold.{u} (manifoldModel (N + 1))}
    {B : CompactManifold.{u} (closedModel N)} {T : SurgeryTube V q r} {s : Surgery T V'}
    {c : RelativeCobordism V V' B} {τ : SurgeryTrace T s c} {ι : V → W} {TR : SurgeryTube W q r}
    {sR : Surgery TR V₁} (tp : TracePaste τ ι sR) :
    ∃ (e0 : W × unitInterval → tp.total.total) (n : (x : W) →
        TangentSpace (cobordismModel (N + 1)) (tp.total.lower x)),
      (∀ a : tp.trace.tube.complement, e0 a.1 = tp.trace.handle.old a) ∧
      (∀ a : W × unitInterval, (show (cylinder W).carrier from a) ∈ tp.trace.tube.complement →
        ContMDiffAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ e0 a) ∧
      (∀ a : W × unitInterval, (show (cylinder W).carrier from a) ∈ tp.trace.tube.complement →
        Injective (show ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 a)) ∧
      IsInwardNormal (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.lower n ∧
      (∀ x, (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from n x) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 (x, 0)
          (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 0))) ∧
      (∀ x, tp.total.lower x = e0 (x, 0)) ∧
      (∀ x (v : Fin (N + 1) → ℝ) (a : ℝ),
        (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.lower x v) +
          a • (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from n x) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 (x, 0)
          (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (v, a • unitTau 0))) ∧
      ∀ x, (x, (0 : unitInterval)) ∈
        {a : W.carrier × unitInterval | (show (cylinder W).carrier from a) ∈
          tp.trace.tube.complement} := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨e0, he0, he0s', de0i, hcurve⟩ := exists_traceCollar tp.trace
  set I1 := cobordismModel (N + 1) with hI1
  set O : Set (W.carrier × unitInterval) :=
    {a | (show (cylinder W).carrier from a) ∈ tp.trace.tube.complement} with hO
  have hOo : IsOpen O := tp.trace.tube.complement.isOpen
  have hm0 : ∀ x : W.carrier, (x, (0 : unitInterval)) ∈ O := fun x =>
    tp.trace.mem_complement x 0 (by simp)
  have hlow : ∀ x, tp.total.lower x = e0 (x, 0) := fun x => by
    rw [show e0 (x, 0) = tp.trace.handle.old ⟨(x, 0), hm0 x⟩ from he0 ⟨(x, 0), hm0 x⟩]
    exact tp.trace.lower_eq x (hm0 x)
  set n0 : (x : W) → TangentSpace I1 (tp.total.lower x) := fun x =>
    (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv I1 I1 e0 (x, 0) (0, unitTau 0)) with hn0
  have htm : ContinuousOn (tangentMapWithin I1 I1 e0 O) (Bundle.TotalSpace.proj ⁻¹' O) :=
    (show ContMDiffOn I1 I1 ∞ e0 O from
      fun a ha => (he0s' a ha).contMDiffWithinAt).continuousOn_tangentMapWithin (by simp)
        hOo.uniqueMDiffOn
  have htm' : ∀ z : TangentBundle I1 (W.carrier × unitInterval), z.proj ∈ O →
      tangentMapWithin I1 I1 e0 O z = tangentMap I1 I1 e0 z := fun z hz => by
    change (⟨e0 z.proj, mfderivWithin I1 I1 e0 O z.proj z.2⟩ : TangentBundle I1 tp.total.total) =
      ⟨e0 z.proj, mfderiv I1 I1 e0 z.proj z.2⟩
    rw [mfderivWithin_of_isOpen hOo hz]
  have hsec : Continuous fun x : W.carrier =>
      (⟨e0 (x, 0), mfderiv I1 I1 e0 (x, 0) (0, unitTau 0)⟩ : TangentBundle I1 tp.total.total) := by
    have h₀ : Continuous fun x : W.carrier => (equivTangentBundleProd (manifoldModel (N + 1))
        W.carrier (𝓡∂ 1) unitInterval).symm
          (⟨x, 0⟩, (⟨0, unitTau 0⟩ : TangentBundle (𝓡∂ 1) unitInterval)) := by
      refine (contMDiff_equivTangentBundleProd_symm (I := manifoldModel (N + 1))
        (M := W.carrier) (I' := 𝓡∂ 1) (M' := unitInterval) (n := ∞)).continuous.comp ?_
      exact (Bundle.contMDiff_zeroSection ℝ
        (TangentSpace (manifoldModel (N + 1)) : W.carrier → Type)
        (IB := manifoldModel (N + 1)) (F := Fin (N + 1) → ℝ) (n := ∞)).continuous.prodMk
          continuous_const
    refine (htm.comp_continuous h₀ fun x => hm0 x).congr fun x => ?_
    exact htm' _ (hm0 x)
  have mapd : ∀ x (v : Fin (N + 1) → ℝ),
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (N + 1)) I1 tp.total.lower x v) =
          mfderiv I1 I1 e0 (x, 0) (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            (v, 0)) := by
    intro x v
    have h₁ := mfderiv_comp (I := manifoldModel (N + 1)) (I' := I1) (I'' := I1) x (g := e0)
      (f := fun x : W.carrier => (x, (0 : unitInterval)))
      ((he0s' _ (hm0 x)).mdifferentiableAt hn)
      ((contMDiff_id.prodMk contMDiff_const :
        ContMDiff (manifoldModel (N + 1)) I1 ∞
          fun x : W.carrier => (x, (0 : unitInterval))).contMDiffAt.mdifferentiableAt hn)
    have h₂ : tp.total.lower = e0 ∘ fun x : W.carrier => (x, (0 : unitInterval)) := funext hlow
    rw [h₂]
    refine (DFunLike.congr_fun h₁ v).trans ?_
    change mfderiv I1 I1 e0 (x, 0) (mfderiv (manifoldModel (N + 1)) I1
      (fun x : W.carrier => (x, (0 : unitInterval))) x v) = _
    rw [mfderiv_prod_left]
    rfl
  have restrict : ∀ x (v : Fin (N + 1) → ℝ) (a : ℝ),
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (N + 1)) I1 tp.total.lower x v) +
        a • (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from n0 x) =
      mfderiv I1 I1 e0 (x, 0) (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        (v, a • unitTau 0)) := by
    intro x v a
    rw [mapd]
    set L : ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := mfderiv I1 I1 e0 (x, 0) with hL
    change L (v, 0) + a • L (0, unitTau 0) = L (v, a • unitTau 0)
    rw [← map_smul, ← map_add]
    refine congrArg L (Prod.ext ?_ ?_)
    · change v + a • (0 : Fin (N + 1) → ℝ) = v
      rw [smul_zero, add_zero]
    · change (0 : EuclideanSpace ℝ (Fin 1)) + a • unitTau 0 = a • unitTau 0
      exact zero_add _
  have hn0c : IsInwardNormal (manifoldModel (N + 1)) I1 tp.total.lower n0 := by
    refine ⟨?_, fun x => ?_, fun x => ?_⟩
    · refine hsec.congr fun x => ?_
      rw [hlow]
    · have h := hcurve x 0 (hm0 x) 1 (by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h hh
        change (0 : ℝ) + h * 1 ∈ Icc (0 : ℝ) 1
        rw [zero_add, mul_one]
        exact ⟨hh.1.le, hh.2.le⟩)
      rw [one_smul] at h
      rw [hlow]
      exact h
    · rintro ⟨v, hv⟩
      have h₃ := mapd x (show Fin (N + 1) → ℝ from v)
      have h₄ := de0i _ (hm0 x) (h₃.symm.trans hv)
      have h₅ := congrArg (fun z : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) => z.2) h₄
      have h₆ := dtau_unitTau 0
      rw [show unitTau 0 = 0 from h₅.symm] at h₆
      exact zero_ne_one ((map_zero (dtau 0)).symm.trans h₆)
  exact ⟨e0, n0, he0, he0s', de0i, hn0c, fun _ => rfl, hlow, restrict, hm0⟩

theorem TracePaste.upper_left {N q r : ℕ} {V V' W V₁ : CompactManifold.{u} (manifoldModel (N + 1))}
    {B : CompactManifold.{u} (closedModel N)} {T : SurgeryTube V q r} {s : Surgery T V'}
    {c : RelativeCobordism V V' B} {τ : SurgeryTrace T s c} {ι : V → W} {TR : SurgeryTube W q r}
    {sR : Surgery TR V₁} (tp : TracePaste τ ι sR) (left : V' → V₁)
    (left_old : ∀ a : T.complement, ∃ h : ι a.1 ∈ TR.complement,
      left (s.old a) = sR.old ⟨ι a.1, h⟩)
    (left_new : ∀ z, left (s.new z) = sR.new z) (w : V') :
    tp.total.upper (left w) = tp.map (c.upper w) := by
  have h : w ∈ range s.old ∪ range s.new := s.covers ▸ mem_univ w
  rcases h with ⟨x, rfl⟩ | ⟨z, rfl⟩
  · obtain ⟨hx, e⟩ := left_old x
    have m₁ : ((x.1, 1) : V × unitInterval) ∈ τ.tube.complement := by
      rintro ⟨p, hp⟩
      have k : τ.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (r + 1 + 1)) = (x.1, 1) := hp
      rw [τ.tube_apply] at k
      exact x.2 ⟨p, (Prod.ext_iff.1 k).1⟩
    have m₂ : ((ι x.1, 1) : W × unitInterval) ∈ tp.trace.tube.complement := by
      rintro ⟨p, hp⟩
      have k : tp.trace.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (r + 1 + 1)) =
          (ι x.1, 1) := hp
      rw [tp.trace.tube_apply] at k
      exact hx ⟨p, (Prod.ext_iff.1 k).1⟩
    rw [e, tp.trace.upper_old ⟨ι x.1, hx⟩ m₂, τ.upper_old x m₁]
    obtain ⟨h', k⟩ := tp.map_old ⟨_, m₁⟩
    exact k.symm
  · obtain ⟨x, y⟩ := z
    rw [left_new, tp.trace.upper_new, τ.upper_new]
    exact (tp.map_rim _).symm

end Novikov.WallSurgery.Tori
