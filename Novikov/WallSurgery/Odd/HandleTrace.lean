module

public import Novikov.WallSurgery.Odd.HandleLevel
public import Novikov.WallSurgery.Odd.HandleAssembly
public import Novikov.WallSurgery.Normal.Complete
public import Novikov.WallSurgery.Normal.Boundary
public import Novikov.WallSurgery.Normal.Trace

@[expose] public section

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  SurgeryTube Surgery)

universe u v

section Pullback

variable {k : ℕ} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) M]
  [IsManifold (cobordismModel (k + 1)) ∞ M] [TopologicalSpace N]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) N]
  [IsManifold (cobordismModel (k + 1)) ∞ N]

def pullbackFraming {η : ProjectionBundle N} {s : ℕ}
    (F : StableFraming (cobordismModel (k + 1)) η s) (κ : C(M, N))
    (hκ : ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ)
    (hd : ∀ x, Injective (mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ x)) :
    StableFraming (cobordismModel (k + 1)) (η.pullback κ) s where
  toFun x :=
    (show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) × (Fin s → ℝ) →L[ℝ]
        ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) × (Fin s → ℝ) from
      F.toFun (κ x)).comp
      ((show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) from
        mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ x).prodMap
        (ContinuousLinearMap.id ℝ ((Fin η.amb → ℝ) × (Fin s → ℝ))))
  continuous := by
    have ht := hκ.continuous_tangentMap (by simp)
    exact F.continuous.comp ((ht.comp continuous_fst).prodMk continuous_snd)
  apply_proj x v w c := F.apply_proj (κ x) _ w c
  bijOn x := by
    set D : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :=
      mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ x with hD
    have hDi : Injective D := hd x
    have hDs : Surjective D := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hDi
    refine ⟨fun _ _ => mem_univ _, fun p hp q hq h => ?_, fun y _ => ?_⟩
    · have h' := (F.bijOn (κ x)).injOn (x₁ := (D p.1, p.2)) hp (x₂ := (D q.1, q.2)) hq h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
      exact Prod.ext (hDi h₁) h₂
    · obtain ⟨p, hp, hpy⟩ := (F.bijOn (κ x)).surjOn (mem_univ y)
      obtain ⟨v, hv⟩ := hDs p.1
      refine ⟨(v, p.2), hp, ?_⟩
      change F.toFun (κ x) (D v, p.2) = y
      rw [hv]
      exact hpy

end Pullback

section Restriction

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k t : ℕ}
  {M : CompactManifold.{u} (manifoldModel (k + 1))}
  {W : CompactManifold.{u} (cobordismModel (k + 1))} {φ : C(M, X)} {ψ : C(W, X)}

theorem exists_restriction_of_pos (G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t)
    (f : M → W) (hfs : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ f)
    (hfψ : ∀ x, ψ (f x) = φ x)
    (hinj : ∀ x, Injective (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f x))
    (h : W → ℝ) (hh : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ h) {a : ℝ}
    (hconst : ∀ x, h (f x) = a) (μ μ' : (x : M) → TangentSpace (cobordismModel (k + 1)) (f x))
    (hμc : Continuous fun x => (⟨f x, μ x⟩ : TangentBundle (cobordismModel (k + 1)) W))
    (hμ'c : Continuous fun x => (⟨f x, μ' x⟩ : TangentBundle (cobordismModel (k + 1)) W))
    (hμ : ∀ x, (0 : ℝ) < mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) h (f x) (μ x))
    (hμ' : ∀ x, (0 : ℝ) < mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) h (f x) (μ' x))
    {F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (t + 1)}
    (hF : IsBoundaryRestriction G f μ F) :
    ∃ F' : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (t + 1),
      IsBoundaryRestriction G f μ' F' ∧ F.StablyHomotopic F' := by
  set ν : unitInterval → (x : M) → TangentSpace (cobordismModel (k + 1)) (f x) :=
    fun τ x => (1 - (τ : ℝ)) • μ x + (τ : ℝ) • μ' x with hν
  have νc : Continuous fun p : unitInterval × M =>
      (⟨f p.2, ν p.1 p.2⟩ : TangentBundle (cobordismModel (k + 1)) W) :=
    continuous_add_tangent (J := cobordismModel (k + 1))
      (continuous_smul_tangent (J := cobordismModel (k + 1)) (hμc.comp continuous_snd)
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))
      (continuous_smul_tangent (J := cobordismModel (k + 1)) (hμ'c.comp continuous_snd)
        (continuous_subtype_val.comp continuous_fst))
  have νr : ∀ (τ : unitInterval) (x : M), ν τ x ∉ range (mfderiv (manifoldModel (k + 1))
      (cobordismModel (k + 1)) f x) := by
    rintro τ x ⟨w, hw⟩
    have hcomp := mfderiv_comp (I' := cobordismModel (k + 1)) x
      (hh.mdifferentiableAt (x := f x) (by simp)) (hfs.mdifferentiableAt (x := x) (by simp))
    have hc : (h ∘ f) = fun _ => a := funext hconst
    rw [hc, mfderiv_const] at hcomp
    have h0 := DFunLike.congr_fun hcomp w
    set l : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) h (f x) with hl
    set m : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := μ x with hm
    set m' : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := μ' x with hm'
    have hz : l ((1 - (τ : ℝ)) • m + (τ : ℝ) • m') = 0 := by
      have e : l ((1 - (τ : ℝ)) • m + (τ : ℝ) • m') = l (mfderiv (manifoldModel (k + 1))
          (cobordismModel (k + 1)) f x w) := congrArg l hw.symm
      exact e.trans h0.symm
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hz
    have h₁ : (0 : ℝ) < l m := hμ x
    have h₂ : (0 : ℝ) < l m' := hμ' x
    rcases τ.2.1.eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, zero_mul, add_zero] at hz
      exact h₁.ne' hz
    · have := mul_nonneg (sub_nonneg.2 τ.2.2) h₁.le
      have := mul_pos h h₂
      linarith
  have h₀ : IsBoundaryRestriction G f (ν 0) F := by
    refine hF.congr rfl fun x => ?_
    change μ x = (1 - ((0 : unitInterval) : ℝ)) • μ x + ((0 : unitInterval) : ℝ) • μ' x
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  obtain ⟨F', hF'⟩ := exists_boundaryRestriction G f hfs hfψ (ν 1)
    (νc.comp (Continuous.prodMk_right (1 : unitInterval))) (νr 1) hinj
  refine ⟨F', hF'.congr rfl fun x => ?_,
    stablyHomotopic_of_homotopic (homotopic_boundaryRestriction hfs hfψ hinj ν νc νr h₀ hF')⟩
  change (1 - ((1 : unitInterval) : ℝ)) • μ x + ((1 : unitInterval) : ℝ) • μ' x = μ' x
  rw [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]

end Restriction

section Trace

variable {k q m : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {T : SurgeryTube V q m} {S : Surgery T V'}
  {c : RelativeCobordism V V' B}

theorem exists_isInwardNormal_lower (τ : SurgeryTrace T S c) :
    ∃ n : (x : V) → TangentSpace (cobordismModel (k + 1)) (c.lower x),
      IsInwardNormal (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.lower n := by
  obtain ⟨e0, he0, he0s, de0i, hcurve⟩ := exists_traceCollar τ
  set I1 := cobordismModel (k + 1) with hI1
  set O : Set (V.carrier × unitInterval) :=
    {a | (show (cylinder V).carrier from a) ∈ τ.tube.complement} with hO
  have hOo : IsOpen O := τ.tube.complement.isOpen
  have hm0 : ∀ x : V.carrier, (x, (0 : unitInterval)) ∈ O := fun x =>
    τ.mem_complement x 0 (by norm_num)
  have hlow : ∀ x, c.lower x = e0 (x, 0) := fun x => by
    rw [show e0 (x, 0) = τ.handle.old ⟨(x, 0), hm0 x⟩ from he0 ⟨(x, 0), hm0 x⟩]
    exact τ.lower_eq x (hm0 x)
  set n0 : (x : V) → TangentSpace I1 (c.lower x) := fun x =>
    (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv I1 I1 e0 (x, 0) (0, unitTau 0)) with hn0
  have htm : ContinuousOn (tangentMapWithin I1 I1 e0 O) (Bundle.TotalSpace.proj ⁻¹' O) :=
    (show ContMDiffOn I1 I1 ∞ e0 O from
      fun a ha => (he0s a ha).contMDiffWithinAt).continuousOn_tangentMapWithin (by simp)
        hOo.uniqueMDiffOn
  have htm' : ∀ z : TangentBundle I1 (V.carrier × unitInterval), z.proj ∈ O →
      tangentMapWithin I1 I1 e0 O z = tangentMap I1 I1 e0 z := fun z hz => by
    change (⟨e0 z.proj, mfderivWithin I1 I1 e0 O z.proj z.2⟩ : TangentBundle I1 c.total) =
      ⟨e0 z.proj, mfderiv I1 I1 e0 z.proj z.2⟩
    rw [mfderivWithin_of_isOpen hOo hz]
  have hsec : Continuous fun y : V.carrier =>
      (⟨e0 (y, 0), mfderiv I1 I1 e0 (y, 0) (0, unitTau 0)⟩ : TangentBundle I1 c.total) := by
    have h₀ : Continuous fun y : V.carrier => (equivTangentBundleProd (manifoldModel (k + 1))
        V.carrier (𝓡∂ 1) unitInterval).symm
          (⟨y, 0⟩, (⟨0, unitTau 0⟩ : TangentBundle (𝓡∂ 1) unitInterval)) := by
      refine (contMDiff_equivTangentBundleProd_symm (I := manifoldModel (k + 1))
        (M := V.carrier) (I' := 𝓡∂ 1) (M' := unitInterval) (n := ∞)).continuous.comp ?_
      exact (Bundle.contMDiff_zeroSection ℝ
        (TangentSpace (manifoldModel (k + 1)) : V.carrier → Type)
        (IB := manifoldModel (k + 1)) (F := Fin (k + 1) → ℝ) (n := ∞)).continuous.prodMk
          continuous_const
    refine (htm.comp_continuous h₀ fun y => hm0 y).congr fun y => ?_
    exact htm' _ (hm0 y)
  refine ⟨n0, ?_, fun x => ?_, fun x => ?_⟩
  · refine hsec.congr fun x => ?_
    change (⟨e0 (x, 0), _⟩ : TangentBundle I1 c.total) = ⟨c.lower x, n0 x⟩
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
    have h₁ := mfderiv_comp (I := manifoldModel (k + 1)) (I' := I1) (I'' := I1) x (g := e0)
      (f := fun x : V.carrier => (x, (0 : unitInterval)))
      ((he0s _ (hm0 x)).mdifferentiableAt (by simp))
      ((contMDiff_id.prodMk contMDiff_const :
        ContMDiff (manifoldModel (k + 1)) I1 ∞
          fun x : V.carrier => (x, (0 : unitInterval))).contMDiffAt.mdifferentiableAt (by simp))
    have h₂ : c.lower = e0 ∘ fun x : V.carrier => (x, (0 : unitInterval)) := funext hlow
    have h₃ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (k + 1)) I1 c.lower x v) =
          mfderiv I1 I1 e0 (x, 0) (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            ((show Fin (k + 1) → ℝ from v), 0)) := by
      rw [h₂]
      refine (DFunLike.congr_fun h₁ v).trans ?_
      change mfderiv I1 I1 e0 (x, 0) (mfderiv (manifoldModel (k + 1)) I1
        (fun x : V.carrier => (x, (0 : unitInterval))) x v) = _
      rw [mfderiv_prod_left]
      rfl
    have h₄ := de0i _ (hm0 x) (h₃.symm.trans hv)
    have h₅ := congrArg (fun z : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) => z.2) h₄
    have h₆ := dtau_unitTau 0
    rw [show unitTau 0 = 0 from h₅.symm] at h₆
    exact zero_ne_one ((map_zero (dtau 0)).symm.trans h₆)

end Trace

section Slab

variable {k : ℕ} {V₀ V₁ : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B₀ : CompactManifold.{u} (closedModel (2 * k))} {c : RelativeCobordism V₀ V₁ B₀}
  {V W : CompactManifold.{u} (manifoldModel (2 * k + 1))}

theorem exists_surgery_isSlabMap (g : c.MorseFunction) (η : g.GradientLikeField)
    (hind : ∀ l, l ≠ k + 1 → η.criticalOfIndex l = ∅) {a b : ℝ} (ha₀ : 0 ≤ a)
    (hb₁ : b ≤ 1) (ha : ∀ p ∈ g.criticalPoints, g p ≠ a) (hb : ∀ p ∈ g.criticalPoints, g p ≠ b)
    (hone : ∃! p, p ∈ g.criticalPoints ∧ g p ∈ Ioo a b)
    (j : V → c.total) (j' : W → c.total)
    (hj : Manifold.IsSmoothEmbedding (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ j)
    (hj' : Manifold.IsSmoothEmbedding (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞
      j')
    (hr : range j = g ⁻¹' {a}) (hr' : range j' = g ⁻¹' {b}) :
    ∃ (T : SurgeryTube V (k + 1) k) (s : Surgery T W),
      ∀ (B' : CompactManifold.{u} (closedModel (2 * k))) (c' : RelativeCobordism V W B')
        (_ : SurgeryTrace T s c'), ∃ κ : c'.total → c.total, IsSlabMap g a b j j' c' κ := by
  obtain ⟨D⟩ := nonempty_slabData g η hind ha₀ hb₁ ha hb hone
  obtain ⟨S⟩ := nonempty_slabSurgery D j j' hj hj' hr hr'
  exact ⟨S.T, S.s, fun _ c' τ => exists_isSlabMap D j j' hj hr hr' S c' τ⟩

end Slab

section Levels

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k : ℕ}
  {P Q : NormalMap.{u} ξ (2 * k + 1)} {B : CompactManifold.{u} (closedModel (2 * k))}
  {c : RelativeCobordism P.manifold Q.manifold B}

theorem exists_surgery_of_isLevelNormalMap (G : NormalBordism P Q c)
    (g : c.MorseFunction) (η : g.GradientLikeField)
    (hind : ∀ l, l ≠ k + 1 → η.criticalOfIndex l = ∅) {a b : ℝ} (ha₀ : 0 ≤ a)
    (hb₁ : b ≤ 1) (ha : ∀ p ∈ g.criticalPoints, g p ≠ a) (hb : ∀ p ∈ g.criticalPoints, g p ≠ b)
    (hone : ∃! p, p ∈ g.criticalPoints ∧ g p ∈ Ioo a b)
    {R R' : NormalMap.{u} ξ (2 * k + 1)} (hR : IsLevelNormalMap G g a R)
    (hR' : IsLevelNormalMap G g b R') :
    ∃ (T : SurgeryTube R.manifold (k + 1) k) (s : Surgery T R'.manifold)
      (B' : CompactManifold.{u} (closedModel (2 * k)))
      (c' : RelativeCobordism R.manifold R'.manifold B') (_ : SurgeryTrace T s c'),
        Nonempty (NormalBordism R R' c') := by
  obtain ⟨j, ν, hj, hr, hmap, hνc, hpos, F, hF, hRF⟩ := hR
  obtain ⟨j', ν', hj', hr', hmap', hνc', hpos', F', hF', hRF'⟩ := hR'
  obtain ⟨T, s, H⟩ := exists_surgery_isSlabMap g η hind ha₀ hb₁ ha hb hone j j' hj hj' hr
    hr'
  obtain ⟨B', ⟨β⟩⟩ := exists_boundaryManifold R.manifold
  obtain ⟨c', -, ⟨τ⟩⟩ := exists_surgeryTrace β s
  obtain ⟨κ, hκs, hκd, hκI, hκl, hκu, hκside⟩ := H B' c' τ
  have hlev : ∀ x, g (j x) = a := fun x => by
    have h : j x ∈ g ⁻¹' {a} := hr ▸ mem_range_self x
    exact h
  have hlev' : ∀ x, g (j' x) = b := fun x => by
    have h : j' x ∈ g ⁻¹' {b} := hr' ▸ mem_range_self x
    exact h
  set I := cobordismModel (2 * k + 1) with hI
  set κc : C(c'.total, c.total) := ⟨κ, hκs.continuous⟩ with hκc
  set G' := pullbackFraming (η := ξ.pullback G.map) G.framing κc hκs hκd with hG'
  set h : c'.total → ℝ := g.toFun ∘ κ with hh
  have hhs : ContMDiff I 𝓘(ℝ) ∞ h := g.contMDiff.comp hκs
  have hdh : ∀ x (v : TangentSpace I x), mfderiv I 𝓘(ℝ) h x v =
      mfderiv I 𝓘(ℝ) g (κ x) (mfderiv I I κ x v) := fun x v =>
    mfderiv_comp_apply x (g.contMDiff.mdifferentiableAt (by simp))
      (hκs.mdifferentiableAt (by simp)) v
  have key : ∀ (M : CompactManifold.{u} (manifoldModel (2 * k + 1))) (f : M → c'.total)
      (i : M → c.total) (μ : (x : M) → TangentSpace I (i x))
      (n : (x : M) → TangentSpace I (f x)) (r : ℝ),
      (∀ x, κ (f x) = i x) → (∀ x, g (i x) = r) →
      Continuous (fun x => (⟨i x, μ x⟩ : TangentBundle I c.total)) →
      Continuous (fun x => (⟨f x, n x⟩ : TangentBundle I c'.total)) →
      ContMDiff (manifoldModel (2 * k + 1)) I ∞ f →
      (∀ x, Injective (mfderiv (manifoldModel (2 * k + 1)) I f x)) →
      (∀ x, (0 : ℝ) < mfderiv I 𝓘(ℝ) g (i x) (μ x)) →
      (∀ x, (0 : ℝ) < mfderiv I 𝓘(ℝ) h (f x) (n x)) →
      ∀ (φ : C(M, X)), (∀ x, G.map (i x) = φ x) →
      ∀ (E : StableFraming (manifoldModel (2 * k + 1)) (ξ.pullback φ) (G.stab + 1)),
      IsBoundaryRestriction G.framing i μ E →
      ∃ E' : StableFraming (manifoldModel (2 * k + 1)) (ξ.pullback φ) (G.stab + 1),
        IsBoundaryRestriction (M := M) (φ := φ) (ψ := G.map.comp κc) G' f n E' ∧
          E.StablyHomotopic E' := by
    intro M f i μ n r hfi hgi hμc hnc hfs hfinj hμ hn φ hφ E hE
    obtain rfl : i = κ ∘ f := funext fun x => (hfi x).symm
    let m : (x : M) → TangentSpace I (κ (f x)) := fun x => mfderiv I I κ (f x) (n x)
    have hmc : Continuous fun x => (⟨κ (f x), m x⟩ : TangentBundle I c.total) :=
      (hκs.continuous_tangentMap (by simp)).comp hnc
    have hchain : ∀ x (v : TangentSpace (manifoldModel (2 * k + 1)) x),
        mfderiv (manifoldModel (2 * k + 1)) I (κ ∘ f) x v =
          mfderiv I I κ (f x) (mfderiv (manifoldModel (2 * k + 1)) I f x v) := fun x v =>
      mfderiv_comp_apply x (hκs.mdifferentiableAt (by simp)) (hfs.mdifferentiableAt (by simp)) v
    have hinj : ∀ x, Injective (mfderiv (manifoldModel (2 * k + 1)) I (κ ∘ f) x) := by
      intro x v v' e
      rw [hchain, hchain] at e
      exact hfinj x (hκd (f x) e)
    obtain ⟨E', hE', hEE⟩ := exists_restriction_of_pos (φ := φ) (ψ := G.map) G.framing (κ ∘ f)
      (hκs.comp hfs) hφ hinj g g.contMDiff hgi μ m hμc hmc hμ
      (fun x => by
        have e := hdh (f x) (n x)
        exact lt_of_lt_of_eq (hn x) e) hE
    refine ⟨E', fun x v w c₀ => ?_, hEE⟩
    have harg : mfderiv I I κ (f x) (mfderiv (manifoldModel (2 * k + 1)) I f x v +
        c₀ (Fin.last G.stab) • n x) =
          (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
              mfderiv (manifoldModel (2 * k + 1)) I (κ ∘ f) x v) +
            c₀ (Fin.last G.stab) •
              (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from m x) := by
      rw [map_add, map_smul, hchain]
      rfl
    have hgoal := hE' x v w c₀
    dsimp only at hgoal ⊢
    change E'.toFun x (v, w, c₀) =
      ((G.framing.toFun (κ (f x)) (mfderiv I I κ (f x)
        (mfderiv (manifoldModel (2 * k + 1)) I f x v + c₀ (Fin.last G.stab) • n x), w,
          fun i => c₀ i.castSucc)).1.1,
        (G.framing.toFun (κ (f x)) (mfderiv I I κ (f x)
          (mfderiv (manifoldModel (2 * k + 1)) I f x v + c₀ (Fin.last G.stab) • n x), w,
            fun i => c₀ i.castSucc)).2.1,
        Fin.snoc (α := fun _ => ℝ) (G.framing.toFun (κ (f x)) (mfderiv I I κ (f x)
          (mfderiv (manifoldModel (2 * k + 1)) I f x v + c₀ (Fin.last G.stab) • n x), w,
            fun i => c₀ i.castSucc)).2.2
          ((G.framing.toFun (κ (f x)) (mfderiv I I κ (f x)
            (mfderiv (manifoldModel (2 * k + 1)) I f x v + c₀ (Fin.last G.stab) • n x), w,
              fun i => c₀ i.castSucc)).1.2 0))
    rw [harg]
    exact hgoal
  have hlow := c'.lower_isSmoothEmbedding
  have hup := c'.upper_isSmoothEmbedding
  have hlinj : ∀ x, Injective (mfderiv (manifoldModel (2 * k + 1)) I c'.lower x) := fun x =>
    hlow.isImmersion.mfderiv_injective (by simp) x
  have huinj : ∀ x, Injective (mfderiv (manifoldModel (2 * k + 1)) I c'.upper x) := fun x =>
    hup.isImmersion.mfderiv_injective (by simp) x
  have hcrit : ∀ y (ρ : TangentSpace I (κ y)), (0 : ℝ) < mfderiv I 𝓘(ℝ) g (κ y) ρ →
      mfderiv I 𝓘(ℝ) h y ≠ 0 := by
    intro y ρ hρ h0
    set D : ((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        ((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) := mfderiv I I κ y with hD
    have hDs : Surjective D :=
      (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 (hκd y)
    obtain ⟨v, hv⟩ := hDs ρ
    have h₁ := hdh y v
    rw [h0] at h₁
    have h₂ : mfderiv I I κ y v = ρ := hv
    rw [h₂] at h₁
    exact hρ.ne h₁
  have hl : ∀ x, h (c'.lower x) = a := fun x => by
    change g (κ (c'.lower x)) = a
    rw [hκl, hlev]
  have hu : ∀ x, h (c'.upper x) = b := fun x => by
    change g (κ (c'.upper x)) = b
    rw [hκu, hlev']
  obtain ⟨n, hn⟩ := exists_isInwardNormal_lower τ
  obtain ⟨e0, he0, he0s, de0i, -⟩ := exists_traceCollar τ
  obtain ⟨N, hNc, hNcone, hNr, -⟩ := exists_traceUpperNormal τ he0 he0s de0i
  have hnpos : ∀ x, (0 : ℝ) < mfderiv I 𝓘(ℝ) h (c'.lower x) (n x) := by
    intro x
    have hd : MDifferentiableAt I 𝓘(ℝ) h (c'.lower x) := hhs.mdifferentiableAt (by simp)
    have hcr : mfderiv I 𝓘(ℝ) h (c'.lower x) ≠ 0 := by
      have e := hκl x
      have hp : (0 : ℝ) < mfderiv I 𝓘(ℝ) g (κ (c'.lower x))
          (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ν x) := by
        rw [e]
        exact hpos x
      exact hcrit _ _ hp
    have hne := mfderiv_ne_zero_of_notMem_range (a := a) hd
      (hlow.contMDiff.mdifferentiableAt (by simp)) (hlinj x) hl hcr (hn.notMem_range x)
    have hmin : IsLocalMinOn (h ∘ (extChartAt I (c'.lower x)).symm) (range I)
        (extChartAt I (c'.lower x) (c'.lower x)) := by
      refine Filter.Eventually.of_forall fun z => ?_
      change h ((extChartAt I (c'.lower x)).symm (extChartAt I (c'.lower x) (c'.lower x))) ≤
        h ((extChartAt I (c'.lower x)).symm z)
      rw [extChartAt_to_inv, hl]
      exact (hκI _).1
    exact lt_of_le_of_ne (hmin.hasFDerivWithinAt_nonneg hd.hasMFDerivAt.2 (hn.mem_cone x))
      hne.symm
  have hN : IsInwardNormal (manifoldModel (2 * k + 1)) I c'.upper N :=
    ⟨hNc, hNcone, fun y ⟨v, hv⟩ => hNr y v hv⟩
  have hNneg : ∀ x, (0 : ℝ) < mfderiv I 𝓘(ℝ) h (c'.upper x)
      (-(show TangentSpace I (c'.upper x) from N x)) := by
    intro x
    have hd : MDifferentiableAt I 𝓘(ℝ) h (c'.upper x) := hhs.mdifferentiableAt (by simp)
    have hcr : mfderiv I 𝓘(ℝ) h (c'.upper x) ≠ 0 := by
      have e := hκu x
      have hp : (0 : ℝ) < mfderiv I 𝓘(ℝ) g (κ (c'.upper x))
          (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ν' x) := by
        rw [e]
        exact hpos' x
      exact hcrit _ _ hp
    have hne := mfderiv_ne_zero_of_notMem_range (a := b) hd
      (hup.contMDiff.mdifferentiableAt (by simp)) (huinj x) hu hcr (hN.notMem_range x)
    have hmax : IsLocalMaxOn (h ∘ (extChartAt I (c'.upper x)).symm) (range I)
        (extChartAt I (c'.upper x) (c'.upper x)) := by
      refine Filter.Eventually.of_forall fun z => ?_
      change h ((extChartAt I (c'.upper x)).symm z) ≤
        h ((extChartAt I (c'.upper x)).symm (extChartAt I (c'.upper x) (c'.upper x)))
      rw [extChartAt_to_inv, hu]
      exact (hκI _).2
    have hle := hmax.hasFDerivWithinAt_nonpos hd.hasMFDerivAt.2 (hN.mem_cone x)
    have hlt : (show ℝ from mfderiv I 𝓘(ℝ) h (c'.upper x) (N x)) < 0 :=
      lt_of_le_of_ne hle hne
    rw [map_neg]
    exact neg_pos.2 hlt
  have hNnc : Continuous fun x => (⟨c'.upper x,
      -(show TangentSpace I (c'.upper x) from N x)⟩ : TangentBundle I c'.total) := by
    have h := continuous_smul_tangent (J := I) hNc (continuous_const (y := (-1 : ℝ)))
    refine h.congr fun x => ?_
    exact congrArg (Bundle.TotalSpace.mk (c'.upper x)) (neg_one_smul ℝ _)
  have hrl : ∃ E : StableFraming (manifoldModel (2 * k + 1)) (ξ.pullback R.map) (G.stab + 1),
      IsBoundaryRestriction (φ := R.map) (ψ := G.map.comp κc) G' c'.lower n E ∧
        R.framing.StablyHomotopic E := by
    obtain ⟨E, hE, hFE⟩ := key R.manifold c'.lower j ν n a hκl hlev hνc hn.continuous
      hlow.contMDiff hlinj hpos hnpos R.map (fun x => (hmap x).symm) F hF
    exact ⟨E, hE, hRF.trans hFE⟩
  have hru : ∃ E : StableFraming (manifoldModel (2 * k + 1)) (ξ.pullback R'.map) (G.stab + 1),
      IsBoundaryRestriction (φ := R'.map) (ψ := G.map.comp κc) G' c'.upper
        (fun x => -(show TangentSpace I (c'.upper x) from N x)) E ∧
        R'.framing.StablyHomotopic E := by
    obtain ⟨E, hE, hFE⟩ := key R'.manifold c'.upper j' ν' _ b hκu hlev' hνc' hNnc
      hup.contMDiff huinj hpos' hNneg R'.map (fun x => (hmap' x).symm) F' hF'
    exact ⟨E, hE, hRF'.trans hFE⟩
  refine ⟨T, s, B', c', τ, ⟨{
    map := G.map.comp κc
    map_lower := fun x => by
      change G.map (κ (c'.lower x)) = R.map x
      rw [hκl, hmap]
    map_upper := fun x => by
      change G.map (κ (c'.upper x)) = R'.map x
      rw [hκu, hmap']
    map_side := fun b' t => by
      obtain ⟨γ, s₁, s₂, h₁, h₂⟩ := hκside b' t
      change G.map (κ (c'.side (b', t))) = R.map (c'.boundary₀ b')
      rw [h₁, G.map_side, hmap, ← hκl, ← c'.side_zero, h₂, G.map_side]
    stab := G.stab
    framing := G'
    inward := n
    isInwardNormal_inward := hn
    restrict_lower := hrl
    inward' := N
    isInwardNormal_inward' := hN
    restrict_upper := hru }⟩⟩

end Levels

end Novikov.WallSurgery.Odd
