module

public import Novikov.HomotopySphere.Framed.Cobordant.Normal
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.Framed

section Frames

variable {X : Type*} [TopologicalSpace X] {E E' F F' : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

theorem HasFrame.conj {P : X → E →L[ℝ] E} {P' : X → E' →L[ℝ] E'} (g : E ≃L[ℝ] E')
    (h : F' ≃L[ℝ] F) (hg : ∀ x v, P' x (g v) = g (P x v)) (hA : HasFrame F P) :
    HasFrame F' P' := by
  obtain ⟨A, hA⟩ := hA
  refine ⟨fun x => (g : E →L[ℝ] E').comp ((A x).comp (h : F' →L[ℝ] F)),
    continuous_const.clm_comp (hA.continuous.clm_comp continuous_const),
    fun x => g.injective.comp ((hA.injective x).comp h.injective), fun x => ?_⟩
  change range (g ∘ A x ∘ h) = range (P' x)
  have e : P' x = g ∘ P x ∘ g.symm := funext fun v => by
    conv_lhs => rw [← g.apply_symm_apply v]
    exact hg x _
  rw [range_comp, h.surjective.range_comp, hA.range_eq x, e, range_comp,
    g.symm.surjective.range_comp]

end Frames

section Peel

variable {EM H : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace H] (J : ModelWithCorners ℝ EM H) {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold J ∞ X] [T2Space X] [CompactSpace X]

include J in
theorem hasFrame_of_hasFrame_prod_euclidean {k : ℕ} (hk : finrank ℝ EM < k) (m : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (P : X → E →L[ℝ] E), (∀ x, P x * P x = P x) →
      HasFrame (EuclideanSpace ℝ (Fin (k + m))) (fun x => (P x).prodMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) →
      HasFrame (EuclideanSpace ℝ (Fin k)) P := by
  induction m with
  | zero =>
    intro E _ _ _ P _ h
    exact HasFrame.conj (ContinuousLinearEquiv.prodUnique ℝ E (EuclideanSpace ℝ (Fin 0)))
      (ContinuousLinearEquiv.refl ℝ _) (fun _ _ => rfl) h
  | succ m ih =>
    intro E _ _ _ P hP h
    refine ih P hP ?_
    refine hasFrame_of_hasFrame_prod (J := J) (fun x => ?_) (by omega : finrank ℝ EM < k + m) ?_
    · exact ContinuousLinearMap.ext fun v => Prod.ext (DFunLike.congr_fun (hP x) v.1) rfl
    let e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin m) × ℝ :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    let g : (E × EuclideanSpace ℝ (Fin (m + 1))) ≃L[ℝ] (E × EuclideanSpace ℝ (Fin m)) × ℝ :=
      ((ContinuousLinearEquiv.refl ℝ E).prodCongr e).trans
        (ContinuousLinearEquiv.prodAssoc ℝ E (EuclideanSpace ℝ (Fin m)) ℝ).symm
    exact HasFrame.conj g
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (k + m + 1)))) (fun _ _ => rfl) h

end Peel

section Normal

variable {EM H : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace H] (J : ModelWithCorners ℝ EM H) {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold J ∞ X] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def coordinates (EM : Type*) [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] : EuclideanSpace ℝ (Fin (finrank ℝ EM)) ≃L[ℝ] EM :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin

def derivativeMap (j : X → F) (x : X) : EuclideanSpace ℝ (Fin (finrank ℝ EM)) →L[ℝ] F :=
  ContinuousLinearMap.comp (show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x)
    (coordinates EM : EuclideanSpace ℝ (Fin (finrank ℝ EM)) →L[ℝ] EM)

def tangentPart (j : X → F) (x : X) : F →L[ℝ] EM :=
  (coordinates EM : EuclideanSpace ℝ (Fin (finrank ℝ EM)) →L[ℝ] EM).comp
    (leftInverseMap (derivativeMap J j x))

def normalProjection (j : X → F) (x : X) : F →L[ℝ] F :=
  ContinuousLinearMap.id ℝ F - (derivativeMap J j x).comp (leftInverseMap (derivativeMap J j x))

variable {j : X → F} (hj : ContMDiff J 𝓘(ℝ, F) ∞ j)
  (hi : ∀ x (v : TangentSpace J x), mfderiv J 𝓘(ℝ, F) j x v = 0 → v = 0)

omit [IsManifold J ∞ X] [FiniteDimensional ℝ F] in
include hi in
theorem injective_derivativeMap (x : X) : Injective (derivativeMap J j x) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  exact (coordinates EM).injective ((hi x _ hv).trans (map_zero (coordinates EM)).symm)

omit [IsManifold J ∞ X] in
theorem mfderiv_tangentPart (x : X) (w : F) :
    (show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x) (tangentPart J j x w) =
      w - normalProjection J j x w :=
  (sub_sub_cancel w _).symm

omit [IsManifold J ∞ X] in
include hi in
theorem tangentPart_mfderiv (x : X) (v : EM) :
    tangentPart J j x ((show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x) v) = v := by
  have h : derivativeMap J j x ((coordinates EM).symm v) =
      (show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x) v :=
    congrArg _ ((coordinates EM).apply_symm_apply v)
  change coordinates EM (leftInverseMap (derivativeMap J j x) _) = v
  rw [← h, leftInverseMap_apply_self (injective_derivativeMap J hi x),
    ContinuousLinearEquiv.apply_symm_apply]

omit [IsManifold J ∞ X] in
include hi in
theorem normalProjection_mfderiv (x : X) (v : EM) :
    normalProjection J j x ((show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x) v) = 0 := by
  have h := mfderiv_tangentPart J (j := j) x ((show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x) v)
  rw [tangentPart_mfderiv J hi] at h
  exact sub_eq_self.mp h.symm

omit [IsManifold J ∞ X] in
include hi in
theorem normalProjection_idem (x : X) :
    normalProjection J j x * normalProjection J j x = normalProjection J j x := by
  refine ContinuousLinearMap.ext fun w => ?_
  change normalProjection J j x (normalProjection J j x w) = normalProjection J j x w
  have h : normalProjection J j x w =
      w - (show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x) (tangentPart J j x w) := by
    rw [mfderiv_tangentPart, sub_sub_cancel]
  conv_lhs => arg 2; rw [h]
  rw [map_sub, normalProjection_mfderiv J hi, sub_zero]

include hj hi in
theorem exists_local_tangentPart (x₀ : X) :
    ∃ Q : X → F →L[ℝ] EM, ContinuousAt Q x₀ ∧
      (∀ᶠ x in 𝓝 x₀, x ∈ (trivializationAt EM (TangentSpace J) x₀).baseSet ∧
        (trivializationAt EM (TangentSpace J) x₀).symm x (Q x 0) = 0 ∧
        ∀ w, (trivializationAt EM (TangentSpace J) x₀).symm x (Q x w) = tangentPart J j x w) ∧
      ContinuousAt (normalProjection J j) x₀ := by
  set e := trivializationAt EM (TangentSpace J) x₀ with he
  set D : X → EM →L[ℝ] F := inTangentCoordinates J 𝓘(ℝ, F) id j (mfderiv J 𝓘(ℝ, F) j) x₀ with hD
  have hDc : ContinuousAt D x₀ :=
    (ContMDiffAt.mfderiv_const (m := 0) (hj x₀) (mod_cast le_top)).continuousAt
  have hbase : ∀ᶠ x in 𝓝 x₀, x ∈ e.baseSet :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt EM (TangentSpace J) x₀)
  have hchart : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt H x₀).source :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  have hfac : ∀ᶠ x in 𝓝 x₀, x ∈ e.baseSet ∧
      ∀ v : EM, D x v = (show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x) (e.symmL ℝ x v) := by
    filter_upwards [hbase, hchart] with x hx hx'
    refine ⟨hx, fun v => ?_⟩
    have h := inTangentCoordinates_eq (I := J) (I' := 𝓘(ℝ, F)) id j (mfderiv J 𝓘(ℝ, F) j)
      (x₀ := x₀) (x := x) hx' (by simp)
    have h2 : e.symmL ℝ x = (tangentBundleCore J X).coordChange (achart H x₀) (achart H x) x :=
      TangentBundle.symmL_trivializationAt_eq_core hx'
    rw [hD, h2]
    refine (DFunLike.congr_fun h v).trans ?_
    exact (tangentBundleCore 𝓘(ℝ, F) F).coordChange_self (achart F (j x)) (j x)
      (mem_univ _) _
  set Dc : X → EuclideanSpace ℝ (Fin (finrank ℝ EM)) →L[ℝ] F := fun x =>
    (D x).comp (coordinates EM : EuclideanSpace ℝ (Fin (finrank ℝ EM)) →L[ℝ] EM) with hDc'
  have hDcc : ContinuousAt Dc x₀ := hDc.clm_comp continuousAt_const
  have hinj : ∀ᶠ x in 𝓝 x₀, Injective (Dc x) := by
    filter_upwards [hfac] with x hx a b hab
    change D x (coordinates EM a) = D x (coordinates EM b) at hab
    rw [hx.2, hx.2] at hab
    have h1 : Injective (show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x) :=
      (injective_iff_map_eq_zero _).mpr fun v hv => hi x v hv
    have h2 := congrArg (e.continuousLinearMapAt ℝ x) (h1 hab)
    rw [e.continuousLinearMapAt_symmL hx.1, e.continuousLinearMapAt_symmL hx.1] at h2
    exact (coordinates EM).injective h2
  have hLc : ContinuousAt (fun x => leftInverseMap (Dc x)) x₀ :=
    continuousAt_leftInverseMap hDcc hinj.self_of_nhds
  set Q : X → F →L[ℝ] EM := fun x =>
    (coordinates EM : EuclideanSpace ℝ (Fin (finrank ℝ EM)) →L[ℝ] EM).comp
      (leftInverseMap (Dc x)) with hQ
  have key : ∀ᶠ x in 𝓝 x₀, x ∈ e.baseSet ∧
      (∀ w, e.symmL ℝ x (Q x w) = tangentPart J j x w) ∧
      normalProjection J j x = ContinuousLinearMap.id ℝ F - (Dc x).comp (leftInverseMap (Dc x)) := by
    filter_upwards [hfac, hinj] with x hx hx'
    have hsymm : ∀ v, e.symmL ℝ x (e.continuousLinearMapAt ℝ x v) = v := fun v =>
      e.symmL_continuousLinearMapAt hx.1 v
    have hrange : LinearMap.range (derivativeMap J j x).toLinearMap =
        LinearMap.range (Dc x).toLinearMap := by
      apply le_antisymm
      · rintro _ ⟨a, rfl⟩
        refine ⟨(coordinates EM).symm (e.continuousLinearMapAt ℝ x (coordinates EM a)), ?_⟩
        refine (congrArg (D x) ((coordinates EM).apply_symm_apply _)).trans ?_
        exact (hx.2 _).trans (congrArg _ (hsymm _))
      · rintro _ ⟨a, rfl⟩
        refine ⟨(coordinates EM).symm (e.symmL ℝ x (coordinates EM a)), ?_⟩
        exact (congrArg (show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x)
          ((coordinates EM).apply_symm_apply _)).trans (hx.2 _).symm
    have hproj : (derivativeMap J j x).comp (leftInverseMap (derivativeMap J j x)) =
        (Dc x).comp (leftInverseMap (Dc x)) := by
      rw [← starProjection_range_eq (injective_derivativeMap J hi x),
        ← starProjection_range_eq hx']
      simp only [hrange]
    refine ⟨hx.1, fun w => ?_, ?_⟩
    · have h1 : Injective (show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x) :=
        (injective_iff_map_eq_zero _).mpr fun v hv => hi x v hv
      refine h1 ?_
      rw [← hx.2]
      exact (DFunLike.congr_fun hproj w).symm
    · unfold normalProjection
      rw [hproj]
  refine ⟨Q, continuousAt_const.clm_comp hLc, ?_, ?_⟩
  · filter_upwards [key] with x hx
    have h : ∀ w, e.symm x (Q x w) = tangentPart J j x w := fun w =>
      (e.symmL_apply hx.1 _).symm.trans (hx.2.1 w)
    exact ⟨hx.1, (h 0).trans (map_zero _), h⟩
  · refine ((continuousAt_const (y := ContinuousLinearMap.id ℝ F)).sub (hDcc.clm_comp hLc)).congr ?_
    filter_upwards [key] with x hx
    exact hx.2.2.symm

include hj hi in
theorem continuous_normalProjection : Continuous (normalProjection J j) :=
  continuous_iff_continuousAt.mpr fun x =>
    let ⟨_, _, _, h⟩ := exists_local_tangentPart J hj hi x
    h

include hj hi in
theorem continuous_tangentPart :
    Continuous fun p : X × F => (⟨p.1, tangentPart J j p.1 p.2⟩ : TangentBundle J X) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨Q, hQc, hQ, -⟩ := exists_local_tangentPart J hj hi p.1
  set e := trivializationAt EM (TangentSpace J) p.1 with he
  have hev : ∀ᶠ q : X × F in 𝓝 p, (⟨q.1, tangentPart J j q.1 q.2⟩ : TangentBundle J X) =
      e.toOpenPartialHomeomorph.symm (q.1, Q q.1 q.2) := by
    filter_upwards [(continuous_fst.tendsto p).eventually hQ] with q hq
    rw [← e.mk_symm hq.1, hq.2.2]
  refine ContinuousAt.congr ?_ (hev.mono fun _ h => h.symm)
  have hpair : ContinuousAt (fun q : X × F => (q.1, Q q.1 q.2)) p :=
    continuousAt_fst.prodMk ((hQc.comp continuousAt_fst).clm_apply continuousAt_snd)
  refine ContinuousAt.comp (g := e.toOpenPartialHomeomorph.symm) ?_ hpair
  refine e.toOpenPartialHomeomorph.continuousAt_symm ?_
  rw [e.target_eq]
  exact ⟨mem_baseSet_trivializationAt EM (TangentSpace J) p.1, mem_univ _⟩

include hj hi in
theorem hasFrame_normalProjection [T2Space X] [CompactSpace X] {k : ℕ}
    (hk : finrank ℝ EM < k) (hF : finrank ℝ F = finrank ℝ EM + k)
    (Φ : TangentBundle J X × ℝ ≃ₜ X × (EM × ℝ)) (hΦ : ∀ v, (Φ v).1 = v.1.proj)
    (hΦl : ∀ x : X, IsLinearMap ℝ fun v : EM × ℝ => (Φ (⟨x, v.1⟩, v.2)).2) :
    HasFrame (EuclideanSpace ℝ (Fin k)) (normalProjection J j) := by
  let φ : X → (EM × ℝ) →ₗ[ℝ] EM × ℝ := fun x => IsLinearMap.mk' _ (hΦl x)
  have hφΦ : ∀ x (v : EM × ℝ), Φ (⟨x, v.1⟩, v.2) = (x, φ x v) := fun x v =>
    Prod.ext (hΦ (⟨x, v.1⟩, v.2)) rfl
  have hφinj : ∀ x, Injective (φ x) := by
    intro x v w h
    have h' : Φ (⟨x, v.1⟩, v.2) = Φ (⟨x, w.1⟩, w.2) := by rw [hφΦ, hφΦ, h]
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Φ.injective h')
    exact Prod.ext (congrArg (fun z : TangentBundle J X => (show EM from z.2)) h1) h2
  have hφsurj : ∀ x, Surjective (φ x) := fun x =>
    LinearMap.injective_iff_surjective.mp (hφinj x)
  set A : X → (F × ℝ) →L[ℝ] F × (EM × ℝ) := fun x =>
    ((normalProjection J j x).comp (ContinuousLinearMap.fst ℝ F ℝ)).prod
      ((φ x).toContinuousLinearMap.comp ((tangentPart J j x).prodMap
        (ContinuousLinearMap.id ℝ ℝ))) with hA
  have hAc : Continuous A := by
    refine continuous_clm_apply.mpr fun v => ?_
    refine ((continuous_normalProjection J hj hi).clm_apply continuous_const).prodMk ?_
    have h : Continuous fun x : X => (Φ (⟨x, tangentPart J j x v.1⟩, v.2)).2 :=
      continuous_snd.comp (Φ.continuous.comp
        (((continuous_tangentPart J hj hi).comp
          (continuous_id.prodMk continuous_const)).prodMk continuous_const))
    exact h
  have hfr : HasFrame (F × ℝ) fun x => (normalProjection J j x).prodMap
      (ContinuousLinearMap.id ℝ (EM × ℝ)) := by
    refine ⟨A, hAc, fun x => ?_, fun x => ?_⟩
    · refine (injective_iff_map_eq_zero (A x)).mpr fun v hv => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj hv
      have h3 := (injective_iff_map_eq_zero (φ x)).mp (hφinj x) _ h2
      obtain ⟨h4, h5⟩ := Prod.mk.inj h3
      have h6 := mfderiv_tangentPart J (j := j) x v.1
      change tangentPart J j x v.1 = 0 at h4
      change normalProjection J j x v.1 = 0 at h1
      rw [h4, map_zero, h1, sub_zero] at h6
      exact Prod.ext h6.symm h5
    · apply Subset.antisymm
      · rintro _ ⟨v, rfl⟩
        refine ⟨(normalProjection J j x v.1, (A x v).2), Prod.ext ?_ rfl⟩
        exact DFunLike.congr_fun (normalProjection_idem J hi x) v.1
      · rintro _ ⟨y, rfl⟩
        obtain ⟨u, hu⟩ := hφsurj x y.2
        set w : F := normalProjection J j x y.1 +
          (show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x) u.1 with hw
        have hP : normalProjection J j x w = normalProjection J j x y.1 := by
          rw [hw, map_add, normalProjection_mfderiv J hi, add_zero]
          exact DFunLike.congr_fun (normalProjection_idem J hi x) y.1
        have hT : tangentPart J j x w = u.1 := by
          have h := mfderiv_tangentPart J (j := j) x w
          rw [hP, hw, add_sub_cancel_left] at h
          have h1 := congrArg (tangentPart J j x) h
          rwa [tangentPart_mfderiv J hi, tangentPart_mfderiv J hi] at h1
        refine ⟨(w, u.2), Prod.ext hP ?_⟩
        change φ x (tangentPart J j x w, u.2) = y.2
        rw [hT, ← hu]
  set d := finrank ℝ EM with hd
  let g : (EM × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hd])
  let h : EuclideanSpace ℝ (Fin (k + (d + 1))) ≃L[ℝ] F × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, finrank_prod, finrank_self, hF]
      omega)
  refine hasFrame_of_hasFrame_prod_euclidean J hk (d + 1) _ (normalProjection_idem J hi) ?_
  exact HasFrame.conj ((ContinuousLinearEquiv.refl ℝ F).prodCongr g) h (fun _ _ => rfl) hfr

end Normal

end Novikov.HomotopySphere.Framed
