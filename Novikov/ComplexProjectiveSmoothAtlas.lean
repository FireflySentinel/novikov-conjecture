module

public import Novikov.ComplexProjectivePositiveOrientation
public import NovikovDefinitions.SmoothHirzebruchClass
public import Novikov.FundamentalClass

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace Novikov

theorem contDiff_complexAffineRealHomeomorph (n : ℕ) : ContDiff ℝ ∞ (complexAffineRealHomeomorph n) := by
  refine contDiff_pi.mpr fun i => ?_
  change ContDiff ℝ ∞ (fun v : Fin n→ℂ => Sum.elim (fun k => (v k).re) (fun k => (v k).im) (finSumFinEquiv.symm i))
  cases finSumFinEquiv.symm i with
  | inl k => exact Complex.reCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin n => ℂ) k)
  | inr k => exact Complex.imCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin n => ℂ) k)

theorem contDiff_complexAffineRealHomeomorph_symm (n : ℕ) : ContDiff ℝ ∞ (complexAffineRealHomeomorph n).symm := by
  refine contDiff_pi.mpr fun i => ?_
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_apply ℝ (fun _ : Fin (n+n) => ℝ) (finSumFinEquiv (Sum.inl i))).prodMk (contDiff_apply ℝ (fun _ : Fin (n+n) => ℝ) (finSumFinEquiv (Sum.inr i))))

theorem contDiff_complexProjectiveAffineRawVector {n : ℕ} (i k : Fin (n+1)) :
    ContDiff ℝ ∞ (fun z : Fin n→ℂ => complexProjectiveAffineRawVector i z k) := by
  refine Fin.succAboveCases i ?_ (fun a => ?_) k
  · simp only [complexProjectiveAffineRawVector_same]
    exact contDiff_const
  · simp only [complexProjectiveAffineRawVector_other]
    exact contDiff_apply ℝ (fun _ : Fin n => ℂ) a

theorem complexProjectiveOpenChart_transition {n : ℕ} (i j : Fin (n+1)) (p : ComplexProjectiveSpace (n+1))
    (hi : p∈complexProjectiveChartDomain (n+1) i) (hj : p∈complexProjectiveChartDomain (n+1) j) :
    let z := complexProjectiveOpenChart i p
    complexProjectiveAffineRawVector i z j≠0 ∧
      complexProjectiveOpenChart j p=fun k => complexProjectiveAffineRawVector i z (j.succAbove k) /
        complexProjectiveAffineRawVector i z j := by
  intro z
  have hsource (a : Fin (n+1)) (ha : p∈complexProjectiveChartDomain (n+1) a) :
      p∈(complexProjectiveOpenChart a).source := by rwa [complexProjectiveOpenChart_source]
  have hp : (complexProjectiveAffineInverse i z).val=p := (complexProjectiveOpenChart i).left_inv (hsource i hi)
  have hv : complexProjectiveProjection (n+1) (complexProjectiveAffineUnitVector i z)=p := hp
  have hr : (complexProjectiveAffineRadius z:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (complexProjectiveAffineRadius_pos z).ne'
  have hz : complexProjectiveAffineRawVector i z j≠0 := by
    intro h
    have hj' : 0<(p.val j j).re := hj
    rw [←hv] at hj'
    change 0<(complexLineProjectionMatrix (complexProjectiveAffineUnitVector i z) j j).re at hj'
    rw [complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.normSq_pos] at hj'
    refine hj' ?_
    change complexProjectiveAffineRawVector i z j/(complexProjectiveAffineRadius z:ℂ)=0
    rw [h,zero_div]
  refine ⟨hz,funext fun k => ?_⟩
  have h : complexProjectiveOpenChart j p=complexProjectiveAffineCoordinates j ⟨p,hj⟩ := by
    let U : TopologicalSpace.Opens (ComplexProjectiveSpace (n+1)) :=
      ⟨complexProjectiveChartDomain (n+1) j,complexProjectiveChartDomain_open (n+1) j⟩
    exact congrArg (complexProjectiveAffineCoordinates j)
      ((U.openPartialHomeomorphSubtypeCoe ⟨complexProjectiveAffineInverse j 0⟩).left_inv
        (x := ⟨p,hj⟩) (Set.mem_univ _))
  rw [h,complexProjectiveAffineCoordinates_eq j _ (complexProjectiveAffineUnitVector i z) hv k]
  exact div_div_div_cancel_right₀ hr _ _

theorem orientedComplexProjectiveSpace_chart (n : ℕ) :
    letI := (orientedComplexProjectiveSpace n).charts
    ∀ e ∈ atlas (Fin (n+1+(n+1))→ℝ) (orientedComplexProjectiveSpace n).space,
      ∃ i : Fin (n+2), (∀ p∈e.source, p∈complexProjectiveChartDomain (n+2) i) ∧
        ∀ p∈e.source, e p=complexAffineRealHomeomorph (n+1) (complexProjectiveOpenChart i p) := by
  let := (orientedComplexProjectiveSpace n).charts
  intro e he
  obtain ⟨c₁,⟨i,rfl⟩,c₂,⟨q,rfl⟩,rfl⟩ := he
  refine ⟨i,fun p hp => ?_,fun p hp => ?_⟩
  · rw [←complexProjectiveOpenChart_source]
    exact hp.1
  · let f := (complexAffineRealHomeomorph (n+1)).symm
    have h := f.isLocalHomeomorph.apply_localInverseAt_of_mem hp.2.1
    exact f.injective (h.trans ((complexAffineRealHomeomorph (n+1)).symm_apply_apply _).symm)

theorem orientedComplexProjectiveSpace_smooth (n : ℕ) :
    PontryaginDef.IsSmoothAtlas (orientedComplexProjectiveSpace n) := by
  let := (orientedComplexProjectiveSpace n).charts
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨i,hi,hie⟩ := orientedComplexProjectiveSpace_chart n e he
  obtain ⟨j,hj,hje⟩ := orientedComplexProjectiveSpace_chart n e' he'
  let A := complexAffineRealHomeomorph (n+1)
  let R := fun (u : Fin (n+1+(n+1))→ℝ) (k : Fin (n+2)) => complexProjectiveAffineRawVector i (A.symm u) k
  have hR (k : Fin (n+2)) : ContDiff ℝ ∞ (fun u => R u k) :=
    (contDiff_complexProjectiveAffineRawVector i k).comp (contDiff_complexAffineRealHomeomorph_symm (n+1))
  have hT : ContDiffOn ℝ ∞ (fun u => A (fun k => R u (j.succAbove k)*(R u j)⁻¹)) {u | R u j≠0} :=
    (contDiff_complexAffineRealHomeomorph (n+1)).comp_contDiffOn (contDiffOn_pi.mpr fun k =>
      (hR (j.succAbove k)).contDiffOn.mul ((hR j).contDiffOn.inv fun _ h => h))
  have h (u : Fin (n+1+(n+1))→ℝ) (hu : u∈(e.symm.trans e').source) :
      R u j≠0 ∧ e' (e.symm u)=A (fun k => R u (j.succAbove k)*(R u j)⁻¹) := by
    have hp : e.symm u∈e.source := e.map_target hu.1
    have hp' : e.symm u∈e'.source := hu.2
    have hz : complexProjectiveOpenChart i (e.symm u)=A.symm u := by
      apply A.injective
      rw [A.apply_symm_apply,←hie _ hp]
      exact e.right_inv hu.1
    have ht := complexProjectiveOpenChart_transition i j (e.symm u) (hi _ hp) (hj _ hp')
    simp only [hz] at ht
    refine ⟨ht.1,(hje _ hp').trans (congrArg A ?_)⟩
    exact ht.2.trans (funext fun k => div_eq_mul_inv _ _)
  change ContDiffOn ℝ ∞ (fun u => e' (e.symm u)) _
  refine (hT.mono fun u hu => ?_).congr fun u hu => ?_
  · exact (h u hu.1).1
  · exact (h u hu.1).2

theorem positivelyOrientedComplexProjective_smooth (k : ℕ) :
    PontryaginDef.IsSmoothAtlas (positivelyOrientedComplexProjective k) := by
  have hcast : ∀ {d e : ℕ} (h : d=e) (M : ClosedOrientedManifold.{0} d), PontryaginDef.IsSmoothAtlas M →
      PontryaginDef.IsSmoothAtlas (h ▸ M : ClosedOrientedManifold.{0} e) := by
    intro d e h M hM
    subst h
    exact hM
  have hc : PontryaginDef.IsSmoothAtlas (complexProjectiveForSignature k) :=
    hcast _ _ (orientedComplexProjectiveSpace_smooth (2*k+1))
  unfold positivelyOrientedComplexProjective
  split_ifs
  · exact hc
  · exact hc

theorem contDiffOn_atlasTransition {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d→ℝ) M]
    [IsManifold (modelWithCornersSelf ℝ (Fin d→ℝ)) ∞ M] {e e' : OpenPartialHomeomorph M (Fin d→ℝ)}
    (he : e∈atlas (Fin d→ℝ) M) (he' : e'∈atlas (Fin d→ℝ) M) :
    ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source := by
  have h := (HasGroupoid.compatible (G := contDiffGroupoid ∞ (modelWithCornersSelf ℝ (Fin d→ℝ))) he he').1
  simpa [contDiffPregroupoid] using h

theorem fderiv_atlasTransition_det_ne_zero {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d→ℝ) M]
    [IsManifold (modelWithCornersSelf ℝ (Fin d→ℝ)) ∞ M] {e e' : OpenPartialHomeomorph M (Fin d→ℝ)}
    (he : e∈atlas (Fin d→ℝ) M) (he' : e'∈atlas (Fin d→ℝ) M) {z : Fin d→ℝ} (hz : z∈(e.symm.trans e').source) :
    (fderiv ℝ (e.symm.trans e') z).det≠0 := by
  let T := e.symm.trans e'
  have hT : DifferentiableAt ℝ T z :=
    ((contDiffOn_atlasTransition he he').differentiableOn (by simp)).differentiableAt (T.open_source.mem_nhds hz)
  have hS : DifferentiableAt ℝ T.symm (T z) :=
    ((contDiffOn_atlasTransition he' he).differentiableOn (by simp)).differentiableAt
      (T.open_target.mem_nhds (T.map_source hz))
  have hid : (T.symm∘T) =ᶠ[nhds z] id :=
    Filter.eventuallyEq_of_mem (T.open_source.mem_nhds hz) fun u hu => T.left_inv hu
  have h := (hS.hasFDerivAt.comp z hT.hasFDerivAt).unique ((hasFDerivAt_id z).congr_of_eventuallyEq hid)
  have hd := congrArg (fun L : (Fin d→ℝ) →L[ℝ] (Fin d→ℝ) => L.det) h
  intro h0
  change LinearMap.det ((fderiv ℝ T.symm (T z)).toLinearMap ∘ₗ (fderiv ℝ T z).toLinearMap) =
    LinearMap.det LinearMap.id at hd
  change LinearMap.det (fderiv ℝ T z).toLinearMap = 0 at h0
  rw [LinearMap.det_comp,LinearMap.det_id,h0,mul_zero] at hd
  exact zero_ne_one hd

def complexAffineRealLinearEquiv (n : ℕ) : (Fin n→ℂ) ≃L[ℝ] (Fin (n+n)→ℝ) :=
  { complexAffineRealHomeomorph n with
    map_add' := fun v w => funext fun i => by
      change Sum.elim (fun k => ((v+w) k).re) (fun k => ((v+w) k).im) (finSumFinEquiv.symm i) =
        Sum.elim (fun k => (v k).re) (fun k => (v k).im) (finSumFinEquiv.symm i) +
          Sum.elim (fun k => (w k).re) (fun k => (w k).im) (finSumFinEquiv.symm i)
      cases finSumFinEquiv.symm i <;> simp
    map_smul' := fun c v => funext fun i => by
      change Sum.elim (fun k => ((c•v) k).re) (fun k => ((c•v) k).im) (finSumFinEquiv.symm i) =
        c*Sum.elim (fun k => (v k).re) (fun k => (v k).im) (finSumFinEquiv.symm i)
      cases finSumFinEquiv.symm i <;> simp }

theorem orientedComplexProjectiveSpace_positive (n : ℕ) :
    letI := (orientedComplexProjectiveSpace n).charts
    PositivelyOriented (n+1+(n+1)) (orientedComplexProjectiveSpace n).space := by
  let := (orientedComplexProjectiveSpace n).charts
  have : IsManifold (modelWithCornersSelf ℝ (Fin (n+1+(n+1))→ℝ)) ∞ (orientedComplexProjectiveSpace n).space :=
    orientedComplexProjectiveSpace_smooth n
  intro e he e' he' z hz
  obtain ⟨i,hi,hie⟩ := orientedComplexProjectiveSpace_chart n e he
  obtain ⟨j,hj,hje⟩ := orientedComplexProjectiveSpace_chart n e' he'
  let A := complexAffineRealLinearEquiv (n+1)
  let R := fun (v : Fin (n+1)→ℂ) (k : Fin (n+2)) => complexProjectiveAffineRawVector i v k
  let φ := fun (v : Fin (n+1)→ℂ) (k : Fin (n+1)) => R v (j.succAbove k)*(R v j)⁻¹
  have hR (k : Fin (n+2)) (v : Fin (n+1)→ℂ) : DifferentiableAt ℂ (fun w => R w k) v := by
    refine Fin.succAboveCases i ?_ (fun a => ?_) k
    · simp only [R,complexProjectiveAffineRawVector_same]
      exact differentiableAt_const _
    · simp only [R,complexProjectiveAffineRawVector_other]
      exact differentiableAt_apply a v
  have h (u : Fin (n+1+(n+1))→ℝ) (hu : u∈(e.symm.trans e').source) :
      R (A.symm u) j≠0 ∧ (e.symm.trans e') u=A (φ (A.symm u)) := by
    have hp : e.symm u∈e.source := e.map_target hu.1
    have hp' : e.symm u∈e'.source := hu.2
    have hz : complexProjectiveOpenChart i (e.symm u)=A.symm u := by
      apply A.injective
      rw [A.apply_symm_apply]
      exact (hie _ hp).symm.trans (e.right_inv hu.1)
    have ht := complexProjectiveOpenChart_transition i j (e.symm u) (hi _ hp) (hj _ hp')
    simp only [hz] at ht
    refine ⟨ht.1,(hje _ hp').trans (congrArg A ?_)⟩
    exact ht.2.trans (funext fun k => div_eq_mul_inv _ _)
  have hne := fderiv_atlasTransition_det_ne_zero he he' hz
  have hφ : DifferentiableAt ℂ φ (A.symm z) := differentiableAt_pi.mpr fun k =>
    (hR (j.succAbove k) _).mul ((hR j _).inv (h z hz).1)
  have heq : (e.symm.trans e' : (Fin (n+1+(n+1))→ℝ)→(Fin (n+1+(n+1))→ℝ)) =ᶠ[nhds z] A∘φ∘A.symm :=
    Filter.eventuallyEq_of_mem ((e.symm.trans e').open_source.mem_nhds hz) fun u hu => (h u hu).2
  have hd : HasFDerivAt (𝕜:=ℝ) (A∘φ∘A.symm)
      (A.toContinuousLinearMap.comp (((fderiv ℂ φ (A.symm z)).restrictScalars ℝ).comp A.symm.toContinuousLinearMap)) z :=
    A.hasFDerivAt.comp z ((hφ.hasFDerivAt.restrictScalars ℝ).comp z A.symm.hasFDerivAt)
  rw [(hd.congr_of_eventuallyEq heq).fderiv] at hne⊢
  have hdet : (A.toContinuousLinearMap.comp (((fderiv ℂ φ (A.symm z)).restrictScalars ℝ).comp
      A.symm.toContinuousLinearMap)).det = Complex.normSq (LinearMap.det (fderiv ℂ φ (A.symm z)).toLinearMap) := by
    change LinearMap.det (A.toLinearEquiv.toLinearMap ∘ₗ
      ((fderiv ℂ φ (A.symm z)).toLinearMap.restrictScalars ℝ) ∘ₗ A.toLinearEquiv.symm.toLinearMap) = _
    rw [LinearMap.det_conj,LinearMap.det_restrictScalars,Algebra.norm_complex_apply]
  rw [hdet] at hne⊢
  exact lt_of_le_of_ne (Complex.normSq_nonneg _) hne.symm

theorem positivelyOrientedComplexProjective_positive (k : ℕ) :
    letI := (positivelyOrientedComplexProjective k).charts
    PositivelyOriented (4*(k+1)) (positivelyOrientedComplexProjective k).space := by
  have hcast : ∀ {d e : ℕ} (h : d=e) (M : ClosedOrientedManifold.{0} d),
      (letI := M.charts; PositivelyOriented d M.space) →
      letI := (h ▸ M : ClosedOrientedManifold.{0} e).charts
      PositivelyOriented e (h ▸ M : ClosedOrientedManifold.{0} e).space := by
    intro d e h M hM
    subst h
    exact hM
  have hc : letI := (complexProjectiveForSignature k).charts
      PositivelyOriented (4*(k+1)) (complexProjectiveForSignature k).space :=
    hcast _ _ (orientedComplexProjectiveSpace_positive (2*k+1))
  have key (b : Prop) [Decidable b] :
      letI := (if b then complexProjectiveForSignature k
        else reverseClosedOrientation (complexProjectiveForSignature k)).charts
      PositivelyOriented (4*(k+1)) (if b then complexProjectiveForSignature k
        else reverseClosedOrientation (complexProjectiveForSignature k)).space := by
    by_cases hb : b
    · rw [ite_eq_left hb]
      exact hc
    · rw [ite_eq_right hb]
      exact hc
  exact key _

end Novikov
