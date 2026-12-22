module

public import Novikov.ThomVanishing
public import Novikov.PositiveDeterminantPath
public import Novikov.IntegralEuclideanLocalHomology

@[expose] public section

noncomputable section

open Set Function Matrix Module Metric
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped unitInterval

namespace Novikov

theorem exists_boundary_of_subsingleton {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {n : ℕ}
    (h : Subsingleton (Homology R X (n+1))) (z : Chains R X (n+1))
    (hz : Chains.boundary R n z = 0) : ∃ w, Chains.boundary R (n+1) w = z :=
  (Complex.subsingleton_homology_iff ..).mp h ((Complex.mem_cycles_succ ..).mpr hz)

theorem exists_boundary_of_homotopic {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) {n : ℕ} (z : Chains R X (n+1))
    (hz : Chains.boundary R n z = 0) :
    ∃ w, Chains.boundary R (n+1) w = Chains.push R f (n+1) z - Chains.push R g (n+1) z := by
  have hc : z ∈ (singularComplex R X).cycles (n+1) := (Complex.mem_cycles_succ ..).mpr hz
  have he := DFunLike.congr_fun (Homology.map_eq_of_homotopic R h (n+1))
    ((singularComplex R X).cycleClass z hc)
  exact (Complex.cycleClass_eq_iff ..).mp he

abbrev PlaneDisk {B : Type} [TopologicalSpace B] {q k : ℕ} (P : C(B, OrientedPlane q k)) :=
  {p : B × EuclideanSpace ℝ (Fin q) // (P p.1).projection p.2 = p.2 ∧ ‖p.2‖ < 1}

namespace PlaneDisk

variable {B B' : Type} [TopologicalSpace B] [TopologicalSpace B'] {q k : ℕ}
  (P : C(B, OrientedPlane q k))

def punctured : Set (PlaneDisk P) := {p | p.1.2 ≠ 0}

def lift (g : C(B', B)) : C(PlaneDisk (P.comp g), PlaneDisk P) :=
  ⟨fun p => ⟨(g p.1.1,p.1.2),p.2⟩,
    ((g.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

end PlaneDisk

def frameRadial {q k : ℕ} (M : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (c : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin q) :=
  (‖c‖ / ‖M c‖) • M c

theorem norm_frameRadial {q k : ℕ} {M : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)}
    (hM : Injective M) (c : EuclideanSpace ℝ (Fin k)) : ‖frameRadial M c‖ = ‖c‖ := by
  by_cases h : c = 0
  · simp [frameRadial,h]
  have h' : ‖M c‖ ≠ 0 := norm_ne_zero_iff.mpr fun e => h (hM (e.trans (map_zero M).symm))
  rw [frameRadial,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ h']

theorem frameRadial_frameRadial {q k : ℕ} {M : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)}
    {N : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin k)} (hM : Injective M)
    (c : EuclideanSpace ℝ (Fin k)) (h : N (M c) = c) : frameRadial N (frameRadial M c) = c := by
  by_cases hc : c = 0
  · simp [frameRadial,hc]
  have h' : ‖M c‖ ≠ 0 := norm_ne_zero_iff.mpr fun e => hc (hM (e.trans (map_zero M).symm))
  have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have ha : 0 < ‖c‖ / ‖M c‖ := by positivity
  have hn : N (frameRadial M c) = (‖c‖ / ‖M c‖) • c := by rw [frameRadial,map_smul,h]
  change (‖frameRadial M c‖ / ‖N (frameRadial M c)‖) • N (frameRadial M c) = c
  rw [norm_frameRadial hM,hn,norm_smul,Real.norm_of_nonneg ha.le,smul_smul,
    show ‖c‖ / (‖c‖ / ‖M c‖ * ‖c‖) * (‖c‖ / ‖M c‖) = 1 by field_simp,one_smul]

theorem continuous_frameRadial {X : Type*} [TopologicalSpace X] {q k : ℕ}
    (M : X → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)) (hM : Continuous M)
    (hi : ∀ x, Injective (M x)) (c : X → EuclideanSpace ℝ (Fin k)) (hc : Continuous c) :
    Continuous fun x => frameRadial (M x) (c x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : c x = 0
  · have h0 : frameRadial (M x) (c x) = 0 := by simp [frameRadial,h]
    change Filter.Tendsto (fun x => frameRadial (M x) (c x)) (nhds x) (nhds (frameRadial (M x) (c x)))
    rw [h0]
    refine squeeze_zero_norm (a := fun y => ‖c y‖) (fun y => (norm_frameRadial (hi y) _).le) ?_
    have ht := (hc.norm.tendsto x)
    rwa [h,norm_zero] at ht
  have hMc : Continuous fun x => M x (c x) := hM.clm_apply hc
  have h' : ‖M x (c x)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun e => h (hi x (e.trans (map_zero (M x)).symm))
  exact (hc.norm.continuousAt.div hMc.norm.continuousAt h').smul hMc.continuousAt

def frameOrientationSign {q k : ℕ} (A : Matrix (Fin q) (Fin k) ℝ)
    (M : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)) : ℝ :=
  ((frameMap A.transpose).comp M).det

theorem frameOrientationSign_mul {q k : ℕ} (A : Matrix (Fin q) (Fin k) ℝ)
    {g : Matrix (Fin k) (Fin k) ℝ} (hg : g ∈ specialOrthogonalGroup (Fin k) ℝ)
    (M : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    frameOrientationSign (A * g) M = frameOrientationSign A M := by
  have h : (frameMap g.transpose).det = 1 := by
    change LinearMap.det (frameMap g.transpose).toLinearMap = 1
    have e : (frameMap g.transpose).toLinearMap = Matrix.toEuclideanLin g.transpose := rfl
    rw [e,Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin,det_transpose,
      (mem_specialOrthogonalGroup_iff.mp hg).2]
  unfold frameOrientationSign
  rw [transpose_mul,frameMap_mul,ContinuousLinearMap.comp_assoc]
  change LinearMap.det ((frameMap g.transpose).toLinearMap ∘ₗ
    ((frameMap A.transpose).comp M).toLinearMap) = _
  rw [LinearMap.det_comp]
  change (frameMap g.transpose).det * _ = _
  rw [h,one_mul]

theorem frameOrientationSign_ne_zero {q k : ℕ} {A : Matrix (Fin q) (Fin k) ℝ}
    {M : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)} (hM : Injective M)
    (h : ∀ c, frameProjection A (M c) = M c) : frameOrientationSign A M ≠ 0 := by
  have hi : Injective ((frameMap A.transpose).comp M) := fun a b e => hM (by
    rw [← h a,← h b]
    exact congrArg (frameMap A) e)
  let E := LinearEquiv.ofInjectiveEndo ((frameMap A.transpose).comp M).toLinearMap hi
  exact E.isUnit_det'.ne_zero

theorem exists_positive_trivialization {n q k : ℕ} (hk : 0 < k)
    (τ : C(Simplex n, OrientedPlane q k)) :
    ∃ M : C(Simplex n, EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)),
      (∀ s, Injective (M s)) ∧ (∀ s c, (τ s).projection (M s c) = M s c) ∧
      ∀ s (A : Frame q k), Quotient.mk (frameSetoid q k) A = τ s → 0 < frameOrientationSign A.1 (M s) := by
  have hcont : Continuous (OrientedPlane.projection : OrientedPlane q k → _) :=
    Continuous.quotient_lift
      (continuous_frameProjection.comp continuous_subtype_val) _
  have hdata (P : OrientedPlane q k) : P.projection * P.projection = P.projection ∧
      finrank ℝ (LinearMap.range P.projection.toLinearMap) = k := by
    obtain ⟨A,rfl⟩ := Quotient.exists_rep P
    exact ⟨frameProjection_mul_self A.2,finrank_range_frameProjection A.2⟩
  obtain ⟨M,-,hi,hm,-⟩ := exists_coordinates (k := k) (q := q) (n := n)
    ⟨fun s => (τ s).projection,hcont.comp τ.continuous⟩ (.const _ 0) (fun s => (hdata _).1)
    (fun s => (hdata _).2) (fun _ => map_zero _)
  change ∀ s c, (τ s).projection (M s c) = M s c at hm
  choose A hA using fun s => Quotient.exists_rep (τ s)
  have hAp (s : Simplex n) (B : Frame q k) (h : Quotient.mk (frameSetoid q k) B = τ s)
      (c : EuclideanSpace ℝ (Fin k)) : frameProjection B.1 (M s c) = M s c := by
    have e : (τ s).projection = frameProjection B.1 := by
      rw [← h]
      rfl
    rw [← e]
    exact hm s c
  have hind (s : Simplex n) (B : Frame q k) (h : Quotient.mk (frameSetoid q k) B = τ s) :
      frameOrientationSign B.1 (M s) = frameOrientationSign (A s).1 (M s) := by
    obtain ⟨g,hg,e⟩ := Quotient.exact ((hA s).trans h.symm)
    rw [e,frameOrientationSign_mul _ hg]
  have hne (s : Simplex n) : frameOrientationSign (A s).1 (M s) ≠ 0 :=
    frameOrientationSign_ne_zero (hi s) (hAp s _ (hA s))
  have hopen (U : Set ℝ) (hU : IsOpen U) :
      IsOpen {s : Simplex n | frameOrientationSign (A s).1 (M s) ∈ U} := by
    refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
    have hc : Continuous fun p : Simplex n × Frame q k => frameOrientationSign p.2.1 (M p.1) := by
      refine ContinuousLinearMap.continuous_det.comp (Continuous.clm_comp ?_
        (M.continuous.comp continuous_fst))
      exact continuous_frameMap.comp (continuous_subtype_val.comp continuous_snd).matrix_transpose
    have hn : (fun p : Simplex n × Frame q k => frameOrientationSign p.2.1 (M p.1)) ⁻¹' U ∈
        nhds (s,A s) := (hU.preimage hc).mem_nhds hs
    obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp hn
    have hq : Quotient.mk (frameSetoid q k) '' W ∈ nhds (τ s) := by
      rw [← hA s]
      exact isOpenQuotientMap_orientedPlane.isOpenMap.image_mem_nhds hW
    refine Filter.mem_of_superset
      (Filter.inter_mem hV (τ.continuous.continuousAt.preimage_mem_nhds hq)) fun t ht => ?_
    obtain ⟨B,hB,e⟩ := ht.2
    have h1 : (t,B) ∈ (fun p : Simplex n × Frame q k => frameOrientationSign p.2.1 (M p.1)) ⁻¹' U :=
      hVW (Set.mk_mem_prod ht.1 hB)
    rw [Set.mem_preimage] at h1
    have h2 := hind t B e
    exact Set.mem_ofPred.mpr (h2 ▸ h1)
  have hsign : (∀ s, 0 < frameOrientationSign (A s).1 (M s)) ∨
      ∀ s, frameOrientationSign (A s).1 (M s) < 0 := by
    by_cases h : ∃ s, 0 < frameOrientationSign (A s).1 (M s)
    swap
    · exact Or.inr fun s => lt_of_le_of_ne (not_lt.mp fun h' => h ⟨s,h'⟩) (hne s)
    refine Or.inl fun s => ?_
    have hcl : IsClopen {s : Simplex n | frameOrientationSign (A s).1 (M s) ∈ Ioi 0} := by
      refine ⟨⟨?_⟩,hopen _ isOpen_Ioi⟩
      have e : {s : Simplex n | frameOrientationSign (A s).1 (M s) ∈ Ioi 0}ᶜ =
          {s : Simplex n | frameOrientationSign (A s).1 (M s) ∈ Iio 0} := by
        ext t
        change ¬ 0 < _ ↔ _ < (0:ℝ)
        exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h) (hne t),fun h h' => lt_asymm h h'⟩
      rw [e]
      exact hopen _ isOpen_Iio
    have : PreconnectedSpace (Simplex n) := Subtype.preconnectedSpace
      (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ _).isPreconnected
    have hu := hcl.eq_univ h
    exact (hu ▸ mem_univ s : s ∈ {s : Simplex n | frameOrientationSign (A s).1 (M s) ∈ Ioi 0})
  have done (N : C(Simplex n, EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)))
      (h1 : ∀ s, Injective (N s)) (h2 : ∀ s c, (τ s).projection (N s c) = N s c)
      (h3 : ∀ s, 0 < frameOrientationSign (A s).1 (N s))
      (h4 : ∀ s (B : Frame q k), Quotient.mk (frameSetoid q k) B = τ s →
        frameOrientationSign B.1 (N s) = frameOrientationSign (A s).1 (N s)) :
      ∃ M : C(Simplex n, EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)),
        (∀ s, Injective (M s)) ∧ (∀ s c, (τ s).projection (M s c) = M s c) ∧
        ∀ s (A : Frame q k), Quotient.mk (frameSetoid q k) A = τ s →
          0 < frameOrientationSign A.1 (M s) :=
    ⟨N,h1,h2,fun s B h => (h4 s B h).symm ▸ h3 s⟩
  rcases hsign with h | h
  · exact done M hi hm h hind
  let d : Fin k → ℝ := update 1 ⟨0,hk⟩ (-1)
  let R : Matrix (Fin k) (Fin k) ℝ := diagonal d
  have hdet : R.det = -1 := by
    rw [det_diagonal,Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp
  have hR : R * R = 1 := by
    rw [diagonal_mul_diagonal,← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    by_cases hi : i = ⟨0,hk⟩
    · subst hi
      simp [d]
    · simp [d,hi]
  have hRi : Injective (frameMap R) := fun a b e => by
    have h := congrArg (frameMap R) e
    rwa [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,← frameMap_mul,hR,
      frameMap_one] at h
  have hdet' : (frameMap R).det = -1 := by
    change LinearMap.det (frameMap R).toLinearMap = -1
    have e : (frameMap R).toLinearMap = Matrix.toEuclideanLin R := rfl
    rw [e,Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin,hdet]
  have hs (B : Matrix (Fin q) (Fin k) ℝ) (s : Simplex n) :
      frameOrientationSign B ((M s).comp (frameMap R)) = -frameOrientationSign B (M s) := by
    unfold frameOrientationSign
    rw [← ContinuousLinearMap.comp_assoc]
    change LinearMap.det (((frameMap B.transpose).comp (M s)).toLinearMap ∘ₗ
      (frameMap R).toLinearMap) = _
    rw [LinearMap.det_comp]
    change _ * (frameMap R).det = _
    rw [hdet',mul_neg_one]
  refine done ⟨fun s => (M s).comp (frameMap R),M.continuous.clm_comp continuous_const⟩
    (fun s => (hi s).comp hRi) (fun s c => hm s _) (fun s => ?_) (fun s B e => ?_)
  · change 0 < frameOrientationSign (A s).1 ((M s).comp (frameMap R))
    rw [hs]
    exact neg_pos.mpr (h s)
  · change frameOrientationSign B.1 ((M s).comp (frameMap R)) =
      frameOrientationSign (A s).1 ((M s).comp (frameMap R))
    rw [hs,hs,hind s B e]

abbrev UnitDisk (k : ℕ) := {c : EuclideanSpace ℝ (Fin k) // ‖c‖ < 1}

def UnitDisk.punctured (k : ℕ) : Set (UnitDisk k) := {c | c.1 ≠ 0}

namespace PlaneDisk

variable {B : Type} [TopologicalSpace B] {q k : ℕ} (τ : C(B, OrientedPlane q k))

structure Trivialization where
  frame : C(B, EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q))
  injective : ∀ s, Injective (frame s)
  mem : ∀ s c, (τ s).projection (frame s c) = frame s c
  positive : ∀ s (A : Frame q k), Quotient.mk (frameSetoid q k) A = τ s →
    0 < frameOrientationSign A.1 (frame s)

def trivialization {n : ℕ} (τ : C(Simplex n, OrientedPlane q k)) (hk : 0 < k) :
    Trivialization τ :=
  let h := exists_positive_trivialization hk τ
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2⟩

variable {τ} (T : Trivialization τ)

def Trivialization.map : C(B × UnitDisk k, PlaneDisk τ) where
  toFun p := ⟨(p.1,frameRadial (T.frame p.1) p.2.1),by
    change (τ p.1).projection ((‖p.2.1‖ / ‖T.frame p.1 p.2.1‖) • T.frame p.1 p.2.1) =
      (‖p.2.1‖ / ‖T.frame p.1 p.2.1‖) • T.frame p.1 p.2.1
    rw [map_smul,T.mem],(norm_frameRadial (T.injective _) _).trans_lt p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_fst.prodMk ?_) _
    exact continuous_frameRadial (fun p : B × UnitDisk k => T.frame p.1)
      (T.frame.continuous.comp continuous_fst) (fun p => T.injective p.1) (fun p => p.2.1)
      (continuous_subtype_val.comp continuous_snd)

def Trivialization.inverse (s : B) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (Ring.inverse ((ContinuousLinearMap.adjoint (T.frame s)).comp (T.frame s))).comp
    (ContinuousLinearMap.adjoint (T.frame s))

theorem Trivialization.inverse_frame (s : B) (c : EuclideanSpace ℝ (Fin k)) :
    T.inverse s (T.frame s c) = c :=
  DFunLike.congr_fun
    (Ring.inverse_mul_cancel _ (isUnit_adjoint_comp_self _ (T.injective s))) c

theorem Trivialization.continuous_inverse : Continuous T.inverse :=
  (continuous_inverse_gram T.frame.continuous T.injective).clm_comp
    (ContinuousLinearMap.adjoint.continuous.comp T.frame.continuous)

theorem Trivialization.exists_frame (s : B) {v : EuclideanSpace ℝ (Fin q)}
    (hv : (τ s).projection v = v) : ∃ c, T.frame s c = v := by
  have hr : finrank ℝ (LinearMap.range (τ s).projection.toLinearMap) = k := by
    obtain ⟨A,h⟩ := Quotient.exists_rep (τ s)
    rw [← h]
    exact finrank_range_frameProjection A.2
  have hle : LinearMap.range (T.frame s).toLinearMap ≤
      LinearMap.range (τ s).projection.toLinearMap := by
    rintro _ ⟨c,rfl⟩
    exact ⟨_,T.mem s c⟩
  have he : LinearMap.range (T.frame s).toLinearMap =
      LinearMap.range (τ s).projection.toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq hle (by
      rw [LinearMap.finrank_range_of_inj (f := (T.frame s).toLinearMap) (T.injective s),
        finrank_euclideanSpace_fin,hr])
  have h : v ∈ LinearMap.range (τ s).projection.toLinearMap := ⟨v,hv⟩
  rw [← he] at h
  exact h

theorem Trivialization.injective_inverse (s : B) {v : EuclideanSpace ℝ (Fin q)}
    (hv : (τ s).projection v = v) : T.frame s (T.inverse s v) = v := by
  obtain ⟨c,rfl⟩ := T.exists_frame s hv
  rw [T.inverse_frame]

def Trivialization.homeomorph : B × UnitDisk k ≃ₜ PlaneDisk τ where
  toFun := T.map
  invFun p := (p.1.1,⟨frameRadial (T.inverse p.1.1) p.1.2,by
    obtain ⟨c,hc⟩ := T.exists_frame p.1.1 p.2.1
    have h : frameRadial (T.inverse p.1.1) p.1.2 = (‖p.1.2‖ / ‖c‖) • c := by
      rw [frameRadial,← hc,T.inverse_frame]
    rw [h]
    by_cases h0 : c = 0
    · simp [h0]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
    exact p.2.2⟩)
  left_inv p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    exact frameRadial_frameRadial (T.injective _) _ (T.inverse_frame _ _)
  right_inv p := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change frameRadial (T.frame p.1.1) (frameRadial (T.inverse p.1.1) p.1.2) = p.1.2
    obtain ⟨c,hc⟩ := T.exists_frame p.1.1 p.2.1
    rw [← hc]
    by_cases h0 : c = 0
    · simp [frameRadial,h0]
    have hc0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hM : ‖T.frame p.1.1 c‖ ≠ 0 := norm_ne_zero_iff.mpr fun e =>
      h0 (T.injective _ (e.trans (map_zero _).symm))
    have h : frameRadial (T.inverse p.1.1) (T.frame p.1.1 c) = (‖T.frame p.1.1 c‖ / ‖c‖) • c := by
      rw [frameRadial,T.inverse_frame]
    rw [h,frameRadial,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),smul_smul]
    rw [show ‖T.frame p.1.1 c‖ / ‖c‖ * ‖c‖ /
      (‖T.frame p.1.1 c‖ / ‖c‖ * ‖T.frame p.1.1 c‖) * (‖T.frame p.1.1 c‖ / ‖c‖) = 1 by
        field_simp,one_smul]
  continuous_toFun := T.map.continuous
  continuous_invFun := by
    refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)
    have hs : Continuous fun p : PlaneDisk τ => T.inverse p.1.1 :=
      T.continuous_inverse.comp (continuous_fst.comp continuous_subtype_val)
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hv : Continuous fun p : PlaneDisk τ => p.1.2 := continuous_snd.comp continuous_subtype_val
    have hb (r : PlaneDisk τ) : ‖frameRadial (T.inverse r.1.1) r.1.2‖ ≤ ‖r.1.2‖ := by
      obtain ⟨c,hc⟩ := T.exists_frame r.1.1 r.2.1
      have h : frameRadial (T.inverse r.1.1) r.1.2 = (‖r.1.2‖ / ‖c‖) • c := by
        rw [frameRadial,← hc,T.inverse_frame]
      rw [h]
      by_cases h0 : c = 0
      · simp [h0]
      rw [norm_smul,Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
    by_cases h0 : p.1.2 = 0
    · have e : frameRadial (T.inverse p.1.1) p.1.2 = 0 := by simp [frameRadial,h0]
      change Filter.Tendsto (fun r : PlaneDisk τ => frameRadial (T.inverse r.1.1) r.1.2) (nhds p)
        (nhds (frameRadial (T.inverse p.1.1) p.1.2))
      rw [e]
      refine squeeze_zero_norm hb ?_
      have ht := hv.norm.tendsto p
      rwa [h0,norm_zero] at ht
    have hw : Continuous fun p : PlaneDisk τ => T.inverse p.1.1 p.1.2 := hs.clm_apply hv
    have hne : ‖T.inverse p.1.1 p.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr fun e => h0 (by
      rw [← T.injective_inverse p.1.1 p.2.1,e,map_zero])
    exact (hv.norm.continuousAt.div hw.norm.continuousAt hne).smul hw.continuousAt

theorem Trivialization.map_mem_punctured (p : B × UnitDisk k) :
    T.map p ∈ punctured τ ↔ p.2.1 ≠ 0 := by
  change frameRadial (T.frame p.1) p.2.1 ≠ 0 ↔ p.2.1 ≠ 0
  rw [ne_eq,ne_eq,← norm_eq_zero,norm_frameRadial (T.injective _),norm_eq_zero]

end PlaneDisk

def puncturedDiskHomeomorph (k : ℕ) :
    UnitDisk.punctured k ≃ₜ puncturedSpace (Fin k → ℝ) := by
  let e : (Fin k → ℝ) ≃ₜ UnitDisk k :=
    ((EuclideanSpace.equiv (Fin k) ℝ).symm.toHomeomorph.trans Homeomorph.unitBall).trans
      (Homeomorph.setCongr (by
        ext c
        exact mem_ball_zero_iff))
  have h (v : Fin k → ℝ) : v ≠ 0 ↔ (e v).1 ≠ 0 := by
    let w : EuclideanSpace ℝ (Fin k) := (EuclideanSpace.equiv (Fin k) ℝ).symm v
    have hw : w = 0 ↔ v = 0 := by
      change (EuclideanSpace.equiv (Fin k) ℝ).symm v = 0 ↔ _
      exact (EuclideanSpace.equiv (Fin k) ℝ).symm.map_eq_zero_iff
    have he : (e v).1 = (Real.sqrt (1+‖w‖^2))⁻¹ • w := rfl
    rw [he,ne_eq,ne_eq,smul_eq_zero,inv_eq_zero,not_or,hw]
    have hs : Real.sqrt (1+‖w‖^2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    exact ⟨fun h => ⟨hs,h⟩,fun h => h.2⟩
  exact (e.subtype h).symm

namespace PlaneDisk

variable {n q k : ℕ} {τ : C(Simplex n, OrientedPlane q k)}

theorem contractible (hk : 0 < k) : ContractibleSpace (PlaneDisk τ) := by
  have : ContractibleSpace (Simplex n) :=
    (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace
      ⟨_,(vertex (0 : Fin (n+1))).2⟩
  have : ContractibleSpace (UnitDisk k) := by
    have h : Convex ℝ {c : EuclideanSpace ℝ (Fin k) | ‖c‖ < 1} := by
      have e : {c : EuclideanSpace ℝ (Fin k) | ‖c‖ < 1} = ball 0 1 := by
        ext c
        exact mem_ball_zero_iff.symm
      rw [e]
      exact convex_ball _ _
    exact h.contractibleSpace ⟨0,show ‖(0 : EuclideanSpace ℝ (Fin k))‖ < 1 by simp⟩
  exact (trivialization τ hk).homeomorph.symm.contractibleSpace

def puncturedHomeomorph (T : Trivialization τ) :
    Simplex n × UnitDisk.punctured k ≃ₜ punctured τ := by
  let h : Simplex n × UnitDisk.punctured k ≃ₜ
      {p : Simplex n × UnitDisk k // p.2.1 ≠ 0} :=
    { toFun := fun p => ⟨(p.1,p.2.1),p.2.2⟩
      invFun := fun p => (p.1.1,⟨p.1.2,p.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  exact h.trans (T.homeomorph.subtype fun p => (T.map_mem_punctured p).symm)

theorem subsingleton_punctured {r n m : ℕ} {τ : C(Simplex n, OrientedPlane q (r+2))}
    (hm : r+1 ≤ m) : Subsingleton (Homology ℤ (punctured τ) (m+1)) := by
  have : ContractibleSpace (Simplex n) :=
    (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace
      ⟨_,(vertex (0 : Fin (n+1))).2⟩
  obtain ⟨h⟩ := ContractibleSpace.hequiv_unit (Simplex n)
  let e : ContinuousMap.HomotopyEquiv (punctured τ) (puncturedSpace (Fin (r+2) → ℝ)) :=
    ((puncturedHomeomorph (trivialization τ (by omega))).symm.toHomotopyEquiv.trans
      (h.prodCongr (puncturedDiskHomeomorph (r+2)).toHomotopyEquiv)).trans
      (Homeomorph.punitProd _).toHomotopyEquiv
  have := oaiPuncturedEuclideanAbove ℤ (r+1) m hm
  exact (oaiHomologyHomotopyEquiv ℤ e (m+1)).injective.subsingleton

def frames (τ : C(Simplex n, OrientedPlane q k)) :
    Set (Simplex n × (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q))) :=
  {p | Injective p.2 ∧ ∀ c, (τ p.1).projection (p.2 c) = p.2 c}

def frameDisk (τ : C(Simplex n, OrientedPlane q k)) :
    C(frames τ × UnitDisk.punctured k, punctured τ) where
  toFun p := ⟨⟨(p.1.1.1,frameRadial p.1.1.2 p.2.1.1),by
      change (τ p.1.1.1).projection ((‖p.2.1.1‖ / ‖p.1.1.2 p.2.1.1‖) • p.1.1.2 p.2.1.1) =
        (‖p.2.1.1‖ / ‖p.1.1.2 p.2.1.1‖) • p.1.1.2 p.2.1.1
      rw [map_smul,p.1.2.2],(norm_frameRadial p.1.2.1 _).trans_lt p.2.1.2⟩,by
      change frameRadial p.1.1.2 p.2.1.1 ≠ 0
      rw [ne_eq,← norm_eq_zero,norm_frameRadial p.1.2.1,norm_eq_zero]
      exact p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    · exact continuous_frameRadial (fun p : frames τ × UnitDisk.punctured k => p.1.1.2)
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)) (fun p => p.1.2.1)
        (fun p => p.2.1.1)
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))

def frameSlice (p : frames τ) : C(UnitDisk.punctured k, punctured τ) :=
  (frameDisk τ).comp (ContinuousMap.prodMk (.const _ p) (.id _))

theorem homotopic_frameSlice {p p' : frames τ} (h : Joined p p') :
    (frameSlice p).Homotopic (frameSlice p') := by
  obtain ⟨γ⟩ := h
  exact ⟨{
    toContinuousMap := (frameDisk τ).comp
      (ContinuousMap.prodMk (γ.toContinuousMap.comp .fst) .snd)
    map_zero_left := fun c => by
      change frameDisk τ (γ 0,c) = frameDisk τ (p,c)
      rw [γ.source]
    map_one_left := fun c => by
      change frameDisk τ (γ 1,c) = frameDisk τ (p',c)
      rw [γ.target] }⟩

variable (T : Trivialization τ)

def Trivialization.point (s : Simplex n) : frames τ :=
  ⟨(s,T.frame s),T.injective s,T.mem s⟩

theorem Trivialization.joined_point (s t : Simplex n) : Joined (T.point s) (T.point t) := by
  have h : Continuous fun a : I => T.point (radialSimplexSegment s (a,t)) := by
    have hg : Continuous fun a : I => radialSimplexSegment s (a,t) :=
      (radialSimplexSegment s).continuous.comp (continuous_id.prodMk continuous_const)
    exact (hg.prodMk (T.frame.continuous.comp hg)).subtype_mk _
  refine ⟨⟨⟨_,h⟩,?_,?_⟩⟩
  · exact congrArg T.point (radialSimplexSegment_zero s t)
  · exact congrArg T.point (radialSimplexSegment_one s t)

theorem Trivialization.joined_positive (s : Simplex n) (p : frames τ) (hp : p.1.1 = s)
    (hpos : ∀ A : Frame q k, Quotient.mk (frameSetoid q k) A = τ s →
      0 < frameOrientationSign A.1 p.1.2) : Joined (T.point s) p := by
  let h : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) := (T.inverse s).comp p.1.2
  have hM : (T.frame s).comp h = p.1.2 := ContinuousLinearMap.ext fun c =>
    T.injective_inverse s (hp ▸ p.2.2 c)
  let H : Matrix (Fin k) (Fin k) ℝ := Matrix.toEuclideanLin.symm h.toLinearMap
  have hH : frameMap H = h := ContinuousLinearMap.ext fun c => by
    change Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm h.toLinearMap) c = h c
    rw [LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨A,hA⟩ := Quotient.exists_rep (τ s)
  have hdet : 0 < H.det := by
    have e : H.det = h.det := by
      have e' : (frameMap H).toLinearMap = Matrix.toEuclideanLin H := rfl
      rw [← hH]
      change H.det = LinearMap.det (frameMap H).toLinearMap
      rw [e',Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
    have hmul : frameOrientationSign A.1 p.1.2 = frameOrientationSign A.1 (T.frame s) * h.det := by
      unfold frameOrientationSign
      rw [← hM,← ContinuousLinearMap.comp_assoc]
      exact LinearMap.det_comp ((frameMap A.1.transpose).comp (T.frame s)).toLinearMap h.toLinearMap
    have h1 := hpos A hA
    rw [hmul] at h1
    rw [e]
    exact pos_of_mul_pos_right h1 (T.positive s A hA).le
  obtain ⟨g,hg⟩ := joinedIn_one_of_det_pos H hdet
  have hinj (a : I) : Injective (frameMap (g a)) := by
    have hu : IsUnit (g a) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hg a))
    obtain ⟨u,hu⟩ := hu
    have e : (↑u⁻¹ : Matrix (Fin k) (Fin k) ℝ) * g a = 1 := by
      rw [← hu]
      exact u.inv_mul
    intro x y hxy
    have h := congrArg (frameMap (↑u⁻¹ : Matrix (Fin k) (Fin k) ℝ)) hxy
    rwa [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,← frameMap_mul,e,
      frameMap_one] at h
  have hmem (a : I) : (s,(T.frame s).comp (frameMap (g a))) ∈ frames τ :=
    ⟨(T.injective s).comp (hinj a),fun c => T.mem s _⟩
  have hc : Continuous fun a => (⟨_,hmem a⟩ : frames τ) :=
    (continuous_const.prodMk (continuous_const.clm_comp
      (continuous_frameMap.comp g.continuous))).subtype_mk _
  refine ⟨⟨⟨_,hc⟩,?_,?_⟩⟩
  · refine Subtype.ext (Prod.ext rfl ?_)
    change (T.frame s).comp (frameMap (g 0)) = T.frame s
    rw [g.source,frameMap_one,ContinuousLinearMap.comp_id]
  · refine Subtype.ext (Prod.ext hp.symm ?_)
    change (T.frame s).comp (frameMap (g 1)) = p.1.2
    rw [g.target,hH,hM]

end PlaneDisk

variable {q r : ℕ}

def transferAt {R : Type} [CommRing R] (n : ℕ)
    (t : ∀ τ : C(Simplex n, OrientedPlane q (r+2)), Chains R (PlaneDisk τ) (r+2+n))
    {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2))) :
    Chains R B n →ₗ[R] Chains R (PlaneDisk P) (r+2+n) :=
  Chains.linearExtend fun ρ => Chains.push R (PlaneDisk.lift P ρ) (r+2+n) (t (P.comp ρ))

theorem transferAt_generator {R : Type} [CommRing R] (n : ℕ)
    (t : ∀ τ : C(Simplex n, OrientedPlane q (r+2)), Chains R (PlaneDisk τ) (r+2+n))
    {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2))) (ρ : SingularSimplex B n) :
    transferAt n t P (Chains.generator ρ) =
      Chains.push R (PlaneDisk.lift P ρ) (r+2+n) (t (P.comp ρ)) :=
  Chains.linearExtend_generator _ _

theorem transferAt_push {R : Type} [CommRing R] (n : ℕ)
    (t : ∀ τ : C(Simplex n, OrientedPlane q (r+2)), Chains R (PlaneDisk τ) (r+2+n))
    {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    (P : C(B, OrientedPlane q (r+2))) (g : C(B', B)) (c : Chains R B' n) :
    Chains.push R (PlaneDisk.lift P g) (r+2+n) (transferAt n t (P.comp g) c) =
      transferAt n t P (Chains.push R g n c) := by
  refine DFunLike.congr_fun (show (Chains.push R (PlaneDisk.lift P g) (r+2+n)).comp
    (transferAt n t (P.comp g)) = (transferAt n t P).comp (Chains.push R g n) from
      Chains.hom_ext fun ρ => ?_) c
  rw [LinearMap.comp_apply,LinearMap.comp_apply,transferAt_generator,Chains.push_generator,
    transferAt_generator,OAI.Topology.SingularHomology.push_comp]
  rfl

def fiberChains (γ : Chains ℤ (UnitDisk (r+2)) (r+2)) :
    ∀ (n : ℕ) (τ : C(Simplex n, OrientedPlane q (r+2))), Chains ℤ (PlaneDisk τ) (r+2+n)
  | 0, τ =>
    Chains.push ℤ ((PlaneDisk.trivialization τ (by omega)).map.comp
      (ContinuousMap.prodMk (.const _ (vertex 0)) (.id _))) (r+2) γ
  | n+1, τ => Classical.epsilon fun c : Chains ℤ (PlaneDisk τ) (r+2+(n+1)) =>
      Chains.boundary ℤ (r+2+n) c - transferAt n (fiberChains γ n) τ
        (Chains.boundary ℤ n (Chains.generator (ContinuousMap.id (Simplex (n+1))))) ∈
        Chains.supportedIn ℤ (PlaneDisk.punctured τ) (r+2+n)

variable {γ : Chains ℤ (UnitDisk (r+2)) (r+2)}

def FiberBoundary (γ : Chains ℤ (UnitDisk (r+2)) (r+2)) (q n : ℕ) : Prop :=
  ∀ τ : C(Simplex (n+1), OrientedPlane q (r+2)),
    Chains.boundary ℤ (r+2+n) (fiberChains γ (n+1) τ) - transferAt n (fiberChains γ n) τ
      (Chains.boundary ℤ n (Chains.generator (ContinuousMap.id (Simplex (n+1))))) ∈
      Chains.supportedIn ℤ (PlaneDisk.punctured τ) (r+2+n)

theorem transfer_boundary_of_fiber {n : ℕ} (h : FiberBoundary γ q n) {B : Type}
    [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2))) (c : Chains ℤ B (n+1)) :
    Chains.boundary ℤ (r+2+n) (transferAt (n+1) (fiberChains γ (n+1)) P c) -
      transferAt n (fiberChains γ n) P (Chains.boundary ℤ n c) ∈
      Chains.supportedIn ℤ (PlaneDisk.punctured P) (r+2+n) := by
  have key : (⊤ : Submodule ℤ (Chains ℤ B (n+1))) ≤
      (Chains.supportedIn ℤ (PlaneDisk.punctured P) (r+2+n)).comap
        ((Chains.boundary ℤ (r+2+n)).comp (transferAt (n+1) (fiberChains γ (n+1)) P) -
          (transferAt n (fiberChains γ n) P).comp (Chains.boundary ℤ n)) := by
    have hsup : (⊤ : Submodule ℤ (Chains ℤ B (n+1))) =
        Chains.supported ℤ (univ : Set (SingularSimplex B (n+1))) := by
      simp [Chains.supported]
    rw [hsup]
    refine Chains.supported_le fun ρ _ => ?_
    change Chains.boundary ℤ (r+2+n)
        (transferAt (n+1) (fiberChains γ (n+1)) P (Chains.generator ρ)) -
      transferAt n (fiberChains γ n) P (Chains.boundary ℤ n (Chains.generator ρ)) ∈
      Chains.supportedIn ℤ (PlaneDisk.punctured P) (r+2+n)
    have e : transferAt n (fiberChains γ n) P (Chains.boundary ℤ n (Chains.generator ρ)) =
        Chains.push ℤ (PlaneDisk.lift P ρ) (r+2+n)
          (transferAt n (fiberChains γ n) (P.comp ρ)
            (Chains.boundary ℤ n (Chains.generator (ContinuousMap.id (Simplex (n+1)))))) := by
      rw [transferAt_push,Chains.push_boundary,Chains.push_generator,ContinuousMap.comp_id]
    rw [transferAt_generator,e]
    change Chains.boundary ℤ (r+2+n) (Chains.push ℤ (PlaneDisk.lift P ρ) (r+2+n+1)
      (fiberChains γ (n+1) (P.comp ρ))) - _ ∈ _
    rw [← Chains.push_boundary,← map_sub]
    exact Chains.push_supportedIn ℤ (PlaneDisk.lift P ρ) (A := PlaneDisk.punctured (P.comp ρ))
      (U := PlaneDisk.punctured P) (fun _ h => h) _ (h (P.comp ρ))
  have hc : c ∈ (⊤ : Submodule ℤ (Chains ℤ B (n+1))) := Submodule.mem_top
  exact key hc

theorem exists_filling_of_punctured_boundary {n d : ℕ}
    (τ : C(Simplex n, OrientedPlane q (r+2))) (y : Chains ℤ (PlaneDisk τ) (d+1))
    (η : Chains ℤ (PlaneDisk.punctured τ) (d+1))
    (h : Chains.boundary ℤ d y = Chains.push ℤ (Chains.inclusion (PlaneDisk.punctured τ))
      d (Chains.boundary ℤ d η)) :
    ∃ c : Chains ℤ (PlaneDisk τ) (d+2), Chains.boundary ℤ (d+1) c - y ∈
      Chains.supportedIn ℤ (PlaneDisk.punctured τ) (d+1) := by
  have := PlaneDisk.contractible (τ := τ) (by omega : 0 < r+2)
  obtain ⟨c,hc⟩ := exists_boundary_of_subsingleton (n := d)
    (Chains.subsingleton_of_contractible ℤ (X := PlaneDisk τ) d)
    (y - Chains.push ℤ (Chains.inclusion (PlaneDisk.punctured τ)) (d+1) η) (by
      rw [map_sub,h,Chains.push_boundary]
      exact sub_self _)
  have hc' : Chains.boundary ℤ (d+1) c - y =
      -Chains.push ℤ (Chains.inclusion (PlaneDisk.punctured τ)) (d+1) η := by
    rw [hc]
    abel
  refine ⟨c,?_⟩
  rw [hc']
  exact neg_mem (Chains.push_supportedIn ℤ (Chains.inclusion (PlaneDisk.punctured τ))
    (A := univ) (U := PlaneDisk.punctured τ) (fun p _ => p.2) _ (Chains.mem_supportedIn_univ η))

theorem exists_punctured_lift {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] (A : Set X) {n : ℕ}
    (c : Chains R X n) (hc : c ∈ Chains.supportedIn R A n) :
    ∃ a : Chains R A n, Chains.push R (Chains.inclusion A) n a = c := by
  have h : Chains.inclusion A '' univ = A := by
    rw [image_univ]
    exact Subtype.range_val
  rw [← h,← Chains.map_supportedIn R _ Topology.IsInducing.subtypeVal] at hc
  obtain ⟨a,-,ha⟩ := hc
  exact ⟨a,ha⟩

theorem exists_filling_of_high_degree {n j : ℕ} (hj : r+1 ≤ j)
    (τ : C(Simplex n, OrientedPlane q (r+2))) (y : Chains ℤ (PlaneDisk τ) (j+1+1))
    (hy : Chains.boundary ℤ (j+1) y ∈
      Chains.supportedIn ℤ (PlaneDisk.punctured τ) (j+1)) :
    ∃ c : Chains ℤ (PlaneDisk τ) (j+1+2), Chains.boundary ℤ (j+1+1) c - y ∈
      Chains.supportedIn ℤ (PlaneDisk.punctured τ) (j+1+1) := by
  obtain ⟨a,ha⟩ := exists_punctured_lift _ _ hy
  have ha0 : Chains.boundary ℤ j a = 0 := by
    refine Chains.injective_push ℤ (Chains.inclusion (PlaneDisk.punctured τ))
      Subtype.val_injective j ?_
    rw [map_zero,Chains.push_boundary,ha,boundary_square]
  obtain ⟨η,hη⟩ := exists_boundary_of_subsingleton (PlaneDisk.subsingleton_punctured hj) a ha0
  refine exists_filling_of_punctured_boundary τ (d := j+1) y η ?_
  rw [hη,ha]

theorem fiberBoundary
    (hγ : Chains.boundary ℤ (r+1) γ ∈ Chains.supportedIn ℤ (UnitDisk.punctured (r+2)) (r+1))
    (n : ℕ) : FiberBoundary γ q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro τ
    have spec (h : ∃ c : Chains ℤ (PlaneDisk τ) (r+2+(n+1)),
        Chains.boundary ℤ (r+2+n) c - transferAt n (fiberChains γ n) τ
          (Chains.boundary ℤ n (Chains.generator (ContinuousMap.id (Simplex (n+1))))) ∈
          Chains.supportedIn ℤ (PlaneDisk.punctured τ) (r+2+n)) :
        Chains.boundary ℤ (r+2+n) (fiberChains γ (n+1) τ) - transferAt n (fiberChains γ n) τ
          (Chains.boundary ℤ n (Chains.generator (ContinuousMap.id (Simplex (n+1))))) ∈
          Chains.supportedIn ℤ (PlaneDisk.punctured τ) (r+2+n) := by
      rw [fiberChains]
      exact Classical.epsilon_spec h
    refine spec ?_
    cases n with
    | zero =>
      let T (i : Fin 2) := PlaneDisk.trivialization
        (τ.comp (facet i : C(Simplex 0, Simplex 1))) (by omega : 0 < r+2)
      let w (i : Fin 2) : Simplex 1 := facet i (vertex 0)
      let N := PlaneDisk.trivialization τ (by omega : 0 < r+2)
      let p (i : Fin 2) : PlaneDisk.frames τ :=
        ⟨(w i,(T i).frame (vertex 0)),(T i).injective _,(T i).mem _⟩
      let φ (i : Fin 2) : C(UnitDisk (r+2), PlaneDisk τ) :=
        (PlaneDisk.lift τ (facet i)).comp ((T i).map.comp
          (ContinuousMap.prodMk (.const _ (vertex 0)) (.id _)))
      let φ' (i : Fin 2) : C(UnitDisk.punctured (r+2), PlaneDisk.punctured τ) :=
        PlaneDisk.frameSlice (p i)
      have hφ (i : Fin 2) : (φ i).comp (Chains.inclusion (UnitDisk.punctured (r+2))) =
          (Chains.inclusion (PlaneDisk.punctured τ)).comp (φ' i) := rfl
      have hp (i : Fin 2) : (PlaneDisk.frameSlice (N.point (w i))).Homotopic (φ' i) :=
        PlaneDisk.homotopic_frameSlice
          (N.joined_positive (w i) (p i) rfl fun A hA => (T i).positive (vertex 0) A hA)
      have h01 : (φ' 0).Homotopic (φ' 1) :=
        (hp 0).symm.trans ((PlaneDisk.homotopic_frameSlice
          (N.joined_point (w 0) (w 1))).trans (hp 1))
      obtain ⟨β,hβ⟩ := exists_punctured_lift _ _ hγ
      have hβ0 : Chains.boundary ℤ r β = 0 := by
        refine Chains.injective_push ℤ (Chains.inclusion (UnitDisk.punctured (r+2)))
          Subtype.val_injective r ?_
        rw [map_zero,Chains.push_boundary,hβ,boundary_square]
      obtain ⟨η,hη⟩ := exists_boundary_of_homotopic h01 β hβ0
      have hy : transferAt 0 (fiberChains γ 0) τ
          (Chains.boundary ℤ 0 (Chains.generator (ContinuousMap.id (Simplex 1)))) =
          Chains.push ℤ (φ 0) (r+2) γ - Chains.push ℤ (φ 1) (r+2) γ := by
        have h (i : Fin 2) : transferAt 0 (fiberChains γ 0) τ (Chains.generator (facet i)) =
            Chains.push ℤ (φ i) (r+2) γ := by
          rw [transferAt_generator]
          change Chains.push ℤ (PlaneDisk.lift τ (facet i)) (r+2)
            (Chains.push ℤ ((T i).map.comp (ContinuousMap.prodMk (.const _ (vertex 0)) (.id _)))
              (r+2) γ) = _
          rw [OAI.Topology.SingularHomology.push_comp]
        rw [Chains.boundary_generator,Fin.sum_univ_two]
        simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul,
          ContinuousMap.id_comp]
        rw [map_add,map_neg,← sub_eq_add_neg]
        exact congrArg₂ (· - ·) (h 0) (h 1)
      rw [hy]
      refine exists_filling_of_punctured_boundary τ (d := r+1) _ η ?_
      rw [hη,map_sub,map_sub,← Chains.push_boundary,← Chains.push_boundary,← hβ,
        OAI.Topology.SingularHomology.push_comp,OAI.Topology.SingularHomology.push_comp,
        OAI.Topology.SingularHomology.push_comp,OAI.Topology.SingularHomology.push_comp,hφ,hφ]
    | succ m =>
      have hm := ih m (by omega)
      let y := transferAt (m+1) (fiberChains γ (m+1)) τ
        (Chains.boundary ℤ (m+1) (Chains.generator (ContinuousMap.id (Simplex (m+1+1)))))
      have hy : Chains.boundary ℤ (r+2+m) y ∈
          Chains.supportedIn ℤ (PlaneDisk.punctured τ) (r+2+m) := by
        have h := transfer_boundary_of_fiber hm τ
          (Chains.boundary ℤ (m+1) (Chains.generator (ContinuousMap.id (Simplex (m+1+1)))))
        rwa [boundary_square,map_zero,sub_zero] at h
      cases m with
      | zero => exact exists_filling_of_high_degree (j := r+1) le_rfl τ y hy
      | succ m => exact exists_filling_of_high_degree (j := r+2+m) (by omega) τ y hy

end Novikov
