module

public import Novikov.HomotopySphere.Basic
public import Novikov.SmoothCobordism.SCobordism
public import Novikov.WhiteheadGroup.BassHellerSwan
public import Novikov.SmoothCobordism.Slide.Sphere
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Module Real
open scoped Manifold ContDiff

namespace Novikov.Cap

open SmoothCobordism (closedModel cobordismModel CompactManifold BoundaryParametrization
  RelativeCobordism)
open HomotopySphere

structure IsLift {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (a : OpenPartialHomeomorph H H') : Prop where
  source_eq : a.source = univ
  exists_rep : ∃ (F : E → E') (G : E' → E) (U : Set E'), ContDiff ℝ ∞ F ∧ ContDiffOn ℝ ∞ G U ∧
    (∀ h, I' (a h) = F (I h)) ∧ (∀ y ∈ a.target, I' y ∈ U) ∧
      ∀ y ∈ a.target, I (a.symm y) = G (I' y)

theorem IsLift.mem_groupoid {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {a b : OpenPartialHomeomorph H H'} (ha : IsLift I I' a) (hb : IsLift I I' b)
    {t : OpenPartialHomeomorph H H} (ht : t ∈ contDiffGroupoid ∞ I) :
    a.symm.trans (t.trans b) ∈ contDiffGroupoid ∞ I' := by
  have key : ∀ (a b : OpenPartialHomeomorph H H') (t : OpenPartialHomeomorph H H),
      IsLift I I' a → IsLift I I' b → ContDiffOn ℝ ∞ (I ∘ t ∘ I.symm) (I.symm ⁻¹' t.source ∩
        range I) → ContDiffOn ℝ ∞ (I' ∘ a.symm.trans (t.trans b) ∘ I'.symm)
          (I'.symm ⁻¹' (a.symm.trans (t.trans b)).source ∩ range I') := by
    intro a b t ha hb ht
    obtain ⟨-, G, U, -, hG, -, haU, haG⟩ := ha.exists_rep
    obtain ⟨F, -, -, hF, -, hbF, -, -⟩ := hb.exists_rep
    set s := I'.symm ⁻¹' (a.symm.trans (t.trans b)).source ∩ range I' with hs
    have hmem : ∀ w ∈ s, I'.symm w ∈ a.target ∧ a.symm (I'.symm w) ∈ t.source ∧
        I' (I'.symm w) = w := by
      rintro w ⟨hw, hr⟩
      exact ⟨hw.1, hw.2.1, I'.right_inv hr⟩
    have hGs : ContDiffOn ℝ ∞ G s := by
      refine hG.mono fun w hw => ?_
      obtain ⟨h1, -, h3⟩ := hmem w hw
      have := haU _ h1
      rwa [h3] at this
    have hGw : ∀ w ∈ s, G w = I (a.symm (I'.symm w)) := by
      intro w hw
      obtain ⟨h1, -, h3⟩ := hmem w hw
      rw [haG _ h1, h3]
    have hmaps : MapsTo G s (I.symm ⁻¹' t.source ∩ range I) := by
      intro w hw
      rw [hGw w hw]
      refine ⟨?_, mem_range_self _⟩
      rw [mem_preimage, I.left_inv]
      exact (hmem w hw).2.1
    refine (hF.comp_contDiffOn (ht.comp hGs hmaps)).congr fun w hw => ?_
    change I' (b (t (a.symm (I'.symm w)))) = F (I (t (I.symm (G w))))
    rw [hbF, hGw w hw, I.left_inv]
  have h := ht
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h ⊢
  refine ⟨key a b t ha hb h.1, ?_⟩
  have e : (a.symm.trans (t.trans b)).symm = b.symm.trans (t.symm.trans a) := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
      OpenPartialHomeomorph.trans_assoc]
  have h2 := key b a t.symm hb ha h.2
  rw [← e] at h2
  exact h2

def unroll (k : ℕ) (x : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ := update x 0 (exp (x 0))

def roll (k : ℕ) (x : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ := update x 0 (log (x 0))

theorem contDiff_unroll (k : ℕ) : ContDiff ℝ ∞ (unroll k) := by
  refine contDiff_pi.2 fun i => ?_
  by_cases hi : i = 0
  · subst hi
    have e : (fun x => unroll k x 0) = fun x => exp (x 0) := funext fun x => update_self _ _ _
    rw [e]
    exact (contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ) 0).exp
  · have e : (fun x => unroll k x i) = fun x => x i := funext fun x => update_of_ne hi _ _
    rw [e]
    exact contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ) i

theorem contDiffOn_roll (k : ℕ) : ContDiffOn ℝ ∞ (roll k) {x | 0 < x 0} := by
  refine contDiffOn_pi.2 fun i => ?_
  by_cases hi : i = 0
  · subst hi
    have e : (fun x => roll k x 0) = fun x => log (x 0) := funext fun x => update_self _ _ _
    rw [e]
    exact (contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ) 0).contDiffOn.log fun x hx => ne_of_gt hx
  · have e : (fun x => roll k x i) = fun x => x i := funext fun x => update_of_ne hi _ _
    rw [e]
    exact (contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ) i).contDiffOn

theorem unroll_pos (k : ℕ) (x : Fin (k + 1) → ℝ) : 0 < unroll k x 0 := by
  rw [unroll, update_self]
  exact exp_pos _

theorem roll_unroll (k : ℕ) (x : Fin (k + 1) → ℝ) : roll k (unroll k x) = x := by
  rw [roll, unroll, update_self, log_exp, update_idem, update_eq_self]

theorem unroll_roll (k : ℕ) {x : Fin (k + 1) → ℝ} (h : 0 < x 0) : unroll k (roll k x) = x := by
  rw [roll, unroll, update_self, exp_log h, update_idem, update_eq_self]

def halfPoint (k : ℕ) (x : Fin (k + 1) → ℝ) : ManifoldHalfSpace (k + 1) :=
  ⟨unroll k x, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact (unroll_pos k x).le⟩

theorem continuous_halfPoint (k : ℕ) : Continuous (halfPoint k) :=
  (contDiff_unroll k).continuous.subtype_mk _

theorem isOpen_halfPos (k : ℕ) : IsOpen {v : ManifoldHalfSpace (k + 1) | 0 < v.1 0} :=
  isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)

def interiorHalf (k : ℕ) :
    OpenPartialHomeomorph (Fin (k + 1) → ℝ) (ManifoldHalfSpace (k + 1)) where
  toFun := halfPoint k
  invFun v := roll k v.1
  source := univ
  target := {v | 0 < v.1 0}
  map_source' x _ := unroll_pos k x
  map_target' _ _ := mem_univ _
  left_inv' x _ := roll_unroll k x
  right_inv' _ hv := Subtype.ext (unroll_roll k hv)
  open_source := isOpen_univ
  open_target := isOpen_halfPos k
  continuousOn_toFun := (continuous_halfPoint k).continuousOn
  continuousOn_invFun :=
    (contDiffOn_roll k).continuousOn.comp continuous_subtype_val.continuousOn fun _ hv => hv

theorem isLift_interiorHalf (k : ℕ) :
    IsLift (closedModel (k + 1)) (manifoldModel (k + 1)) (interiorHalf k) :=
  ⟨rfl, unroll k, roll k, {x | 0 < x 0}, contDiff_unroll k, contDiffOn_roll k, fun _ => rfl,
    fun _ hy => hy, fun _ _ => rfl⟩

def cornerPoint (k : ℕ) (a : Fin (k + 1) → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) :=
  (halfPoint k a, ⟨WithLp.toLp 2 fun _ => t, ht⟩)

def timeVec (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => t

theorem contDiff_timeVec : ContDiff ℝ ∞ timeVec :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 => ℝ).symm.contDiff.comp
    (contDiff_pi.2 fun _ => contDiff_id)

theorem timeVec_apply (v : EuclideanSpace ℝ (Fin 1)) : timeVec (v 0) = v := by
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  rfl

section Corner

variable (k : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : ((Fin (k + 1) → ℝ) × V) ≃L[ℝ] (Fin (k + 2) → ℝ)) (s : ℝ →L[ℝ] V)
  (hs : ∀ (a : Fin (k + 1) → ℝ) (t : ℝ), A (a, s t) 0 = t)
  (hA : ∀ v : Fin (k + 2) → ℝ, s (v 0) = (A.symm v).2)

def cornerChart : OpenPartialHomeomorph (ManifoldHalfSpace (k + 2))
    (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) where
  toFun v := cornerPoint k (A.symm v.1).1 (v.1 0) (v.2 0 rfl)
  invFun y := ⟨A (roll k y.1.1, s (y.2.1 0)), fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    rw [hs]
    exact y.2.2⟩
  source := univ
  target := {y | 0 < y.1.1 0}
  map_source' v _ := unroll_pos k _
  map_target' _ _ := mem_univ _
  left_inv' v _ := by
    refine Subtype.ext ?_
    change A (roll k (unroll k (A.symm v.1).1), s (v.1 0)) = v.1
    rw [roll_unroll, hA, Prod.mk.eta, A.apply_symm_apply]
  right_inv' y hy := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change unroll k (A.symm (A (roll k y.1.1, s (y.2.1 0)))).1 = y.1.1
      rw [A.symm_apply_apply]
      exact unroll_roll k hy
    · change timeVec (A (roll k y.1.1, s (y.2.1 0)) 0) = y.2.1
      rw [hs]
      exact timeVec_apply _
  open_source := isOpen_univ
  open_target := (isOpen_halfPos k).preimage continuous_fst
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.prodMk ?_ ?_)
    · exact (continuous_halfPoint k).comp
        (continuous_fst.comp (A.symm.continuous.comp continuous_subtype_val))
    · exact (contDiff_timeVec.continuous.comp
        ((continuous_apply 0).comp continuous_subtype_val)).subtype_mk _
  continuousOn_invFun := by
    have h1 : Continuous fun y : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) =>
        y.1.1 := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun y : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) =>
        y.2.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
    have h3 : ContinuousOn (fun y : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) =>
        roll k y.1.1) {y | 0 < y.1.1 0} :=
      (contDiffOn_roll k).continuousOn.comp h1.continuousOn fun _ hy => hy
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact (A.continuous.comp ((continuousOn_iff_continuous_domRestrict.1 h3).prodMk
      ((s.continuous.comp h2).comp continuous_subtype_val))).subtype_mk _

omit [FiniteDimensional ℝ V] in
theorem isLift_cornerChart :
    IsLift (manifoldModel (k + 2)) (cobordismModel (k + 1)) (cornerChart k A s hs hA) := by
  refine ⟨rfl, fun v => (unroll k (A.symm v).1, timeVec (v 0)),
    fun w => A (roll k w.1, s (w.2 0)), {w | 0 < w.1 0}, ?_, ?_, fun _ => rfl, fun _ hy => hy,
    fun _ _ => rfl⟩
  · exact ((contDiff_unroll k).comp (contDiff_fst.comp A.symm.contDiff)).prodMk
      (contDiff_timeVec.comp (contDiff_apply ℝ (fun _ : Fin (k + 2) => ℝ) 0))
  · refine A.contDiff.comp_contDiffOn (ContDiffOn.prodMk ?_ ?_)
    · exact (contDiffOn_roll k).comp contDiff_fst.contDiffOn fun _ hw => hw
    · exact (s.contDiff.comp ((contDiff_euclidean.1 contDiff_id 0).comp contDiff_snd)).contDiffOn

end Corner

def frontEquiv (k : ℕ) :
    ((Fin (k + 1) → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 2) → ℝ) :=
  ({ toFun := fun p => Fin.cons p.2 p.1
     invFun := fun v => (Fin.tail v, v 0)
     left_inv := fun p => by simp
     right_inv := fun v => Fin.cons_self_tail v
     map_add' := fun p q => by
       funext i
       refine Fin.cases ?_ (fun j => ?_) i <;> simp
     map_smul' := fun c p => by
       funext i
       refine Fin.cases ?_ (fun j => ?_) i <;> simp } :
    ((Fin (k + 1) → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (k + 2) → ℝ)).toContinuousLinearEquiv

def standardCorner (k : ℕ) : OpenPartialHomeomorph (ManifoldHalfSpace (k + 2))
    (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) :=
  cornerChart k (frontEquiv k) (ContinuousLinearMap.id ℝ ℝ) (fun _ _ => rfl) (fun _ => rfl)

theorem isLift_standardCorner (k : ℕ) :
    IsLift (manifoldModel (k + 2)) (cobordismModel (k + 1)) (standardCorner k) :=
  isLift_cornerChart k _ _ _ _

theorem interior_range_manifoldModel (n : ℕ) :
    interior (range (manifoldModel (n + 1))) = {v | 0 < v 0} := by
  have hr : range (manifoldModel (n + 1)) = (fun v : Fin (n + 1) → ℝ => v 0) ⁻¹' Ici 0 := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2 0 rfl
    · intro h
      refine ⟨⟨v, fun i hi => ?_⟩, rfl⟩
      obtain rfl : i = 0 := Fin.ext hi
      exact h
  have ho : IsOpenMap fun v : Fin (n + 1) → ℝ => v 0 := isOpenMap_eval 0
  rw [hr, ← ho.preimage_interior_eq_interior_preimage (continuous_apply 0), interior_Ici]
  rfl

theorem interior_range_halfLine :
    interior (range (𝓡∂ 1)) = {v : EuclideanSpace ℝ (Fin 1) | 0 < v 0} :=
  interior_range_modelWithCornersEuclideanHalfSpace 1

theorem exists_boundary_section {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ((Fin (k + 1) → ℝ) × F) ≃L[ℝ] (Fin (k + 2) → ℝ)) {O : Set (Fin (k + 1) → ℝ)}
    (hO : IsOpen O) (hne : O.Nonempty) (h0 : ∀ u ∈ O, A (u, 0) 0 = 0) :
    ∃ s : ℝ →L[ℝ] F, (∀ (a : Fin (k + 1) → ℝ) (t : ℝ), A (a, s t) 0 = t) ∧
      (∀ v : Fin (k + 2) → ℝ, s (v 0) = (A.symm v).2) ∧ FiniteDimensional ℝ F := by
  have : FiniteDimensional ℝ ((Fin (k + 1) → ℝ) × F) :=
    LinearEquiv.finiteDimensional A.symm.toLinearEquiv
  have : FiniteDimensional ℝ F :=
    FiniteDimensional.of_surjective (LinearMap.snd ℝ (Fin (k + 1) → ℝ) F) LinearMap.snd_surjective
  have hrank : finrank ℝ F = 1 := by
    have h := A.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  set φ : (Fin (k + 1) → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp
    ((A : (Fin (k + 1) → ℝ) × F →L[ℝ] Fin (k + 2) → ℝ).comp
      (ContinuousLinearMap.inl ℝ (Fin (k + 1) → ℝ) F)) with hφ
  set ψ : F →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp
    ((A : (Fin (k + 1) → ℝ) × F →L[ℝ] Fin (k + 2) → ℝ).comp
      (ContinuousLinearMap.inr ℝ (Fin (k + 1) → ℝ) F)) with hψ
  have hφ0 : ∀ a, A (a, 0) 0 = 0 := by
    obtain ⟨u, hu⟩ := hne
    have he : φ =ᶠ[𝓝 u] 0 := by
      filter_upwards [hO.mem_nhds hu] with w hw using h0 w hw
    have h1 : φ = 0 := by
      have h2 := he.fderiv_eq (𝕜 := ℝ)
      rw [φ.fderiv] at h2
      rw [h2]
      exact fderiv_const_apply _
    intro a
    exact DFunLike.congr_fun h1 a
  have hsplit : ∀ a b, A (a, b) 0 = ψ b := by
    intro a b
    have e : ((a, b) : (Fin (k + 1) → ℝ) × F) = (a, 0) + (0, b) := by simp
    rw [e, map_add, Pi.add_apply, hφ0, zero_add]
    rfl
  have hψ0 : ψ ≠ 0 := by
    intro h
    have h1 := hsplit (A.symm (Pi.single 0 1)).1 (A.symm (Pi.single 0 1)).2
    rw [Prod.mk.eta, A.apply_symm_apply, Pi.single_eq_same, h] at h1
    exact one_ne_zero h1
  obtain ⟨e, he⟩ : ∃ e, ψ e ≠ 0 := by
    by_contra h
    push Not at h
    exact hψ0 (ContinuousLinearMap.ext h)
  have he0 : e ≠ 0 := fun h => he (by rw [h, map_zero])
  have hspan : ∀ b : F, ∃ c : ℝ, c • e = b :=
    (finrank_eq_one_iff_of_nonzero' e he0).1 hrank
  refine ⟨(ContinuousLinearMap.id ℝ ℝ).smulRight ((ψ e)⁻¹ • e), fun a t => ?_, fun v => ?_,
    this⟩
  · rw [hsplit]
    change ψ (t • (ψ e)⁻¹ • e) = t
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ he, mul_one]
  · obtain ⟨c, hc⟩ := hspan (A.symm v).2
    have h1 : v 0 = c * ψ e := by
      have h2 := hsplit (A.symm v).1 (A.symm v).2
      rw [Prod.mk.eta, A.apply_symm_apply, ← hc, map_smul, smul_eq_mul] at h2
      exact h2
    change v 0 • (ψ e)⁻¹ • e = (A.symm v).2
    rw [h1, smul_smul, mul_assoc, mul_inv_cancel₀ he, mul_one, hc]

theorem nonempty_diffeomorph_of_hCobordant {m : ℕ} (hm : 5 ≤ m)
    (M N : OrientedHomotopySphere.{0} m) (h : HCobordant M N) :
    Nonempty (M.space ≃ₘ⟮closedModel m, closedModel m⟯ N.space) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨c⟩ := h
  have closedCharts : ∀ X : OrientedHomotopySphere.{0} (k + 1),
      ∃ cs : ChartedSpace (ManifoldHalfSpace (k + 1)) X.space,
        (∀ x, cs.chartAt x = (chartAt (Fin (k + 1) → ℝ) x).trans (interiorHalf k)) ∧
          (letI := cs; IsManifold (manifoldModel (k + 1)) ∞ X.space) ∧
          ∀ e ∈ cs.atlas, ∃ x : X.space,
            e = (chartAt (Fin (k + 1) → ℝ) x).trans (interiorHalf k) := by
    intro X
    let cs : ChartedSpace (ManifoldHalfSpace (k + 1)) X.space :=
      { atlas := range fun x : X.space => (chartAt (Fin (k + 1) → ℝ) x).trans (interiorHalf k)
        chartAt := fun x => (chartAt (Fin (k + 1) → ℝ) x).trans (interiorHalf k)
        mem_chart_source := fun x => ⟨mem_chart_source _ x, mem_univ _⟩
        chart_mem_atlas := fun x => mem_range_self x }
    refine ⟨cs, fun _ => rfl, ?_, fun e he => ?_⟩
    rotate_left
    · obtain ⟨x, rfl⟩ := he
      exact ⟨x, rfl⟩
    have : HasGroupoid X.space (contDiffGroupoid ∞ (manifoldModel (k + 1))) := by
      refine ⟨?_⟩
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      have ht : (chartAt (Fin (k + 1) → ℝ) x).symm.trans (chartAt (Fin (k + 1) → ℝ) y) ∈
          contDiffGroupoid ∞ (closedModel (k + 1)) :=
        (contDiffGroupoid ∞ (closedModel (k + 1))).compatible (chart_mem_atlas _ x)
          (chart_mem_atlas _ y)
      have h := (isLift_interiorHalf k).mem_groupoid (isLift_interiorHalf k) ht
      rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
        ← OpenPartialHomeomorph.trans_assoc (chartAt (Fin (k + 1) → ℝ) x).symm]
    exact IsManifold.mk' _ _ _
  obtain ⟨csM, hcsM, mfM, atM⟩ := closedCharts M
  obtain ⟨csN, hcsN, mfN, atN⟩ := closedCharts N
  set W := c.total with hW
  let csW : ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W :=
    { atlas := range fun x : W => (chartAt (ManifoldHalfSpace (k + 2)) x).trans (standardCorner k)
      chartAt := fun x => (chartAt (ManifoldHalfSpace (k + 2)) x).trans (standardCorner k)
      mem_chart_source := fun x => ⟨mem_chart_source _ x, mem_univ _⟩
      chart_mem_atlas := fun x => mem_range_self x }
  have mfW : IsManifold (cobordismModel (k + 1)) ∞ W := by
    have : HasGroupoid W (contDiffGroupoid ∞ (cobordismModel (k + 1))) := by
      refine ⟨?_⟩
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      have ht : (chartAt (ManifoldHalfSpace (k + 2)) x).symm.trans
          (chartAt (ManifoldHalfSpace (k + 2)) y) ∈ contDiffGroupoid ∞ (manifoldModel (k + 2)) :=
        (contDiffGroupoid ∞ (manifoldModel (k + 2))).compatible (chart_mem_atlas _ x)
          (chart_mem_atlas _ y)
      have h := (isLift_standardCorner k).mem_groupoid (isLift_standardCorner k) ht
      rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
        ← OpenPartialHomeomorph.trans_assoc (chartAt (ManifoldHalfSpace (k + 2)) x).symm]
    exact IsManifold.mk' _ _ _
  let VM : CompactManifold.{0} (manifoldModel (k + 1)) :=
    { carrier := M.space, charts := csM, smooth := mfM }
  let VN : CompactManifold.{0} (manifoldModel (k + 1)) :=
    { carrier := N.space, charts := csN, smooth := mfN }
  let TW : CompactManifold.{0} (cobordismModel (k + 1)) :=
    { carrier := W, charts := csW, smooth := mfW }
  let csE : ChartedSpace (Fin k → ℝ) Empty := ChartedSpace.empty _ _
  have mfE : IsManifold (closedModel k) ∞ Empty := by
    have : HasGroupoid Empty (contDiffGroupoid ∞ (closedModel k)) :=
      ⟨fun {_ _} he _ => False.elim he⟩
    exact IsManifold.mk' _ _ _
  let B : CompactManifold.{0} (closedModel k) := { carrier := Empty, charts := csE, smooth := mfE }
  have hint : ∀ (X : OrientedHomotopySphere.{0} (k + 1))
      (cs : ChartedSpace (ManifoldHalfSpace (k + 1)) X.space),
      (∀ x, cs.chartAt x = (chartAt (Fin (k + 1) → ℝ) x).trans (interiorHalf k)) →
      (letI := cs; (manifoldModel (k + 1)).boundary X.space) = ∅ := by
    intro X cs hcs
    refine eq_empty_of_forall_notMem fun x hx => ?_
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 ?_ hx
    change manifoldModel (k + 1) (cs.chartAt x x) ∈ interior (range (manifoldModel (k + 1)))
    rw [interior_range_manifoldModel, hcs]
    exact unroll_pos k _
  have hbW : (cobordismModel (k + 1)).boundary TW = (manifoldModel (k + 2)).boundary c.total := by
    have hint : ∀ x : c.total, (cobordismModel (k + 1)).IsInteriorPoint (M := W) x ↔
        (manifoldModel (k + 2)).IsInteriorPoint x := by
      intro x
      set v := manifoldModel (k + 2) (chartAt (ManifoldHalfSpace (k + 2)) x x) with hv
      change (unroll k ((frontEquiv k).symm v).1, timeVec (v 0)) ∈
        interior (range (cobordismModel (k + 1))) ↔ v ∈ interior (range (manifoldModel (k + 2)))
      have hr : range (cobordismModel (k + 1)) =
          range (manifoldModel (k + 1)) ×ˢ range (𝓡∂ 1) := ModelWithCorners.range_prod
      rw [hr, interior_prod_eq, interior_range_manifoldModel, interior_range_manifoldModel,
        interior_range_halfLine]
      exact and_iff_right (unroll_pos k _)
    ext x
    have h1 := (cobordismModel (k + 1)).isInteriorPoint_iff_not_isBoundaryPoint (M := W) x
    have h2 := (manifoldModel (k + 2)).isInteriorPoint_iff_not_isBoundaryPoint (M := c.total) x
    exact not_iff_not.1 (h1.symm.trans ((hint x).trans h2))
  have hmemc : ∀ (e : OpenPartialHomeomorph W (ManifoldHalfSpace (k + 2)))
      (_ : e ∈ IsManifold.maximalAtlas (manifoldModel (k + 2)) ∞ c.total)
      (a : OpenPartialHomeomorph (ManifoldHalfSpace (k + 2))
        (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))),
      IsLift (manifoldModel (k + 2)) (cobordismModel (k + 1)) a →
      e.trans a ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W := by
    intro e he a ha
    refine mem_maximalAtlas_iff.2 ?_
    rintro _ ⟨y, rfl⟩
    have h1 : e.symm.trans (chartAt (ManifoldHalfSpace (k + 2)) y) ∈
        contDiffGroupoid ∞ (manifoldModel (k + 2)) :=
      (mem_maximalAtlas_iff.1 he _ (chart_mem_atlas _ y)).1
    have h2 : (chartAt (ManifoldHalfSpace (k + 2)) y).symm.trans e ∈
        contDiffGroupoid ∞ (manifoldModel (k + 2)) :=
      (mem_maximalAtlas_iff.1 he _ (chart_mem_atlas _ y)).2
    constructor
    · have h := ha.mem_groupoid (isLift_standardCorner k) h1
      rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
        ← OpenPartialHomeomorph.trans_assoc e.symm]
    · have h := (isLift_standardCorner k).mem_groupoid ha h2
      rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
        ← OpenPartialHomeomorph.trans_assoc (chartAt (ManifoldHalfSpace (k + 2)) y).symm]
  have hemb : ∀ (X : OrientedHomotopySphere.{0} (k + 1))
      (cs : ChartedSpace (ManifoldHalfSpace (k + 1)) X.space)
      (hcs : ∀ x, cs.chartAt x = (chartAt (Fin (k + 1) → ℝ) x).trans (interiorHalf k))
      (mf : letI := cs; IsManifold (manifoldModel (k + 1)) ∞ X.space)
      (_ : ∀ e ∈ cs.atlas, ∃ x : X.space,
        e = (chartAt (Fin (k + 1) → ℝ) x).trans (interiorHalf k))
      (i : X.space → c.total)
      (hi : Manifold.IsSmoothEmbedding (closedModel (k + 1)) (manifoldModel (k + 2)) ∞ i)
      (hib : range i ⊆ (manifoldModel (k + 2)).boundary c.total),
      (letI := cs; Manifold.IsSmoothEmbedding (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞
        (i : X.space → W)) := by
    intro X cs hcs mf hat i hi hib
    let := cs
    refine ⟨?_, hi.isEmbedding⟩
    refine Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun x => ?_
    have him := hi.isImmersion
    have hx := him.isImmersionOfComplement_complement x
    set A := hx.equiv with hA
    set dom := hx.domChart with hdom
    set cod := hx.codChart with hcod
    have hxd : x ∈ dom.source := hx.mem_domChart_source
    have hxc : i x ∈ cod.source := hx.mem_codChart_source
    have hwr : ∀ u ∈ dom.target, manifoldModel (k + 2) (cod (i (dom.symm u))) = A (u, 0) := by
      intro u hu
      have hmem : u ∈ (dom.extend (closedModel (k + 1))).target := by
        rw [OpenPartialHomeomorph.extend_target]
        exact ⟨hu, ⟨u, rfl⟩⟩
      have h := hx.writtenInCharts hmem
      exact h
    set O := dom.target ∩ dom.symm ⁻¹' (i ⁻¹' cod.source) with hO
    have hOo : IsOpen O :=
      dom.isOpen_inter_preimage_symm (cod.open_source.preimage hi.isEmbedding.continuous)
    have hOne : O.Nonempty := ⟨dom x, dom.map_source hxd, by
      change i (dom.symm (dom x)) ∈ cod.source
      rwa [dom.left_inv hxd]⟩
    have h0 : ∀ u ∈ O, A (u, 0) 0 = 0 := by
      intro u hu
      rw [← hwr u hu.1]
      set y := i (dom.symm u) with hy
      have hb : (manifoldModel (k + 2)).IsBoundaryPoint y := hib (mem_range_self _)
      have hyc : y ∈ cod.source := hu.2
      let Φc : PartialDiffeomorph (manifoldModel (k + 2)) (manifoldModel (k + 2)) c.total
          (ManifoldHalfSpace (k + 2)) ∞ :=
        { toPartialEquiv := cod.toPartialEquiv
          open_source := cod.open_source
          open_target := cod.open_target
          contMDiffOn_toFun :=
            contMDiffOn_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas
          contMDiffOn_invFun :=
            contMDiffOn_symm_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas }
      have hld : IsLocalDiffeomorphAt (manifoldModel (k + 2)) (manifoldModel (k + 2)) ∞ cod y :=
        Φc.isLocalDiffeomorphAt _ _ _ hyc
      have hnb : manifoldModel (k + 2) (cod y) ∉ interior (range (manifoldModel (k + 2))) := by
        intro hc
        have h1 : (manifoldModel (k + 2)).IsInteriorPoint (cod y) := by
          change extChartAt (manifoldModel (k + 2)) (cod y) (cod y) ∈ _
          simpa using hc
        have h2 := (hld.isInteriorPoint_iff (by simp)).2 h1
        exact ((manifoldModel (k + 2)).isInteriorPoint_iff_not_isBoundaryPoint y).1 h2 hb
      rw [interior_range_manifoldModel] at hnb
      have hge : 0 ≤ (cod y).1 0 := (cod y).2 0 rfl
      exact le_antisymm (not_lt.1 hnb) hge
    obtain ⟨s, hs, hsA, hfin⟩ := exists_boundary_section A hOo hOne h0
    have := hfin
    set Λ := cornerChart k A s hs hsA with hΛ
    set dom' := dom.trans (interiorHalf k) with hdom'
    set cod' := cod.trans Λ with hcod'
    have hdm : dom' ∈ IsManifold.maximalAtlas (manifoldModel (k + 1)) ∞ X.space := by
      refine mem_maximalAtlas_iff.2 fun e' he' => ?_
      obtain ⟨y, rfl⟩ := hat e' he'
      have h1 : dom.symm.trans (chartAt (Fin (k + 1) → ℝ) y) ∈
          contDiffGroupoid ∞ (closedModel (k + 1)) :=
        (mem_maximalAtlas_iff.1 hx.domChart_mem_maximalAtlas _ (chart_mem_atlas _ y)).1
      have h2 : (chartAt (Fin (k + 1) → ℝ) y).symm.trans dom ∈
          contDiffGroupoid ∞ (closedModel (k + 1)) :=
        (mem_maximalAtlas_iff.1 hx.domChart_mem_maximalAtlas _ (chart_mem_atlas _ y)).2
      constructor
      · have h := (isLift_interiorHalf k).mem_groupoid (isLift_interiorHalf k) h1
        rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.trans_assoc, ← OpenPartialHomeomorph.trans_assoc dom.symm]
      · have h := (isLift_interiorHalf k).mem_groupoid (isLift_interiorHalf k) h2
        rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.trans_assoc,
          ← OpenPartialHomeomorph.trans_assoc (chartAt (Fin (k + 1) → ℝ) y).symm]
    have hcm : cod' ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W :=
      hmemc cod hx.codChart_mem_maximalAtlas Λ (isLift_cornerChart k A s hs hsA)
    have hxd' : x ∈ dom'.source := ⟨hxd, mem_univ _⟩
    have hxc' : i x ∈ cod'.source := ⟨hxc, mem_univ _⟩
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      hi.isEmbedding.continuous.continuousAt (ContinuousLinearEquiv.refl ℝ _) dom' cod' hxd'
      hxc' hdm hcm ?_
    intro w hw
    have hwt : w ∈ range (manifoldModel (k + 1)) ∧ (manifoldModel (k + 1)).symm w ∈ dom'.target := by
      rw [OpenPartialHomeomorph.extend_target] at hw
      exact ⟨hw.2, hw.1⟩
    set v := (manifoldModel (k + 1)).symm w with hv
    have hvw : v.1 = w := (manifoldModel (k + 1)).right_inv hwt.1
    have hvt : 0 < v.1 0 ∧ roll k v.1 ∈ dom.target := hwt.2
    set u := roll k v.1 with hu
    have huw : unroll k u = w := by
      rw [hu, unroll_roll k hvt.1, hvw]
    have hback : (dom'.extend (manifoldModel (k + 1))).symm w = dom.symm u := rfl
    change cod'.extend (cobordismModel (k + 1))
      (i ((dom'.extend (manifoldModel (k + 1))).symm w)) = (w, 0)
    rw [hback]
    have h1 := hwr u hvt.2
    change (unroll k (A.symm (cod (i (dom.symm u))).1).1,
      timeVec ((cod (i (dom.symm u))).1 0)) = (w, 0)
    have h2 : (cod (i (dom.symm u))).1 = A (u, 0) := h1
    have h3 : A (u, 0) 0 = 0 := by
      have h4 := hs u 0
      rwa [map_zero] at h4
    rw [h2, A.symm_apply_apply, h3, huw]
    refine Prod.ext rfl ?_
    refine PiLp.ext fun j => ?_
    rfl
  have hrangeB : ∀ i : Empty → M.space, range i = ∅ := fun i => range_eq_empty i
  have hib : range c.inl ⊆ (manifoldModel (k + 2)).boundary c.total := by
    rw [c.boundary_total]
    exact subset_union_left
  have hib' : range c.inr ⊆ (manifoldModel (k + 2)).boundary c.total := by
    rw [c.boundary_total]
    exact subset_union_right
  have hE : ∀ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
      {H' : Type} [TopologicalSpace H'] {I : ModelWithCorners ℝ (Fin k → ℝ) (Fin k → ℝ)}
      {J : ModelWithCorners ℝ F G} {Y : Type} [TopologicalSpace Y] [ChartedSpace G Y]
      (i : Empty → Y), True := fun _ => trivial
  have bpar : ∀ (V : CompactManifold.{0} (manifoldModel (k + 1))),
      (manifoldModel (k + 1)).boundary V = ∅ →
      ∃ β : BoundaryParametrization B V, True := by
    intro V hV
    refine ⟨⟨fun z : Empty => z.elim, ⟨Manifold.IsImmersionOfComplement.isImmersion
      (F := Fin 0 → ℝ) fun z => Empty.elim z, IsEmbedding.of_subsingleton _⟩, ?_⟩, trivial⟩
    rw [hV]
    exact range_eq_empty (fun z : Empty => (z.elim : V))
  obtain ⟨β₀, -⟩ := bpar VM (hint M csM hcsM)
  obtain ⟨β₁, -⟩ := bpar VN (hint N csN hcsN)
  have hsideE : IsEmpty (B × unitInterval) := by
    change IsEmpty (Empty × unitInterval)
    infer_instance
  let rc : RelativeCobordism VM VN B :=
    { boundary₀ := β₀
      boundary₁ := β₁
      total := TW
      lower := c.inl
      upper := c.inr
      side := fun p => (hsideE.false p).elim
      lower_isSmoothEmbedding := hemb M csM hcsM mfM atM c.inl c.inl_isSmoothEmbedding hib
      upper_isSmoothEmbedding := hemb N csN hcsN mfN atN c.inr c.inr_isSmoothEmbedding hib'
      side_isSmoothEmbedding := ⟨Manifold.IsImmersionOfComplement.isImmersion (F := Fin 0 → ℝ)
        fun z => (hsideE.false z).elim, by
          have : Subsingleton (B × unitInterval) := ⟨fun a => (hsideE.false a).elim⟩
          exact IsEmbedding.of_subsingleton _⟩
      disjoint_lower_upper := c.disjoint_range
      side_zero := fun b => (b : Empty).elim
      side_one := fun b => (b : Empty).elim
      eq_zero_of_side_mem_lower := fun p => (hsideE.false p).elim
      eq_one_of_side_mem_upper := fun p => (hsideE.false p).elim
      boundary_total := by
        have hr : range (fun p : B × unitInterval => ((hsideE.false p).elim : TW)) = ∅ :=
          @range_eq_empty _ _ hsideE _
        rw [hr, union_empty, hbW]
        exact c.boundary_total
      isCorner_side_zero := fun b => (b : Empty).elim
      isCorner_side_one := fun b => (b : Empty).elim }
  have hsimp : SimplyConnectedSpace M.space := by
    obtain ⟨e⟩ := M.homotopyEquivSphere
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (k + 1 + 1))) := by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < k + 1 + 1)
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 1))) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 1))) 1) :=
      SmoothCobordism.Slide.simplyConnectedSpace_sphere
        (by rw [finrank_euclideanSpace_fin]; omega)
    exact e.simplyConnectedSpace
  have hWsc : SimplyConnectedSpace c.total := c.inl.symm.simplyConnectedSpace
  have hsimpT : SimplyConnectedSpace rc.total := hWsc
  have : ConnectedSpace rc.total := inferInstance
  have hc : rc.IsHCobordism := ⟨⟨c.inl, rfl⟩, ⟨c.inr, rfl⟩⟩
  obtain ⟨x⟩ : Nonempty rc.total := PathConnectedSpace.nonempty
  have hπ : Subsingleton (FundamentalGroup rc.total x) := inferInstance
  have hWh : Subsingleton (WhiteheadGroup (FundamentalGroup rc.total x)) := by
    let ψ : FundamentalGroup rc.total x ≃* Multiplicative (Fin 0 → ℤ) :=
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => (mul_one 1).symm }
    have h0 : ∀ y : WhiteheadGroup (FundamentalGroup rc.total x), y = 0 := fun y => by
      have h1 : WhiteheadGroup.map ψ.symm.toMonoidHom
          (WhiteheadGroup.map ψ.toMonoidHom y) = y := by
        rw [WhiteheadGroup.map_map, show ψ.symm.toMonoidHom.comp ψ.toMonoidHom =
          MonoidHom.id _ from MonoidHom.ext fun a => ψ.symm_apply_apply a,
          WhiteheadGroup.map_id]
      rw [← h1, WhiteheadGroup.freeAbelian_eq_zero 0 (WhiteheadGroup.map ψ.toMonoidHom y),
        map_zero]
    exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  obtain ⟨Φ, hΦ0, -, hΦ1⟩ := SmoothCobordism.sCobordism (by omega : 4 ≤ k) rc hc x hWh
  have hstep : ∀ y : M.space, ∃ z : N.space, c.inr z = Φ (y, 1) := by
    intro y
    have h : Φ (y, 1) ∈ range rc.upper := hΦ1 ▸ mem_range_self (f := fun x => Φ (x, 1)) y
    exact h
  have hstep' : ∀ z : N.space, ∃ y : M.space, Φ (y, 1) = c.inr z := by
    intro z
    have h : c.inr z ∈ range fun x => Φ (x, 1) := hΦ1.symm ▸ mem_range_self (f := c.inr) z
    exact h
  choose g hg using hstep
  choose g' hg' using hstep'
  have hinr : Injective c.inr := c.inr_isSmoothEmbedding.isEmbedding.injective
  have hgg' : ∀ z, g (g' z) = z := fun z => hinr ((hg _).trans (hg' z))
  have hg'g : ∀ y, g' (g y) = y := by
    intro y
    have h1 : Φ (g' (g y), 1) = Φ (y, 1) := (hg' _).trans (hg y)
    have h2 := Φ.injective h1
    exact (Prod.mk.inj h2).1
  have hidM : ∀ (X : OrientedHomotopySphere.{0} (k + 1))
      (cs : ChartedSpace (ManifoldHalfSpace (k + 1)) X.space)
      (hcs : ∀ x, cs.chartAt x = (chartAt (Fin (k + 1) → ℝ) x).trans (interiorHalf k))
      (mf : letI := cs; IsManifold (manifoldModel (k + 1)) ∞ X.space),
      (letI := cs; ContMDiff (closedModel (k + 1)) (manifoldModel (k + 1)) ∞
        (id : X.space → X.space)) ∧
      (letI := cs; ContMDiff (manifoldModel (k + 1)) (closedModel (k + 1)) ∞
        (id : X.space → X.space)) := by
    intro X cs hcs mf
    let := cs
    have hnew : ∀ x : X.space, (chartAt (Fin (k + 1) → ℝ) x).trans (interiorHalf k) ∈
        IsManifold.maximalAtlas (manifoldModel (k + 1)) ∞ X.space := by
      intro x
      rw [← hcs x]
      exact IsManifold.chart_mem_maximalAtlas x
    have hih : ContMDiff (closedModel (k + 1)) (manifoldModel (k + 1)) ∞ (halfPoint k) := by
      intro a
      rw [contMDiffAt_iff_target]
      refine ⟨(continuous_halfPoint k).continuousAt, ?_⟩
      have e : extChartAt (manifoldModel (k + 1)) (halfPoint k a) ∘ halfPoint k = unroll k := by
        funext b
        rfl
      rw [e]
      exact (contDiff_unroll k).contMDiff.contMDiffAt
    have hihs : ContMDiffOn (manifoldModel (k + 1)) (closedModel (k + 1)) ∞
        (fun v : ManifoldHalfSpace (k + 1) => roll k v.1) {v | 0 < v.1 0} := by
      have h1 : ContMDiff (manifoldModel (k + 1)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
          (manifoldModel (k + 1)) := (manifoldModel (k + 1)).contMDiff
      exact (contDiffOn_roll k).contMDiffOn.comp h1.contMDiffOn fun v hv => hv
    constructor
    · intro x
      set c₀ := chartAt (Fin (k + 1) → ℝ) x with hc₀
      have hx : x ∈ c₀.source := mem_chart_source _ x
      have he := hnew x
      set e' := c₀.trans (interiorHalf k) with he'
      have h1 : ContMDiffAt (closedModel (k + 1)) (closedModel (k + 1)) ∞ c₀ x :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hx
      have h2 := (hih (c₀ x)).comp x h1
      have hmem : halfPoint k (c₀ x) ∈ e'.target := by
        have : e' x = halfPoint k (c₀ x) := rfl
        rw [← this]
        exact e'.map_source ⟨hx, mem_univ _⟩
      have h3 : ContMDiffAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ e'.symm
          (halfPoint k (c₀ x)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e'.open_target.mem_nhds hmem)
      refine (h3.comp x h2).congr_of_eventuallyEq ?_
      filter_upwards [c₀.open_source.mem_nhds hx] with w hw
      exact (e'.left_inv ⟨hw, mem_univ _⟩).symm
    · intro x
      set c₀ := chartAt (Fin (k + 1) → ℝ) x with hc₀
      have hx : x ∈ c₀.source := mem_chart_source _ x
      have he := hnew x
      set e' := c₀.trans (interiorHalf k) with he'
      have hxe : x ∈ e'.source := ⟨hx, mem_univ _⟩
      have h1 : ContMDiffAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ e' x :=
        (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e'.open_source.mem_nhds hxe)
      have hpos : 0 < (e' x).1 0 := unroll_pos k _
      have h2 := (hihs.contMDiffAt ((isOpen_halfPos k).mem_nhds hpos)).comp x h1
      have hval : roll k (e' x).1 = c₀ x := roll_unroll k _
      have h3 : ContMDiffAt (closedModel (k + 1)) (closedModel (k + 1)) ∞ c₀.symm
          (roll k (e' x).1) := by
        rw [hval]
        exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
          (c₀.map_source hx)
      refine (h3.comp x h2).congr_of_eventuallyEq ?_
      filter_upwards [c₀.open_source.mem_nhds hx] with w hw
      have : roll k (e' w).1 = c₀ w := roll_unroll k _
      change w = c₀.symm (roll k (e' w).1)
      rw [this, c₀.left_inv hw]
  have hstd : ContMDiff (manifoldModel (k + 2)) (cobordismModel (k + 1)) ∞ (standardCorner k) := by
    intro a
    rw [contMDiffAt_iff_target]
    have hc : Continuous (standardCorner k) := by
      rw [← continuousOn_univ]
      exact (standardCorner k).continuousOn
    refine ⟨hc.continuousAt, ?_⟩
    have e : extChartAt (cobordismModel (k + 1)) (standardCorner k a) ∘ standardCorner k =
        (fun v : Fin (k + 2) → ℝ => (unroll k ((frontEquiv k).symm v).1, timeVec (v 0))) ∘
          manifoldModel (k + 2) := by
      funext b
      rfl
    rw [e]
    have h1 : ContMDiff (manifoldModel (k + 2)) 𝓘(ℝ, Fin (k + 2) → ℝ) ∞
        (manifoldModel (k + 2)) := (manifoldModel (k + 2)).contMDiff
    have h2 : ContDiff ℝ ∞ fun v : Fin (k + 2) → ℝ =>
        (unroll k ((frontEquiv k).symm v).1, timeVec (v 0)) :=
      ((contDiff_unroll k).comp (contDiff_fst.comp (frontEquiv k).symm.contDiff)).prodMk
        (contDiff_timeVec.comp (contDiff_apply ℝ (fun _ : Fin (k + 2) => ℝ) 0))
    have h3 : ContMDiffAt 𝓘(ℝ, Fin (k + 2) → ℝ)
        𝓘(ℝ, (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞
        (fun v : Fin (k + 2) → ℝ => (unroll k ((frontEquiv k).symm v).1, timeVec (v 0)))
        (manifoldModel (k + 2) a) := h2.contMDiff.contMDiffAt
    exact h3.comp a h1.contMDiffAt
  have hstds : ContMDiffOn (cobordismModel (k + 1)) (manifoldModel (k + 2)) ∞
      (standardCorner k).symm (standardCorner k).target := by
    intro y hy
    refine (contMDiffWithinAt_iff_target.2 ⟨(standardCorner k).continuousOn_symm y hy, ?_⟩)
    have e : extChartAt (manifoldModel (k + 2)) ((standardCorner k).symm y) ∘
        (standardCorner k).symm =
        (fun w : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) =>
          frontEquiv k (roll k w.1, w.2 0)) ∘ cobordismModel (k + 1) := by
      funext z
      rfl
    rw [e]
    have h1 : ContMDiff (cobordismModel (k + 1))
        𝓘(ℝ, (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞ (cobordismModel (k + 1)) :=
      (cobordismModel (k + 1)).contMDiff
    have h2 : ContDiffOn ℝ ∞ (fun w : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) =>
        frontEquiv k (roll k w.1, w.2 0)) {w | 0 < w.1 0} :=
      (frontEquiv k).contDiff.comp_contDiffOn
        (((contDiffOn_roll k).comp contDiff_fst.contDiffOn fun _ hw => hw).prodMk
          ((contDiff_euclidean.1 contDiff_id 0).comp contDiff_snd).contDiffOn)
    exact h2.contMDiffOn.comp h1.contMDiffOn (fun z hz => hz) y hy
  have hON : ContMDiff (manifoldModel (k + 2)) (cobordismModel (k + 1)) ∞
      (id : c.total → W) := by
    intro x
    set c₀ := chartAt (ManifoldHalfSpace (k + 2)) x with hc₀
    have hx : x ∈ c₀.source := mem_chart_source _ x
    set e' := c₀.trans (standardCorner k) with he'
    have he : e' ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W :=
      IsManifold.chart_mem_maximalAtlas (I := cobordismModel (k + 1)) (M := W) x
    have h1 : ContMDiffAt (manifoldModel (k + 2)) (manifoldModel (k + 2)) ∞ c₀ x :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hx
    have h2 := (hstd (c₀ x)).comp x h1
    have hmem : standardCorner k (c₀ x) ∈ e'.target := e'.map_source ⟨hx, mem_univ _⟩
    have h3 := (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e'.open_target.mem_nhds hmem)
    refine (h3.comp x h2).congr_of_eventuallyEq ?_
    filter_upwards [c₀.open_source.mem_nhds hx] with w hw
    exact (e'.left_inv ⟨hw, mem_univ _⟩).symm
  have hNO : ContMDiff (cobordismModel (k + 1)) (manifoldModel (k + 2)) ∞
      (id : W → c.total) := by
    intro x
    set c₀ := chartAt (ManifoldHalfSpace (k + 2)) x with hc₀
    have hx : x ∈ c₀.source := mem_chart_source _ x
    set e' := c₀.trans (standardCorner k) with he'
    have he : e' ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W :=
      IsManifold.chart_mem_maximalAtlas (I := cobordismModel (k + 1)) (M := W) x
    have hxe : x ∈ e'.source := ⟨hx, mem_univ _⟩
    have h1 := (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e'.open_source.mem_nhds hxe)
    have hmem : e' x ∈ (standardCorner k).target :=
      (standardCorner k).map_source (mem_univ _)
    have h2 := (hstds.contMDiffAt ((standardCorner k).open_target.mem_nhds hmem)).comp x h1
    have hval : (standardCorner k).symm (e' x) = c₀ x := (standardCorner k).left_inv (mem_univ _)
    have h3 : ContMDiffAt (manifoldModel (k + 2)) (manifoldModel (k + 2)) ∞ c₀.symm
        ((standardCorner k).symm (e' x)) := by
      rw [hval]
      exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
        (c₀.map_source hx)
    refine (h3.comp x h2).congr_of_eventuallyEq ?_
    filter_upwards [c₀.open_source.mem_nhds hx] with w hw
    have : (standardCorner k).symm (e' w) = c₀ w := (standardCorner k).left_inv (mem_univ _)
    change w = c₀.symm ((standardCorner k).symm (e' w))
    rw [this, c₀.left_inv hw]
  have hMa := (hidM M csM hcsM mfM).1
  have hMb := (hidM M csM hcsM mfM).2
  have hNa := (hidM N csN hcsN mfN).1
  have hF : ContMDiff (closedModel (k + 1)) (manifoldModel (k + 2)) ∞
      (fun y : M.space => (Φ (y, 1) : c.total)) := by
    have h1 : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞
        (fun y : M.space => (Φ (y, 1) : W)) := by
      have h : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞
          (fun y : VM => (y, (1 : unitInterval))) := contMDiff_id.prodMk contMDiff_const
      exact Φ.contMDiff.comp h
    exact (hNO.comp h1).comp hMa
  have hgc : Continuous g := by
    refine c.inr_isSmoothEmbedding.isEmbedding.continuous_iff.2 ?_
    have e : c.inr ∘ g = fun y : M.space => (Φ (y, 1) : c.total) := funext hg
    rw [e]
    exact hF.continuous
  have hgs : ContMDiff (closedModel (k + 1)) (closedModel (k + 1)) ∞ g := by
    refine (ContMDiff.iff_comp_isImmersion c.inr_isSmoothEmbedding.isImmersion).2 ⟨hgc, ?_⟩
    have e : c.inr ∘ g = fun y : M.space => (Φ (y, 1) : c.total) := funext hg
    rw [e]
    exact hF
  have hg's : ContMDiff (closedModel (k + 1)) (closedModel (k + 1)) ∞ g' := by
    have e : g' = fun z : N.space => (Φ.symm (c.inr z)).1 := by
      funext z
      have h : Φ.symm (c.inr z) = (g' z, 1) := by
        rw [← hg' z]
        exact Φ.symm_apply_apply _
      rw [h]
    have h1 : ContMDiff (closedModel (k + 1)) (cobordismModel (k + 1)) ∞
        (fun z : N.space => (c.inr z : W)) :=
      hON.comp c.inr_isSmoothEmbedding.isImmersion.contMDiff
    have h2 : ContMDiff (closedModel (k + 1)) (manifoldModel (k + 1)) ∞
        (fun z : N.space => ((Φ.symm (c.inr z)).1 : M.space)) := by
      have h : ContMDiff (cobordismModel (k + 1)) (manifoldModel (k + 1)) ∞
          (fun p : VM × unitInterval => p.1) := contMDiff_fst
      exact (h.comp Φ.symm.contMDiff).comp h1
    rw [e]
    exact hMb.comp h2
  exact ⟨{ toFun := g
           invFun := g'
           left_inv := hg'g
           right_inv := hgg'
           contMDiff_toFun := hgs
           contMDiff_invFun := hg's }⟩

end Novikov.Cap
