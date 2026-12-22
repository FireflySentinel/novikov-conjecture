module

public import Novikov.HomotopySphere.EvenSurgery.KinkModel
public import Novikov.SmoothCobordism.Slide.NormalOrientation
public import Novikov.SmoothCobordism.Slide.Orientation
public import Novikov.SmoothCobordism.Whitney.Immersion
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide

section Orientation

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℝ, E) ∞ V]

theorem nonempty_manifoldOrientation_of_simplyConnected [SimplyConnectedSpace V] :
    Nonempty (ManifoldOrientation E V) := by
  have : LocallyPathConnectedSpace V := ChartedSpace.locallyPathConnectedSpace E V
  have hi : ∀ y : V, (modelWithCornersSelf ℝ E).IsInteriorPoint y :=
    fun y => BoundarylessManifold.isInteriorPoint
  let U : V → Set V := fun x => (chartAt E x).source
  have hU : ∀ x, IsOpen (U x) := fun x => (chartAt E x).open_source
  have hmem : ∀ x, x ∈ U x := fun x => mem_chart_source E x
  let g : V → V → ℤˣ := fun x y => unitSign (chartDet 𝓘(ℝ, E) x y)
  have hsq : ∀ a : ℤˣ, a * a = 1 := Int.units_mul_self
  have hratio : ∀ x z w, w ∈ U x → w ∈ U z →
      g x w * g z w = unitSign (transitionDet 𝓘(ℝ, E) x z w) := by
    intro x z w hx hz
    simp only [g]
    rw [chartDet_eq 𝓘(ℝ, E) hx hz (hi w), unitSign_mul (transitionDet_ne_zero _ hx hz (hi w))
      (chartDet_ne_zero _ hz (hi w)), mul_assoc, hsq, mul_one]
  have hg : ∀ x z, ∀ y ∈ U x ∩ U z, ∀ᶠ w in 𝓝 y, g x w * g z w = g x y * g z y := by
    intro x z y hy
    have h₁ := unitSign_eventually_eq (continuousAt_transitionDet 𝓘(ℝ, E) hy.1 hy.2 (hi y))
      (transitionDet_ne_zero _ hy.1 hy.2 (hi y))
    have h₃ : ∀ᶠ w in 𝓝 y, w ∈ U x ∩ U z := ((hU x).inter (hU z)).mem_nhds hy
    filter_upwards [h₁, h₃] with w hw₁ hw₃
    rw [hratio x z w hw₃.1 hw₃.2, hratio x z y hy.1 hy.2]
    exact hw₁
  have hself : ∀ x, g x x = 1 := fun x => by
    have h1 : unitSign 1 = 1 := by simp [unitSign]
    simp only [g]
    rw [chartDet_self _ _ (hi x), h1]
  obtain ⟨sign, hsign⟩ := exists_sign_of_cocycle U hU hmem g hg hself
  refine ⟨⟨sign, fun x => ?_⟩⟩
  filter_upwards [hsign x, (hU x).mem_nhds (hmem x)] with y hy hyU
  change ((sign y : ℤˣ) : ℤ) = ((sign x : ℤˣ) : ℤ) *
    (SignType.sign (chartDet 𝓘(ℝ, E) x y) : ℤ)
  rw [hy, ← coe_unitSign (chartDet_ne_zero _ hyU (hi y)), ← Units.val_mul]

variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
  [ChartedSpace F M]

def pullbackNormalOrientation (oV : ManifoldOrientation E V) (oM : ManifoldOrientation F M)
    (h : M → V) (hc : Continuous h) : NormalOrientation F 𝓘(ℝ, E) h where
  sign y := oV.sign (h y) * oM.sign y
  compatible x := by
    filter_upwards [hc.continuousAt.eventually (oV.compatible (h x)), oM.compatible x]
      with y h₁ h₂
    rw [Units.val_mul, Units.val_mul, h₁, h₂]
    have hsq : ((oM.sign x : ℤˣ) : ℤ) * (oM.sign x : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    ring

end Orientation

section Arcs

variable {m : ℕ}

theorem exists_generic_vector (hm : 3 ≤ m) (A C : EuclideanSpace ℝ (Fin m))
    {Z : Set (EuclideanSpace ℝ (Fin m))} (hZ : Z.Finite) {c : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc : ContDiff ℝ 1 c) :
    ∃ w : EuclideanSpace ℝ (Fin m), w ∉ range (fun t : ℝ => t • (C - A)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, A + t • (C - A) + (t * (1 - t)) • w ∉ Z) ∧
      ∀ s : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, A + t • (C - A) + (t * (1 - t)) • w ≠ c s := by
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, t * (1 - t) ≠ 0 := fun t ht =>
    (mul_pos ht.1 (sub_pos.2 ht.2)).ne'
  have hsolve : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w y : EuclideanSpace ℝ (Fin m),
      A + t • (C - A) + (t * (1 - t)) • w = y →
        (t * (1 - t))⁻¹ • (y - A - t • (C - A)) = w := by
    intro t ht w y h
    rw [← h, show A + t • (C - A) + (t * (1 - t)) • w - A - t • (C - A) = (t * (1 - t)) • w by
      abel, inv_smul_smul₀ (hne t ht)]
  set B₀ : Set (EuclideanSpace ℝ (Fin m)) := range fun t : ℝ => t • (C - A)
  set B₁ : Set (EuclideanSpace ℝ (Fin m)) :=
    ⋃ z ∈ Z, (fun t : ℝ => (t * (1 - t))⁻¹ • (z - A - t • (C - A))) '' Ioo 0 1
  set B₂ : Set (EuclideanSpace ℝ (Fin m)) :=
    (fun p : ℝ × ℝ => (p.2 * (1 - p.2))⁻¹ • (c p.1 - A - p.2 • (C - A))) '' (univ ×ˢ Ioo 0 1)
  have hinv : ContDiffOn ℝ 1 (fun t : ℝ => (t * (1 - t))⁻¹) (Ioo 0 1) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn.inv hne
  have h₀ : dimH B₀ ≤ 1 := by
    refine (Differentiable.dimH_range_le (differentiable_id.smul_const (C - A))).trans ?_
    rw [finrank_self, Nat.cast_one]
  have h₁ : dimH B₁ ≤ 1 := by
    rw [show dimH B₁ = ⨆ z ∈ Z, dimH ((fun t : ℝ =>
      (t * (1 - t))⁻¹ • (z - A - t • (C - A))) '' Ioo 0 1) from dimH_bUnion hZ.countable _]
    refine iSup₂_le fun z _ => ?_
    have h : ContDiffOn ℝ 1 (fun t : ℝ => (t * (1 - t))⁻¹ • (z - A - t • (C - A))) (Ioo 0 1) :=
      hinv.smul (contDiff_const.sub (contDiff_id.smul contDiff_const)).contDiffOn
    refine (h.differentiableOn one_ne_zero).dimH_image_le.trans ((dimH_mono (subset_univ _)).trans ?_)
    exact Real.dimH_univ.le
  have h₂ : dimH B₂ ≤ 2 := by
    have h : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (p.2 * (1 - p.2))⁻¹ • (c p.1 - A - p.2 • (C - A)))
        (univ ×ˢ Ioo 0 1) := by
      refine (hinv.comp contDiffOn_snd fun p hp => hp.2).smul ?_
      exact (((hc.comp contDiff_fst).sub contDiff_const).sub
        (contDiff_snd.smul contDiff_const)).contDiffOn
    refine (h.differentiableOn one_ne_zero).dimH_image_le.trans
      ((dimH_mono (subset_univ _)).trans ?_)
    rw [Real.dimH_univ_eq_finrank, finrank_prod, finrank_self]
    norm_num
  have hdim : dimH (B₀ ∪ B₁ ∪ B₂) < finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [dimH_union, dimH_union, finrank_euclideanSpace_fin]
    have h2 : (2 : ENNReal) < m := by exact_mod_cast (show 2 < m by omega)
    have h1 : (1 : ENNReal) < m := by exact_mod_cast (show 1 < m by omega)
    exact max_lt (max_lt (h₀.trans_lt h1) (h₁.trans_lt h1)) (h₂.trans_lt h2)
  obtain ⟨w, hw⟩ := (dense_compl_of_dimH_lt_finrank hdim).nonempty
  simp only [mem_compl_iff, mem_union, not_or] at hw
  refine ⟨w, hw.1.1, fun t ht hz => hw.1.2 ?_, fun s t ht h => hw.2 ?_⟩
  · exact mem_iUnion₂.2 ⟨_, hz, t, ht, hsolve t ht w _ rfl⟩
  · exact ⟨(s, t), ⟨mem_univ _, ht⟩, hsolve t ht w _ h⟩

def quadraticArc (A C w : EuclideanSpace ℝ (Fin m)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  A + t • (C - A) + (t * (1 - t)) • w

theorem contDiff_quadraticArc (A C w : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ ∞ (quadraticArc A C w) :=
  (contDiff_const.add (contDiff_id.smul contDiff_const)).add
    ((contDiff_id.mul (contDiff_const.sub contDiff_id)).smul contDiff_const)

theorem injective_quadraticArc {A C w : EuclideanSpace ℝ (Fin m)} (hAC : A ≠ C)
    (hw : w ∉ range fun t : ℝ => t • (C - A)) : Injective (quadraticArc A C w) := by
  intro s t h
  by_contra hst
  have h' : (s - t) • ((C - A) + (1 - s - t) • w) = 0 := by
    have e : (s - t) • ((C - A) + (1 - s - t) • w) =
        quadraticArc A C w s - quadraticArc A C w t := by
      simp only [quadraticArc]
      module
    rw [e, h, sub_self]
  have h₂ := (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hst)
  rcases eq_or_ne (1 - s - t) 0 with h0 | h0
  · rw [h0, zero_smul, add_zero] at h₂
    exact hAC (sub_eq_zero.1 h₂).symm
  · refine hw ⟨-(1 - s - t)⁻¹, ?_⟩
    have h₃ : (1 - s - t) • w = -(C - A) := eq_neg_of_add_eq_zero_right h₂
    calc -(1 - s - t)⁻¹ • (C - A) = (1 - s - t)⁻¹ • (1 - s - t) • w := by
          rw [h₃, neg_smul, smul_neg]
      _ = w := inv_smul_smul₀ h0 w

theorem hasDerivAt_quadraticArc (A C w : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (quadraticArc A C w) ((C - A) + (1 - 2 * t) • w) t := by
  have h₁ := ((hasDerivAt_id t).smul_const (C - A)).const_add A
  have h₂ := ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).smul_const w
  refine (h₁.add h₂).congr_deriv ?_
  simp only [id_eq, one_smul]
  rw [show 1 * (1 - t) + t * -1 = 1 - 2 * t by ring]

theorem quadraticArc_deriv_ne_zero {A C w : EuclideanSpace ℝ (Fin m)} (hAC : A ≠ C)
    (hw : w ∉ range fun t : ℝ => t • (C - A)) (t : ℝ) : (C - A) + (1 - 2 * t) • w ≠ 0 := by
  intro h
  rcases eq_or_ne (1 - 2 * t) 0 with h0 | h0
  · rw [h0, zero_smul, add_zero] at h
    exact hAC (sub_eq_zero.1 h).symm
  · refine hw ⟨-(1 - 2 * t)⁻¹, ?_⟩
    have h₃ : (1 - 2 * t) • w = -(C - A) := eq_neg_of_add_eq_zero_right h
    calc -(1 - 2 * t)⁻¹ • (C - A) = (1 - 2 * t)⁻¹ • (1 - 2 * t) • w := by
          rw [h₃, neg_smul, smul_neg]
      _ = w := inv_smul_smul₀ h0 w

theorem quadraticArc_zero (A C w : EuclideanSpace ℝ (Fin m)) : quadraticArc A C w 0 = A := by
  simp [quadraticArc]

theorem quadraticArc_one (A C w : EuclideanSpace ℝ (Fin m)) : quadraticArc A C w 1 = C := by
  simp [quadraticArc]

end Arcs

section Sphere

variable {q : ℕ}

local notation "EM" => EuclideanSpace ℝ (Fin (q + 3))
local notation "S" => HandleSphere (q + 4)

instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 4))) = q + 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem infinite_handleSphere : Infinite (HandleSphere (q + 4)) := by
  have : Infinite (Icc (0 : ℝ) 1) := (Icc_infinite zero_lt_one).to_subtype
  refine Infinite.of_injective (fun t : Icc (0 : ℝ) 1 =>
    (⟨WithLp.toLp 2 (Fin.cons (t : ℝ) (Fin.cons (Real.sqrt (1 - (t : ℝ) ^ 2)) 0)), ?_⟩ :
      HandleSphere (q + 4))) fun s t h => ?_
  · have ht : 0 ≤ 1 - (t : ℝ) ^ 2 := by
      have h₁ := t.2.1
      have h₂ := t.2.2
      nlinarith
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [Real.sq_sqrt ht]
  · have h₁ := congrArg (fun v : HandleSphere (q + 4) =>
      (v : EuclideanSpace ℝ (Fin (q + 4))) 0) h
    exact Subtype.ext h₁

theorem exists_chart_of_finite {F : Set (HandleSphere (q + 4))} (hF : F.Finite) :
    ∃ x : HandleSphere (q + 4), F ⊆ (chartAt (EuclideanSpace ℝ (Fin (q + 3))) x).source ∧
      (chartAt (EuclideanSpace ℝ (Fin (q + 3))) x).target = univ := by
  have := infinite_handleSphere (q := q)
  obtain ⟨y, hy⟩ := (hF.image fun v => -v).exists_notMem
  refine ⟨y, fun v hv => ?_, stereographic'_target (-y)⟩
  change v ∈ (stereographic' (q + 3) (-y)).source
  rw [stereographic'_source]
  intro h
  rw [mem_singleton_iff] at h
  exact hy ⟨v, hv, by rw [h]; exact neg_neg y⟩

theorem contMDiff_chart_symm_of_target {x : HandleSphere (q + 4)}
    (hx : (chartAt (EuclideanSpace ℝ (Fin (q + 3))) x).target = univ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 3))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 3))) ∞
      (chartAt (EuclideanSpace ℝ (Fin (q + 3))) x).symm := by
  rw [← contMDiffOn_univ, ← hx]
  exact contMDiffOn_chart_symm

theorem exists_embedded_quadratic {x : HandleSphere (q + 4)}
    (hx : (chartAt (EuclideanSpace ℝ (Fin (q + 3))) x).target = univ)
    {A C w : EuclideanSpace ℝ (Fin (q + 3))} (hAC : A ≠ C)
    (hw : w ∉ range fun t : ℝ => t • (C - A)) :
    IsEmbeddedArc (EuclideanSpace ℝ (Fin (q + 3)))
      fun t => (chartAt (EuclideanSpace ℝ (Fin (q + 3))) x).symm (quadraticArc A C w t) := by
  set χ := chartAt (EuclideanSpace ℝ (Fin (q + 3))) x with hχ
  have hs := contMDiff_chart_symm_of_target hx
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) ∞ (quadraticArc A C w) :=
    (contDiff_quadraticArc A C w).contMDiff
  refine ⟨hs.comp hc, fun s _ t _ h => injective_quadraticArc hAC hw ?_, fun t _ => ?_⟩
  · have hm : ∀ u, quadraticArc A C w u ∈ χ.target := fun u => hx.symm ▸ mem_univ _
    rw [← χ.right_inv (hm s), ← χ.right_inv (hm t)]
    exact congrArg χ h
  · have hm : quadraticArc A C w t ∈ χ.target := hx.symm ▸ mem_univ _
    have hd := hasDerivAt_quadraticArc A C w t
    have hsd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EM) χ.symm (quadraticArc A C w t) :=
      (hs _).mdifferentiableAt (by simp)
    have hχd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EM) χ (χ.symm (quadraticArc A C w t)) :=
      mdifferentiableAt_chartAt_of_mem _ (χ.map_target hm)
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) (χ.symm ∘ quadraticArc A C w) t :=
      ((hs.comp hc) t).mdifferentiableAt (by simp)
    intro h0
    have he : χ ∘ (χ.symm ∘ quadraticArc A C w) = quadraticArc A C w := funext fun u =>
      χ.right_inv (hx.symm ▸ mem_univ _)
    have hcomp := mfderiv_comp t (I'' := 𝓘(ℝ, EM)) (g := χ)
      (f := χ.symm ∘ quadraticArc A C w) hχd hcd
    rw [he, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at hcomp
    have h1 := DFunLike.congr_fun hcomp (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) (χ.symm ∘ quadraticArc A C w) t = 0 at h0
    rw [h0] at h1
    refine quadraticArc_deriv_ne_zero hAC hw t ?_
    change (1 : ℝ) • ((C - A) + (1 - 2 * t) • w) = _ at h1
    rw [one_smul] at h1
    exact h1.trans (map_zero (show EM →L[ℝ] EM from
      mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) χ (χ.symm (quadraticArc A C w t))))

theorem exists_two_arcs {F : Set (HandleSphere (q + 4))} (hF : F.Finite)
    {a b c d : HandleSphere (q + 4)} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F)
    (hac : a ≠ c) (hdb : d ≠ b) (had : a ≠ d) (hcd : c ≠ d) (hab : a ≠ b) (hcb : c ≠ b) :
    ∃ γ γ' : ℝ → HandleSphere (q + 4),
      IsEmbeddedArc (EuclideanSpace ℝ (Fin (q + 3))) γ ∧
      IsEmbeddedArc (EuclideanSpace ℝ (Fin (q + 3))) γ' ∧
      γ 0 = a ∧ γ 1 = c ∧ γ' 0 = d ∧ γ' 1 = b ∧ Disjoint (γ '' Icc 0 1) (γ' '' Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ F) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, γ' t ∉ F := by
  obtain ⟨x, hFx, hx⟩ := exists_chart_of_finite hF
  set χ := chartAt (EuclideanSpace ℝ (Fin (q + 3))) x with hχ
  have hinj : ∀ u ∈ F, ∀ v ∈ F, χ u = χ v → u = v := fun u hu v hv h =>
    χ.injOn (hFx hu) (hFx hv) h
  have hAC : χ a ≠ χ c := fun h => hac (hinj a ha c hc h)
  have hDB : χ d ≠ χ b := fun h => hdb (hinj d hd b hb h)
  have hZ : (χ '' F).Finite := hF.image χ
  obtain ⟨w, hw, hwZ, -⟩ := exists_generic_vector (by omega) (χ a) (χ c) hZ
    (c := fun _ => χ a) contDiff_const
  obtain ⟨w', hw', hwZ', hwc⟩ := exists_generic_vector (by omega) (χ d) (χ b) hZ
    (c := quadraticArc (χ a) (χ c) w)
    ((contDiff_quadraticArc _ _ _).of_le (mod_cast le_top))
  have hback : ∀ u, χ (χ.symm u) = u := fun u => χ.right_inv (hx.symm ▸ mem_univ _)
  have havoid : ∀ (A C v : EuclideanSpace ℝ (Fin (q + 3))),
      (∀ t ∈ Ioo (0 : ℝ) 1, A + t • (C - A) + (t * (1 - t)) • v ∉ χ '' F) →
        ∀ t ∈ Ioo (0 : ℝ) 1, χ.symm (quadraticArc A C v t) ∉ F := by
    intro A C v h t ht hm
    exact h t ht ⟨_, hm, hback _⟩
  have hγ := havoid _ _ _ hwZ
  have hγ' := havoid _ _ _ hwZ'
  have e0 : ∀ u ∈ F, χ.symm (χ u) = u := fun u hu => χ.left_inv (hFx hu)
  refine ⟨_, _, exists_embedded_quadratic hx hAC hw, exists_embedded_quadratic hx hDB hw',
    ?_, ?_, ?_, ?_, ?_, hγ, hγ'⟩
  · rw [quadraticArc_zero, e0 a ha]
  · rw [quadraticArc_one, e0 c hc]
  · rw [quadraticArc_zero, e0 d hd]
  · rw [quadraticArc_one, e0 b hb]
  · rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    have h' : quadraticArc (χ d) (χ b) w' t = quadraticArc (χ a) (χ c) w s := by
      have := congrArg χ h
      rwa [hback, hback] at this
    by_cases htI : t ∈ Ioo (0 : ℝ) 1
    · exact hwc s t htI h'
    have htend : ∃ u ∈ F, (u = d ∨ u = b) ∧ quadraticArc (χ d) (χ b) w' t = χ u := by
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · exact ⟨d, hd, Or.inl rfl, by rw [← h0, quadraticArc_zero]⟩
      · have h1 : t = 1 := le_antisymm ht.2 (not_lt.1 fun h1 => htI ⟨h0, h1⟩)
        exact ⟨b, hb, Or.inr rfl, by rw [h1, quadraticArc_one]⟩
    obtain ⟨u, hu, hudb, huv⟩ := htend
    rw [huv] at h'
    by_cases hsI : s ∈ Ioo (0 : ℝ) 1
    · refine hγ s hsI ?_
      rw [← h', e0 u hu]
      exact hu
    have hsend : s = 0 ∨ s = 1 := by
      rcases eq_or_lt_of_le hs.1 with h0 | h0
      · exact Or.inl h0.symm
      · exact Or.inr (le_antisymm hs.2 (not_lt.1 fun h1 => hsI ⟨h0, h1⟩))
    rcases hsend with rfl | rfl
    · rw [quadraticArc_zero] at h'
      have := hinj u hu a ha h'
      rcases hudb with rfl | rfl
      · exact had this.symm
      · exact hab this.symm
    · rw [quadraticArc_one] at h'
      have := hinj u hu c hc h'
      rcases hudb with rfl | rfl
      · exact hcd this.symm
      · exact hcb this.symm

end Sphere

section Removal

variable {q : ℕ} {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV]
  [FiniteDimensional ℝ EV] [TopologicalSpace V] [T2Space V] [ChartedSpace EV V]
  [IsManifold 𝓘(ℝ, EV) ∞ V]

local notation "EM" => EuclideanSpace ℝ (Fin (q + 3))
local notation "S" => HandleSphere (q + 4)

omit [T2Space V] in
theorem exists_chartSlice (hdim : finrank ℝ EV = 2 * (q + 3))
    (g : C(HandleSphere (q + 4), V))
    (hg : IsGenericImmersion (EuclideanSpace ℝ (Fin (q + 3))) 𝓘(ℝ, EV) g)
    (p : HandleSphere (q + 4)) :
    ∃ (G : EuclideanSpace ℝ (Fin (q + 3)) × EuclideanSpace ℝ (Fin (q + 3)) → EV) (r : ℝ),
      0 < r ∧ ContDiffOn ℝ ∞ G (ball 0 r) ∧ InjOn G (ball 0 r) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (q + 3)) × EuclideanSpace ℝ (Fin (q + 3))) r,
        Injective (fderiv ℝ G z) ∧ G z ∈ (chartAt EV (g p)).target) ∧
      ∀ u : EuclideanSpace ℝ (Fin (q + 3)), ‖u‖ < r →
        let s := (chartAt (EuclideanSpace ℝ (Fin (q + 3))) p).symm
          (chartAt (EuclideanSpace ℝ (Fin (q + 3))) p p + u)
        g s ∈ (chartAt EV (g p)).source ∧ G (u, 0) = chartAt EV (g p) (g s) := by
  set χ := chartAt (EuclideanSpace ℝ (Fin (q + 3))) p with hχ
  set κ := chartAt EV (g p) with hκ
  set u₀ := χ p with hu₀
  have htarget : χ.target = univ := stereographic'_target (-p)
  have hsymm : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EM) ∞ χ.symm := contMDiff_chart_symm_of_target htarget
  have hpχ : p ∈ χ.source := mem_chart_source _ p
  have hp0 : χ.symm u₀ = p := χ.left_inv hpχ
  set c : EM → S := fun u => χ.symm (u₀ + u) with hc
  have hcs : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EM) ∞ c :=
    hsymm.comp (contDiff_const.add contDiff_id).contMDiff
  have hc0 : c 0 = p := by
    change χ.symm (u₀ + 0) = p
    rw [add_zero, hp0]
  set Ω : Set EM := (g ∘ c) ⁻¹' κ.source with hΩ
  have hΩo : IsOpen Ω := κ.open_source.preimage (g.continuous.comp hcs.continuous)
  have h0Ω : (0 : EM) ∈ Ω := by
    change g (c 0) ∈ κ.source
    rw [hc0]
    exact mem_chart_source EV (g p)
  set h : EM → EV := fun u => κ (g (c u)) with hh
  have hhs : ContDiffOn ℝ ∞ h Ω := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact (contMDiffOn_chart (I := 𝓘(ℝ, EV)) (n := ∞) (x := g p)).comp
      (hg.contMDiff.comp hcs).contMDiffOn fun u hu => hu
  have hdh : Injective (fderiv ℝ h 0) := by
    have hu0 : u₀ + 0 ∈ χ.target := htarget.symm ▸ mem_univ _
    have hsd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EM) c 0 := (hcs 0).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EV) g (c 0) :=
      (hg.contMDiff (c 0)).mdifferentiableAt (by simp)
    have hmem : g (c 0) ∈ κ.source := h0Ω
    have hκd : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) κ (g (c 0)) :=
      mdifferentiableAt_chartAt_of_mem _ hmem
    have h₁ : mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) h 0 =
        (mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) κ (g (c 0))).comp
          ((mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g (c 0)).comp (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) c 0)) := by
      have h₂ := mfderiv_comp (0 : EM) hgd hsd
      have h₃ := mfderiv_comp (I'' := 𝓘(ℝ, EV)) (g := κ) (f := g ∘ c) (0 : EM) hκd
        (hgd.comp (0 : EM) hsd)
      rw [h₂] at h₃
      exact h₃
    have hci : Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) c 0) := by
      have he : χ ∘ c = fun u => u₀ + u := funext fun u => χ.right_inv (htarget.symm ▸ mem_univ _)
      have hχd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EM) χ (c 0) :=
        mdifferentiableAt_chartAt_of_mem _ (χ.map_target hu0)
      have h₂ := mfderiv_comp (I'' := 𝓘(ℝ, EM)) (g := χ) (f := c) (0 : EM) hχd hsd
      rw [he, mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id] at h₂
      intro v w hvw
      have h₃ := DFunLike.congr_fun h₂ v
      have h₄ := DFunLike.congr_fun h₂ w
      exact h₃.trans ((congrArg _ hvw).trans h₄.symm)
    have hgi : Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g (c 0)) := hg.injective_mfderiv _
    have hκi : Injective (mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) κ (g (c 0))) :=
      (mdifferentiable_chart (I := 𝓘(ℝ, EV)) (g p)).mfderiv_injective hmem
    rw [mfderiv_eq_fderiv] at h₁
    intro v w hvw
    have h₄ := (DFunLike.congr_fun h₁ v).symm.trans (hvw.trans (DFunLike.congr_fun h₁ w))
    exact hci (hgi (hκi h₄))
  set dh : EM →L[ℝ] EV := fderiv ℝ h 0 with hdhdef
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range dh.toLinearMap)
  have hQr : finrank ℝ Q = q + 3 := by
    have h₁ := Submodule.finrank_add_eq_of_isCompl hQ
    rw [LinearMap.finrank_range_of_inj (f := dh.toLinearMap) hdh, finrank_euclideanSpace_fin,
      hdim] at h₁
    omega
  let eQ : EM ≃ₗ[ℝ] Q := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin, hQr])
  set L : EM →L[ℝ] EV := (Q.subtype.comp eQ.toLinearMap).toContinuousLinearMap with hL
  set G : EM × EM → EV := fun z => h z.1 + L z.2 with hG
  have hGs : ContDiffOn ℝ ∞ G (Ω ×ˢ univ) :=
    (hhs.comp contDiffOn_fst fun z hz => hz.1).add (L.contDiff.comp contDiff_snd).contDiffOn
  have hG0 : ContDiffAt ℝ ∞ G 0 :=
    hGs.contDiffAt ((hΩo.prod isOpen_univ).mem_nhds ⟨h0Ω, mem_univ _⟩)
  have hGd : HasFDerivAt G (dh.coprod L) 0 := by
    have h₁ : HasFDerivAt h dh 0 :=
      ((hhs.contDiffAt (hΩo.mem_nhds h0Ω)).differentiableAt (by simp)).hasFDerivAt
    have h₂ := (h₁.comp (0 : EM × EM) hasFDerivAt_fst).add
      (L.hasFDerivAt.comp (0 : EM × EM) hasFDerivAt_snd)
    refine h₂.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  have hinj : Injective (dh.coprod L) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h₁ : dh v.1 = -L v.2 := eq_neg_of_add_eq_zero_left hv
    have h₂ : dh v.1 ∈ Q := h₁ ▸ neg_mem (eQ v.2).2
    have h₃ : dh v.1 = 0 :=
      Submodule.disjoint_def.1 hQ.disjoint _ (LinearMap.mem_range_self _ _) h₂
    have h₄ : L v.2 = 0 := by
      rw [h₃, eq_comm, neg_eq_zero] at h₁
      exact h₁
    have h₅ : eQ v.2 = 0 := Subtype.ext h₄
    exact Prod.ext (hdh (h₃.trans (map_zero _).symm)) (eQ.map_eq_zero_iff.1 h₅)
  let D₀ : (EM × EM) ≃L[ℝ] EV := (LinearEquiv.ofInjectiveOfFinrankEq
    (dh.coprod L).toLinearMap hinj (by
      rw [finrank_prod, finrank_euclideanSpace_fin, hdim, two_mul])).toContinuousLinearEquiv
  have hD₀ : (D₀ : EM × EM →L[ℝ] EV) = dh.coprod L := ContinuousLinearMap.ext fun _ => rfl
  have hGd' : HasFDerivAt G (D₀ : EM × EM →L[ℝ] EV) 0 := hD₀.symm ▸ hGd
  set Φ := hG0.toOpenPartialHomeomorph G hGd' (by simp) with hΦ
  have hΦc : (Φ : EM × EM → EV) = G := hG0.toOpenPartialHomeomorph_coe hGd' (by simp)
  have h0Φ : (0 : EM × EM) ∈ Φ.source := hG0.mem_toOpenPartialHomeomorph_source hGd' (by simp)
  set δ : EM × EM → ℝ := fun z =>
    ((D₀.symm : EV →L[ℝ] EM × EM).comp (fderiv ℝ G z)).det with hδ
  have hδc : ContinuousAt δ 0 := by
    refine ContinuousLinearMap.continuous_det.continuousAt.comp ?_
    exact continuousAt_const.clm_comp (hG0.fderiv_right (m := 0) (by simp)).continuousAt
  have hδ0 : δ 0 = 1 := by
    have h₁ : (D₀.symm : EV →L[ℝ] EM × EM).comp (fderiv ℝ G 0) =
        ContinuousLinearMap.id ℝ (EM × EM) := by
      rw [hGd'.fderiv]
      exact ContinuousLinearMap.ext fun v => D₀.symm_apply_apply v
    change ContinuousLinearMap.det _ = 1
    rw [h₁]
    exact LinearMap.det_id
  have hev : ∀ᶠ z in 𝓝 (0 : EM × EM), z ∈ Φ.source ∧ z.1 ∈ Ω ∧ G z ∈ κ.target ∧ δ z ≠ 0 := by
    have h₁ : ∀ᶠ z in 𝓝 (0 : EM × EM), z ∈ Φ.source := Φ.open_source.mem_nhds h0Φ
    have h₂ : ∀ᶠ z in 𝓝 (0 : EM × EM), z.1 ∈ Ω :=
      continuousAt_fst.preimage_mem_nhds (hΩo.mem_nhds h0Ω)
    have h₃ : ∀ᶠ z in 𝓝 (0 : EM × EM), G z ∈ κ.target := by
      refine hG0.continuousAt.preimage_mem_nhds (κ.open_target.mem_nhds ?_)
      change h 0 + L 0 ∈ κ.target
      rw [map_zero, add_zero]
      exact κ.map_source h0Ω
    have h₄ : ∀ᶠ z in 𝓝 (0 : EM × EM), δ z ≠ 0 :=
      hδc.eventually_ne (by rw [hδ0]; exact one_ne_zero)
    filter_upwards [h₁, h₂, h₃, h₄] with z a b c d
    exact ⟨a, b, c, d⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨G, r, hr, hGs.mono fun z hz => ⟨(hball z hz).2.1, mem_univ _⟩, ?_, fun z hz => ?_,
    fun u hu => ?_⟩
  · rw [← hΦc]
    exact Φ.injOn.mono fun z hz => (hball z hz).1
  · refine ⟨fun v w hvw => ?_, (hball z hz).2.2.1⟩
    have hd := (hball z hz).2.2.2
    have hunit : IsUnit (((D₀.symm : EV →L[ℝ] EM × EM).comp (fderiv ℝ G z)).toLinearMap) :=
      (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
    have hi := ((Module.End.isUnit_iff _).1 hunit).injective
    exact hi (congrArg D₀.symm hvw)
  · have hz : ((u, 0) : EM × EM) ∈ ball (0 : EM × EM) r := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact hu
    refine ⟨(hball _ hz).2.1, ?_⟩
    change h u + L 0 = _
    rw [map_zero, add_zero]

theorem exists_kink (hdim : finrank ℝ EV = 2 * (q + 3)) (g : C(HandleSphere (q + 4), V))
    (hg : IsGenericImmersion (EuclideanSpace ℝ (Fin (q + 3))) 𝓘(ℝ, EV) g)
    (p : HandleSphere (q + 4)) (hp : p ∉ Prod.fst '' doublePoints g)
    {e : EuclideanSpace ℝ (Fin (q + 3))} (he : ‖e‖ = 1) :
    ∃ c d : HandleSphere (q + 4), c ≠ d ∧ (∀ x ∈ Prod.fst '' doublePoints g, x ≠ c ∧ x ≠ d) ∧
      ∃ (y : V) (D : (EuclideanSpace ℝ (Fin (q + 3)) × EuclideanSpace ℝ (Fin (q + 3))) ≃L[ℝ] EV)
        (T : EuclideanSpace ℝ (Fin (q + 3)) × EuclideanSpace ℝ (Fin (q + 3)) →L[ℝ]
          EuclideanSpace ℝ (Fin (q + 3)) × EuclideanSpace ℝ (Fin (q + 3))),
        ∀ ρ : EuclideanSpace ℝ (Fin (q + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 3)), ρ e = e →
          ∃ g' : C(HandleSphere (q + 4), V), g.Homotopic g' ∧
            IsGenericImmersion (EuclideanSpace ℝ (Fin (q + 3))) 𝓘(ℝ, EV) g' ∧
            doublePoints g' = doublePoints g ∪ {(c, d), (d, c)} ∧
            (∀ x ∈ Prod.fst '' doublePoints g, g' =ᶠ[𝓝 x] g) ∧ g' c = y ∧ g' d = y ∧
            crossingDerivative (EuclideanSpace ℝ (Fin (q + 3))) (EuclideanSpace ℝ (Fin (q + 3)))
                𝓘(ℝ, EV) g' g' c d =
              (D : EM × EM →L[ℝ] EV).comp (((ContinuousLinearMap.id ℝ EM).prodMap
                (ρ.toContinuousLinearEquiv : EM →L[ℝ] EM)).comp T) := by
  obtain ⟨G, r, hr, hGs, hGinj, hGd, hGg⟩ := exists_chartSlice hdim g hg p
  set χ := chartAt (EuclideanSpace ℝ (Fin (q + 3))) p with hχ
  set κ := chartAt EV (g p) with hκ
  set u₀ := χ p with hu₀
  have htarget : χ.target = univ := stereographic'_target (-p)
  have hsymm : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EM) ∞ χ.symm := contMDiff_chart_symm_of_target htarget
  have hpχ : p ∈ χ.source := mem_chart_source _ p
  have hback : ∀ v, χ (χ.symm v) = v := fun v => χ.right_inv (htarget.symm ▸ mem_univ _)
  have hsrc : ∀ v, χ.symm v ∈ χ.source := fun v => χ.map_target (htarget.symm ▸ mem_univ _)
  set Ψ : EM × EM → V := fun z => κ.symm (G z) with hΨ
  have hΨinj : InjOn Ψ (ball 0 r) := by
    intro z hz z' hz' h
    refine hGinj hz hz' ?_
    rw [← κ.right_inv (hGd z hz).2, ← κ.right_inv (hGd z' hz').2]
    exact congrArg κ h
  have hΨs : ContMDiffOn 𝓘(ℝ, EM × EM) 𝓘(ℝ, EV) ∞ Ψ (ball 0 r) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, EV)) (n := ∞) (x := g p)).comp hGs.contMDiffOn
      fun z hz => (hGd z hz).2
  have hmemr : ∀ u : EM, ‖u‖ < r → ((u, 0) : EM × EM) ∈ ball (0 : EM × EM) r := by
    intro u hu
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact hu
  have hΨg : ∀ s ∈ χ.source, ‖χ s - u₀‖ < r → Ψ (χ s - u₀, 0) = g s := by
    intro s hs hu
    have h := hGg _ hu
    have hs' : χ.symm (u₀ + (χ s - u₀)) = s := by
      rw [add_sub_cancel]
      exact χ.left_inv hs
    rw [hs'] at h
    change κ.symm (G _) = _
    rw [h.2]
    exact κ.left_inv h.1
  set D₀ : Set S := χ.source ∩ (fun s => χ s - u₀) ⁻¹' ball 0 r with hD₀
  have hD₀o : IsOpen D₀ :=
    (χ.continuousOn.sub continuousOn_const).isOpen_inter_preimage χ.open_source isOpen_ball
  set W : Set V := (g '' D₀ᶜ)ᶜ with hW
  have hWo : IsOpen W := (hD₀o.isClosed_compl.isCompact.image g.continuous).isClosed.isOpen_compl
  have hΨ0 : Ψ 0 = g p := by
    have h := hΨg p hpχ (by rw [← hu₀, sub_self, norm_zero]; exact hr)
    rwa [← hu₀, sub_self] at h
  have hpW : g p ∈ W := by
    rintro ⟨s, hs, h⟩
    by_cases hsp : s = p
    · refine hs ⟨hsp ▸ hpχ, ?_⟩
      change χ s - u₀ ∈ ball 0 r
      rw [hsp, ← hu₀, sub_self]
      exact mem_ball_self hr
    · exact hp ⟨(p, s), ⟨Ne.symm hsp, h.symm⟩, rfl⟩
  obtain ⟨r', hr', hr'r, hr'W⟩ : ∃ r' > 0, r' ≤ r ∧ ∀ z ∈ ball (0 : EM × EM) r', Ψ z ∈ W := by
    have hc : ContinuousAt Ψ 0 :=
      hΨs.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
    obtain ⟨a, ha, hab⟩ := Metric.eventually_nhds_iff_ball.1
      (hc.preimage_mem_nhds (hWo.mem_nhds (hΨ0.symm ▸ hpW)))
    exact ⟨min a r, lt_min ha hr, min_le_right _ _,
      fun z hz => hab z (ball_subset_ball (min_le_left _ _) hz)⟩
  obtain ⟨ε, hε, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * ε = r' :=
    ⟨r' / 4, by positivity, by ring⟩
  set α : (EM ≃ₗᵢ[ℝ] EM) → EM → EM × EM := fun ρ u =>
    (ε • (Kink.model e (ε⁻¹ • u)).1, ρ (ε • (Kink.model e (ε⁻¹ • u)).2)) with hα
  have hαs : ∀ ρ, ContDiff ℝ ∞ (α ρ) := by
    intro ρ
    have h := (Kink.contDiff_model e).comp (contDiff_const_smul (R := ℝ) (F := EM) ε⁻¹)
    exact (h.fst.const_smul ε).prodMk
      (ρ.toContinuousLinearEquiv.contDiff.comp (h.snd.const_smul ε))
  have hfar : ∀ ρ u, ε ≤ ‖u‖ → α ρ u = (u, 0) := by
    intro ρ u hu
    have h1 : 1 ≤ ‖ε⁻¹ • u‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, ← div_eq_inv_mul, le_div_iff₀ hε,
        one_mul]
      exact hu
    refine Prod.ext ?_ ?_
    · change ε • (Kink.model e (ε⁻¹ • u)).1 = u
      rw [Kink.model_of_one_le e h1, smul_inv_smul₀ hε.ne']
    · change ρ (ε • (Kink.model e (ε⁻¹ • u)).2) = 0
      rw [Kink.model_of_one_le e h1, smul_zero, map_zero]
  have hnorm : ∀ ρ u, ‖u‖ < 2 * ε → ‖α ρ u‖ < r' := by
    intro ρ u hu
    rcases le_or_gt ε ‖u‖ with h | h
    · rw [hfar ρ u h, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      linarith
    · have h1 : ‖ε⁻¹ • u‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, ← div_eq_inv_mul, div_le_one hε]
        exact h.le
      have h2 := Kink.norm_model_le he h1
      rw [Prod.norm_def] at h2
      have h3 : ‖α ρ u‖ ≤ ε * 3 := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · change ‖ε • (Kink.model e (ε⁻¹ • u)).1‖ ≤ ε * 3
          rw [norm_smul, Real.norm_of_nonneg hε.le]
          exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans h2) hε.le
        · change ‖ρ (ε • (Kink.model e (ε⁻¹ • u)).2)‖ ≤ ε * 3
          rw [ρ.norm_map, norm_smul, Real.norm_of_nonneg hε.le]
          exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h2) hε.le
      linarith
  set t₀ : ℝ := Kink.doubleRadius with ht₀
  have ht₀2 : t₀ ^ 2 = 1 / 2 := Kink.doubleRadius_sq
  have ht₀p : 0 < t₀ := Kink.doubleRadius_pos
  have ht₀1 : t₀ < 1 := by nlinarith
  have hnt : ∀ t : ℝ, t ^ 2 = 1 / 2 → ‖(ε * t) • e‖ < ε := by
    intro t ht
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
    have : |t| < 1 := (sq_lt_one_iff_abs_lt_one t).1 (by rw [ht]; norm_num)
    exact (mul_lt_mul_of_pos_left this hε).trans_eq (mul_one ε)
  set z₀ : EM × EM := (0, (ε / 2) • e) with hz₀
  have hαt : ∀ ρ : EM ≃ₗᵢ[ℝ] EM, ρ e = e → ∀ t : ℝ, t ^ 2 = 1 / 2 → α ρ ((ε * t) • e) = z₀ := by
    intro ρ hρ t ht
    have h : ε⁻¹ • ((ε * t) • e) = t • e := by
      rw [smul_smul, inv_mul_cancel_left₀ hε.ne']
    refine Prod.ext ?_ ?_
    · change ε • (Kink.model e (ε⁻¹ • ((ε * t) • e))).1 = 0
      rw [h, Kink.model_smul_unit he ht, smul_zero]
    · change ρ (ε • (Kink.model e (ε⁻¹ • ((ε * t) • e))).2) = (ε / 2) • e
      rw [h, Kink.model_smul_unit he ht, smul_smul, map_smul, hρ, mul_one_div]
  set c : S := χ.symm (u₀ + (ε * t₀) • e) with hc
  set d : S := χ.symm (u₀ + (ε * -t₀) • e) with hd
  have hcu : χ c - u₀ = (ε * t₀) • e := by rw [hc, hback, add_sub_cancel_left]
  have hdu : χ d - u₀ = (ε * -t₀) • e := by rw [hd, hback, add_sub_cancel_left]
  have ht₀n : (-t₀) ^ 2 = 1 / 2 := by rw [neg_sq, ht₀2]
  have hcd : c ≠ d := by
    intro h
    have h1 : (ε * t₀) • e = (ε * -t₀) • e := by rw [← hcu, ← hdu, h]
    have h2 := congrArg (fun v => ⟪e, v⟫) h1
    simp only [Kink.inner_smul_unit he] at h2
    have := mul_pos hε ht₀p
    linarith
  set D : Set S := χ.source ∩ (fun s => χ s - u₀) ⁻¹' ball 0 (2 * ε) with hD
  have hDo : IsOpen D :=
    (χ.continuousOn.sub continuousOn_const).isOpen_inter_preimage χ.open_source isOpen_ball
  set K : Set S := χ.symm '' closedBall u₀ ε with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image hsymm.continuous
  have hKD : K ⊆ D := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨hsrc v, ?_⟩
    change χ (χ.symm v) - u₀ ∈ ball 0 (2 * ε)
    rw [hback, mem_ball_zero_iff, ← dist_eq_norm]
    exact lt_of_le_of_lt (mem_closedBall.1 hv) (by linarith)
  have hcD : ∀ t : ℝ, t ^ 2 = 1 / 2 → χ.symm (u₀ + (ε * t) • e) ∈ D := by
    intro t ht
    refine ⟨hsrc _, ?_⟩
    change χ (χ.symm _) - u₀ ∈ ball 0 (2 * ε)
    rw [hback, add_sub_cancel_left, mem_ball_zero_iff]
    exact (hnt t ht).trans (by linarith)
  have hcmem : c ∈ D := hcD t₀ ht₀2
  have hdmem : d ∈ D := hcD (-t₀) ht₀n
  have hfarK : ∀ s ∈ D, s ∉ K → ε ≤ ‖χ s - u₀‖ := by
    intro s hs hsK
    by_contra h
    refine hsK ⟨χ s, ?_, χ.left_inv hs.1⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (not_le.1 h).le
  have hDr : ∀ s ∈ D, ‖χ s - u₀‖ < r := fun s hs =>
    lt_of_lt_of_le (mem_ball_zero_iff.1 hs.2) (by linarith)
  have hαr : ∀ ρ, ∀ s ∈ D, α ρ (χ s - u₀) ∈ ball (0 : EM × EM) r' := fun ρ s hs =>
    mem_ball_zero_iff.2 (hnorm ρ _ (mem_ball_zero_iff.1 hs.2))
  have hold : ∀ x ∈ Prod.fst '' doublePoints g, x ∉ D := by
    rintro _ ⟨⟨x, y⟩, ⟨hxy, hgxy⟩, rfl⟩ hx
    have hxr : ((χ x - u₀, 0) : EM × EM) ∈ ball (0 : EM × EM) r' := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact (mem_ball_zero_iff.1 hx.2).trans (by linarith)
    have hxW : g x ∈ W := hΨg x hx.1 (hDr x hx) ▸ hr'W _ hxr
    have hy : y ∈ D₀ := by
      by_contra hy
      exact (show g y ∉ W from fun h => h ⟨y, hy, rfl⟩) (hgxy ▸ hxW)
    have h := hΨinj (ball_subset_ball hr'r hxr) (hmemr _ (mem_ball_zero_iff.1 hy.2))
      (by rw [hΨg x hx.1 (hDr x hx), hΨg y hy.1 (mem_ball_zero_iff.1 hy.2)]; exact hgxy)
    have h' : χ x = χ y := sub_left_injective (Prod.ext_iff.1 h).1
    exact hxy (χ.injOn hx.1 hy.1 h')
  have holdK : ∀ x ∈ Prod.fst '' doublePoints g, x ∉ K := fun x hx h => hold x hx (hKD h)
  obtain ⟨y, hy⟩ : ∃ y, y = Ψ z₀ := ⟨_, rfl⟩
  have hz₀r : z₀ ∈ ball (0 : EM × EM) r := by
    refine ball_subset_ball hr'r ?_
    rw [← hαt (LinearIsometryEquiv.refl ℝ EM) rfl t₀ ht₀2, ← hcu]
    exact hαr _ c hcmem
  have hyκ : y ∈ κ.source := hy ▸ κ.map_target (hGd z₀ hz₀r).2
  have hκdiff := mdifferentiable_chart (I := 𝓘(ℝ, EV)) (M := V) (g p)
  set Dκ : EV ≃L[ℝ] EV := hκdiff.mfderiv hyκ with hDκ
  have hGz : Injective (fderiv ℝ G z₀) := (hGd z₀ hz₀r).1
  let DG : (EM × EM) ≃L[ℝ] EV := (LinearEquiv.ofInjectiveOfFinrankEq
    (fderiv ℝ G z₀).toLinearMap hGz (by
      rw [finrank_prod, finrank_euclideanSpace_fin, hdim, two_mul])).toContinuousLinearEquiv
  set dχ : S → EM →L[ℝ] EM := fun s => mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) χ s with hdχ
  have hdχbij : ∀ s ∈ χ.source, Bijective (dχ s) := fun s hs =>
    ((mdifferentiable_chart (I := 𝓘(ℝ, EM)) (M := S) p).mfderiv hs).bijective
  set T : EM × EM →L[ℝ] EM × EM :=
    ((Kink.modelDeriv e (t₀ • e)).comp (dχ c)).coprod
      ((Kink.modelDeriv e ((-t₀) • e)).comp (dχ d)) with hT
  have hTs : Surjective T := by
    intro z
    obtain ⟨⟨v, w⟩, h⟩ := Kink.surjective_modelDeriv_pair he ht₀2 z
    obtain ⟨a, ha⟩ := (hdχbij c hcmem.1).surjective v
    obtain ⟨b, hb⟩ := (hdχbij d hdmem.1).surjective w
    refine ⟨(a, b), ?_⟩
    change Kink.modelDeriv e (t₀ • e) (dχ c a) +
      Kink.modelDeriv e ((-t₀) • e) (dχ d b) = z
    rw [ha, hb]
    exact h
  refine ⟨c, d, hcd, fun x hx => ⟨fun h => hold x hx (h ▸ hcmem), fun h => hold x hx (h ▸ hdmem)⟩,
    y, DG.trans Dκ.symm, T, fun ρ hρ => ?_⟩
  classical
  set f : S → V := D.piecewise (fun s => Ψ (α ρ (χ s - u₀))) g with hf
  have hfD : ∀ s ∈ D, f s = Ψ (α ρ (χ s - u₀)) := fun s hs => piecewise_eq_of_mem D _ _ hs
  have hfK : ∀ s ∉ K, f s = g s := by
    intro s hsK
    by_cases hs : s ∈ D
    · rw [hfD s hs, hfar ρ _ (hfarK s hs hsK)]
      exact hΨg s hs.1 (hDr s hs)
    · exact piecewise_eq_of_notMem D _ _ hs
  have heD : ∀ s ∈ D, f =ᶠ[𝓝 s] fun s => Ψ (α ρ (χ s - u₀)) := fun s hs => by
    filter_upwards [hDo.mem_nhds hs] with w hw
    exact hfD w hw
  have heK : ∀ s ∉ K, f =ᶠ[𝓝 s] g := fun s hs => by
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hs] with w hw
    exact hfK w hw
  have hcover : ∀ s, s ∈ D ∨ s ∉ K := fun s => by
    by_cases h : s ∈ K
    · exact Or.inl (hKD h)
    · exact Or.inr h
  have hχs : ∀ s ∈ χ.source, ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EM) ∞ χ s := fun s hs =>
    (contMDiffOn_chart (I := 𝓘(ℝ, EM)) (n := ∞) (x := p)).contMDiffAt (χ.open_source.mem_nhds hs)
  have hfs : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ f := by
    intro s
    rcases hcover s with hs | hs
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (heD s hs)
      have h₁ : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EM × EM) ∞ (fun s => α ρ (χ s - u₀)) s := by
        have h₂ : ContDiff ℝ ∞ fun v => α ρ (v - u₀) :=
          (hαs ρ).comp (contDiff_id.sub contDiff_const)
        exact h₂.contMDiff.contMDiffAt.comp s (hχs s hs.1)
      have h₃ : ContMDiffAt 𝓘(ℝ, EM × EM) 𝓘(ℝ, EV) ∞ Ψ (α ρ (χ s - u₀)) :=
        hΨs.contMDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hr'r (hαr ρ s hs)))
      exact ContMDiffAt.comp (g := Ψ) (f := fun s => α ρ (χ s - u₀)) s h₃ h₁
    · exact (hg.contMDiff s).congr_of_eventuallyEq (heK s hs)
  set g' : C(S, V) := ⟨f, hfs.continuous⟩ with hg'
  have hkey : ∀ s ∈ D, ∀ v : EM, (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) κ (f s))
      ((show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f s) v) =
      fderiv ℝ G (α ρ (χ s - u₀)) (((ContinuousLinearMap.id ℝ EM).prodMap
        (ρ.toContinuousLinearEquiv : EM →L[ℝ] EM))
        (Kink.modelDeriv e (ε⁻¹ • (χ s - u₀)) (dχ s v))) := by
    intro s hs v
    have hzr : α ρ (χ s - u₀) ∈ ball (0 : EM × EM) r := ball_subset_ball hr'r (hαr ρ s hs)
    have hfsκ : f s ∈ κ.source := by
      rw [hfD s hs]
      exact κ.map_target (hGd _ hzr).2
    have hev : κ ∘ f =ᶠ[𝓝 s] fun s => G (α ρ (χ s - u₀)) := by
      filter_upwards [hDo.mem_nhds hs] with w hw
      change κ (f w) = _
      rw [hfD w hw]
      exact κ.right_inv (hGd _ (ball_subset_ball hr'r (hαr ρ w hw))).2
    have hκd : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) κ (f s) :=
      mdifferentiableAt_chartAt_of_mem _ hfsκ
    have hfd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EV) f s := (hfs s).mdifferentiableAt (by simp)
    have h₁ := mfderiv_comp (I'' := 𝓘(ℝ, EV)) (g := κ) (f := f) s hκd hfd
    have hαd : HasFDerivAt (α ρ) ((((ContinuousLinearMap.id ℝ EM).prodMap
        (ρ.toContinuousLinearEquiv : EM →L[ℝ] EM))).comp
          (Kink.modelDeriv e (ε⁻¹ • (χ s - u₀)))) (χ s - u₀) := by
      have h₂ := ((Kink.hasFDerivAt_model e (ε⁻¹ • (χ s - u₀))).comp (χ s - u₀)
        ((hasFDerivAt_id (χ s - u₀)).const_smul ε⁻¹)).const_smul ε
      have h₃ := ((ContinuousLinearMap.id ℝ EM).prodMap
        (ρ.toContinuousLinearEquiv : EM →L[ℝ] EM)).hasFDerivAt.comp (χ s - u₀) h₂
      refine h₃.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      change ((ContinuousLinearMap.id ℝ EM).prodMap (ρ.toContinuousLinearEquiv : EM →L[ℝ] EM))
        (ε • Kink.modelDeriv e (ε⁻¹ • (χ s - u₀)) (ε⁻¹ • w)) = _
      rw [map_smul (Kink.modelDeriv e (ε⁻¹ • (χ s - u₀))), smul_inv_smul₀ hε.ne']
      rfl
    have hGa : HasFDerivAt G (fderiv ℝ G (α ρ (χ s - u₀))) (α ρ (χ s - u₀)) :=
      ((hGs.contDiffAt (isOpen_ball.mem_nhds hzr)).differentiableAt (by simp)).hasFDerivAt
    have hGα : HasFDerivAt (fun w => G (α ρ (w - u₀)))
        ((fderiv ℝ G (α ρ (χ s - u₀))).comp ((((ContinuousLinearMap.id ℝ EM).prodMap
          (ρ.toContinuousLinearEquiv : EM →L[ℝ] EM))).comp
            (Kink.modelDeriv e (ε⁻¹ • (χ s - u₀))))) (χ s) := by
      have h₄ : HasFDerivAt (fun w => α ρ (w - u₀)) (((((ContinuousLinearMap.id ℝ EM).prodMap
          (ρ.toContinuousLinearEquiv : EM →L[ℝ] EM))).comp
            (Kink.modelDeriv e (ε⁻¹ • (χ s - u₀)))).comp (ContinuousLinearMap.id ℝ EM)) (χ s) :=
        hαd.comp (χ s) ((hasFDerivAt_id (χ s)).sub_const u₀)
      rw [ContinuousLinearMap.comp_id] at h₄
      exact hGa.comp (χ s) h₄
    have hχd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EM) χ s :=
      (hχs s hs.1).mdifferentiableAt (by simp)
    have h₅ := (hGα.hasMFDerivAt.comp s hχd.hasMFDerivAt).mfderiv
    have h₆ := hev.mfderiv_eq (I := 𝓘(ℝ, EM)) (I' := 𝓘(ℝ, EV))
    exact (DFunLike.congr_fun h₁ v).symm.trans ((DFunLike.congr_fun h₆ v).trans
      (DFunLike.congr_fun h₅ v))
  have himm : ∀ s, Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f s) := by
    intro s
    rcases hcover s with hs | hs
    · intro v w hvw
      have hzr : α ρ (χ s - u₀) ∈ ball (0 : EM × EM) r := ball_subset_ball hr'r (hαr ρ s hs)
      have h := (hkey s hs v).symm.trans ((congrArg
        (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) κ (f s)) hvw).trans (hkey s hs w))
      have h₁ := (hGd _ hzr).1 h
      have h₂ : Kink.modelDeriv e (ε⁻¹ • (χ s - u₀)) (dχ s v) =
          Kink.modelDeriv e (ε⁻¹ • (χ s - u₀)) (dχ s w) :=
        Prod.ext (congrArg Prod.fst h₁ :) (ρ.injective (congrArg Prod.snd h₁ :))
      exact (hdχbij s hs.1).injective (Kink.injective_modelDeriv he _ h₂)
    · have h := (heK s hs).mfderiv_eq (I := 𝓘(ℝ, EM)) (I' := 𝓘(ℝ, EV))
      intro v w hvw
      exact hg.injective_mfderiv s ((DFunLike.congr_fun h v).symm.trans
        (hvw.trans (DFunLike.congr_fun h w)))
  have hfc : f c = y := by
    rw [hfD c hcmem, hcu, hαt ρ hρ t₀ ht₀2, hy]
  have hfd : f d = y := by
    rw [hfD d hdmem, hdu, hαt ρ hρ (-t₀) ht₀n, hy]
  have hcross : crossingDerivative EM EM 𝓘(ℝ, EV) f f c d =
      ((DG.trans Dκ.symm : (EM × EM) ≃L[ℝ] EV) : EM × EM →L[ℝ] EV).comp
        (((ContinuousLinearMap.id ℝ EM).prodMap
          (ρ.toContinuousLinearEquiv : EM →L[ℝ] EM)).comp T) := by
    have hside : ∀ (s : S), s ∈ D → ∀ t : ℝ, t ^ 2 = 1 / 2 → χ s - u₀ = (ε * t) • e → f s = y →
        ∀ v : EM, (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f s) v =
          Dκ.symm (DG (((ContinuousLinearMap.id ℝ EM).prodMap
            (ρ.toContinuousLinearEquiv : EM →L[ℝ] EM))
            (Kink.modelDeriv e (t • e) (dχ s v)))) := by
      intro s hs t ht hsu hfy v
      have h := hkey s hs v
      rw [hsu, hαt ρ hρ t ht, smul_smul, inv_mul_cancel_left₀ hε.ne', hfy] at h
      exact (Dκ.eq_symm_apply).2 h
    refine ContinuousLinearMap.ext fun v => ?_
    change (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f c) v.1 +
      (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f d) v.2 = _
    rw [hside c hcmem t₀ ht₀2 hcu hfc v.1, hside d hdmem (-t₀) ht₀n hdu hfd v.2,
      ← map_add Dκ.symm, ← map_add DG, ← map_add]
    rfl
  have hfold : ∀ x ∈ Prod.fst '' doublePoints g, f x = g x := fun x hx => hfK x (holdK x hx)
  have hpair : ∀ s t, s ≠ t → f s = f t → s ∈ D →
      (s = c ∧ t = d) ∨ (s = d ∧ t = c) := by
    intro s t hst hfst hs
    have hzr := hαr ρ s hs
    by_cases ht : t ∈ D
    · rw [hfD s hs, hfD t ht] at hfst
      have h := hΨinj (ball_subset_ball hr'r hzr) (ball_subset_ball hr'r (hαr ρ t ht)) hfst
      have h₁ : Kink.model e (ε⁻¹ • (χ s - u₀)) = Kink.model e (ε⁻¹ • (χ t - u₀)) := by
        refine Prod.ext (smul_right_injective EM hε.ne' (congrArg Prod.fst h :)) ?_
        exact smul_right_injective EM hε.ne' (ρ.injective (congrArg Prod.snd h :))
      have hne : ε⁻¹ • (χ s - u₀) ≠ ε⁻¹ • (χ t - u₀) := fun hc' => by
        have h' := sub_left_injective (smul_right_injective EM (inv_ne_zero hε.ne') hc')
        exact hst (χ.injOn hs.1 ht.1 h')
      obtain ⟨τ, hτ, ha, hb⟩ := Kink.eq_of_model_eq he h₁ hne
      have hval : ∀ (w : S), w ∈ χ.source → ∀ a : ℝ, ε⁻¹ • (χ w - u₀) = a • e →
          w = χ.symm (u₀ + (ε * a) • e) := by
        intro w hw a ha
        have h' : χ w - u₀ = (ε * a) • e := by
          rw [mul_smul, ← ha, smul_inv_smul₀ hε.ne']
        rw [← h', add_sub_cancel]
        exact (χ.left_inv hw).symm
      have hs' := hval s hs.1 τ ha
      have ht' := hval t ht.1 (-τ) hb
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hτ.trans ht₀2.symm) with h' | h'
      · exact Or.inl ⟨by rw [hs', h'], by rw [ht', h']⟩
      · exact Or.inr ⟨by rw [hs', h'], by rw [ht', h', neg_neg]⟩
    · exfalso
      have htK : t ∉ K := fun h => ht (hKD h)
      rw [hfD s hs, hfK t htK] at hfst
      have htW : g t ∈ W := hfst ▸ hr'W _ hzr
      have ht₀' : t ∈ D₀ := by
        by_contra h
        exact htW ⟨t, h, rfl⟩
      have htr := mem_ball_zero_iff.1 ht₀'.2
      have h := hΨinj (ball_subset_ball hr'r hzr) (hmemr _ htr)
        (hfst.trans (hΨg t ht₀'.1 htr).symm)
      have h2 : (Kink.model e (ε⁻¹ • (χ s - u₀))).2 = 0 := by
        have h' : ρ (ε • (Kink.model e (ε⁻¹ • (χ s - u₀))).2) = 0 := congrArg Prod.snd h
        rw [map_eq_zero_iff ρ ρ.injective] at h'
        exact (smul_eq_zero.1 h').resolve_left hε.ne'
      have hb := Kink.bump_eq_zero_of_snd he h2
      have h1 : ε • (Kink.model e (ε⁻¹ • (χ s - u₀))).1 = χ t - u₀ := congrArg Prod.fst h
      rw [Kink.model_of_bump_eq_zero e hb, smul_inv_smul₀ hε.ne'] at h1
      have h3 : χ s = χ t := sub_left_injective h1
      exact hst (χ.injOn hs.1 ht₀'.1 h3)
  have hdp : doublePoints f = doublePoints g ∪ {(c, d), (d, c)} := by
    ext ⟨s, t⟩
    constructor
    · rintro ⟨hst, hfst⟩
      change s ≠ t at hst
      change f s = f t at hfst
      by_cases hs : s ∈ D
      · rcases hpair s t hst hfst hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      by_cases ht : t ∈ D
      · rcases hpair t s hst.symm hfst.symm ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      have hsK : s ∉ K := fun h => hs (hKD h)
      have htK : t ∉ K := fun h => ht (hKD h)
      rw [hfK s hsK, hfK t htK] at hfst
      exact Or.inl ⟨hst, hfst⟩
    · rintro (h | h | h)
      · have h₁ : s ∈ Prod.fst '' doublePoints g := ⟨(s, t), h, rfl⟩
        have h₂ : t ∈ Prod.fst '' doublePoints g := ⟨(t, s), ⟨h.1.symm, h.2.symm⟩, rfl⟩
        refine ⟨h.1, ?_⟩
        change f s = f t
        rw [hfold s h₁, hfold t h₂]
        exact h.2
      · rw [h]
        exact ⟨hcd, hfc.trans hfd.symm⟩
      · rw [mem_singleton_iff] at h
        rw [h]
        exact ⟨hcd.symm, hfd.trans hfc.symm⟩
  have hsurj : Surjective (crossingDerivative EM EM 𝓘(ℝ, EV) f f c d) := by
    rw [hcross]
    have h : Surjective ((ContinuousLinearMap.id ℝ EM).prodMap
        (ρ.toContinuousLinearEquiv : EM →L[ℝ] EM)) := fun z =>
      ⟨(z.1, ρ.symm z.2), Prod.ext rfl (ρ.apply_symm_apply _)⟩
    exact (DG.trans Dκ.symm).surjective.comp (h.comp hTs)
  have htrans : ∀ s t, s ≠ t → f s = f t →
      Surjective (crossingDerivative EM EM 𝓘(ℝ, EV) f f s t) := by
    intro s t hst hfst
    have h : (s, t) ∈ doublePoints g ∪ {(c, d), (d, c)} := hdp ▸ ⟨hst, hfst⟩
    rcases h with h | h | h
    · have h₁ : s ∈ Prod.fst '' doublePoints g := ⟨(s, t), h, rfl⟩
      have h₂ : t ∈ Prod.fst '' doublePoints g := ⟨(t, s), ⟨h.1.symm, h.2.symm⟩, rfl⟩
      have e₁ : (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f s) =
          mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g s := (heK s (holdK s h₁)).mfderiv_eq
      have e₂ : (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f t) =
          mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g t := (heK t (holdK t h₂)).mfderiv_eq
      have e : crossingDerivative EM EM 𝓘(ℝ, EV) f f s t =
          crossingDerivative EM EM 𝓘(ℝ, EV) g g s t := by
        exact congrArg₂ (fun A B : EM →L[ℝ] EV => A.coprod B) e₁ e₂
      rw [e]
      exact hg.transverse s t h.1 h.2
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact hsurj
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (mem_singleton_iff.1 h)
      intro w
      obtain ⟨v, hv⟩ := hsurj w
      exact ⟨(v.2, v.1), (add_comm _ _).trans hv⟩
  have htriple : ∀ x y z, f x = f y → f y = f z → x = y ∨ y = z ∨ x = z := by
    intro x y' z h₁ h₂
    by_contra hcon
    push Not at hcon
    obtain ⟨hxy, hyz, hxz⟩ := hcon
    by_cases hy' : y' ∈ D
    · rcases hpair y' x hxy.symm h₁.symm hy' with ⟨a, b⟩ | ⟨a, b⟩
      · rcases hpair y' z hyz h₂ hy' with ⟨-, b'⟩ | ⟨a', -⟩
        · exact hxz (b.trans b'.symm)
        · exact hcd (a.symm.trans a')
      · rcases hpair y' z hyz h₂ hy' with ⟨a', -⟩ | ⟨-, b'⟩
        · exact hcd (a'.symm.trans a)
        · exact hxz (b.trans b'.symm)
    have hx : x ∉ D := fun hx => by
      rcases hpair x y' hxy h₁ hx with ⟨-, b⟩ | ⟨-, b⟩
      · exact hy' (b ▸ hdmem)
      · exact hy' (b ▸ hcmem)
    have hz : z ∉ D := fun hz => by
      rcases hpair z y' hyz.symm h₂.symm hz with ⟨-, b⟩ | ⟨-, b⟩
      · exact hy' (b ▸ hdmem)
      · exact hy' (b ▸ hcmem)
    have hK' : ∀ w ∉ D, f w = g w := fun w hw => hfK w fun h => hw (hKD h)
    rw [hK' x hx, hK' y' hy'] at h₁
    rw [hK' y' hy', hK' z hz] at h₂
    rcases hg.eq_or_eq_of_apply_eq x y' z h₁ h₂ with h | h | h
    · exact hxy h
    · exact hyz h
    · exact hxz h
  have hhom : g.Homotopic g' := by
    set H : unitInterval × S → V := (univ ×ˢ D).piecewise
      (fun z => Ψ ((1 - (z.1 : ℝ)) • ((χ z.2 - u₀, 0) : EM × EM) +
        (z.1 : ℝ) • α ρ (χ z.2 - u₀))) fun z => g z.2 with hH
    have hcomb : ∀ (t : unitInterval) (s : S), s ∈ D →
        (1 - (t : ℝ)) • ((χ s - u₀, 0) : EM × EM) + (t : ℝ) • α ρ (χ s - u₀) ∈
          ball (0 : EM × EM) r := by
      intro t s hs
      refine convex_ball (0 : EM × EM) r (hmemr _ (hDr s hs))
        (ball_subset_ball hr'r (hαr ρ s hs)) (sub_nonneg.2 t.2.2) t.2.1 (by ring)
    have hHD : ∀ z : unitInterval × S, z.2 ∈ D → H z = Ψ ((1 - (z.1 : ℝ)) •
        ((χ z.2 - u₀, 0) : EM × EM) + (z.1 : ℝ) • α ρ (χ z.2 - u₀)) := fun z hz =>
      piecewise_eq_of_mem _ _ _ ⟨mem_univ _, hz⟩
    have hHK : ∀ z : unitInterval × S, z.2 ∉ K → H z = g z.2 := by
      intro z hz
      by_cases h : z.2 ∈ D
      · rw [hHD z h, hfar ρ _ (hfarK _ h hz), ← add_smul, sub_add_cancel, one_smul]
        exact hΨg _ h.1 (hDr _ h)
      · exact piecewise_eq_of_notMem _ _ _ fun h' => h h'.2
    have hHc : Continuous H := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      rcases hcover z.2 with hz | hz
      · have hev : H =ᶠ[𝓝 z] fun z => Ψ ((1 - (z.1 : ℝ)) • ((χ z.2 - u₀, 0) : EM × EM) +
            (z.1 : ℝ) • α ρ (χ z.2 - u₀)) := by
          filter_upwards [continuousAt_snd.preimage_mem_nhds (hDo.mem_nhds hz)] with w hw
          exact hHD w hw
        refine ContinuousAt.congr ?_ hev.symm
        have hχc : ContinuousAt (fun w : unitInterval × S => χ w.2 - u₀) z :=
          ((χ.continuousAt hz.1).comp (x := z) continuousAt_snd).sub continuousAt_const
        have ht : ContinuousAt (fun w : unitInterval × S => (w.1 : ℝ)) z :=
          (continuous_subtype_val.comp continuous_fst).continuousAt
        have hin : ContinuousAt (fun w : unitInterval × S =>
            (1 - (w.1 : ℝ)) • ((χ w.2 - u₀, 0) : EM × EM) + (w.1 : ℝ) • α ρ (χ w.2 - u₀)) z :=
          ((continuousAt_const.sub ht).smul (hχc.prodMk continuousAt_const)).add
            (ht.smul ((hαs ρ).continuous.continuousAt.comp (x := z) hχc))
        have h₃ : ContinuousAt Ψ ((1 - (z.1 : ℝ)) • ((χ z.2 - u₀, 0) : EM × EM) +
            (z.1 : ℝ) • α ρ (χ z.2 - u₀)) :=
          hΨs.continuousOn.continuousAt (isOpen_ball.mem_nhds (hcomb _ _ hz))
        exact ContinuousAt.comp (g := Ψ) (x := z) h₃ hin
      · have hev : H =ᶠ[𝓝 z] fun z => g z.2 := by
          filter_upwards [continuousAt_snd.preimage_mem_nhds
            (hKc.isClosed.isOpen_compl.mem_nhds hz)] with w hw
          exact hHK w hw
        exact (g.continuous.comp continuous_snd).continuousAt.congr hev.symm
    refine ⟨{ toFun := H, continuous_toFun := hHc, map_zero_left := fun s => ?_,
              map_one_left := fun s => ?_ }⟩
    · by_cases hs : s ∈ D
      · rw [hHD _ hs]
        change Ψ ((1 - 0 : ℝ) • ((χ s - u₀, 0) : EM × EM) + (0 : ℝ) • α ρ (χ s - u₀)) = g s
        rw [sub_zero, one_smul, zero_smul, add_zero]
        exact hΨg s hs.1 (hDr s hs)
      · exact hHK _ fun h => hs (hKD h)
    · change H (1, s) = f s
      by_cases hs : s ∈ D
      · rw [hHD _ hs, hfD s hs]
        change Ψ ((1 - 1 : ℝ) • ((χ s - u₀, 0) : EM × EM) + (1 : ℝ) • α ρ (χ s - u₀)) = _
        rw [sub_self, zero_smul, one_smul, zero_add]
      · have hsK : s ∉ K := fun h => hs (hKD h)
        rw [hHK _ hsK, hfK s hsK]
  refine ⟨g', hhom, ⟨hfs, himm, htrans, fun _ => BoundarylessManifold.isInteriorPoint, htriple⟩,
    hdp, fun x hx => heK x (holdK x hx), hfc, hfd, hcross⟩

theorem exists_fewer_doublePoints [SimplyConnectedSpace V] [SecondCountableTopology V]
    (hdim : finrank ℝ EV = 2 * (q + 3)) (g : C(HandleSphere (q + 4), V))
    (hg : IsGenericImmersion (EuclideanSpace ℝ (Fin (q + 3))) 𝓘(ℝ, EV) g)
    (hne : (doublePoints g).Nonempty) :
    ∃ g' : C(HandleSphere (q + 4), V), g.Homotopic g' ∧
      IsGenericImmersion (EuclideanSpace ℝ (Fin (q + 3))) 𝓘(ℝ, EV) g' ∧
      doublePoints g' ⊂ doublePoints g := by
  have := infinite_handleSphere (q := q)
  have hEM : finrank ℝ EV = finrank ℝ EM + finrank ℝ EM := by
    rw [finrank_euclideanSpace_fin, hdim, two_mul]
  have hfin : (doublePoints g).Finite := finite_doublePoints hEM hg
  obtain ⟨⟨a, b⟩, hab⟩ := hne
  obtain ⟨p, hp⟩ := (hfin.image Prod.fst).exists_notMem
  set e₀ : EM := EuclideanSpace.single 0 1 with he₀
  set e₁ : EM := EuclideanSpace.single 1 1 with he₁
  have he : ‖e₀‖ = 1 := by simp [he₀]
  have he₁0 : e₁ ≠ 0 := fun h => by
    have := congrArg norm h
    simp [he₁] at this
  set ρ₁ : EM ≃ₗᵢ[ℝ] EM := (ℝ ∙ e₁)ᗮ.reflection with hρ₁
  have hρ₁e : ρ₁ e₀ = e₀ := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
    rw [he₁, he₀, EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp
  have hρ₁d : LinearMap.det (ρ₁.toLinearEquiv : EM →ₗ[ℝ] EM) = -1 := by
    have h := Submodule.det_reflection (𝕜 := ℝ) (K := (ℝ ∙ e₁)ᗮ)
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton he₁0, pow_one] at h
    exact h
  obtain ⟨c, d, hcd, hsep, y, D, T, hk⟩ := exists_kink hdim g hg p hp he
  obtain ⟨oV⟩ := nonempty_manifoldOrientation_of_simplyConnected (E := EV) (V := V)
  obtain ⟨oM⟩ := nonempty_manifoldOrientation_sphere (q + 1)
  let E : (EM × EM) ≃L[ℝ] EV := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod, hEM])
  have ha : a ∈ Prod.fst '' doublePoints g := ⟨(a, b), hab, rfl⟩
  have hb : b ∈ Prod.fst '' doublePoints g := ⟨(b, a), ⟨hab.1.symm, hab.2.symm⟩, rfl⟩
  set δ : (EM × EM →L[ℝ] EV) → ℝ := fun L =>
    LinearMap.det ((L : EM × EM →ₗ[ℝ] EV) ∘ₗ (E.symm : EV →ₗ[ℝ] EM × EM)) with hδ
  have hδne : ∀ L : EM × EM →L[ℝ] EV, Surjective L → δ L ≠ 0 := by
    intro L hL h
    have hs : Surjective ((L : EM × EM →ₗ[ℝ] EV) ∘ₗ (E.symm : EV →ₗ[ℝ] EM × EM)) :=
      hL.comp E.symm.surjective
    have hu : IsUnit ((L : EM × EM →ₗ[ℝ] EV) ∘ₗ (E.symm : EV →ₗ[ℝ] EM × EM)) := by
      rw [Module.End.isUnit_iff]
      exact ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩
    exact (isUnit_iff_ne_zero.1 ((LinearMap.isUnit_iff_isUnit_det _).1 hu)) h
  have hsgn : ∀ x : ℝ, x ≠ 0 → (SignType.sign x : ℤ) = 1 ∨ (SignType.sign x : ℤ) = -1 := by
    intro x hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact Or.inr (by rw [sign_neg h]; rfl)
    · exact Or.inl (by rw [sign_pos h]; rfl)
  set Sab : ℤ := ((oV.sign (g b) * oM.sign b : ℤˣ) : ℤ) * (oM.sign a : ℤ) *
    (SignType.sign (δ (crossingDerivative EM EM 𝓘(ℝ, EV) g g a b)) : ℤ) with hSab
  set Scd : ℤ := ((oV.sign y * oM.sign d : ℤˣ) : ℤ) * (oM.sign c : ℤ) with hScd
  set T₀ : EM × EM →L[ℝ] EV := (D : EM × EM →L[ℝ] EV).comp T with hT₀
  obtain ⟨g₁, -, hg₁, -, -, hg₁c, hg₁d, hcr₁⟩ := hk (LinearIsometryEquiv.refl ℝ EM) rfl
  have hid : (D : EM × EM →L[ℝ] EV).comp (((ContinuousLinearMap.id ℝ EM).prodMap
      ((LinearIsometryEquiv.refl ℝ EM).toContinuousLinearEquiv : EM →L[ℝ] EM)).comp T) = T₀ :=
    ContinuousLinearMap.ext fun _ => rfl
  rw [hid] at hcr₁
  have hT₀ne : δ T₀ ≠ 0 := by
    refine hδne _ (hcr₁ ▸ hg₁.transverse c d hcd (hg₁c.trans hg₁d.symm))
  have habne : δ (crossingDerivative EM EM 𝓘(ℝ, EV) g g a b) ≠ 0 :=
    hδne _ (hg.transverse a b hab.1 hab.2)
  have hsq : ∀ u : ℤˣ, (u : ℤ) = 1 ∨ (u : ℤ) = -1 := fun u => by
    rcases Int.units_eq_one_or u with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hSab1 : Sab = 1 ∨ Sab = -1 := by
    rcases hsq (oV.sign (g b) * oM.sign b) with h₁ | h₁ <;>
      rcases hsq (oM.sign a) with h₂ | h₂ <;>
      rcases hsgn _ habne with h₃ | h₃ <;> rw [hSab, h₁, h₂, h₃] <;> norm_num
  have hScd1 : Scd * (SignType.sign (δ T₀) : ℤ) = 1 ∨
      Scd * (SignType.sign (δ T₀) : ℤ) = -1 := by
    rcases hsq (oV.sign y * oM.sign d) with h₁ | h₁ <;>
      rcases hsq (oM.sign c) with h₂ | h₂ <;>
      rcases hsgn _ hT₀ne with h₃ | h₃ <;> rw [hScd, h₁, h₂, h₃] <;> norm_num
  have hflip : δ ((D : EM × EM →L[ℝ] EV).comp (((ContinuousLinearMap.id ℝ EM).prodMap
      (ρ₁.toContinuousLinearEquiv : EM →L[ℝ] EM)).comp T)) = -δ T₀ := by
    set P : EM × EM →ₗ[ℝ] EM × EM := LinearMap.prodMap LinearMap.id
      (ρ₁.toLinearEquiv : EM →ₗ[ℝ] EM) with hP
    have hPd : LinearMap.det P = -1 := by
      rw [hP, LinearMap.det_prodMap, LinearMap.det_id, hρ₁d, one_mul]
    set DP : EV →ₗ[ℝ] EV := (D.toLinearEquiv : EM × EM →ₗ[ℝ] EV) ∘ₗ P ∘ₗ
      (D.toLinearEquiv.symm : EV →ₗ[ℝ] EM × EM) with hDP
    have hDPd : LinearMap.det DP = -1 := by
      rw [hDP, LinearMap.det_conj, hPd]
    have he' : ((D : EM × EM →L[ℝ] EV).comp (((ContinuousLinearMap.id ℝ EM).prodMap
        (ρ₁.toContinuousLinearEquiv : EM →L[ℝ] EM)).comp T) : EM × EM →ₗ[ℝ] EV) ∘ₗ
          (E.symm : EV →ₗ[ℝ] EM × EM) =
        DP ∘ₗ ((T₀ : EM × EM →ₗ[ℝ] EV) ∘ₗ (E.symm : EV →ₗ[ℝ] EM × EM)) := by
      refine LinearMap.ext fun v => ?_
      change D (P (T (E.symm v))) = D (P (D.symm (D (T (E.symm v)))))
      rw [D.symm_apply_apply]
    change LinearMap.det _ = -δ T₀
    rw [he', LinearMap.det_comp, hDPd, neg_one_mul]
  obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ : EM ≃ₗᵢ[ℝ] EM, ρ e₀ = e₀ ∧
      Scd * (SignType.sign (δ ((D : EM × EM →L[ℝ] EV).comp
        (((ContinuousLinearMap.id ℝ EM).prodMap
          (ρ.toContinuousLinearEquiv : EM →L[ℝ] EM)).comp T))) : ℤ) = -Sab := by
    by_cases h : Scd * (SignType.sign (δ T₀) : ℤ) = -Sab
    · exact ⟨LinearIsometryEquiv.refl ℝ EM, rfl, by rw [hid]; exact h⟩
    · refine ⟨ρ₁, hρ₁e, ?_⟩
      rw [hflip, Left.sign_neg, SignType.coe_neg, mul_neg, neg_inj]
      rcases hScd1 with h₁ | h₁ <;> rcases hSab1 with h₂ | h₂ <;> rw [h₁, h₂] at h ⊢ <;>
        omega
  obtain ⟨g₂, hhom, hg₂, hdp, hnear, hg₂c, hg₂d, hcr⟩ := hk ρ hρ
  have hfin₂ : (doublePoints g₂).Finite := finite_doublePoints hEM hg₂
  set F : Set S := Prod.fst '' doublePoints g₂ with hF
  have hFmem : ∀ x y, (x, y) ∈ doublePoints g₂ → x ∈ F ∧ y ∈ F := fun x y h =>
    ⟨⟨(x, y), h, rfl⟩, ⟨(y, x), ⟨h.1.symm, h.2.symm⟩, rfl⟩⟩
  have hab₂ : (a, b) ∈ doublePoints g₂ := hdp ▸ Or.inl hab
  have hcd₂ : (c, d) ∈ doublePoints g₂ := hdp ▸ Or.inr (Or.inl rfl)
  obtain ⟨hac, had⟩ := hsep a ha
  obtain ⟨hbc, hbd⟩ := hsep b hb
  obtain ⟨γ, γ', hγ, hγ', h0, h1, h0', h1', hdisj, hmiss, hmiss'⟩ :=
    exists_two_arcs (q := q) (hfin₂.image Prod.fst) (hFmem _ _ hab₂).1 (hFmem _ _ hab₂).2
      (hFmem _ _ hcd₂).1 (hFmem _ _ hcd₂).2 hac hbd.symm had hcd hab.1 hbc.symm
  set oN := pullbackNormalOrientation oV oM g₂ g₂.continuous with hoN
  have h01 : g₂ (γ 0) = g₂ (γ' 1) := by
    rw [h0, h1']
    exact hab₂.2
  have h10 : g₂ (γ 1) = g₂ (γ' 0) := by
    rw [h1, h0']
    exact hcd₂.2
  have hsimple : ∀ (β : ℝ → S), (∀ t ∈ Ioo (0 : ℝ) 1, β t ∉ F) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z, g₂ z = g₂ (β t) → z = β t := by
    intro β hβ t ht z hz
    by_contra h
    exact hβ t ht (hFmem (β t) z ⟨Ne.symm h, hz.symm⟩).1
  have hsign : intersectionSign E oM oN g₂ (γ 0) (γ' 1) =
      -intersectionSign E oM oN g₂ (γ 1) (γ' 0) := by
    have e₁ : (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g₂ a) =
        mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g a := (hnear a ha).mfderiv_eq
    have e₂ : (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g₂ b) =
        mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g b := (hnear b hb).mfderiv_eq
    have hcrab : crossingDerivative EM EM 𝓘(ℝ, EV) g₂ g₂ a b =
        crossingDerivative EM EM 𝓘(ℝ, EV) g g a b :=
      congrArg₂ (fun A B : EM →L[ℝ] EV => A.coprod B) e₁ e₂
    have hgb : g₂ b = g b := (hnear b hb).eq_of_nhds
    have hab' : intersectionSign E oM oN g₂ a b = Sab := by
      change (oM.sign a : ℤ) * ((oV.sign (g₂ b) * oM.sign b : ℤˣ) : ℤ) *
        (SignType.sign (δ (crossingDerivative EM EM 𝓘(ℝ, EV) g₂ g₂ a b)) : ℤ) = Sab
      rw [hcrab, hgb, hSab]
      ring
    have hcd' : intersectionSign E oM oN g₂ c d = -Sab := by
      change (oM.sign c : ℤ) * ((oV.sign (g₂ d) * oM.sign d : ℤˣ) : ℤ) *
        (SignType.sign (δ (crossingDerivative EM EM 𝓘(ℝ, EV) g₂ g₂ c d)) : ℤ) = -Sab
      rw [hcr, hg₂d, ← hρs, hScd]
      ring
    rw [h0, h1', h1, h0', hab', hcd', neg_neg]
  have hnull : (arcLoop hg₂.contMDiff.continuous hg₂.contMDiff.continuous hγ.contMDiff.continuous
      hγ'.contMDiff.continuous h01 h10).Homotopic (Path.refl _) :=
    SimplyConnectedSpace.paths_homotopic _ _
  obtain ⟨H, hHs, -, hH0, hH1, hHdp⟩ := exists_regularHomotopy_cancel_pair hEM
    (by rw [finrank_euclideanSpace_fin]; omega) hg₂ E oM oN hγ hγ' hdisj h01 h10
    (hsimple γ hmiss) (hsimple γ' hmiss') hsign hnull
  set g₃ : C(S, V) := ⟨H 1, hH1.contMDiff.continuous⟩ with hg₃
  have h₂₃ : g₂.Homotopic g₃ := by
    refine ⟨{ toFun := fun z => H z.1 z.2, continuous_toFun := ?_, map_zero_left := fun x => ?_,
              map_one_left := fun _ => rfl }⟩
    · exact hHs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    · exact congrFun hH0 x
  refine ⟨g₃, hhom.trans h₂₃, hH1, ?_⟩
  have hdp₃ : doublePoints g₃ = doublePoints g \ {(a, b), (b, a)} := by
    change doublePoints (H 1) = _
    rw [hHdp, h0, h1', h1, h0', hdp]
    ext ⟨s, t⟩
    have hsep' : (s, t) ∈ doublePoints g → (s, t) ≠ (c, d) ∧ (s, t) ≠ (d, c) := by
      intro h
      have hs := hsep s ⟨(s, t), h, rfl⟩
      exact ⟨fun h' => hs.1 (Prod.ext_iff.1 h').1, fun h' => hs.2 (Prod.ext_iff.1 h').1⟩
    simp only [Set.mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h | h | h, hn⟩
      · exact ⟨h, fun h' => hn (h'.imp_right Or.inl)⟩
      · exact absurd (Or.inr (Or.inr (Or.inl h))) hn
      · exact absurd (Or.inr (Or.inr (Or.inr h))) hn
    · rintro ⟨h, hn⟩
      refine ⟨Or.inl h, ?_⟩
      rintro (h' | h' | h' | h')
      · exact hn (Or.inl h')
      · exact hn (Or.inr h')
      · exact (hsep' h).1 h'
      · exact (hsep' h).2 h'
  rw [hdp₃]
  exact ⟨sdiff_subset, fun h => (h hab).2 (Or.inl rfl)⟩

theorem exists_embedding_homotopic [SimplyConnectedSpace V] [SecondCountableTopology V]
    (hdim : finrank ℝ EV = 2 * (q + 3)) (f : C(HandleSphere (q + 4), V)) :
    ∃ g : C(HandleSphere (q + 4), V), f.Homotopic g ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 3))) 𝓘(ℝ, EV) ∞ g ∧ Injective g ∧
      ∀ x, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 3))) 𝓘(ℝ, EV) g x) := by
  have hEM : finrank ℝ EV = 2 * finrank ℝ EM := by rw [finrank_euclideanSpace_fin, hdim]
  obtain ⟨g₀, h₀, hg₀⟩ := exists_isGenericImmersion_homotopic hEM
    (by rw [finrank_euclideanSpace_fin]; omega) f
  have key : ∀ N : ℕ, ∀ g : C(S, V), IsGenericImmersion EM 𝓘(ℝ, EV) g →
      (doublePoints g).ncard = N →
        ∃ g' : C(S, V), g.Homotopic g' ∧ IsGenericImmersion EM 𝓘(ℝ, EV) g' ∧
          doublePoints g' = ∅ := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro g hg hN
      rcases (doublePoints g).eq_empty_or_nonempty with h | h
      · exact ⟨g, ContinuousMap.Homotopic.refl g, hg, h⟩
      obtain ⟨g₁, h₁, hg₁, hss⟩ := exists_fewer_doublePoints hdim g hg h
      have hf : (doublePoints g).Finite := finite_doublePoints (by rw [hEM, two_mul]) hg
      obtain ⟨g₂, h₂, hg₂, he⟩ := ih _ (hN ▸ Set.ncard_lt_ncard hss hf) g₁ hg₁ rfl
      exact ⟨g₂, h₁.trans h₂, hg₂, he⟩
  obtain ⟨g, h, hg, hempty⟩ := key _ g₀ hg₀ rfl
  refine ⟨g, h₀.trans h, hg.contMDiff, fun x y hxy => ?_, hg.injective_mfderiv⟩
  by_contra hne
  exact (eq_empty_iff_forall_notMem.1 hempty) (x, y) ⟨hne, hxy⟩

end Removal

end Novikov.HomotopySphere.EvenSurgery
