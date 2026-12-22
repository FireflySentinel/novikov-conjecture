module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.Constancy

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide SmoothCobordism.Slide.Inverse

universe u

theorem projection_homologyMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (W : Set Y) (n : ℕ) (z : Homology ℤ X n) :
    (supportedComplex ℤ W).projection.homologyMap n (Homology.map ℤ g n z) =
      (Relative.inducedMap ℤ (∅ : Set X) W g (mapsTo_empty _ _)).homologyMap n
        ((supportedComplex ℤ (∅ : Set X)).projection.homologyMap n z) := by
  obtain ⟨y, hy, rfl⟩ := (singularComplex ℤ X).exists_representative n z
  change (supportedComplex ℤ W).projection.homologyMap n
      ((inducedMap ℤ g).homologyMap n ((singularComplex ℤ X).cycleClass y hy)) = _
  rw [ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass,
    ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass]
  refine congrArg ((Relative.complex ℤ W).quotientMap n) (Subtype.ext ?_)
  rfl

theorem localDegree_shrinkPi (q : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hm : PunctureMap (shrinkPi q ε)) : localDegree (shrinkPi q ε) hm = 1 := by
  have hpos : ∀ v : Fin (q + 2) → ℝ, 0 < ε / Real.sqrt (1 + ‖v‖ ^ 2) := fun v =>
    div_pos hε (Real.sqrt_pos.2 (by positivity))
  have hc : Continuous fun v : Fin (q + 2) → ℝ => ε / Real.sqrt (1 + ‖v‖ ^ 2) :=
    continuous_const.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2)))
      fun v => (Real.sqrt_pos.2 (by positivity)).ne'
  let T : ContinuousMap.Homotopy (ContinuousMap.id (Fin (q + 2) → ℝ)) (shrinkPi q ε) :=
    { toFun := fun w => ((1 - (w.1 : ℝ)) + (w.1 : ℝ) * (ε / Real.sqrt (1 + ‖w.2‖ ^ 2))) • w.2
      continuous_toFun := by
        have h := hc.comp (continuous_snd (X := I) (Y := Fin (q + 2) → ℝ))
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
          ((continuous_subtype_val.comp continuous_fst).mul h)).smul continuous_snd
      map_zero_left := fun v => by simp
      map_one_left := fun v => by
        change ((1 - (1 : ℝ)) + 1 * (ε / Real.sqrt (1 + ‖v‖ ^ 2))) • v =
          (ε / Real.sqrt (1 + ‖v‖ ^ 2)) • v
        rw [sub_self, zero_add, one_mul] }
  rw [← localDegree_eq_of_homotopy (punctureMap_id (q + 2)) hm T (fun t v hv => ?_), localDegree_id]
  refine smul_ne_zero (ne_of_gt ?_) hv
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  rcases h1.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg h0 (hpos v).le)
  · change 0 < (1 - (t : ℝ)) + (t : ℝ) * (ε / Real.sqrt (1 + ‖v‖ ^ 2))
    rw [h, sub_self, zero_add, one_mul]
    exact hpos v

variable (q : ℕ)

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

local notation "ℙ" => Fin (q + 2) → ℝ

local notation "𝒮" => HandleSphere (q + 3)

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V] [T2Space V]
  [SecondCountableTopology V]
  (e : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (q + 2))) ≃L[ℝ] EV)
  {Y : Type u} [TopologicalSpace Y] {ι : C(V, Y)} {f : HandleSphere (q + 3) → V}

theorem finite_crossings (e : (𝔼 × 𝔼) ≃L[ℝ] EV)
    (hf : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV f) (h : C(𝒮, V))
    (hh : ContMDiff (𝓡 (q + 2)) 𝓘(ℝ, EV) ∞ h)
    (htr : IsTransverse 𝔼 𝔼 𝓘(ℝ, EV) h f) : {p : 𝒮 × 𝒮 | h p.1 = f p.2}.Finite := by
  have hdim : finrank ℝ EV = finrank ℝ 𝔼 + finrank ℝ 𝔼 := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_prod]
  set P : Set (𝒮 × 𝒮) := {p | h p.1 = f p.2}
  have hPc : IsCompact P := (isClosed_eq (h.continuous.comp continuous_fst)
    (hf.contMDiff.continuous.comp continuous_snd)).isCompact
  have hiso : ∀ p : P, ∃ O : Set (𝒮 × 𝒮), IsOpen O ∧ O ∩ P = {p.1} := fun p =>
    exists_isOpen_inter_eq_singleton (EM := 𝔼) (EN := 𝔼) hdim hh hf.contMDiff p.2 (htr _ _ p.2)
  choose O hOo hO using hiso
  have hcover : P ⊆ ⋃ p : P, O p := fun p hp => by
    refine mem_iUnion.2 ⟨⟨p, hp⟩, ?_⟩
    have : p ∈ O ⟨p, hp⟩ ∩ P := by
      rw [hO]
      rfl
    exact this.1
  obtain ⟨t, ht⟩ := hPc.elim_finite_subcover O hOo hcover
  refine (t.finite_toSet.image Subtype.val).subset fun p hp => ?_
  obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 (ht hp)
  have : p ∈ O a ∩ P := ⟨hpa, hp⟩
  rw [hO] at this
  exact ⟨a, ha, (mem_singleton_iff.1 this).symm⟩

theorem exists_intersection_sum (hι : IsOpenEmbedding ι)
    (hf : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV f)
    (oM : ManifoldOrientation 𝔼 𝒮) (oN : NormalOrientation 𝔼 𝓘(ℝ, EV) f) :
    ∃ (z : Homology ℤ 𝒮 (q + 2))
      (δ : Relative.Homology ℤ (range (ι ∘ f))ᶜ (q + 2)) (w : ℤˣ),
      (∀ z' : Homology ℤ 𝒮 (q + 2), ∃ m : ℤ, z' = m • z) ∧
        ∀ h : C(𝒮, V), ContMDiff (𝓡 (q + 2)) 𝓘(ℝ, EV) ∞ h → IsTransverse 𝔼 𝔼 𝓘(ℝ, EV) h f →
          (supportedComplex ℤ (range (ι ∘ f))ᶜ).projection.homologyMap (q + 2)
              (Homology.map ℤ (ι.comp h) (q + 2) z) =
            ((w : ℤ) * ∑ᶠ p : 𝒮 × 𝒮, ∑ᶠ _ : h p.1 = f p.2,
              intersectionSign e oM oN h p.1 p.2) • δ := by
  classical
  obtain ⟨d₀, hd₀⟩ := exists_constant_class q e hι hf oN
  obtain ⟨z₀, sg, w, hgen, hres, hsg⟩ := exists_sphere_class q oM
  have hempty : ∀ m, Subsingleton (Homology ℤ (∅ : Set 𝒮) m) := by
    intro m
    have : Subsingleton (Chains ℤ (∅ : Set 𝒮) m) := by
      have : IsEmpty (SingularSimplex (∅ : Set 𝒮) m) :=
        ⟨fun τ => (τ (Classical.arbitrary _)).2⟩
      exact Finsupp.uniqueOfLeft.instSubsingleton
    refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨a, ha, rfl⟩ := (singularComplex ℤ (∅ : Set 𝒮)).exists_representative m z
    have e0 : a = 0 := this.elim a 0
    subst e0
    exact Complex.cycleClass_zero _ m ha
  have hP := bijective_projection_sphere q (∅ : Set 𝒮) (hempty _) (hempty _)
  obtain ⟨z, hz⟩ := hP.2 z₀
  refine ⟨z, d₀, w, fun z' => ?_, fun h hh htr => ?_⟩
  · obtain ⟨m, hm⟩ := hgen ((supportedComplex ℤ (∅ : Set 𝒮)).projection.homologyMap (q + 2) z')
    exact ⟨m, hP.1 (by rw [hm, map_zsmul, hz])⟩
  rw [projection_homologyMap, hz]
  have hfin := finite_crossings q e hf h hh htr
  set P := hfin.toFinset
  have memP : ∀ p, p ∈ P ↔ h p.1 = f p.2 := fun p => hfin.mem_toFinset
  set Z : Finset 𝒮 := P.image Prod.fst with hZ
  have hZm : ∀ x, x ∈ Z ↔ ∃ y, h x = f y := by
    intro x
    rw [hZ, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, (memP p).1 hp⟩
    · rintro ⟨y, hy⟩
      exact ⟨(x, y), (memP _).2 hy, rfl⟩
  choose y hy using fun x : Z => (hZm x.1).1 x.2
  have hB : ∀ y : 𝒮, sheetDerivative q (EV := EV) f y =
      (show 𝔼 →L[ℝ] EV from mfderiv (𝓡 (q + 2)) 𝓘(ℝ, EV) f y) :=
    fun y => sheetDerivative_eq_mfderiv q hf y
  let A : 𝒮 → (𝔼 →L[ℝ] EV) := fun x => mfderiv (𝓡 (q + 2)) 𝓘(ℝ, EV) h x
  have hA : ∀ x : Z, Injective ((A x.1).coprod (sheetDerivative q (EV := EV) f (y x))) := by
    intro x
    have hs : Surjective ((A x.1).coprod (sheetDerivative q (EV := EV) f (y x))) := by
      rw [hB]
      exact htr x.1 (y x) (hy x)
    have hdim : finrank ℝ (𝔼 × 𝔼) = finrank ℝ EV := e.toLinearEquiv.finrank_eq
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := ((A x.1).coprod (sheetDerivative q (EV := EV) f (y x))).toLinearMap)).2 hs
  set c : Z → ℤ := fun x => (oN.sign (y x) : ℤ) *
    frameSign q e (A x.1) (sheetDerivative q (EV := EV) f (y x)) with hc
  have hloc : ∀ x : Z, ∃ ε > (0 : ℝ),
      MapsTo (fun v => ι (h (sphereParam q x.1 (shrink q ε v)))) ({0}ᶜ : Set ℙ)
        (range (ι ∘ f))ᶜ ∧
      discClass q (range (ι ∘ f))ᶜ (fun v => ι (h (sphereParam q x.1 (shrink q ε v)))) =
        c x • d₀ := by
    intro x
    have hA' : HasFDerivAt (fun u => chartAt EV (f (y x)) (h (sphereParam q x.1 u))) (A x.1) 0 := by
      have h₁ := (hh.mdifferentiableAt (x := x.1) (by simp)).hasMFDerivAt.2
      have h₂ : extChartAt (𝓡 (q + 2)) x.1 x.1 = 0 := chartAt_self_sphere q x.1
      rw [h₂, ModelWithCorners.range_eq_univ] at h₁
      have e₁ : (fun u => chartAt EV (f (y x)) (h (sphereParam q x.1 u))) =
          writtenInExtChartAt (𝓡 (q + 2)) 𝓘(ℝ, EV) x.1 h := by
        funext u
        change chartAt EV (f (y x)) (h (sphereParam q x.1 u)) =
          chartAt EV (h x.1) (h ((chartAt 𝔼 x.1).symm u))
        rw [sphereParam_apply, hy x]
      rw [e₁]
      exact h₁.hasFDerivAt univ_mem
    have hg0 : h (sphereParam q x.1 0) = f (y x) := by rw [sphereParam_zero, hy x]
    obtain ⟨δ, hδ, H⟩ := isDiscClass_of_smooth q ι hf hι (y x) (fun u => h (sphereParam q x.1 u))
      hg0 (Eventually.of_forall fun u => (hh.comp (contMDiff_sphereParam q x.1)).contMDiffAt)
      (A x.1) hA' (hA x) (c x • d₀) (hd₀ (y x) (A x.1) (hA x))
    exact ⟨δ, hδ, H δ ⟨hδ, le_rfl⟩⟩
  choose ε hε hm hcl using hloc
  set ψ : 𝒮 → C(ℙ, 𝒮) := fun x => if hx : x ∈ Z then
    (sphereChart q x).comp (shrinkPi q (ε ⟨x, hx⟩)) else sphereChart q x
  have eψ : ∀ x : Z, ψ x.1 = (sphereChart q x.1).comp (shrinkPi q (ε x)) := fun x =>
    dite_eq_left x.2
  have par : ∀ (x : 𝒮) (δ : ℝ) (v : ℙ), sphereParam q x (shrink q δ v) =
      sphereChart q x (shrinkPi q δ v) := by
    intro x δ v
    change sphereChart q x (chartEquiv q ((chartEquiv q).symm (shrinkPi q δ v))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have sm : ∀ x : Z, PunctureMap (shrinkPi q (ε x)) := fun x v hv =>
    shrinkPi_ne_zero q (hε x) hv
  have ψ0 : ∀ x : Z, ψ x.1 0 = x.1 := fun x => by
    rw [eψ]
    change sphereChart q x.1 (shrinkPi q (ε x) 0) = x.1
    rw [show shrinkPi q (ε x) 0 = 0 from smul_zero _, sphereChart_zero]
  have ψm : ∀ x : Z, MapsTo (ψ x.1) ({0}ᶜ : Set ℙ) ({x.1}ᶜ : Set 𝒮) := fun x => by
    rw [eψ]
    exact (mapsTo_sphereChart q x.1).comp (sm x)
  have Fm : ∀ x : Z, MapsTo ((ι.comp h).comp (ψ x.1)) ({0}ᶜ : Set ℙ) (range (ι ∘ f))ᶜ :=
    fun x v hv => by
      rw [eψ]
      change ι (h (sphereChart q x.1 (shrinkPi q (ε x) v))) ∈ (range (ι ∘ f))ᶜ
      rw [← par]
      exact hm x hv
  have cls : ∀ x : Z, (Relative.inducedMap ℤ _ _ (ψ x.1) (ψm x)).homologyMap (q + 2)
      (localStandardClass (q + 2)) = chartClass q x.1 := by
    intro x
    have hc' : MapsTo ((sphereChart q x.1).comp (shrinkPi q (ε x))) ({0}ᶜ : Set ℙ)
        ({x.1}ᶜ : Set 𝒮) := (mapsTo_sphereChart q x.1).comp (sm x)
    rw [WallSurgery.Odd.relativeMap_congr _ _ _ _ (eψ x) (ψm x) hc']
    refine (WallSurgery.Odd.relativeMap_comp ({0}ᶜ : Set ℙ) {0}ᶜ ({x.1}ᶜ : Set 𝒮)
      (shrinkPi q (ε x)) (sphereChart q x.1) (sm x) (mapsTo_sphereChart q x.1) (q + 2) _).symm.trans
        ?_
    have h1 : (Relative.inducedMap ℤ ({0}ᶜ : Set ℙ) {0}ᶜ (shrinkPi q (ε x)) (sm x)).homologyMap
        (q + 2) (localStandardClass (q + 2)) = localStandardClass (q + 2) := by
      change punctureHomologyMap (shrinkPi q (ε x)) (sm x) (q + 2) _ = _
      rw [punctureHomologyMap_eq_localDegree_smul, localDegree_shrinkPi q (hε x), one_smul]
    rw [h1]
    rfl
  have hFZ : MapsTo (ι.comp h) (↑Z : Set 𝒮)ᶜ (range (ι ∘ f))ᶜ := by
    rintro x hx ⟨t, ht⟩
    refine hx ((hZm x).2 ⟨t, ?_⟩)
    exact (hι.injective ht).symm
  have hsum := inducedMap_eq_sum_local (n := q + 1) (S := 𝒮)
    (fun x => ⟨⟨sphereChart q x, isOpenEmbedding_sphereChart q x⟩, 0, sphereChart_zero q x⟩)
    (ι.comp h) ((range (ι ∘ f))ᶜ) Z hFZ z₀ ψ (fun x hx => ψ0 ⟨x, hx⟩)
    (fun x hx v hv => by
      by_contra h0
      obtain ⟨t, ht⟩ := (hZm _).1 hv
      refine Fm ⟨x, hx⟩ h0 ⟨t, ?_⟩
      change ι (f t) = ι (h (ψ x v))
      rw [ht])
    (fun x hx => ψm ⟨x, hx⟩) sg
    (fun x hx => by
      refine (hres x).trans (congrArg (sg x • ·) ?_)
      exact (cls ⟨x, hx⟩).symm)
    (fun x hx => Fm ⟨x, hx⟩)
  have hterm : ∀ x : Z, (Relative.inducedMap ℤ ({0}ᶜ : Set ℙ) (range (ι ∘ f))ᶜ
      ((ι.comp h).comp (ψ x.1)) (Fm x)).homologyMap (q + 2) (localStandardClass (q + 2)) =
        c x • d₀ := by
    intro x
    let D : C(ℙ, Y) := (ι.comp h).comp ((sphereChart q x.1).comp (shrinkPi q (ε x)))
    have De : ⇑D = fun v => ι (h (sphereParam q x.1 (shrink q (ε x) v))) := funext fun v => by
      rw [par]
      rfl
    have Dm : MapsTo D ({0}ᶜ : Set ℙ) (range (ι ∘ f))ᶜ := by
      rw [De]
      exact hm x
    have e₁ : (ι.comp h).comp (ψ x.1) = D := by
      rw [eψ]
    rw [WallSurgery.Odd.relativeMap_congr _ _ _ _ e₁ (Fm x) Dm,
      ← discClass_eq q _ D Dm, De]
    exact hcl x
  refine hsum.trans ?_
  have hsign : ∀ x : Z, sg x.1 * c x =
      (w : ℤ) * intersectionSign e oM oN h x.1 (y x) := by
    intro x
    have h1 : sg x.1 = (w : ℤ) * (oM.sign x.1 : ℤ) := by
      rw [← hsg x.1, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
    have h2 : intersectionSign e oM oN h x.1 (y x) = (oM.sign x.1 : ℤ) * c x := by
      rw [hc]
      change (oM.sign x.1 : ℤ) * (oN.sign (y x) : ℤ) * _ =
        (oM.sign x.1 : ℤ) * ((oN.sign (y x) : ℤ) * frameSign q e (A x.1)
          (sheetDerivative q (EV := EV) f (y x)))
      rw [mul_assoc, frameSign, hB]
      rfl
    rw [h1, h2, mul_assoc]
  have hfin2 : (∑ᶠ p : 𝒮 × 𝒮, ∑ᶠ _ : h p.1 = f p.2, intersectionSign e oM oN h p.1 p.2) =
      ∑ x ∈ Z.attach, intersectionSign e oM oN h x.1 (y x) := by
    have h1 : (∑ᶠ p : 𝒮 × 𝒮, ∑ᶠ _ : h p.1 = f p.2, intersectionSign e oM oN h p.1 p.2) =
        ∑ p ∈ P, intersectionSign e oM oN h p.1 p.2 := by
      rw [finsum_eq_sum_of_support_subset _ (s := P) (fun p hp => by
        rw [Finset.mem_coe, memP]
        by_contra hn
        have : IsEmpty (h p.1 = f p.2) := ⟨hn⟩
        exact hp (finsum_of_isEmpty _))]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [finsum_eq_dif]
      exact dite_eq_left ((memP p).1 hp)
    rw [h1]
    symm
    refine Finset.sum_bij (fun x _ => (x.1, y x)) (fun x _ => (memP _).2 (hy x))
      (fun a _ b _ hab => Subtype.ext (congrArg Prod.fst hab)) (fun p hp => ?_) (fun _ _ => rfl)
    have hp1 : p.1 ∈ Z := (hZm _).2 ⟨p.2, (memP p).1 hp⟩
    refine ⟨⟨p.1, hp1⟩, Finset.mem_attach _ _, Prod.ext rfl ?_⟩
    exact hf.isEmbedding.injective ((hy ⟨p.1, hp1⟩).symm.trans ((memP p).1 hp))
  rw [hfin2, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hterm x, smul_smul, hsign x]

end Novikov.HomotopySphere.EvenSurgery
