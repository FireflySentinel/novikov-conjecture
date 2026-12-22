module

public import Novikov.HomotopySphere.EvenSurgery.NormalBundle
public import Novikov.HomotopySphere.EvenSurgery.NormalDirection
public import Novikov.HomotopySphere.EvenSurgery.TubeSphere
public import Novikov.HomotopySphere.EvenSurgery.SphereProductHomology
public import Novikov.HomotopySphere.EvenSurgery.OpenDuality
public import Novikov.HomotopySphere.EvenSurgery.Disjoint.Complement

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)
open SmoothCobordism.Whitney (Ambient)
open Framed (HasFrame)

universe u

theorem exists_coboundary_of_vanishing_on_cycles {X : Type u} [TopologicalSpace X] (j : ℕ)
    (h0 : Module.Projective ℤ (Homology ℤ X 0))
    (hH : ∀ i, 0 < i → i < j + 1 → Subsingleton (Homology ℤ X i))
    (θ : LefschetzDuality.Cochain ℤ X (j + 1))
    (hθ : ∀ z ∈ (singularComplex ℤ X).cycles (j + 1), θ z = 0) :
    ∃ χ : LefschetzDuality.Cochain ℤ X j, coboundary ℤ j χ = θ := by
  obtain ⟨χ, hχ⟩ := exists_cochain_of_vanishing_on_cycles ℤ X j h0 hH θ fun z hz =>
    hθ z (((singularComplex ℤ X).mem_cycles_succ j z).2 hz)
  exact ⟨χ, LinearMap.ext hχ⟩

theorem bijective_homologyMap_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Bijective (Homology.map ℤ e.toFun n) := by
  refine bijective_iff_has_inverse.2 ⟨Homology.map ℤ e.invFun n, fun a => ?_, fun a => ?_⟩
  · rw [← LinearMap.comp_apply, ← Homology.map_comp, Homology.map_eq_of_homotopic ℤ e.left_inv,
      Homology.map_id]
    rfl
  · rw [← LinearMap.comp_apply, ← Homology.map_comp, Homology.map_eq_of_homotopic ℤ e.right_inv,
      Homology.map_id]
    rfl

theorem exists_antigraph_retraction {m : ℕ} (u : C(HandleSphere (m + 3), HandleSphere (m + 3)))
    (c : ℝ) (hc : -1 < c) (hc0 : c ≤ 0)
    (T : Set (HandleSphere (m + 3) × HandleSphere (m + 3)))
    (hT : ∀ p, p ∈ T ↔
      ⟪(u p.1 : EuclideanSpace ℝ (Fin (m + 3))), (p.2 : EuclideanSpace ℝ (Fin (m + 3)))⟫ < c) :
    Nonempty (ContinuousMap.HomotopyEquiv (HandleSphere (m + 3)) T) := by
  have hu1 (s) : ‖(u s : EuclideanSpace ℝ (Fin (m + 3)))‖ = 1 := mem_sphere_zero_iff_norm.1 (u s).2
  have ht1 (t : HandleSphere (m + 3)) : ‖(t : EuclideanSpace ℝ (Fin (m + 3)))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 t.2
  have hanti (s) : (s, sphereNeg (m + 3) (u s)) ∈ T := by
    rw [hT]
    change ⟪(u s : EuclideanSpace ℝ (Fin (m + 3))), -(u s : EuclideanSpace ℝ (Fin (m + 3)))⟫ < c
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hu1, one_pow]
    exact hc
  let σ : C(HandleSphere (m + 3), T) :=
    ⟨fun s => ⟨(s, sphereNeg (m + 3) (u s)), hanti s⟩,
      (continuous_id.prodMk ((sphereNeg (m + 3)).continuous.comp u.continuous)).subtype_mk _⟩
  let p : C(T, HandleSphere (m + 3)) :=
    ⟨fun x => x.1.1, continuous_fst.comp continuous_subtype_val⟩
  set V : unitInterval × T → EuclideanSpace ℝ (Fin (m + 3)) := fun x =>
    (1 - (x.1 : ℝ)) • (x.2.1.2 : EuclideanSpace ℝ (Fin (m + 3))) -
      (x.1 : ℝ) • (u x.2.1.1 : EuclideanSpace ℝ (Fin (m + 3))) with hV
  have hin (x : unitInterval × T) :
      ⟪(u x.2.1.1 : EuclideanSpace ℝ (Fin (m + 3))), V x⟫ ≤
        ⟪(u x.2.1.1 : EuclideanSpace ℝ (Fin (m + 3))),
          (x.2.1.2 : EuclideanSpace ℝ (Fin (m + 3)))⟫ := by
    have h := neg_le_of_abs_le (abs_real_inner_le_norm
      (u x.2.1.1 : EuclideanSpace ℝ (Fin (m + 3))) (x.2.1.2 : EuclideanSpace ℝ (Fin (m + 3))))
    rw [hu1, ht1, mul_one] at h
    change ⟪(u x.2.1.1 : EuclideanSpace ℝ (Fin (m + 3))),
      (1 - (x.1 : ℝ)) • (x.2.1.2 : EuclideanSpace ℝ (Fin (m + 3))) -
        (x.1 : ℝ) • (u x.2.1.1 : EuclideanSpace ℝ (Fin (m + 3)))⟫ ≤ _
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu1, one_pow, mul_one]
    nlinarith [x.1.2.1]
  have hlt (x : unitInterval × T) :
      ⟪(u x.2.1.1 : EuclideanSpace ℝ (Fin (m + 3))),
        (x.2.1.2 : EuclideanSpace ℝ (Fin (m + 3)))⟫ < c := (hT _).1 x.2.2
  have hV0 (x) : V x ≠ 0 := fun h => by
    have h1 := hin x
    rw [h, inner_zero_right] at h1
    linarith [hlt x]
  have hVn (x) : ‖V x‖ ≤ 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, ht1, hu1, mul_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 x.1.2.2), Real.norm_of_nonneg x.1.2.1]
    linarith
  have hmem (x) : ‖V x‖⁻¹ • V x ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 :=
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hV0 x))
  have hVT (x : unitInterval × T) : (x.2.1.1, (⟨_, hmem x⟩ : HandleSphere (m + 3))) ∈ T := by
    rw [hT]
    change ⟪(u x.2.1.1 : EuclideanSpace ℝ (Fin (m + 3))), ‖V x‖⁻¹ • V x⟫ < c
    rw [real_inner_smul_right, inv_mul_eq_div, div_lt_iff₀ (norm_pos_iff.2 (hV0 x))]
    have h1 := (hin x).trans_lt (hlt x)
    have h2 := (hin x)
    have h3 := hlt x
    nlinarith [hVn x, norm_nonneg (V x)]
  have hVc : Continuous V := by
    have h1 : Continuous fun x : unitInterval × T => (x.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun x : unitInterval × T => (x.2.1.2 : EuclideanSpace ℝ (Fin (m + 3))) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    have h3 : Continuous fun x : unitInterval × T =>
        (u x.2.1.1 : EuclideanSpace ℝ (Fin (m + 3))) :=
      continuous_subtype_val.comp (u.continuous.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    exact ((continuous_const.sub h1).smul h2).sub (h1.smul h3)
  refine ⟨{ toFun := σ, invFun := p, left_inv := ?_, right_inv := ?_ }⟩
  · have e : p.comp σ = ContinuousMap.id _ := ContinuousMap.ext fun _ => rfl
    rw [e]
  · refine ⟨ContinuousMap.Homotopy.symm
      { toFun := fun x => ⟨(x.2.1.1, ⟨_, hmem x⟩), hVT x⟩
        continuous_toFun := ?_
        map_zero_left := fun x => ?_
        map_one_left := fun x => ?_ }⟩
    · refine Continuous.subtype_mk ?_ _
      refine (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk ?_
      exact ((hVc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hV0 x)).smul hVc).subtype_mk _
    · refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
      change ‖V (0, x)‖⁻¹ • V (0, x) = (x.1.2 : EuclideanSpace ℝ (Fin (m + 3)))
      have h : V (0, x) = x.1.2 := by
        change (1 - (0 : ℝ)) • (x.1.2 : EuclideanSpace ℝ (Fin (m + 3))) - (0 : ℝ) • _ = _
        rw [sub_zero, one_smul, zero_smul, sub_zero]
      rw [h, ht1, inv_one, one_smul]
    · refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
      change ‖V (1, x)‖⁻¹ • V (1, x) = -(u x.1.1 : EuclideanSpace ℝ (Fin (m + 3)))
      have h : V (1, x) = -(u x.1.1 : EuclideanSpace ℝ (Fin (m + 3))) := by
        change (1 - (1 : ℝ)) • _ - (1 : ℝ) • (u x.1.1 : EuclideanSpace ℝ (Fin (m + 3))) = _
        rw [sub_self, zero_smul, one_smul, zero_sub]
      rw [h, norm_neg, hu1, inv_one, one_smul]

theorem selfIntersection_sphere {m n r : ℕ} (heven : Even m) (hm : 0 < m) (hn : m + 2 + (m + 2) = n + 1)
    {V : Type u} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
    [ChartedSpace (Fin (n + 1) → ℝ) V] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V]
    (D : NormalData n (m + 1) V)
    (hT : HasFrame (EuclideanSpace ℝ (Fin (n + 1 + r)))
      fun s => (D.ambient.proj (D.lift s)).prodMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))))
    (μ : FundamentalFamily (∅ : Set V) n) (φ : compactCocycles ℤ (∅ : Set V) (m + 2))
    (K : Set V) (hK : IsCompact K) (hφK : ∀ c ∈ supportedIn ℤ Kᶜ (m + 2), φ.1 c = 0)
    (g : Homology ℤ (HandleSphere (m + 3)) (m + 2))
    (hc : capAt ℤ (m + 2) (m + 2) (n + 1) hn φ.1 (intCast ℤ (n + 1) (μ.chain K hK)) ∈
      (singularComplex ℤ V).cycles (m + 2))
    (hdual : (singularComplex ℤ V).cycleClass _ hc = Homology.map ℤ D.lift (m + 2) g)
    (w : (singularComplex ℤ V).cycles (m + 2))
    (hw : (singularComplex ℤ V).cycleClass w.1 w.2 = Homology.map ℤ D.lift (m + 2) g) :
    Even (φ.1 w.1) ∧ (AddSubgroup.zmultiples g = ⊤ → φ.1 w.1 = 0 →
      HasFrame (EuclideanSpace ℝ (Fin (m + 2))) D.normal) := by
  have hn' : m + 1 + 1 + (m + 1 + 1) = n + 1 := by omega
  obtain ⟨u, a, hu, ha, hat, htr, hnull⟩ :=
    D.exists_normalDirection (D.hasFrame_normal_prod hn' hT)
  obtain ⟨E, hE, hEγ⟩ := D.exists_sphereTube hn' hu ha hat htr
  set Ω : TopologicalSpace.Opens V := ⟨range E, hE.isOpen_range⟩ with hΩ
  let e : sphereGraphComplement u ≃ₜ Ω := hE.isEmbedding.toHomeomorph
  have he (p) : (e p : V) = E p := rfl
  set γW : C(HandleSphere (m + 3), sphereGraphComplement u) :=
    ⟨fun s => ⟨(s, u s), mem_sphereGraphComplement_self u s⟩,
      (continuous_id.prodMk u.continuous).subtype_mk _⟩ with hγW
  set γ : C(HandleSphere (m + 3), Ω) := (e : C(sphereGraphComplement u, Ω)).comp γW with hγ
  set ι : C(Ω, V) := Chains.inclusion (Ω : Set V) with hι
  have hιo : IsOpenEmbedding ι := Ω.isOpen.isOpenEmbedding_subtypeVal
  have hιγ : ι.comp γ = D.lift := ContinuousMap.ext fun s => hEγ s
  have : ChartedSpace (Fin (n + 1) → ℝ) Ω := inferInstance
  have h1 : (m + 2) + (m + 2) = n + 1 := hn
  obtain ⟨DV, hDV⟩ := exists_relativeDuality ℤ (isCollaredManifold_empty_of_charted (n := n)) μ
    (m + 2) (m + 2) h1
  obtain ⟨μΩ, hμΩ⟩ := exists_fundamentalFamily_restrict μ Ω
  obtain ⟨DΩ, hDΩ⟩ := exists_relativeDuality ℤ
    (isCollaredManifold_empty_of_charted (n := n) (X := Ω)) μΩ (m + 2) (m + 2) h1
  obtain ⟨ψ, hψ⟩ : ∃ ψ : compactCocycles ℤ (∅ : Set Ω) (m + 2),
      compactClass ℤ ψ = DΩ.symm (Homology.map ℤ γ (m + 2) g) :=
    Submodule.Quotient.mk_surjective _ _
  have hDψ : DΩ (compactClass ℤ ψ) = Homology.map ℤ γ (m + 2) g := by
    rw [hψ, DΩ.apply_symm_apply]
  obtain ⟨Kψ, hKψ, hψK⟩ := ψ.2.1.2
  obtain ⟨hcψ, hDcψ⟩ := hDΩ ψ Kψ hKψ hψK
  obtain ⟨Φ, χ, hC, hΦK, hχK, hdiff, hclass⟩ := exists_extension_dual (k := m + 1) h1 hιo μΩ μ
    hμΩ ψ Kψ hKψ hψK hcψ
  have hΦφ : compactClass ℤ Φ = compactClass ℤ φ := by
    refine DV.injective ?_
    obtain ⟨c1, e1⟩ := hDV Φ (ι '' Kψ) (hKψ.image ι.continuous) hΦK
    obtain ⟨c2, e2⟩ := hDV φ K hK hφK
    rw [e1, e2, hdual, hclass, ← hDcψ, hDψ, ← hιγ]
    exact (LinearMap.congr_fun (Homology.map_comp ℤ γ ι (m + 2)) _).symm
  have hΦφw : φ.1 w.1 = Φ.1 w.1 := by
    have h := (Submodule.Quotient.eq _).1 hΦφ
    change Φ.1 - φ.1 ∈ compactCoboundaries ℤ (∅ : Set V) (m + 2) at h
    obtain ⟨θ, -, hθ⟩ := h
    have hw0 : Chains.boundary ℤ (m + 1) w.1 = 0 :=
      ((singularComplex ℤ V).mem_cycles_succ (m + 1) _).1 w.2
    have h0 := LinearMap.congr_fun hθ w.1
    change θ (Chains.boundary ℤ (m + 1) w.1) = Φ.1 w.1 - φ.1 w.1 at h0
    rw [hw0, map_zero, eq_comm, sub_eq_zero] at h0
    exact h0.symm
  obtain ⟨zg, hzg, rfl⟩ := (singularComplex ℤ (HandleSphere (m + 3))).exists_representative
    (m + 2) g
  change Chains ℤ (HandleSphere (m + 3)) (m + 2) at zg
  have hzg0 : Chains.boundary ℤ (m + 1) zg = 0 :=
    ((singularComplex ℤ (HandleSphere (m + 3))).mem_cycles_succ (m + 1) _).1 hzg
  have hpush {X : Type} [TopologicalSpace X] (f : C(HandleSphere (m + 3), X)) :
      push ℤ f (m + 2) zg ∈ (singularComplex ℤ X).cycles (m + 2) :=
    (inducedMap ℤ f).maps_cycles hzg
  have hpushu (f : C(HandleSphere (m + 3), Ω)) :
      push ℤ f (m + 2) zg ∈ (singularComplex ℤ Ω).cycles (m + 2) :=
    (inducedMap ℤ f).maps_cycles hzg
  have hwγ : Φ.1 w.1 = Φ.1 (push ℤ ι (m + 2) (push ℤ γ (m + 2) zg)) := by
    have hz : push ℤ ι (m + 2) (push ℤ γ (m + 2) zg) ∈ (singularComplex ℤ V).cycles (m + 2) :=
      (inducedMap ℤ ι).maps_cycles (hpushu γ)
    have hcl : (singularComplex ℤ V).cycleClass w.1 w.2 =
        (singularComplex ℤ V).cycleClass _ hz := by
      rw [hw, ← hιγ, Homology.map_comp, LinearMap.comp_apply]
      exact (congrArg (Homology.map ℤ ι (m + 2))
        ((inducedMap ℤ γ).homologyMap_cycleClass hzg)).trans
          ((inducedMap ℤ ι).homologyMap_cycleClass (hpushu γ))
    obtain ⟨b, hb⟩ := ((singularComplex ℤ V).cycleClass_eq_iff w.2 hz).1 hcl
    have hΦc : coboundary ℤ (m + 2) Φ.1 = 0 := LinearMap.mem_ker.1 Φ.2.2
    have h0 : Φ.1 ((singularComplex ℤ V).d (m + 2) b) = 0 := LinearMap.congr_fun hΦc b
    exact sub_eq_zero.1 ((map_sub Φ.1 _ _).symm.trans ((congrArg Φ.1 hb.symm).trans h0))
  have hwψ : φ.1 w.1 = ψ.1 (push ℤ γ (m + 2) zg) := by
    rw [hΦφw, hwγ]
    have h0 := LinearMap.congr_fun hdiff (push ℤ γ (m + 2) zg)
    have hb : Chains.boundary ℤ (m + 1) (push ℤ γ (m + 2) zg) = 0 := by
      rw [← push_boundary, hzg0, map_zero]
    change Φ.1 _ - ψ.1 _ = χ (Chains.boundary ℤ (m + 1) (push ℤ γ (m + 2) zg)) at h0
    rw [hb, map_zero, sub_eq_zero] at h0
    exact h0
  set ψW : LefschetzDuality.Cochain ℤ (sphereGraphComplement u) (m + 2) :=
    ψ.1.comp (push ℤ (e : C(sphereGraphComplement u, Ω)) (m + 2)) with hψW
  have hψWc : coboundary ℤ (m + 2) ψW = 0 := by
    refine LinearMap.ext fun c => ?_
    change ψ.1 (push ℤ (e : C(sphereGraphComplement u, Ω)) (m + 2)
      (Chains.boundary ℤ (m + 2) c)) = 0
    rw [push_boundary]
    exact LinearMap.congr_fun (LinearMap.mem_ker.1 ψ.2.2) _
  have hwψW : φ.1 w.1 = ψW (push ℤ γW (m + 2) zg) := by
    rw [hwψ]
    refine congrArg ψ.1 ?_
    exact (push_comp ℤ γW (e : C(sphereGraphComplement u, Ω)) (m + 2) zg).symm
  set KW : Set (sphereGraphComplement u) := e.symm '' Kψ with hKW
  have hKWc : IsCompact KW := hKψ.image e.symm.continuous
  set q : sphereGraphComplement u → ℝ := fun p =>
    ⟪(u p.1.1 : EuclideanSpace ℝ (Fin (m + 3))), (p.1.2 : EuclideanSpace ℝ (Fin (m + 3)))⟫ with hq
  have hqc : Continuous q :=
    ((continuous_subtype_val.comp u.continuous).comp
      (continuous_fst.comp continuous_subtype_val)).inner
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hu1 (s) : ‖(u s : EuclideanSpace ℝ (Fin (m + 3)))‖ = 1 := mem_sphere_zero_iff_norm.1 (u s).2
  have hq1 (p : sphereGraphComplement u) : -1 < q p ∧ q p ≤ 1 := by
    have h1 := one_add_inner_pos (hu1 p.1.1) (mem_sphere_zero_iff_norm.1 p.1.2.2) p.2
    have h2 := real_inner_le_norm (u p.1.1 : EuclideanSpace ℝ (Fin (m + 3)))
      (p.1.2 : EuclideanSpace ℝ (Fin (m + 3)))
    rw [hu1, mem_sphere_zero_iff_norm.1 p.1.2.2, mul_one] at h2
    exact ⟨by change -1 < ⟪_, _⟫; linarith, h2⟩
  obtain ⟨c, hc1, hc0, hcK⟩ : ∃ c : ℝ, -1 < c ∧ c ≤ 0 ∧ ∀ p ∈ KW, c ≤ q p := by
    rcases KW.eq_empty_or_nonempty with h | h
    · exact ⟨0, by norm_num, le_rfl, fun p hp => by rw [h] at hp; exact hp.elim⟩
    obtain ⟨p, hp, hmin⟩ := hKWc.exists_isMinOn h hqc.continuousOn
    have h1 := hq1 p
    refine ⟨(q p - 1) / 2, by linarith [h1.1], by linarith [h1.2], fun p' hp' => ?_⟩
    have := hmin hp'
    change q p ≤ q p' at this
    linarith [h1.1]
  set Kc : Set (sphereGraphComplement u) := {p | c ≤ q p} with hKc
  set Kc' : Set (HandleSphere (m + 3) × HandleSphere (m + 3)) := {p | c ≤
    ⟪(u p.1 : EuclideanSpace ℝ (Fin (m + 3))), (p.2 : EuclideanSpace ℝ (Fin (m + 3)))⟫} with hKc'
  have hKc'c : IsCompact Kc' := by
    refine (isClosed_le continuous_const ?_).isCompact
    exact ((continuous_subtype_val.comp u.continuous).comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)
  have hKcim : Subtype.val '' Kc = Kc' := by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact hp
    have hW : p ∈ sphereGraphComplement u := by
      intro h
      change c ≤ ⟪(u p.1 : EuclideanSpace ℝ (Fin (m + 3))),
        (p.2 : EuclideanSpace ℝ (Fin (m + 3)))⟫ at hp
      rw [h, inner_neg_right, real_inner_self_eq_norm_sq, hu1, one_pow] at hp
      linarith
    exact ⟨⟨p, hW⟩, hp, rfl⟩
  have hKcc : IsCompact Kc := by
    rw [Subtype.isCompact_iff, hKcim]
    exact hKc'c
  have hψWK : ∀ x ∈ supportedIn ℤ Kcᶜ (m + 2), ψW x = 0 := by
    intro x hx
    refine hψK _ (push_supportedIn ℤ _ (fun p hp => ?_) (m + 2) hx)
    intro h
    refine hp (hcK p ⟨e p, h, e.symm_apply_apply p⟩)
  set val : C(sphereGraphComplement u, HandleSphere (m + 3) × HandleSphere (m + 3)) :=
    Chains.inclusion (sphereGraphComplement u) with hval
  have hvalo : IsOpenEmbedding val := (isOpen_sphereGraphComplement u).isOpenEmbedding_subtypeVal
  obtain ⟨Ψ, χ₂, hΨ, hΨK, hχ₂K, hdiff₂⟩ :=
    exists_extension_compact hvalo hKcc (m + 1) ψW hψWc hψWK
  change ∀ x ∈ supportedIn ℤ (Subtype.val '' Kc)ᶜ (m + 2), Ψ x = 0 at hΨK
  rw [hKcim] at hΨK
  have hwΨ : φ.1 w.1 = Ψ (push ℤ (val.comp γW) (m + 2) zg) := by
    have h0 := LinearMap.congr_fun hdiff₂ (push ℤ γW (m + 2) zg)
    have hb : Chains.boundary ℤ (m + 1) (push ℤ γW (m + 2) zg) = 0 := by
      rw [← push_boundary, hzg0, map_zero]
    change Ψ (push ℤ val (m + 2) (push ℤ γW (m + 2) zg)) - ψW _ =
      χ₂ (Chains.boundary ℤ (m + 1) (push ℤ γW (m + 2) zg)) at h0
    rw [hb, map_zero, sub_eq_zero] at h0
    rw [hwψW, ← h0]
    exact congrArg Ψ (push_comp ℤ γW val (m + 2) zg)
  have hΨcyc (x y : Chains ℤ (HandleSphere (m + 3) × HandleSphere (m + 3)) (m + 2))
      (hx : x ∈ (singularComplex ℤ _).cycles (m + 2))
      (hy : y ∈ (singularComplex ℤ _).cycles (m + 2))
      (h : (singularComplex ℤ _).cycleClass x hx = (singularComplex ℤ _).cycleClass y hy) :
      Ψ x = Ψ y := by
    obtain ⟨b, hb⟩ := ((singularComplex ℤ _).cycleClass_eq_iff hx hy).1 h
    have h0 : Ψ ((singularComplex ℤ (HandleSphere (m + 3) × HandleSphere (m + 3))).d (m + 2) b) =
        0 := LinearMap.congr_fun hΨ b
    exact sub_eq_zero.1 ((map_sub Ψ x y).symm.trans ((congrArg Ψ hb.symm).trans h0))
  set v : C(HandleSphere (m + 3), HandleSphere (m + 3)) := (sphereNeg (m + 3)).comp u with hv
  set σ : C(HandleSphere (m + 3), HandleSphere (m + 3) × HandleSphere (m + 3)) :=
    (ContinuousMap.id _).prodMk v with hσ
  have hσc (s) : σ s ∈ Kc'ᶜ := by
    intro h
    change c ≤ ⟪(u s : EuclideanSpace ℝ (Fin (m + 3))),
      -(u s : EuclideanSpace ℝ (Fin (m + 3)))⟫ at h
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hu1, one_pow] at h
    linarith
  have hΨσ (x : Chains ℤ (HandleSphere (m + 3)) (m + 2)) : Ψ (push ℤ σ (m + 2) x) = 0 := by
    refine hΨK _ (push_supportedIn ℤ σ (A := univ) (fun s _ => hσc s) (m + 2) ?_)
    exact (mem_supportedIn x).2 (subset_univ _)
  have hcl (f : C(HandleSphere (m + 3), HandleSphere (m + 3) × HandleSphere (m + 3))) :
      (singularComplex ℤ _).cycleClass _ (hpush f) =
        Homology.map ℤ f (m + 2) ((singularComplex ℤ _).cycleClass zg hzg) :=
    ((inducedMap ℤ f).homologyMap_cycleClass hzg).symm
  obtain ⟨d, hd⟩ := homology_map_eq_smul m u
  have hΓ : val.comp γW = (ContinuousMap.id _).prodMk u := ContinuousMap.ext fun _ => rfl
  have key : φ.1 w.1 = 2 * d * Ψ (push ℤ (sphereInr m) (m + 2) zg) := by
    have h := homology_graph_sub_antigraph m heven u d hd
      ((singularComplex ℤ _).cycleClass zg hzg)
    rw [← hv, ← hσ, map_zsmul, ← hcl, ← hcl, ← hcl] at h
    have hsub : push ℤ ((ContinuousMap.id _).prodMk u) (m + 2) zg - push ℤ σ (m + 2) zg ∈
        (singularComplex ℤ _).cycles (m + 2) := sub_mem (hpush _) (hpush σ)
    have hsm : (2 * d) • push ℤ (sphereInr m) (m + 2) zg ∈ (singularComplex ℤ _).cycles (m + 2) :=
      zsmul_mem (hpush _) _
    have h' := hΨcyc _ _ hsub hsm h
    rw [map_sub, hΨσ, sub_zero, map_zsmul, smul_eq_mul] at h'
    rw [hwΨ, hΓ, h']
  refine ⟨⟨d * Ψ (push ℤ (sphereInr m) (m + 2) zg), by rw [key]; ring⟩, fun hgen h0 => ?_⟩
  refine hnull ?_
  have hd0 : d = 0 := by
    by_contra hd0
    have hΨi : Ψ (push ℤ (sphereInr m) (m + 2) zg) = 0 := by
      rw [h0, eq_comm, mul_eq_zero] at key
      exact key.resolve_left (mul_ne_zero two_ne_zero hd0)
    have hmul (x : Homology ℤ (HandleSphere (m + 3)) (m + 2)) :
        ∃ k : ℤ, x = k • (singularComplex ℤ _).cycleClass zg hzg := by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
        (show x ∈ AddSubgroup.zmultiples ((singularComplex ℤ _).cycleClass zg hzg) from
          hgen ▸ AddSubgroup.mem_top _)
      exact ⟨k, hk.symm⟩
    have hΨz : ∀ z ∈ (singularComplex ℤ (HandleSphere (m + 3) × HandleSphere (m + 3))).cycles
        (m + 2), Ψ z = 0 := by
      intro z hz
      set Z := (singularComplex ℤ (HandleSphere (m + 3) × HandleSphere (m + 3))).cycleClass z hz
        with hZ
      obtain ⟨k1, hk1⟩ := hmul (Homology.map ℤ ContinuousMap.fst (m + 2) Z)
      set Z' := Z - k1 • Homology.map ℤ σ (m + 2)
        ((singularComplex ℤ _).cycleClass zg hzg) with hZ'
      have hfst : Homology.map ℤ ContinuousMap.fst (m + 2) Z' = 0 := by
        rw [hZ', map_sub, map_zsmul, hk1, ← LinearMap.comp_apply
          (Homology.map ℤ ContinuousMap.fst (m + 2)), ← Homology.map_comp]
        change _ - k1 • Homology.map ℤ (ContinuousMap.id _) (m + 2) _ = 0
        rw [Homology.map_id, LinearMap.id_apply, sub_self]
      obtain ⟨k2, hk2⟩ := hmul (Homology.map ℤ ContinuousMap.snd (m + 2) Z')
      have h1 := homology_eq_map_sphereInr m Z' hfst
      rw [hk2, map_zsmul, hZ', sub_eq_iff_eq_add, ← hcl, ← hcl, hZ] at h1
      have hsm : k2 • push ℤ (sphereInr m) (m + 2) zg + k1 • push ℤ σ (m + 2) zg ∈
          (singularComplex ℤ _).cycles (m + 2) :=
        add_mem (zsmul_mem (hpush _) _) (zsmul_mem (hpush _) _)
      have h2 := hΨcyc z _ hz hsm h1
      rw [h2, map_add, map_zsmul, map_zsmul, hΨi, hΨσ, smul_zero, smul_zero, add_zero]
    have := simplyConnectedSpace_handleSphere m
    obtain ⟨Θ, hΘ⟩ := exists_coboundary_of_vanishing_on_cycles (m + 1) projective_homology_zero
      (subsingleton_homology_prod_sphere m) Ψ hΨz
    set T : Set (HandleSphere (m + 3) × HandleSphere (m + 3)) := Kc'ᶜ with hTdef
    obtain ⟨eT⟩ := exists_antigraph_retraction u c hc1 hc0 T fun p => by
      change ¬c ≤ _ ↔ _
      rw [not_le]
    have : PathConnectedSpace T := by
      refine pathConnectedSpace_iff_univ.2 ?_
      refine ⟨(eT (sphereBase m)), mem_univ _, fun y _ => ?_⟩
      obtain ⟨H⟩ := eT.right_inv
      have h1 : Joined (eT (sphereBase m)) (eT (eT.invFun y)) :=
        (PathConnectedSpace.joined (sphereBase m) (eT.invFun y)).map eT.toFun.continuous
      exact joinedIn_univ.2 (h1.trans ⟨H.evalAt y⟩)
    have hTH : ∀ i, 0 < i → i < m + 1 → Subsingleton (Homology ℤ T i) := by
      intro i hi0 hi
      have := subsingleton_homology_handleSphere m i hi0 (by omega)
      exact (bijective_homologyMap_of_homotopyEquiv eT i).surjective.subsingleton
    have hTm : Subsingleton (Homology ℤ T (m + 1)) := by
      have := subsingleton_homology_handleSphere m (m + 1) (by omega) (by omega)
      exact (bijective_homologyMap_of_homotopyEquiv eT (m + 1)).surjective.subsingleton
    set iT : C(T, HandleSphere (m + 3) × HandleSphere (m + 3)) := Chains.inclusion T with hiT
    set θ : LefschetzDuality.Cochain ℤ T (m + 1) := Θ.comp (push ℤ iT (m + 1)) with hθ
    have hθz : ∀ z ∈ (singularComplex ℤ T).cycles (m + 1), θ z = 0 := by
      intro z hz
      have hcl0 : (singularComplex ℤ T).cycleClass z hz = 0 := Subsingleton.elim _ _
      obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 hcl0
      change Chains ℤ T (m + 2) at b
      change Chains.boundary ℤ (m + 1) b = z at hb
      change Θ (push ℤ iT (m + 1) z) = 0
      rw [← hb, push_boundary]
      have h1 := LinearMap.congr_fun hΘ (push ℤ iT (m + 2) b)
      change Θ (Chains.boundary ℤ (m + 1) (push ℤ iT (m + 2) b)) = Ψ (push ℤ iT (m + 2) b) at h1
      rw [h1]
      exact hΨK _ (push_inclusion_mem ℤ T b)
    obtain ⟨lam, hlam⟩ := exists_coboundary_of_vanishing_on_cycles m projective_homology_zero
      hTH θ hθz
    obtain ⟨π, hπ⟩ : ∃ π : Chains ℤ (HandleSphere (m + 3) × HandleSphere (m + 3)) m →ₗ[ℤ]
        Chains ℤ T m, π.comp (push ℤ iT m) = LinearMap.id := by
      have hinj : Injective (fun σ : SingularSimplex T m => iT.comp σ) := fun σ τ h =>
        ContinuousMap.ext fun x => Subtype.ext (DFunLike.congr_fun h x)
      refine ⟨Finsupp.lcomapDomain _ hinj, Chains.hom_ext fun σ => ?_⟩
      rw [LinearMap.comp_apply, push_generator, LinearMap.id_apply]
      exact Finsupp.comapDomain_single _ _ _ hinj.injOn
    set Θ' := Θ - coboundary ℤ m (lam.comp π) with hΘ'
    have hΘ'Ψ : coboundary ℤ (m + 1) Θ' = Ψ := by
      rw [hΘ', map_sub, hΘ]
      have h0 : coboundary ℤ (m + 1) (coboundary ℤ m (lam.comp π)) = 0 := by
        refine LinearMap.ext fun x => ?_
        change lam (π (Chains.boundary ℤ m (Chains.boundary ℤ (m + 1) x))) = 0
        rw [show Chains.boundary ℤ m (Chains.boundary ℤ (m + 1) x) = 0 from
          (singularComplex ℤ _).d_sq m x, map_zero, map_zero]
      rw [h0, sub_zero]
    have hΘ'T : ∀ x ∈ supportedIn ℤ T (m + 1), Θ' x = 0 := by
      intro x hx
      rw [← range_push_inclusion] at hx
      obtain ⟨y, rfl⟩ := hx
      change Θ (push ℤ iT (m + 1) y) - lam (π (Chains.boundary ℤ m (push ℤ iT (m + 1) y))) = 0
      rw [← push_boundary, show π (push ℤ iT m (Chains.boundary ℤ m y)) =
        Chains.boundary ℤ m y from LinearMap.congr_fun hπ _]
      exact sub_eq_zero.2 (LinearMap.congr_fun hlam y).symm
    have hψWcb : coboundary ℤ (m + 1) (Θ'.comp (push ℤ val (m + 1)) - χ₂) = ψW := by
      have h1 : coboundary ℤ (m + 1) (Θ'.comp (push ℤ val (m + 1))) =
          Ψ.comp (push ℤ val (m + 2)) := by
        refine LinearMap.ext fun x => ?_
        change Θ' (push ℤ val (m + 1) (Chains.boundary ℤ (m + 1) x)) = Ψ (push ℤ val (m + 2) x)
        rw [push_boundary, ← hΘ'Ψ]
        rfl
      rw [map_sub, h1, ← hdiff₂, sub_sub_cancel]
    have hzero : compactClass ℤ ψ = 0 := by
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      change ψ.1 ∈ compactCoboundaries ℤ (∅ : Set Ω) (m + 2)
      set η := (Θ'.comp (push ℤ val (m + 1)) - χ₂).comp
        (push ℤ (e.symm : C(Ω, sphereGraphComplement u)) (m + 1)) with hη
      have hback (l : ℕ) (c : Chains ℤ Ω l) : push ℤ (e : C(sphereGraphComplement u, Ω)) l
          (push ℤ (e.symm : C(Ω, sphereGraphComplement u)) l c) = c := by
        rw [push_comp, show (e : C(sphereGraphComplement u, Ω)).comp
          (e.symm : C(Ω, sphereGraphComplement u)) = ContinuousMap.id Ω from
            ContinuousMap.ext e.apply_symm_apply, push_id]
      refine ⟨η, ⟨fun x hx => ?_, e '' Kc, hKcc.image e.continuous, fun x hx => ?_⟩, ?_⟩
      · rw [supportedIn_empty_eq_bot, Submodule.mem_bot] at hx
        rw [hx, map_zero]
      · have hx' : push ℤ (e.symm : C(Ω, sphereGraphComplement u)) (m + 1) x ∈
            supportedIn ℤ Kcᶜ (m + 1) := by
          exact push_supportedIn ℤ _ (show MapsTo (e.symm : C(Ω, sphereGraphComplement u))
            (e '' Kc)ᶜ Kcᶜ from fun y hy h => hy ⟨e.symm y, h, e.apply_symm_apply y⟩) (m + 1) hx
        have h1 : Θ' (push ℤ val (m + 1)
            (push ℤ (e.symm : C(Ω, sphereGraphComplement u)) (m + 1) x)) = 0 := by
          exact hΘ'T _ (push_supportedIn ℤ val
            (show MapsTo val Kcᶜ T from fun p hp h => hp h) (m + 1) hx')
        change Θ' (push ℤ val (m + 1) _) - χ₂ _ = 0
        rw [h1, hχ₂K _ hx', sub_zero]
      · refine LinearMap.ext fun x => ?_
        change (Θ'.comp (push ℤ val (m + 1)) - χ₂)
          (push ℤ (e.symm : C(Ω, sphereGraphComplement u)) (m + 1)
            (Chains.boundary ℤ (m + 1) x)) = ψ.1 x
        rw [push_boundary]
        have h1 := LinearMap.congr_fun hψWcb
          (push ℤ (e.symm : C(Ω, sphereGraphComplement u)) (m + 2) x)
        refine h1.trans ?_
        exact congrArg ψ.1 (hback (m + 2) x)
    have hγ0 : Homology.map ℤ γ (m + 2) ((singularComplex ℤ _).cycleClass zg hzg) = 0 := by
      rw [← hDψ, hzero, map_zero]
    set p1 : C(Ω, HandleSphere (m + 3)) :=
      (ContinuousMap.fst.comp val).comp (e.symm : C(Ω, sphereGraphComplement u)) with hp1
    have hpγ : p1.comp γ = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun s => ?_
      change (e.symm (e (γW s))).1.1 = s
      rw [e.symm_apply_apply]
      rfl
    have hg0 : (singularComplex ℤ _).cycleClass zg hzg = 0 := by
      have h1 := congrArg (Homology.map ℤ p1 (m + 2)) hγ0
      rw [← LinearMap.comp_apply, ← Homology.map_comp, hpγ, Homology.map_id, map_zero] at h1
      exact h1
    obtain ⟨eS, -⟩ := exists_sphere_generator m
    have h1 := hmul (eS.symm 1)
    obtain ⟨k, hk⟩ := h1
    rw [hg0, zsmul_zero] at hk
    exact one_ne_zero (eS.symm.map_eq_zero_iff.1 hk)
  refine ⟨sphereBase m, homotopic_of_homology_map_eq m _ _ fun x => ?_⟩
  rw [hd, hd0, zero_zsmul, homology_map_const_eq_zero]

theorem even_selfIntersection_of_stablyFramed {m n r : ℕ} (hm : 3 ≤ m) (heven : Even m)
    (h : m + m = n + 1) {V : Type u} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
    [ChartedSpace (Fin (n + 1) → ℝ) V] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V]
    (f : C(HandleSphere (m + 1), V)) (hf : Injective f)
    (hfs : ContMDiff (𝓡 (m + 1 - 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ f)
    (hfd : ∀ s, Injective (mfderiv (𝓡 (m + 1 - 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) f s))
    (A : Ambient (Fin (n + 1) → ℝ) V)
    (hT : HasFrame (EuclideanSpace ℝ (Fin (n + 1 + r)))
      fun s => (A.proj (f s)).prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))))
    (μ : FundamentalFamily (∅ : Set V) n) (φ : compactCocycles ℤ (∅ : Set V) m)
    (K : Set V) (hK : IsCompact K) (hφK : ∀ c ∈ supportedIn ℤ Kᶜ m, φ.1 c = 0)
    (g : Homology ℤ (HandleSphere (m + 1)) m)
    (hc : capAt ℤ m m (n + 1) h φ.1 (intCast ℤ (n + 1) (μ.chain K hK)) ∈
      (singularComplex ℤ V).cycles m)
    (hdual : (singularComplex ℤ V).cycleClass _ hc = Homology.map ℤ f m g)
    (w : (singularComplex ℤ V).cycles m)
    (hw : (singularComplex ℤ V).cycleClass w.1 w.2 = Homology.map ℤ f m g) :
    Even (φ.1 w.1) := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
  have hl : Even l := (Nat.even_add.1 heven).2 even_two
  exact (selfIntersection_sphere (m := l) hl (by omega) h
    (⟨A, f, hfs, hf, hfd⟩ : NormalData n (l + 1) V) hT μ φ K hK hφK g hc hdual w hw).1

theorem exists_fundamentalFamily_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] {n : ℕ} (e : X ≃ₜ Y) (μ : FundamentalFamily (∅ : Set Y) n) :
    ∃ μ' : FundamentalFamily (∅ : Set X) n, ∀ (K : Set X) (hK : IsCompact K),
      push ℤ (e : C(X, Y)) (n + 1) (μ'.chain K hK) = μ.chain (e '' K) (hK.image e.continuous) := by
  have h1 (l : ℕ) (c : Chains ℤ Y l) : push ℤ (e : C(X, Y)) l (push ℤ (e.symm : C(Y, X)) l c) =
      c := by
    rw [push_comp, show (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y from
      ContinuousMap.ext e.apply_symm_apply, push_id]
  have hmaps (K : Set X) : MapsTo (e.symm : C(Y, X)) (e '' K)ᶜ Kᶜ := fun y hy h =>
    hy ⟨e.symm y, h, e.apply_symm_apply y⟩
  refine ⟨⟨fun K hK => push ℤ (e.symm : C(Y, X)) (n + 1) (μ.chain (e '' K) (hK.image e.continuous)),
    fun K hK => ?_, fun K L hK hL hKL => ?_, fun K hK x hx _ => ?_⟩, fun K hK => h1 _ _⟩
  · have h := μ.boundary_mem (e '' K) (hK.image e.continuous)
    rw [supportedIn_empty_eq_bot, bot_sup_eq] at h
    rw [← push_boundary]
    exact Submodule.mem_sup_right (push_supportedIn ℤ _ (hmaps K) n h)
  · have h := μ.sub_mem (e '' K) (e '' L) (hK.image e.continuous) (hL.image e.continuous)
      (image_mono hKL)
    rw [supportedIn_empty_eq_bot, sup_bot_eq] at h
    obtain ⟨_, ⟨a, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.1 h
    rw [supportedIn_empty_eq_bot, sup_bot_eq, ← map_sub, ← hab, map_add]
    refine Submodule.add_mem_sup ⟨push ℤ (e.symm : C(Y, X)) (n + 2) a, ?_⟩
      (push_supportedIn ℤ _ (hmaps K) (n + 1) hb)
    exact (push_boundary ℤ _ (n + 1) a).symm
  · have hj : IsOpenEmbedding (e.symm : C(Y, X)) := e.symm.isOpenEmbedding
    have hy : e x ∈ e '' K := mem_image_of_mem e hx
    have hgen := μ.isLocalGenerator (e '' K) (hK.image e.continuous) (e x) hy (notMem_empty _)
    have hcyc : (supportedComplex ℤ ({e x}ᶜ : Set Y)).projection.f (n + 1)
        (μ.chain (e '' K) (hK.image e.continuous)) ∈
          (Relative.complex ℤ ({e x}ᶜ : Set Y)).cycles (n + 1) := hgen.1
    have h := (localGenerator_push hj hcyc).1 hgen
    have hx' : (e.symm : C(Y, X)) (e x) = x := e.symm_apply_apply x
    rwa [hx'] at h

namespace Filling

variable {n k : ℕ} {M : OrientedHomotopySphere.{u} n} (F : Filling k M)

theorem extends_of_form_self_eq_zero (hk : 3 ≤ k) (h : k + k = n + 1) (heven : Even k)
    (f : C(HandleSphere (k + 1), F.total)) (hf : F.IsEmbeddedSphere f) (x : F.homology)
    (hx : F.Carries f x) (h0 : F.form x x = 0) : F.Extends f := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  have hl : Even l := (Nat.even_add.1 heven).2 even_two
  have hn : l + 2 + (l + 2) = n + 1 := h
  obtain ⟨D⟩ := F.nonempty_sphereData (j := l + 1) f hf
  obtain ⟨T, hTf⟩ := exists_tangentFrame F.isParallelizable D.ambient D.lift
    (X := HandleSphere (l + 1 + 2))
  have hT : HasFrame (EuclideanSpace ℝ (Fin (n + 1 + 0))) fun s =>
      (D.ambient.proj (D.lift s)).prodMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 0))) :=
    Framed.HasFrame.conj
      (ContinuousLinearEquiv.prodUnique ℝ _ (EuclideanSpace ℝ (Fin 0))).symm
      (ContinuousLinearEquiv.refl ℝ _) (fun s v => Prod.ext rfl (Subsingleton.elim _ _))
      (show HasFrame (EuclideanSpace ℝ (Fin (n + 1))) fun s => D.ambient.proj (D.lift s) from
        Framed.HasFrame.conj (ContinuousLinearEquiv.refl ℝ _)
          (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1) => ℝ) (fun _ _ => rfl) ⟨T, hTf⟩)
  set Ω : TopologicalSpace.Opens F.total :=
    ⟨(manifoldModel (n + 1)).interior F.total,
      (manifoldModel (n + 1)).isOpen_interior (M := F.total) (n := ∞) (by simp)⟩ with hΩ
  have hdisj : Disjoint (Ω : Set F.total) (range F.boundaryMap) := by
    refine disjoint_left.2 fun y hy hb => ?_
    change y ∈ range F.boundary.toFun at hb
    rw [F.boundary.range_eq] at hb
    exact ((manifoldModel (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint y).1 hy hb
  obtain ⟨μ₀, hμ₀⟩ := exists_fundamentalFamily_open F.isFundamentalChain.relative Ω hdisj
  let e : ManifoldInterior (manifoldModel (n + 1)) F.total ≃ₜ Ω :=
    { toFun := fun v => ⟨v.val, v.val_mem⟩
      invFun := fun y => ManifoldInterior.mk y.1 y.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ManifoldInterior.continuous_val.subtype_mk _
      continuous_invFun :=
        ManifoldInterior.isOpenEmbedding_val.isEmbedding.continuous_iff.2 continuous_subtype_val }
  obtain ⟨μ, hμ⟩ := exists_fundamentalFamily_homeomorph e μ₀
  set j : C(ManifoldInterior (manifoldModel (n + 1)) F.total, F.total) :=
    ⟨ManifoldInterior.val, ManifoldInterior.continuous_val⟩ with hj
  have hjo : IsOpenEmbedding j := ManifoldInterior.isOpenEmbedding_val
  have hje : j = (Chains.inclusion (Ω : Set F.total)).comp (e : C(_, Ω)) :=
    ContinuousMap.ext fun _ => rfl
  have hcompat : ∀ (K : Set (ManifoldInterior (manifoldModel (n + 1)) F.total))
      (hK : IsCompact K), ∃ w, push ℤ j (n + 1) (μ.chain K hK) - F.chain -
        Chains.boundary ℤ (n + 1) w ∈ supportedIn ℤ (j '' K)ᶜ (n + 1) := by
    intro K hK
    obtain ⟨w, hw⟩ := hμ₀ (e '' K) (hK.image e.continuous)
    refine ⟨w, ?_⟩
    have himg : j '' K = Subtype.val '' (e '' K) := by
      rw [image_image]
      rfl
    rw [himg, hje, ← push_comp, hμ K hK]
    exact hw
  obtain ⟨DV, hDV⟩ := exists_relativeDuality ℤ
    (isCollaredManifold_empty_of_charted (n := n)
      (X := ManifoldInterior (manifoldModel (n + 1)) F.total)) μ (l + 2) (l + 2) hn
  obtain ⟨g, hg, hfx⟩ := hx
  have hjf : j.comp D.lift = f := ContinuousMap.ext D.val_lift
  obtain ⟨φ, hφ⟩ : ∃ φ : compactCocycles ℤ
      (∅ : Set (ManifoldInterior (manifoldModel (n + 1)) F.total)) (l + 2),
      compactClass ℤ φ = DV.symm (Homology.map ℤ D.lift (l + 2) g) :=
    Submodule.Quotient.mk_surjective _ _
  have hDφ : DV (compactClass ℤ φ) = Homology.map ℤ D.lift (l + 2) g := by
    rw [hφ, DV.apply_symm_apply]
  obtain ⟨K, hK, hφK⟩ := φ.2.1.2
  obtain ⟨hc, hcD⟩ := hDV φ K hK hφK
  obtain ⟨w, hw, hwg⟩ := (singularComplex ℤ _).exists_representative (l + 2)
    (Homology.map ℤ D.lift (l + 2) g)
  have hxx : F.form x x = φ.1 w := by
    have h1 := F.form_map_of_family hk h μ hjo hcompat φ DV hDV ⟨w, hw⟩
    have h2 : Homology.map ℤ j (l + 2) (Homology.map ℤ D.lift (l + 2) g) = x := by
      rw [← LinearMap.comp_apply, ← Homology.map_comp, hjf, hfx]
    change F.form (Homology.map ℤ j (l + 2) (DV (compactClass ℤ φ)))
      (Homology.map ℤ j (l + 2) ((singularComplex ℤ _).cycleClass w hw)) = φ.1 w at h1
    rw [hwg, hDφ, h2] at h1
    exact h1
  have hframe := (selfIntersection_sphere (m := l) hl (by omega) hn D.toNormalData hT μ φ K hK
    hφK g hc (hcD.symm.trans hDφ) ⟨w, hw⟩ hwg).2 hg (hxx.symm.trans h0)
  exact D.extends_of_hasFrame_normal (j := l + 1) h hframe

theorem represented_iff_of_even (hk : 3 ≤ k) (h : k + k = n + 1) (heven : Even k)
    (x : F.homology) : F.Represented x ↔ F.form x x = 0 := by
  refine ⟨F.form_self_eq_zero_of_tube hk h x, fun h0 => ?_⟩
  obtain ⟨f, hf, hx⟩ := F.exists_embeddedSphere hk h x
  exact F.represented_of_extends hx (F.extends_of_form_self_eq_zero hk h heven f hf x hx h0)

end Filling

end Novikov.HomotopySphere.EvenSurgery
