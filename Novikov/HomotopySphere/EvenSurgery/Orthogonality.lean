module

public import Novikov.HomotopySphere.EvenSurgery.Filling
public import Novikov.HomotopySphere.OddSurgery.Finiteness
public import Novikov.IntegralLocalHomologyComparison
public import Novikov.HomotopySphere.Framed.Generator
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Compactification.OnePoint.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (CompactManifold SurgeryTube HandleSphere)

universe u

theorem cap_push {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (p q r : ℕ) (h : p + q = r) (φ : LefschetzDuality.Cochain ℤ Y q) (z : Chains ℤ X r) :
    capAt ℤ p q r h φ (push ℤ f r z) =
      push ℤ f p (capAt ℤ p q r h (φ.comp (push ℤ f q)) z) := by
  refine LinearMap.congr_fun (show (capAt ℤ p q r h φ).comp (push ℤ f r) =
    (push ℤ f p).comp (capAt ℤ p q r h (φ.comp (push ℤ f q))) from
      Chains.hom_ext fun σ => ?_) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator]
  simp only [capAt, linearExtend_generator, map_smul, LinearMap.comp_apply, push_generator]
  rfl

theorem cap_eq_zero {X : Type*} [TopologicalSpace X] (A : Set X) (p q r : ℕ) (h : p + q = r)
    (φ : LefschetzDuality.Cochain ℤ X q) (hφ : ∀ c ∈ supportedIn ℤ A q, φ c = 0)
    (z : Chains ℤ X r) (hz : z ∈ supportedIn ℤ A r) : capAt ℤ p q r h φ z = 0 := by
  rw [← range_push_inclusion] at hz
  obtain ⟨w, rfl⟩ := hz
  have hzero : φ.comp (push ℤ (Chains.inclusion A) q) = 0 :=
    LinearMap.ext fun c => hφ _ (push_inclusion_mem ℤ A c)
  rw [cap_push, hzero]
  have : capAt ℤ p q r h (0 : LefschetzDuality.Cochain ℤ A q) = 0 :=
    Chains.hom_ext fun σ => by
      simp [capAt]
  rw [this, LinearMap.zero_apply, map_zero]

theorem exists_boundary_capAt_boundary {V : Type u} [TopologicalSpace V] (p q m : ℕ)
    (h : p + q = m) (φ : LefschetzDuality.Cochain ℤ V q) (hφ : coboundary ℤ q φ = 0)
    (a : Chains ℤ V (m + 1)) :
    ∃ b, capAt ℤ p q m h φ (Chains.boundary ℤ m a) = Chains.boundary ℤ p b := by
  let := trivialDeck V
  have : ContinuousConstSMul PUnit.{1} V := ⟨fun _ => continuous_id⟩
  have hf := trivialDeck_covering V
  have hN : p + 1 + q = m + 1 := by omega
  have hN' : p + (q + 1) = m + 1 := by omega
  have e := cap_boundary (R := ℤ) (N := m + 1) hf h hN hN' rfl
    (trivialCochain_equivariant ℤ φ) a
  have cast (n : ℕ) (c : Chains ℤ V n) : intCast ℤ n c = c := Finsupp.ext fun _ => rfl
  have h0 : (trivialCochain ℤ q φ).comp (Chains.boundary ℤ q) = 0 := by
    rw [trivialCochain_comp_boundary, hφ, map_zero]
  have h1 : baseCap hf p q m h (trivialCochain ℤ q φ) (Chains.boundary ℤ m a) =
      capAt ℤ p q m h φ (Chains.boundary ℤ m a) := by
    have := cap_trivialCochain ℤ p m h φ (Chains.boundary ℤ m a)
    rw [cap, cast] at this
    exact this
  have h2 : cap ℤ hf p (q + 1) hN' ((trivialCochain ℤ q φ).comp (Chains.boundary ℤ q)) a = 0 := by
    rw [h0, cap, cast]
    have : (0 : Chains ℤ V (q + 1) →ₗ[ℤ] MonoidAlgebra ℤ PUnit.{1}) =
        trivialCochain ℤ (q + 1) 0 := (map_zero _).symm
    rw [this]
    have h3 := cap_trivialCochain ℤ p (m + 1) hN' (0 : LefschetzDuality.Cochain ℤ V (q + 1)) a
    rw [cap, cast] at h3
    rw [h3]
    have : capAt ℤ p (q + 1) (m + 1) hN' (0 : LefschetzDuality.Cochain ℤ V (q + 1)) = 0 :=
      Chains.hom_ext fun σ => by simp [capAt]
    rw [this, LinearMap.zero_apply]
  rw [cast, h1, h2, smul_zero, add_zero] at e
  exact ⟨_, e.symm⟩

theorem isLocalGenerator_of_sub_mem {X : Type*} [TopologicalSpace X] {j : ℕ} {x : X}
    {z z' : Chains ℤ X (j + 1)} (hz : IsLocalGenerator (j + 1) x z)
    (h : z' - z ∈ LinearMap.range (Chains.boundary ℤ (j + 1)) ⊔
      supportedIn ℤ ({x}ᶜ : Set X) (j + 1)) : IsLocalGenerator (j + 1) x z' := by
  obtain ⟨hc, e, he⟩ := hz
  obtain ⟨a, ⟨b, rfl⟩, r, hr, hab⟩ := Submodule.mem_sup.1 h
  have hz' : z' = z + Chains.boundary ℤ (j + 1) b + r := by
    rw [add_assoc, hab]
    abel
  set π := (supportedComplex ℤ ({x}ᶜ : Set X)).projection with hπ
  have hr0 : π.f (j + 1) r = 0 := (Submodule.Quotient.mk_eq_zero _).2 hr
  have hb : π.f (j + 1) (Chains.boundary ℤ (j + 1) b) =
      (Relative.complex ℤ ({x}ᶜ : Set X)).d (j + 1) (π.f (j + 2) b) := π.comm (j + 1) b
  have e1 : π.f (j + 1) z' = π.f (j + 1) z +
      (Relative.complex ℤ ({x}ᶜ : Set X)).d (j + 1) (π.f (j + 2) b) := by
    have h2 : π.f (j + 1) z' = π.f (j + 1) z + π.f (j + 1) (Chains.boundary ℤ (j + 1) b) +
        π.f (j + 1) r := by
      rw [hz']
      exact (LinearMap.map_add (π.f (j + 1)) _ _).trans
        (congrArg (· + π.f (j + 1) r) (LinearMap.map_add (π.f (j + 1)) _ _))
    rw [h2, hr0, add_zero, hb]
  have hd : (Relative.complex ℤ ({x}ᶜ : Set X)).d (j + 1) (π.f (j + 2) b) ∈
      (Relative.complex ℤ ({x}ᶜ : Set X)).boundaries (j + 1) := ⟨_, rfl⟩
  have hc' : π.f (j + 1) z' ∈ (Relative.complex ℤ ({x}ᶜ : Set X)).cycles (j + 1) := by
    rw [e1]
    exact add_mem hc ((Relative.complex ℤ ({x}ᶜ : Set X)).boundaries_le_cycles _ hd)
  refine ⟨hc', e, ?_⟩
  refine Eq.trans (congrArg e ?_) he
  refine ((Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass_eq_iff hc' hc).2 ?_
  rw [e1, add_sub_cancel_left]
  exact hd

theorem exists_relative_cycle_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {j : C(X, Y)} (hj : IsOpenEmbedding j) (A : Set Y) (hA : IsOpen A)
    (hcover : range j ∪ A = univ) (m : ℕ) (z : Chains ℤ Y (m + 1))
    (hz : (supportedComplex ℤ A).projection.f (m + 1) z ∈ (Relative.complex ℤ A).cycles (m + 1)) :
    ∃ c : Chains ℤ X (m + 1),
      (supportedComplex ℤ (j ⁻¹' A)).projection.f (m + 1) c ∈
        (Relative.complex ℤ (j ⁻¹' A)).cycles (m + 1) ∧
      ∃ w, push ℤ j (m + 1) c - z - Chains.boundary ℤ (m + 1) w ∈ supportedIn ℤ A (m + 1) := by
  have hm : MapsTo j (j ⁻¹' A) A := mapsTo_preimage _ _
  set ρ := Relative.inducedMap ℤ (j ⁻¹' A) A j hm with hρ
  have hq : ρ.QuasiIso := Relative.excision ℤ j hA hj hcover
  obtain ⟨a, ha⟩ := (hq (m + 1)).2 ((Relative.complex ℤ A).cycleClass _ hz)
  obtain ⟨y, hy, rfl⟩ := (Relative.complex ℤ (j ⁻¹' A)).exists_representative (m + 1) a
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hc : (supportedComplex ℤ (j ⁻¹' A)).projection.f (m + 1) c ∈
      (Relative.complex ℤ (j ⁻¹' A)).cycles (m + 1) := hy
  refine ⟨c, hc, ?_⟩
  have hjc : (supportedComplex ℤ A).projection.f (m + 1) (push ℤ j (m + 1) c) ∈
      (Relative.complex ℤ A).cycles (m + 1) := ρ.maps_cycles hc
  refine exists_boundary_of_relative_cycleClass_eq A m _ z hjc hz ?_
  refine Eq.trans ?_ ha
  refine (Eq.trans ?_ (ρ.homologyMap_cycleClass hc).symm)
  rfl

theorem exists_fundamentalFamily_open {V : Type u} [TopologicalSpace V] [T2Space V] {n : ℕ}
    {A : Set V} {z : Chains ℤ V (n + 1)} (hz : LefschetzDuality.IsFundamentalChain A n z)
    (Ω : TopologicalSpace.Opens V) (hΩ : Disjoint (Ω : Set V) A) :
    ∃ μ : FundamentalFamily (∅ : Set Ω) n, ∀ (K : Set Ω) (hK : IsCompact K),
      ∃ w, push ℤ (Chains.inclusion (Ω : Set V)) (n + 1) (μ.chain K hK) - z -
        Chains.boundary ℤ (n + 1) w ∈
          supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1) := by
  set j : C(Ω, V) := Chains.inclusion (Ω : Set V) with hj
  have hjo : IsOpenEmbedding j := Ω.isOpen.isOpenEmbedding_subtypeVal
  have hpre (K : Set Ω) : j ⁻¹' (Subtype.val '' K)ᶜ = Kᶜ := by
    rw [preimage_compl]
    exact congrArg compl (preimage_image_eq K Subtype.val_injective)
  have hAK (K : Set Ω) : A ⊆ (Subtype.val '' K : Set V)ᶜ := by
    rintro a ha ⟨x, -, rfl⟩
    exact Set.disjoint_left.1 hΩ x.2 ha
  have hrel (K : Set Ω) : (supportedComplex ℤ (Subtype.val '' K : Set V)ᶜ).projection.f (n + 1) z ∈
      (Relative.complex ℤ (Subtype.val '' K : Set V)ᶜ).cycles (n + 1) :=
    (supportedComplex ℤ _).projection_mem_cycles.2
      (supportedComplex_mono (hAK K) n hz.boundary_mem)
  have key : ∀ (K : Set Ω), IsCompact K → ∃ c : Chains ℤ Ω (n + 1),
      (supportedComplex ℤ (Kᶜ : Set Ω)).projection.f (n + 1) c ∈
        (Relative.complex ℤ (Kᶜ : Set Ω)).cycles (n + 1) ∧
      ∃ w, push ℤ j (n + 1) c - z - Chains.boundary ℤ (n + 1) w ∈
        supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1) := by
    intro K hK
    have h := exists_relative_cycle_lift hjo (Subtype.val '' K : Set V)ᶜ
      (hK.image continuous_subtype_val).isClosed.isOpen_compl
      (eq_univ_of_forall fun y => by
        by_cases hy : y ∈ (Subtype.val '' K : Set V)
        · obtain ⟨x, -, rfl⟩ := hy
          exact Or.inl ⟨x, rfl⟩
        · exact Or.inr hy) n z (hrel K)
    rwa [hpre K] at h
  choose c hc w hw using key
  have hbd (K : Set Ω) (hK : IsCompact K) :
      Chains.boundary ℤ n (c K hK) ∈ supportedIn ℤ (Kᶜ : Set Ω) n :=
    (supportedComplex ℤ (Kᶜ : Set Ω)).projection_mem_cycles.1 (hc K hK)
  refine ⟨⟨c, fun K hK => Submodule.mem_sup_right (hbd K hK), fun K L hK hL hKL => ?_,
    fun K hK x hx _ => ?_⟩, fun K hK => ⟨w K hK, hw K hK⟩⟩
  · have hcL : (supportedComplex ℤ (Kᶜ : Set Ω)).projection.f (n + 1) (c L hL) ∈
        (Relative.complex ℤ (Kᶜ : Set Ω)).cycles (n + 1) :=
      (supportedComplex ℤ (Kᶜ : Set Ω)).projection_mem_cycles.2
        (supportedComplex_mono (compl_subset_compl.2 hKL) n (hbd L hL))
    have hm : MapsTo j (Kᶜ : Set Ω) (Subtype.val '' K : Set V)ᶜ := fun y hy h => by
      exact hy ((Subtype.val_injective.mem_set_image).1 h)
    set ρ := Relative.inducedMap ℤ (Kᶜ : Set Ω) (Subtype.val '' K : Set V)ᶜ j hm with hρ
    have hq : ρ.QuasiIso := by
      have h : ∀ (T : Set Ω), T = j ⁻¹' (Subtype.val '' K)ᶜ →
          ∀ hm : MapsTo j T (Subtype.val '' K : Set V)ᶜ,
          (Relative.inducedMap ℤ T (Subtype.val '' K : Set V)ᶜ j hm).QuasiIso := by
        rintro T rfl hm
        refine Relative.excision ℤ j (hK.image continuous_subtype_val).isClosed.isOpen_compl hjo
          (eq_univ_of_forall fun y => ?_)
        by_cases hy : y ∈ (Subtype.val '' K : Set V)
        · obtain ⟨x, -, rfl⟩ := hy
          exact Or.inl ⟨x, rfl⟩
        · exact Or.inr hy
      exact h _ (hpre K).symm hm
    have hcls : ρ.homologyMap (n + 1)
        ((Relative.complex ℤ (Kᶜ : Set Ω)).cycleClass _ hcL) =
        ρ.homologyMap (n + 1)
        ((Relative.complex ℤ (Kᶜ : Set Ω)).cycleClass _ (hc K hK)) := by
      rw [ρ.homologyMap_cycleClass, ρ.homologyMap_cycleClass]
      refine ((Relative.complex ℤ (Subtype.val '' K : Set V)ᶜ).cycleClass_eq_iff _ _).2 ?_
      set π := (supportedComplex ℤ (Subtype.val '' K : Set V)ᶜ).projection with hπ
      have hwL : push ℤ j (n + 1) (c L hL) - z - Chains.boundary ℤ (n + 1) (w L hL) ∈
          supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1) :=
        supportedComplex_mono (compl_subset_compl.2 (image_mono hKL)) (n + 1) (hw L hL)
      have hdiff : push ℤ j (n + 1) (c L hL) - push ℤ j (n + 1) (c K hK) -
          Chains.boundary ℤ (n + 1) (w L hL - w K hK) ∈
            supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1) := by
        have := sub_mem hwL (hw K hK)
        convert this using 1
        rw [map_sub]
        abel
      refine ⟨π.f (n + 2) (w L hL - w K hK), ?_⟩
      have h0 := (Submodule.Quotient.mk_eq_zero _).2 hdiff
      change π.f (n + 1) _ = 0 at h0
      have h1 := (LinearMap.sub_mem_ker_iff (f := π.f (n + 1))).1 (LinearMap.mem_ker.2 h0)
      exact (π.comm (n + 1) _).symm.trans (h1.symm.trans (LinearMap.map_sub (π.f (n + 1)) _ _))
    have h := ((Relative.complex ℤ (Kᶜ : Set Ω)).cycleClass_eq_iff _ _).1 ((hq (n + 1)).1 hcls)
    obtain ⟨y, hy⟩ := h
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    set π := (supportedComplex ℤ (Kᶜ : Set Ω)).projection with hπ
    have h0 : π.f (n + 1) (c L hL - c K hK - Chains.boundary ℤ (n + 1) b) = 0 :=
      LinearMap.mem_ker.1 ((LinearMap.sub_mem_ker_iff (f := π.f (n + 1))).2
        ((LinearMap.map_sub (π.f (n + 1)) _ _).trans
          (hy.symm.trans (π.comm (n + 1) b).symm)))
    have hmem := (Submodule.Quotient.mk_eq_zero _).1 h0
    refine Submodule.mem_sup.2 ⟨Chains.boundary ℤ (n + 1) b, Submodule.mem_sup_left ⟨b, rfl⟩,
      _, hmem, ?_⟩
    abel
  · have hxc : (supportedComplex ℤ ({x}ᶜ : Set Ω)).projection.f (n + 1) (c K hK) ∈
        (Relative.complex ℤ ({x}ᶜ : Set Ω)).cycles (n + 1) :=
      (supportedComplex ℤ ({x}ᶜ : Set Ω)).projection_mem_cycles.2
        (supportedComplex_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) n (hbd K hK))
    refine (localGenerator_push hjo hxc).2 ?_
    have hxA : j x ∉ A := Set.disjoint_left.1 hΩ x.2
    refine isLocalGenerator_of_sub_mem (hz.isLocalGenerator (j x) hxA) ?_
    have hsub : (Subtype.val '' K : Set V)ᶜ ⊆ ({j x}ᶜ : Set V) :=
      compl_subset_compl.2 (singleton_subset_iff.2 (mem_image_of_mem _ hx))
    refine Submodule.mem_sup.2 ⟨Chains.boundary ℤ (n + 1) (w K hK), ⟨_, rfl⟩,
      _, supportedComplex_mono hsub (n + 1) (hw K hK), ?_⟩
    abel

theorem exists_localGenerator_vectorSpace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {j : ℕ} (hE : Module.finrank ℝ E = j + 1) :
    ∃ d : Chains ℤ E (j + 1), IsLocalGenerator (j + 1) (0 : E) d := by
  let e₀ : Relative.Homology ℤ ({0}ᶜ : Set (Fin (j + 1) → ℝ)) (j + 1) ≃ₗ[ℤ] ℤ :=
    (integralLocalHomologyEquiv (TopCat.of (Fin (j + 1) → ℝ)) 0 (j + 1)).symm.trans
      (euclideanLocalEquiv (j + 1))
  obtain ⟨y, hy, he⟩ := (Relative.complex ℤ ({0}ᶜ : Set (Fin (j + 1) → ℝ))).exists_representative
    (j + 1) (e₀.symm 1)
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hd : IsLocalGenerator (j + 1) (0 : Fin (j + 1) → ℝ) d :=
    ⟨hy, e₀, by rw [← e₀.apply_symm_apply 1, ← he]; rfl⟩
  let L : (Fin (j + 1) → ℝ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun, hE])
  let g : C(Fin (j + 1) → ℝ, E) := ⟨L, L.continuous⟩
  have hg : IsOpenEmbedding g := L.toHomeomorph.isOpenEmbedding
  have h := (localGenerator_push hg hy).1 hd
  rw [show g 0 = 0 from map_zero L] at h
  exact ⟨_, h⟩

open Classical in
def ballCollapse (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : OnePoint E :=
  if h : v ∈ ball (0 : E) 1 then ((Homeomorph.unitBall.symm ⟨v, h⟩ : E) : OnePoint E)
  else OnePoint.infty

theorem ballCollapse_of_mem (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E)
    (h : v ∈ ball (0 : E) 1) :
    ballCollapse E v = ((Homeomorph.unitBall.symm ⟨v, h⟩ : E) : OnePoint E) := dite_eq_left h

theorem ballCollapse_of_notMem (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E)
    (h : v ∉ ball (0 : E) 1) : ballCollapse E v = OnePoint.infty := dite_eq_right h

theorem continuous_ballCollapse (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Continuous (ballCollapse E) := by
  have hcoe : (fun v : ball (0 : E) 1 => ballCollapse E v) =
      fun v => ((Homeomorph.unitBall.symm v : E) : OnePoint E) :=
    funext fun v => ballCollapse_of_mem E v.1 v.2
  have hball : Continuous fun v : ball (0 : E) 1 => ballCollapse E v := by
    rw [hcoe]
    exact OnePoint.continuous_coe.comp Homeomorph.unitBall.symm.continuous
  refine continuous_def.2 fun O hO => ?_
  by_cases hinf : (OnePoint.infty : OnePoint E) ∈ O
  · have hC : IsCompact ((↑) ⁻¹' O : Set E)ᶜ := ((OnePoint.isOpen_iff_of_mem hinf).1 hO).2
    have he : ballCollapse E ⁻¹' O =
        ((fun v => (Homeomorph.unitBall v : E)) '' ((↑) ⁻¹' O : Set E)ᶜ)ᶜ := by
      ext v
      by_cases hv : v ∈ ball (0 : E) 1
      · rw [mem_preimage, ballCollapse_of_mem E v hv]
        constructor
        · rintro h ⟨w, hw, rfl⟩
          have : (⟨(Homeomorph.unitBall w : E), hv⟩ : ball (0 : E) 1) = Homeomorph.unitBall w :=
            rfl
          rw [this, Homeomorph.symm_apply_apply] at h
          exact hw h
        · intro h
          by_contra hn
          exact h ⟨_, hn, congrArg Subtype.val (Homeomorph.unitBall.apply_symm_apply ⟨v, hv⟩)⟩
      · rw [mem_preimage, ballCollapse_of_notMem E v hv]
        refine iff_of_true hinf ?_
        rintro ⟨w, -, rfl⟩
        exact hv (Homeomorph.unitBall w).2
    rw [he]
    exact (hC.image (continuous_subtype_val.comp Homeomorph.unitBall.continuous)).isClosed
      |>.isOpen_compl
  · have he : ballCollapse E ⁻¹' O =
        Subtype.val '' ((fun v : ball (0 : E) 1 => ballCollapse E v) ⁻¹' O) := by
      ext v
      constructor
      · intro h
        by_cases hv : v ∈ ball (0 : E) 1
        · exact ⟨⟨v, hv⟩, h, rfl⟩
        · rw [mem_preimage, ballCollapse_of_notMem E v hv] at h
          exact absurd h hinf
      · rintro ⟨w, hw, rfl⟩
        exact hw
    rw [he]
    exact isOpen_ball.isOpenMap_subtype_val _ (hO.preimage hball)

theorem exists_collapse_cocycle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {j : ℕ} (hj : 1 ≤ j) (hE : Module.finrank ℝ E = j + 1) :
    ∃ (c : C(E, HandleSphere (j + 1 + 1)))
      (θ : LefschetzDuality.Cochain ℤ (HandleSphere (j + 1 + 1)) (j + 1))
      (p₀ : HandleSphere (j + 1 + 1)),
      coboundary ℤ (j + 1) θ = 0 ∧
      (∀ p, ∀ z ∈ supportedIn ℤ ({p} : Set (HandleSphere (j + 1 + 1))) (j + 1), θ z = 0) ∧
      (∀ v, 1 ≤ ‖v‖ → c v = p₀) ∧
      ∀ R : ℝ, ∃ d : Chains ℤ E (j + 1),
        Chains.boundary ℤ j d ∈ supportedIn ℤ (closedBall (0 : E) R)ᶜ j ∧
          θ (push ℤ c (j + 1) d) ≠ 0 ∧
          ∃ z ∈ (singularComplex ℤ (HandleSphere (j + 1 + 1))).cycles (j + 1), θ z ≠ 0 := by
  classical
  let e : OnePoint E ≃ₜ HandleSphere (j + 1 + 1) :=
    onePointEquivSphereOfFinrankEq (ι := Fin (j + 1 + 1)) (by rw [hE, Fintype.card_fin])
  let q : E → OnePoint E := ballCollapse E
  have hqin (v : E) (h : v ∈ ball (0 : E) 1) :
      q v = ((Homeomorph.unitBall.symm ⟨v, h⟩ : E) : OnePoint E) := ballCollapse_of_mem E v h
  have hqout (v : E) (h : v ∉ ball (0 : E) 1) : q v = OnePoint.infty :=
    ballCollapse_of_notMem E v h
  have hq : Continuous q := continuous_ballCollapse E
  let c : C(E, HandleSphere (j + 1 + 1)) := ⟨e ∘ q, e.continuous.comp hq⟩
  let p₀ := e OnePoint.infty
  let N := e ((0 : E) : OnePoint E)
  have h0 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self one_pos
  have hu0 : Homeomorph.unitBall (0 : E) = ⟨0, h0⟩ :=
    Subtype.ext (OpenPartialHomeomorph.univUnitBall_apply_zero)
  have hs0 : Homeomorph.unitBall.symm ⟨(0 : E), h0⟩ = (0 : E) := by
    rw [← hu0, Homeomorph.symm_apply_apply]
  have hc0 : c 0 = N := by
    change e (q 0) = e _
    rw [hqin 0 h0, hs0]
  have hcp₀ (v : E) (hv : 1 ≤ ‖v‖) : c v = p₀ :=
    congrArg e (hqout v (by rwa [mem_ball_zero_iff, not_lt]))
  have hcN (v : E) (hv : c v = N) : v = 0 := by
    have h : q v = ((0 : E) : OnePoint E) := e.injective hv
    by_cases hb : v ∈ ball (0 : E) 1
    · rw [hqin v hb] at h
      have h' := congrArg Homeomorph.unitBall (OnePoint.coe_injective h)
      rw [Homeomorph.apply_symm_apply, hu0] at h'
      exact congrArg Subtype.val h'
    · rw [hqout v hb] at h
      exact absurd h (OnePoint.infty_ne_coe _)
  have hpN : p₀ ≠ N := fun h => OnePoint.infty_ne_coe (0 : E) (e.injective h)
  set B : TopologicalSpace.Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩ with hB
  let ι : C(B, E) := Chains.inclusion (B : Set E)
  have hι : IsOpenEmbedding ι := B.isOpen.isOpenEmbedding_subtypeVal
  let J : C(B, HandleSphere (j + 1 + 1)) := c.comp ι
  have hJ : IsOpenEmbedding J := by
    have : (J : B → HandleSphere (j + 1 + 1)) =
        e ∘ ((↑) : E → OnePoint E) ∘ fun v : ball (0 : E) 1 => Homeomorph.unitBall.symm v :=
      funext fun v => congrArg e (hqin v.1 v.2)
    rw [this]
    exact e.isOpenEmbedding.comp
      (OnePoint.isOpenEmbedding_coe.comp Homeomorph.unitBall.symm.isOpenEmbedding)
  obtain ⟨d₀, hd₀⟩ := exists_localGenerator_vectorSpace hE
  have hd₀c := hd₀.1
  have hcover : range ι ∪ ({0}ᶜ : Set E) = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y = 0
    · exact Or.inl ⟨⟨0, h0⟩, hy.symm⟩
    · exact Or.inr hy
  obtain ⟨d', hd', w, hw⟩ := exists_relative_cycle_lift hι ({0}ᶜ : Set E)
    isOpen_compl_singleton hcover j d₀ hd₀c
  have hpre : ι ⁻¹' ({0}ᶜ : Set E) = ({⟨0, h0⟩}ᶜ : Set B) := by
    ext y
    exact ⟨fun hy h => hy (congrArg Subtype.val h), fun hy h => hy (Subtype.ext h)⟩
  rw [hpre] at hd'
  have hgen₁ : IsLocalGenerator (j + 1) (0 : E) (push ℤ ι (j + 1) d') := by
    refine isLocalGenerator_of_sub_mem hd₀ ?_
    refine Submodule.mem_sup.2 ⟨Chains.boundary ℤ (j + 1) w, ⟨_, rfl⟩, _, hw, ?_⟩
    abel
  have hgen₂ : IsLocalGenerator (j + 1) (⟨0, h0⟩ : B) d' :=
    (localGenerator_push hι hd').2 hgen₁
  have hgen₃ : IsLocalGenerator (j + 1) N (push ℤ J (j + 1) d') := by
    have h := (localGenerator_push hJ hd').1 hgen₂
    rwa [show J ⟨0, h0⟩ = N from hc0] at h
  obtain ⟨hNc, eN, heN⟩ := hgen₃
  let S := HandleSphere (j + 1 + 1)
  have : PathConnectedSpace S := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (j + 1 + 1))) = j + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < j + 2)) 0 zero_le_one)
  let π := (supportedComplex ℤ ({N}ᶜ : Set S)).projection
  let f : Module.Dual ℤ (Homology ℤ S (j + 1)) := eN.toLinearMap ∘ₗ π.homologyMap (j + 1)
  obtain ⟨eK, heK⟩ := exists_kroneckerEquiv (R := ℤ) (X := S) j projective_homology_zero
    (fun i hi0 hi => subsingleton_homology_sphere hi0 (by omega))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : compactCocycles ℤ (∅ : Set S) (j + 1), eK (compactClass ℤ ψ) = f := by
    obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _ (eK.symm f)
    exact ⟨ψ, (congrArg eK hψ).trans (eK.apply_symm_apply f)⟩
  let ω₀ : LefschetzDuality.Cochain ℤ S (j + 1) := ψ.1
  have hω₀ : coboundary ℤ (j + 1) ω₀ = 0 := LinearMap.mem_ker.1 ψ.2.2
  have hω₀f (z : Chains ℤ S (j + 1)) (hz : z ∈ (singularComplex ℤ S).cycles (j + 1)) :
      ω₀ z = f ((singularComplex ℤ S).cycleClass z hz) := by
    rw [← hψ]
    exact (heK ψ ⟨z, hz⟩).symm
  let constS (m : ℕ) (p : S) : SingularSimplex S m := ContinuousMap.const _ p
  let χ : LefschetzDuality.Cochain ℤ S j := linearExtend fun σ =>
    ω₀ (generator (constS (j + 1) (σ (vertex 0))))
  let θ : LefschetzDuality.Cochain ℤ S (j + 1) := ω₀ - χ ∘ₗ Chains.boundary ℤ j
  have hω : coboundary ℤ (j + 1) θ = 0 := by
    refine LinearMap.ext fun x => ?_
    have h1 : ω₀ (Chains.boundary ℤ (j + 1) x) = 0 := LinearMap.congr_fun hω₀ x
    have h2 : Chains.boundary ℤ j (Chains.boundary ℤ (j + 1) x) = 0 :=
      (singularComplex ℤ S).d_sq j x
    change ω₀ (Chains.boundary ℤ (j + 1) x) -
      χ (Chains.boundary ℤ j (Chains.boundary ℤ (j + 1) x)) = 0
    rw [h1, h2, map_zero, sub_zero]
  have hωcycle (z : Chains ℤ S (j + 1)) (hz : Chains.boundary ℤ j z = 0) : θ z = ω₀ z := by
    change ω₀ z - χ (Chains.boundary ℤ j z) = ω₀ z
    rw [hz, map_zero, sub_zero]
  have hbconst (m : ℕ) (p : S) : Chains.boundary ℤ m (generator (constS (m + 1) p)) =
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val) • generator (constS m p) := by
    rw [boundary_generator, Finset.sum_smul]
    rfl
  have hsum (m : ℕ) : (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val) = if Even m then 0 else 1 := by
    rw [Fin.sum_univ_eq_sum_range fun i => (-1 : ℤ) ^ i, neg_one_geom_sum]
    rcases Nat.even_or_odd m with hm | hm
    · rw [ite_eq_left hm, ite_eq_left (hm.add even_two)]
    · rw [ite_eq_right (Nat.not_even_iff_odd.2 hm), ite_eq_right]
      exact Nat.not_even_iff_odd.2 (hm.add_even even_two)
  have hωconst (p : S) : θ (generator (constS (j + 1) p)) = 0 := by
    change ω₀ (generator (constS (j + 1) p)) -
      χ (Chains.boundary ℤ j (generator (constS (j + 1) p))) = 0
    rw [hbconst, hsum]
    split_ifs with hjp
    · rw [zero_smul, map_zero, sub_zero]
      have hb : Chains.boundary ℤ (j + 1) (generator (constS (j + 2) p)) =
          generator (constS (j + 1) p) := by
        rw [hbconst, hsum, ite_eq_right (by rwa [Nat.even_add_one, not_not]), one_smul]
      rw [← hb]
      exact LinearMap.congr_fun hω₀ _
    · rw [one_smul]
      have : χ (generator (constS j p)) = ω₀ (generator (constS (j + 1) p)) :=
        linearExtend_generator _ _
      rw [this, sub_self]
  have hωpt (p : S) (z : Chains ℤ S (j + 1)) (hz : z ∈ supportedIn ℤ ({p} : Set S) (j + 1)) :
      θ z = 0 := by
    have hle : supportedIn ℤ ({p} : Set S) (j + 1) ≤ LinearMap.ker θ := by
      refine supported_le fun σ hσ => ?_
      have : σ = constS (j + 1) p := ContinuousMap.ext fun t => hσ t
      rw [this]
      exact LinearMap.mem_ker.2 (hωconst p)
    exact LinearMap.mem_ker.1 (hle hz)
  refine ⟨c, θ, p₀, hω, hωpt, hcp₀, fun R => ?_⟩
  have hbd₀ : Chains.boundary ℤ j d₀ ∈ supportedIn ℤ ({0}ᶜ : Set E) j :=
    (supportedComplex ℤ ({0}ᶜ : Set E)).projection_mem_cycles.1 hd₀c
  have hbdK : ∃ K : Set E, IsCompact K ∧ K ⊆ {0}ᶜ ∧
      Chains.boundary ℤ j d₀ ∈ supportedIn ℤ K j := by
    set z := Chains.boundary ℤ j d₀ with hz
    refine ⟨⋃ σ ∈ z.support, range σ,
      z.support.finite_toSet.isCompact_biUnion fun σ _ => isCompact_range σ.continuous,
      iUnion₂_subset fun σ hσ => ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ((Finsupp.mem_supported ℤ z).1 hbd₀ hσ) t
    · exact (Finsupp.mem_supported ℤ z).2 fun σ hσ t =>
        mem_biUnion (Finset.mem_coe.1 hσ) (mem_range_self t)
  obtain ⟨K, hK, hK0, hbK⟩ := hbdK
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 fun h => hK0 h rfl
  set R' := max R 1 with hR'
  have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set t : ℝ := (R' + 1) / ε with ht
  have ht0 : 0 < t := div_pos (by positivity) hε
  let μ : C(E, E) := ⟨fun v => t • v, continuous_const_smul t⟩
  have hμ : IsOpenEmbedding μ := (Homeomorph.smulOfNeZero t ht0.ne').isOpenEmbedding
  have hμK : MapsTo μ K (closedBall (0 : E) R')ᶜ := by
    intro v hv hmem
    have hεv : ε ≤ ‖v‖ := by
      by_contra hlt
      exact hεK (mem_ball_zero_iff.2 (not_le.1 hlt)) hv
    rw [mem_closedBall_zero_iff] at hmem
    change ‖t • v‖ ≤ R' at hmem
    rw [norm_smul, Real.norm_of_nonneg ht0.le] at hmem
    have : t * ε ≤ t * ‖v‖ := mul_le_mul_of_nonneg_left hεv ht0.le
    have hte : t * ε = R' + 1 := div_mul_cancel₀ _ hε.ne'
    linarith
  set d := push ℤ μ (j + 1) d₀ with hd
  have hbd : Chains.boundary ℤ j d ∈ supportedIn ℤ (closedBall (0 : E) R')ᶜ j := by
    rw [hd, ← push_boundary]
    exact push_supportedIn ℤ μ hμK j hbK
  have hgen : IsLocalGenerator (j + 1) (0 : E) d := by
    have h := (localGenerator_push hμ hd₀c).1 hd₀
    rwa [show μ 0 = 0 from smul_zero t] at h
  have hdc := hgen.1
  refine ⟨d, supportedComplex_mono (compl_subset_compl.2
    (closedBall_subset_closedBall (le_max_left R 1))) j hbd, ?_⟩
  obtain ⟨d'', hd'', w', hw'⟩ := exists_relative_cycle_lift hι ({0}ᶜ : Set E)
    isOpen_compl_singleton hcover j d hdc
  rw [hpre] at hd''
  have hgen₄ : IsLocalGenerator (j + 1) (⟨0, h0⟩ : B) d'' := by
    refine (localGenerator_push hι hd'').2 (isLocalGenerator_of_sub_mem (x := ι ⟨0, h0⟩) hgen ?_)
    refine Submodule.mem_sup.2 ⟨Chains.boundary ℤ (j + 1) w', ⟨_, rfl⟩, _, hw', ?_⟩
    abel
  have hgen₅ : IsLocalGenerator (j + 1) N (push ℤ c (j + 1) d) := by
    have h := (localGenerator_push hJ hd'').1 hgen₄
    rw [show J ⟨0, h0⟩ = N from hc0] at h
    have hcsub : MapsTo c ({0}ᶜ : Set E) ({N}ᶜ : Set S) := fun v hv h => hv (hcN v h)
    refine isLocalGenerator_of_sub_mem h ?_
    have hr : push ℤ c (j + 1) (push ℤ ι (j + 1) d'' - d - Chains.boundary ℤ (j + 1) w') ∈
        supportedIn ℤ ({N}ᶜ : Set S) (j + 1) := push_supportedIn ℤ c hcsub (j + 1) hw'
    rw [LinearMap.map_sub (push ℤ c (j + 1)), LinearMap.map_sub (push ℤ c (j + 1)),
      push_boundary] at hr
    have hJd : push ℤ J (j + 1) d'' = push ℤ c (j + 1) (push ℤ ι (j + 1) d'') := by
      change push ℤ (c.comp ι) (j + 1) d'' = _
      rw [push_comp]
    rw [hJd]
    refine Submodule.mem_sup.2 ⟨-(Chains.boundary ℤ (j + 1) (push ℤ c (j + 2) w')),
      neg_mem ⟨_, rfl⟩, _, neg_mem hr, ?_⟩
    abel
  obtain ⟨hcd, eN', heN'⟩ := hgen₅
  have hbcd : Chains.boundary ℤ j (push ℤ c (j + 1) d) ∈ supportedIn ℤ ({p₀} : Set S) j := by
    rw [← push_boundary]
    refine push_supportedIn ℤ c (A := (closedBall (0 : E) R')ᶜ) (fun v hv => ?_) j hbd
    refine hcp₀ v (le_of_lt (lt_of_le_of_lt (le_max_right R 1) ?_))
    rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hv
  obtain ⟨b, hb⟩ : ∃ b ∈ supportedIn ℤ ({p₀} : Set S) (j + 1),
      Chains.boundary ℤ j b = Chains.boundary ℤ j (push ℤ c (j + 1) d) := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [← range_push_inclusion] at hbcd
    obtain ⟨a, ha⟩ := hbcd
    have hacyc : Chains.boundary ℤ i a = 0 := by
      apply injective_push ℤ (Chains.inclusion ({p₀} : Set S)) Subtype.val_injective i
      rw [map_zero, push_boundary, ha]
      exact (singularComplex ℤ S).d_sq i _
    have : ContractibleSpace ({p₀} : Set S) :=
      (convex_singleton (𝕜 := ℝ) (0 : ℝ)).contractibleSpace (singleton_nonempty _)
        |> fun _ => by
          have : Unique ({p₀} : Set S) := Set.uniqueSingleton p₀
          infer_instance
    have h0' : (singularComplex ℤ ({p₀} : Set S)).cycleClass a
        (((singularComplex ℤ ({p₀} : Set S)).mem_cycles_succ i a).2 hacyc) = 0 :=
      (subsingleton_of_contractible ℤ i).elim _ _
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero
      ((singularComplex ℤ ({p₀} : Set S)).boundariesInCycles (i + 1))).1 h0'
    let y' : Chains ℤ ({p₀} : Set S) (i + 2) := y
    have hy' : Chains.boundary ℤ (i + 1) y' = a := hy
    refine ⟨push ℤ (Chains.inclusion ({p₀} : Set S)) (i + 2) y', push_inclusion_mem ℤ _ _, ?_⟩
    rw [← push_boundary, hy', ha]
  obtain ⟨hbp, hbbd⟩ := hb
  set z := push ℤ c (j + 1) d - b with hz
  have hzc : Chains.boundary ℤ j z = 0 := by rw [hz, map_sub, hbbd, sub_self]
  have hzm : z ∈ (singularComplex ℤ S).cycles (j + 1) :=
    ((singularComplex ℤ S).mem_cycles_succ j z).2 hzc
  have hfz : f ((singularComplex ℤ S).cycleClass z hzm) ≠ 0 := by
    have hπb : π.f (j + 1) b = 0 := (Submodule.Quotient.mk_eq_zero _).2
      (supportedComplex_mono (singleton_subset_iff.2 hpN) (j + 1) hbp)
    have hπz : π.f (j + 1) z = π.f (j + 1) (push ℤ c (j + 1) d) := by
      rw [hz]
      exact (LinearMap.map_sub (π.f (j + 1)) _ _).trans ((congrArg _ hπb).trans (sub_zero _))
    have he : f ((singularComplex ℤ S).cycleClass z hzm) =
        eN ((Relative.complex ℤ ({N}ᶜ : Set S)).cycleClass _ hcd) := by
      exact congrArg eN ((π.homologyMap_cycleClass hzm).trans (congrArg _ (Subtype.ext hπz)))
    rw [he]
    intro h
    have h0 := eN.map_eq_zero_iff.1 h
    rw [h0, map_zero] at heN'
    exact zero_ne_one heN'
  have hωz : θ z ≠ 0 := by rwa [hωcycle z hzc, hω₀f z hzm]
  have : θ (push ℤ c (j + 1) d) = θ z + θ b := by rw [hz, map_sub, sub_add_cancel]
  exact ⟨by rwa [this, hωpt p₀ b hbp, add_zero], z, hzm, hωz⟩

theorem isCollaredManifold_empty_of_isInteriorPoint {n : ℕ}
    {V : CompactManifold.{u} (manifoldModel (n + 1))} (Ω : TopologicalSpace.Opens V)
    (hint : ∀ y : Ω, (manifoldModel (n + 1)).IsInteriorPoint y.1) :
    IsCollaredManifold n (∅ : Set Ω) := by
  let := OddSurgery.interiorChartedSpace Ω hint
  refine ⟨⟨fun p => p.1.1, ?_, fun a => absurd a.2 (notMem_empty _), ?_⟩, ?_,
    ⟨ChartedSpace.empty _ _⟩⟩
  · exact IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_subtype_val.comp continuous_fst) (fun a => absurd a.1.2 (notMem_empty _))
      fun s _ => by
        have : (fun p : (∅ : Set Ω) × unitInterval => p.1.1) '' s = ∅ :=
          eq_empty_of_forall_notMem fun x ⟨a, _, _⟩ => a.1.2
        rw [this]
        exact isClosed_empty
  · have : (fun p : (∅ : Set Ω) × unitInterval => p.1.1) '' {p | (p.2 : ℝ) < 1} = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨a, _, _⟩ => a.1.2
    rw [this]
    exact isOpen_empty
  · let e : ((∅ : Set Ω)ᶜ : Set Ω) ≃ₜ Ω :=
      (Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ Ω)
    let : ChartedSpace Ω ((∅ : Set Ω)ᶜ : Set Ω) :=
      e.toOpenPartialHomeomorph.singletonChartedSpace rfl
    exact ⟨ChartedSpace.comp (Fin (n + 1) → ℝ) Ω _⟩

namespace Filling

variable {n k : ℕ} {M : OrientedHomotopySphere.{u} n} (F : Filling k M)

theorem form_self_eq_zero_of_tube (hk : 3 ≤ k) (h : k + k = n + 1) (x : F.homology)
    (hx : F.Represented x) : F.form x x = 0 := by
  classical
  obtain ⟨T, g, hg, hxg⟩ := hx
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let W := EuclideanSpace ℝ (Fin (j + 1 - 1 + 1))
  let S := HandleSphere (j + 1 + 1)
  have hW : Module.finrank ℝ W = j + 1 := by
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨c, θ, p₀, hω, hωpt, hcp₀, hcd⟩ := exists_collapse_cocycle (E := W) (by omega) hW
  have hTo : IsOpenEmbedding T.toFun := T.isSmoothOpenEmbedding.isOpenEmbedding
  set Ω : TopologicalSpace.Opens F.total := ⟨range T.toFun, hTo.isOpen_range⟩ with hΩ
  let τ : S × W ≃ₜ Ω := hTo.isEmbedding.toHomeomorph
  let G : F.total → S := fun p => if hp : p ∈ (Ω : Set F.total) then c (τ.symm ⟨p, hp⟩).2 else p₀
  have hGT (s : S) (v : W) : G (T.toFun (s, v)) = c v := by
    have hm : T.toFun (s, v) ∈ (Ω : Set F.total) := mem_range_self _
    refine (dite_eq_left hm).trans ?_
    have : (⟨T.toFun (s, v), hm⟩ : Ω) = τ (s, v) := rfl
    rw [this, τ.symm_apply_apply]
  set K : Set F.total := T.toFun '' (univ ×ˢ closedBall (0 : W) 1) with hK
  have hKc : IsCompact K := (isCompact_univ.prod (isCompact_closedBall _ _)).image hTo.continuous
  have hGout (p : F.total) (hp : p ∉ K) : G p = p₀ := by
    by_cases hm : p ∈ range T.toFun
    · obtain ⟨⟨s, v⟩, rfl⟩ := hm
      rw [hGT]
      refine hcp₀ v (le_of_lt (not_le.1 fun hv => hp ?_))
      exact mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_zero_iff.2 hv⟩
    · exact dite_eq_right hm
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p ∈ (Ω : Set F.total)
    · have hon : ContinuousOn G Ω := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : (Ω : Set F.total).domRestrict G = fun q : Ω => c (τ.symm q).2 :=
          funext fun q => dite_eq_left q.2
        rw [this]
        exact c.continuous.comp (continuous_snd.comp τ.symm.continuous)
      exact hon.continuousAt (Ω.isOpen.mem_nhds hp)
    · have hpK : p ∉ K := fun hpK => hp (image_subset_range _ _ hpK)
      refine (continuousAt_const (y := p₀)).congr ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hpK] with q hq
      exact (hGout q hq).symm
  let GC : C(F.total, S) := ⟨G, hGc⟩
  let Φ : LefschetzDuality.Cochain ℤ F.total (j + 1) := θ ∘ₗ push ℤ GC (j + 1)
  have hΦ : coboundary ℤ (j + 1) Φ = 0 := by
    refine LinearMap.ext fun z => ?_
    change θ (push ℤ GC (j + 1) (Chains.boundary ℤ (j + 1) z)) = 0
    rw [push_boundary]
    exact LinearMap.congr_fun hω _
  have hΦc : Φ ∈ compactCocycles ℤ (∅ : Set F.total) (j + 1) := by
    refine ⟨by rw [compactCochains_empty]; exact Submodule.mem_top, LinearMap.mem_ker.2 hΦ⟩
  have hΦp (p : S) (Z : Set F.total) (hZ : MapsTo G Z {p}) (z : Chains ℤ F.total (j + 1))
      (hz : z ∈ supportedIn ℤ Z (j + 1)) : Φ z = 0 :=
    hωpt p _ (push_supportedIn ℤ GC (A := Z) hZ (j + 1) hz)
  have hdisj : Disjoint (Ω : Set F.total) (range F.boundaryMap) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨b, hb⟩
    have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hi : (manifoldModel (n + 1)).IsInteriorPoint (T.toFun y) :=
      ((T.isSmoothOpenEmbedding.isLocalDiffeomorph y).isInteriorPoint_iff hne).1
        BoundarylessManifold.isInteriorPoint
    have hbd : T.toFun y ∈ (manifoldModel (n + 1)).boundary F.total := by
      rw [← hb]
      exact F.boundary.range_eq.le ⟨b, rfl⟩
    exact (manifoldModel (n + 1)).disjoint_interior_boundary.le_bot ⟨hi, hbd⟩
  obtain ⟨μ, hμ⟩ := exists_fundamentalFamily_open F.isFundamentalChain.relative Ω hdisj
  let ι : C(Ω, F.total) := Chains.inclusion (Ω : Set F.total)
  have hcol : IsCollaredManifold n (∅ : Set Ω) := by
    refine isCollaredManifold_empty_of_isInteriorPoint Ω fun y => ?_
    obtain ⟨z, hz⟩ := y.2
    have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    rw [← hz]
    exact ((T.isSmoothOpenEmbedding.isLocalDiffeomorph z).isInteriorPoint_iff hne).1
      BoundarylessManifold.isInteriorPoint
  have hdim : j + 1 + (j + 1) = n + 1 := h
  obtain ⟨D, hD⟩ := exists_relativeDuality ℤ hcol μ (j + 1) (j + 1) hdim
  let ψ : LefschetzDuality.Cochain ℤ Ω (j + 1) := Φ ∘ₗ push ℤ ι (j + 1)
  set K₁ : Set Ω := Subtype.val ⁻¹' K with hK₁
  have hK₁c : IsCompact K₁ := Ω.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isInducing
    |>.isCompact_preimage' hKc (by
      rw [Subtype.range_coe]
      exact image_subset_range _ _)
  have hψK : ∀ z ∈ supportedIn ℤ K₁ᶜ (j + 1), ψ z = 0 := fun z hz => by
    refine hΦp p₀ Kᶜ (fun p hp => hGout p hp) _ (push_supportedIn ℤ ι (A := K₁ᶜ) ?_ (j + 1) hz)
    exact fun y hy => hy
  have hψc : ψ ∈ compactCocycles ℤ (∅ : Set Ω) (j + 1) := by
    refine ⟨⟨fun z hz => ?_, K₁, hK₁c, hψK⟩, LinearMap.mem_ker.2 (LinearMap.ext fun z => ?_)⟩
    · rw [supportedIn_empty_eq_bot, Submodule.mem_bot] at hz
      rw [hz, map_zero]
    · change Φ (push ℤ ι (j + 1) (Chains.boundary ℤ (j + 1) z)) = 0
      rw [push_boundary]
      exact LinearMap.congr_fun hΦ _
  obtain ⟨hzc, hzD⟩ := hD ⟨ψ, hψc⟩ K₁ hK₁c hψK
  have cast {X : Type u} [TopologicalSpace X] (m : ℕ) (a : Chains ℤ X m) :
      intCast ℤ m a = a := Finsupp.ext fun _ => rfl
  simp only [cast] at hzc hzD
  have hcne : compactClass ℤ (⟨ψ, hψc⟩ : compactCocycles ℤ (∅ : Set Ω) (j + 1)) ≠ 0 := by
    intro h0
    have hmem : ψ ∈ compactCoboundaries ℤ (∅ : Set Ω) (j + 1) :=
      (Submodule.Quotient.mk_eq_zero
        ((compactCoboundaries ℤ (∅ : Set Ω) (j + 1)).comap
          (compactCocycles ℤ (∅ : Set Ω) (j + 1)).subtype)).1 h0
    obtain ⟨b, ⟨-, L, hL, hbL⟩, hbψ⟩ := hmem
    obtain ⟨s₀⟩ : Nonempty S := ⟨⟨EuclideanSpace.single 0 1,
      mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
    let f : C(W, Ω) := ⟨fun v => τ (s₀, v), τ.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hL' : IsCompact ((fun y => (τ.symm y).2) '' L) :=
      hL.image (continuous_snd.comp τ.symm.continuous)
    obtain ⟨R, hR⟩ := hL'.isBounded.subset_closedBall (0 : W)
    obtain ⟨d, hd, hωd, -⟩ := hcd R
    have hfd : push ℤ f j (Chains.boundary ℤ j d) ∈ supportedIn ℤ Lᶜ j := by
      have hmaps : MapsTo f (closedBall (0 : W) R)ᶜ Lᶜ := fun v hv hmem => hv (hR (by
        exact ⟨f v, hmem, by
        change (τ.symm (τ (s₀, v))).2 = v
        rw [τ.symm_apply_apply]⟩))
      exact push_supportedIn ℤ f hmaps j hd
    refine hωd ?_
    have h1 : ψ (push ℤ f (j + 1) d) = 0 := by
      rw [← hbψ]
      change b (Chains.boundary ℤ j (push ℤ f (j + 1) d)) = 0
      rw [← push_boundary]
      exact hbL _ hfd
    have h2 : push ℤ GC (j + 1) (push ℤ ι (j + 1) (push ℤ f (j + 1) d)) =
        push ℤ c (j + 1) d := by
      have e : (GC.comp ι).comp f = c := ContinuousMap.ext fun v => hGT s₀ v
      rw [← e, push_comp, push_comp]
    rw [← h2]
    exact h1
  set zΩ := capAt ℤ (j + 1) (j + 1) (n + 1) hdim ψ (μ.chain K₁ hK₁c) with hzΩ
  set cls := (singularComplex ℤ Ω).cycleClass zΩ hzc with hcls
  have hcls0 : cls ≠ 0 := fun h0 => hcne (D.map_eq_zero_iff.1 (hzD.trans h0))
  let core : C(S, Ω) := ⟨fun s => τ (s, 0), τ.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let pr : C(Ω, S) := ⟨fun y => (τ.symm y).1, continuous_fst.comp τ.symm.continuous⟩
  have hhom : (core.comp pr).Homotopic (ContinuousMap.id Ω) := by
    refine ⟨{ toFun := fun p => τ ((τ.symm p.2).1, (p.1 : ℝ) • (τ.symm p.2).2)
              continuous_toFun := ?_
              map_zero_left := fun y => ?_
              map_one_left := fun y => ?_ }⟩
    · refine τ.continuous.comp ((continuous_fst.comp
        (τ.symm.continuous.comp continuous_snd)).prodMk
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_snd.comp (τ.symm.continuous.comp continuous_snd))))
    · change τ ((τ.symm y).1, (0 : ℝ) • (τ.symm y).2) = τ ((τ.symm y).1, 0)
      rw [zero_smul]
    · change τ ((τ.symm y).1, (1 : ℝ) • (τ.symm y).2) = y
      rw [one_smul]
      exact τ.apply_symm_apply y
  have key (y : Homology ℤ Ω (j + 1)) : ∃ m : ℤ, y = m • Homology.map ℤ core (j + 1) g := by
    have h1 : Homology.map ℤ core (j + 1) (Homology.map ℤ pr (j + 1) y) = y :=
      (LinearMap.congr_fun (Homology.map_comp ℤ pr core (j + 1)) y).symm.trans
        ((LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ hhom (j + 1)) y).trans
          (LinearMap.congr_fun (Homology.map_id ℤ Ω (j + 1)) y))
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((AddSubgroup.eq_top_iff' _).1 hg (Homology.map ℤ pr (j + 1) y))
    refine ⟨m, ?_⟩
    rw [← h1, ← hm]
    exact map_zsmul (Homology.map ℤ core (j + 1)).toAddMonoidHom m g
  obtain ⟨m, hm⟩ := key cls
  have hm0 : m ≠ 0 := fun h0 => hcls0 (by rw [hm, h0, zero_smul])
  have hjx : Homology.map ℤ ι (j + 1) (Homology.map ℤ core (j + 1) g) = x := by
    refine (LinearMap.congr_fun (Homology.map_comp ℤ core ι (j + 1)) g).symm.trans ?_
    rw [← hxg]
    exact congrArg (fun φ => Homology.map ℤ φ (j + 1) g) (ContinuousMap.ext fun _ => rfl)
  have hwc : push ℤ ι (j + 1) zΩ ∈ (singularComplex ℤ F.total).cycles (j + 1) :=
    (inducedMap ℤ ι).maps_cycles hzc
  have hwx : (singularComplex ℤ F.total).cycleClass (push ℤ ι (j + 1) zΩ) hwc = m • x := by
    have h1 : Homology.map ℤ ι (j + 1) cls =
        (singularComplex ℤ F.total).cycleClass (push ℤ ι (j + 1) zΩ) hwc :=
      (inducedMap ℤ ι).homologyMap_cycleClass hzc
    rw [← h1, hm, ← hjx]
    exact map_zsmul (Homology.map ℤ ι (j + 1)).toAddMonoidHom m _
  obtain ⟨w, hw⟩ := hμ K₁ hK₁c
  have himage : (Subtype.val '' K₁ : Set F.total) = K := by
    rw [hK₁, image_preimage_eq_inter_range, Subtype.range_coe]
    exact inter_eq_left.2 (image_subset_range _ _)
  rw [himage] at hw
  obtain ⟨r, hr, hrw⟩ : ∃ r ∈ supportedIn ℤ Kᶜ (n + 1),
      F.chain = push ℤ ι (n + 1) (μ.chain K₁ hK₁c) - Chains.boundary ℤ (n + 1) w - r :=
    ⟨_, hw, by abel⟩
  obtain ⟨b, hb⟩ := exists_boundary_capAt_boundary (j + 1) (j + 1) (n + 1) hdim Φ hΦ w
  have hcap : capAt ℤ (j + 1) (j + 1) (n + 1) hdim Φ F.chain =
      push ℤ ι (j + 1) zΩ - Chains.boundary ℤ (j + 1) b := by
    have h0 : capAt ℤ (j + 1) (j + 1) (n + 1) hdim Φ r = 0 :=
      cap_eq_zero Kᶜ (j + 1) (j + 1) (n + 1) hdim Φ
        (fun z hz => hΦp p₀ Kᶜ (fun p hp => hGout p hp) z hz) r hr
    rw [hrw, map_sub, map_sub, h0, sub_zero, hb, cap_push]
  have hrel : F.Related h ⟨push ℤ ι (j + 1) zΩ, hwc⟩ ⟨Φ, hΦc⟩ := by
    have hx' := (supportedComplex ℤ (range F.boundaryMap)).projection.maps_cycles hwc
    set π := (supportedComplex ℤ (range F.boundaryMap)).projection with hπ
    have he : π.f (j + 1) (capAt ℤ (j + 1) (j + 1) (n + 1) h Φ
          (intCast ℤ (n + 1) F.chain)) = π.f (j + 1) (push ℤ ι (j + 1) zΩ) -
        (Relative.complex ℤ (range F.boundaryMap)).d (j + 1) (π.f (j + 2) b) := by
      rw [cast, hcap]
      exact (LinearMap.map_sub (π.f (j + 1)) _ _).trans (congrArg _ (π.comm (j + 1) b))
    have hbd : (Relative.complex ℤ (range F.boundaryMap)).d (j + 1) (π.f (j + 2) b) ∈
        (Relative.complex ℤ (range F.boundaryMap)).boundaries (j + 1) := ⟨_, rfl⟩
    have hc' : π.f (j + 1) (capAt ℤ (j + 1) (j + 1) (n + 1) h Φ (intCast ℤ (n + 1) F.chain)) ∈
        (Relative.complex ℤ (range F.boundaryMap)).cycles (j + 1) := by
      rw [he]
      exact sub_mem hx' ((Relative.complex ℤ (range F.boundaryMap)).boundaries_le_cycles _ hbd)
    refine ⟨hx', hc', ?_⟩
    refine ((Relative.complex ℤ (range F.boundaryMap)).cycleClass_eq_iff hx' hc').2 ?_
    rw [he, sub_sub_cancel]
    exact hbd
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v₁, hv₁⟩ := exists_norm_eq W zero_le_one
  let side : C(S, F.total) := ⟨fun s => T.toFun (s, v₁),
    hTo.continuous.comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨y₀, hy₀, hyg⟩ := (singularComplex ℤ S).exists_representative (j + 1) g
  have hyc : push ℤ side (j + 1) y₀ ∈ (singularComplex ℤ F.total).cycles (j + 1) :=
    (inducedMap ℤ side).maps_cycles hy₀
  have hyx : (singularComplex ℤ F.total).cycleClass (push ℤ side (j + 1) y₀) hyc = x := by
    have h1 : Homology.map ℤ side (j + 1) g =
        (singularComplex ℤ F.total).cycleClass (push ℤ side (j + 1) y₀) hyc := by
      rw [← hyg]
      exact (inducedMap ℤ side).homologyMap_cycleClass hy₀
    rw [← h1, ← hxg]
    refine LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ ?_ (j + 1)) g
    refine ⟨{ toFun := fun p => T.toFun (p.2, (1 - (p.1 : ℝ)) • v₁)
              continuous_toFun := hTo.continuous.comp (continuous_snd.prodMk
                ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
                  continuous_const))
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_ }⟩
    · change T.toFun (s, (1 - (0 : ℝ)) • v₁) = T.toFun (s, v₁)
      rw [sub_zero, one_smul]
    · change T.toFun (s, (1 - (1 : ℝ)) • v₁) = T.toFun (s, 0)
      rw [sub_self, zero_smul]
  have hΦy : Φ (push ℤ side (j + 1) y₀) = 0 := by
    have hrange : push ℤ side (j + 1) y₀ ∈ supportedIn ℤ (range side) (j + 1) :=
      push_supportedIn ℤ side (A := univ) (fun s _ => mem_range_self s) (j + 1)
        ((Finsupp.mem_supported ℤ y₀).2 fun σ _ t => mem_univ _)
    refine hΦp (c v₁) (range side) ?_ _ hrange
    rintro _ ⟨s, rfl⟩
    exact hGT s v₁
  have hform := F.form_of_related hk h hrel ⟨push ℤ side (j + 1) y₀, hyc⟩
  rw [hwx, hyx] at hform
  have h0 : m * F.form x x = 0 := by
    have : F.form (m • x) x = m * F.form x x := by
      rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    rw [← this, hform]
    exact hΦy
  exact (mul_eq_zero.1 h0).resolve_left hm0

end Filling

end Novikov.HomotopySphere.EvenSurgery
