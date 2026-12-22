module

public import Novikov.CollarSign

@[expose] public section

noncomputable section

open Set Topology Filter
open OAI.Topology.SingularHomology OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov

abbrev PunctureMap {n m : ℕ} (f : C(Fin n → ℝ, Fin m → ℝ)) : Prop :=
  MapsTo f ({0}ᶜ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin m → ℝ))

theorem PunctureMap.comp {l m n : ℕ} {g : C(Fin m → ℝ, Fin n → ℝ)}
    {f : C(Fin l → ℝ, Fin m → ℝ)} (hg : PunctureMap g) (hf : PunctureMap f) :
    PunctureMap (g.comp f) := fun _ hv => hg (hf hv)

theorem punctureMap_id (n : ℕ) : PunctureMap (ContinuousMap.id (Fin n → ℝ)) := mapsTo_id _

def punctureHomologyMap {n m : ℕ} (f : C(Fin n → ℝ, Fin m → ℝ)) (hf : PunctureMap f) (k : ℕ) :
    Relative.Homology ℤ ({0}ᶜ : Set (Fin n → ℝ)) k →ₗ[ℤ]
      Relative.Homology ℤ ({0}ᶜ : Set (Fin m → ℝ)) k :=
  (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin m → ℝ)) f hf).homologyMap k

def localDegree {n : ℕ} (f : C(Fin n → ℝ, Fin n → ℝ)) (hf : PunctureMap f) : ℤ :=
  RealLocalHomology.Cycles.topEquiv n (punctureHomologyMap f hf n (localStandardClass n))

theorem eq_smul_localStandardClass {n : ℕ}
    (β : Relative.Homology ℤ ({0}ᶜ : Set (Fin n → ℝ)) n) :
    β = RealLocalHomology.Cycles.topEquiv n β • localStandardClass n := by
  refine (RealLocalHomology.Cycles.topEquiv n).injective ?_
  rw [map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

theorem punctureHomologyMap_eq_localDegree_smul {n : ℕ} (f : C(Fin n → ℝ, Fin n → ℝ))
    (hf : PunctureMap f) (β : Relative.Homology ℤ ({0}ᶜ : Set (Fin n → ℝ)) n) :
    punctureHomologyMap f hf n β = localDegree f hf • β := by
  conv_lhs => rw [eq_smul_localStandardClass β]
  rw [map_zsmul, eq_smul_localStandardClass (punctureHomologyMap f hf n (localStandardClass n))]
  conv_rhs => rw [eq_smul_localStandardClass β]
  rw [smul_comm]
  rfl

theorem localDegree_eq_of_apply {n : ℕ} {f : C(Fin n → ℝ, Fin n → ℝ)} {hf : PunctureMap f}
    {d : ℤ} (h : punctureHomologyMap f hf n (localStandardClass n) = d • localStandardClass n) :
    localDegree f hf = d := by
  rw [localDegree, h, map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, smul_eq_mul,
    mul_one]

theorem localDegree_comp {n : ℕ} (g f : C(Fin n → ℝ, Fin n → ℝ)) (hg : PunctureMap g)
    (hf : PunctureMap f) :
    localDegree (g.comp f) (hg.comp hf) = localDegree g hg * localDegree f hf := by
  refine localDegree_eq_of_apply ?_
  have h : punctureHomologyMap (g.comp f) (hg.comp hf) n (localStandardClass n) =
      punctureHomologyMap g hg n (punctureHomologyMap f hf n (localStandardClass n)) := by
    obtain ⟨z, hz, e⟩ := exists_relative_chain _ n (localStandardClass n)
    rw [← e]
    have h₁ : punctureHomologyMap (g.comp f) (hg.comp hf) n
        ((Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _ hz) =
        (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _
          ((Relative.inducedMap ℤ _ _ (g.comp f) (hg.comp hf)).maps_cycles hz) :=
      ChainMap.homologyMap_cycleClass _ _
    have h₂ : punctureHomologyMap f hf n
        ((Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _ hz) =
        (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _
          ((Relative.inducedMap ℤ _ _ f hf).maps_cycles hz) :=
      ChainMap.homologyMap_cycleClass _ _
    have h₃ : punctureHomologyMap g hg n
        ((Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _
          ((Relative.inducedMap ℤ _ _ f hf).maps_cycles hz)) =
        (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _
          ((Relative.inducedMap ℤ _ _ g hg).maps_cycles
            ((Relative.inducedMap ℤ _ _ f hf).maps_cycles hz)) :=
      ChainMap.homologyMap_cycleClass _ _
    rw [h₁, h₂, h₃]
    congr 1
    change (Chains.supportedComplex ℤ _).projection.f n (Chains.push ℤ (g.comp f) n z) =
      (Chains.supportedComplex ℤ _).projection.f n (Chains.push ℤ g n (Chains.push ℤ f n z))
    rw [push_comp]
  rw [h, punctureHomologyMap_eq_localDegree_smul f hf, map_zsmul,
    punctureHomologyMap_eq_localDegree_smul g hg, smul_smul, mul_comm]

theorem punctureHomologyMap_id (n k : ℕ) (β : Relative.Homology ℤ ({0}ᶜ : Set (Fin n → ℝ)) k) :
    punctureHomologyMap (ContinuousMap.id _) (punctureMap_id n) k β = β := by
  obtain ⟨z, hz, rfl⟩ := exists_relative_chain _ k β
  refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
  congr 1
  exact (congrArg ((Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f k)
    (push_id ℤ k z) :)

theorem localDegree_id (n : ℕ) : localDegree (ContinuousMap.id _) (punctureMap_id n) = 1 := by
  refine localDegree_eq_of_apply ?_
  rw [punctureHomologyMap_id, one_smul]

theorem localDegree_eq_of_homotopy {n : ℕ} {f g : C(Fin n → ℝ, Fin n → ℝ)} (hf : PunctureMap f)
    (hg : PunctureMap g) (T : ContinuousMap.Homotopy f g)
    (hT : ∀ (t : unitInterval) x, x ≠ 0 → T (t, x) ≠ 0) :
    localDegree f hf = localDegree g hg :=
  congrArg (RealLocalHomology.Cycles.topEquiv n)
    (relative_homologyMap_eq_of_homotopy T _ _ hf hg hT n _)

def ballRetraction (n : ℕ) (r : ℝ) (hr : 0 < r) : C(Fin n → ℝ, Fin n → ℝ) :=
  ⟨fun v => (r / max ‖v‖ r) • v,
    (continuous_const.div (continuous_norm.max continuous_const)
      fun _ => (lt_max_of_lt_right hr).ne').smul continuous_id⟩

theorem ballRetraction_scalar_pos {n : ℕ} {r : ℝ} (hr : 0 < r) (v : Fin n → ℝ) :
    0 < r / max ‖v‖ r := div_pos hr (lt_max_of_lt_right hr)

theorem ballRetraction_of_norm_le {n : ℕ} {r : ℝ} (hr : 0 < r) {v : Fin n → ℝ} (hv : ‖v‖ ≤ r) :
    ballRetraction n r hr v = v := by
  change (r / max ‖v‖ r) • v = v
  rw [max_eq_right hv, div_self hr.ne', one_smul]

theorem norm_ballRetraction_le {n : ℕ} {r : ℝ} (hr : 0 < r) (v : Fin n → ℝ) :
    ‖ballRetraction n r hr v‖ ≤ r := by
  change ‖(r / max ‖v‖ r) • v‖ ≤ r
  rw [norm_smul, Real.norm_of_nonneg (ballRetraction_scalar_pos hr v).le, div_mul_eq_mul_div,
    div_le_iff₀ (lt_max_of_lt_right hr)]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hr.le

theorem punctureMap_ballRetraction (n : ℕ) (r : ℝ) (hr : 0 < r) :
    PunctureMap (ballRetraction n r hr) := fun v hv =>
  smul_ne_zero (ballRetraction_scalar_pos hr v).ne' hv

def ballRetractionHomotopy (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ContinuousMap.Homotopy (ContinuousMap.id (Fin n → ℝ)) (ballRetraction n r hr) where
  toFun p := ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * (r / max ‖p.2‖ r)) • p.2
  continuous_toFun := by
    have h : Continuous fun p : unitInterval × (Fin n → ℝ) => r / max ‖p.2‖ r :=
      continuous_const.div (continuous_snd.norm.max continuous_const)
        fun _ => (lt_max_of_lt_right hr).ne'
    fun_prop
  map_zero_left v := by simp
  map_one_left v := by
    change ((1 - (1 : ℝ)) + 1 * (r / max ‖v‖ r)) • v = (r / max ‖v‖ r) • v
    rw [sub_self, zero_add, one_mul]

theorem ballRetractionHomotopy_ne_zero {n : ℕ} {r : ℝ} (hr : 0 < r) (t : unitInterval)
    {v : Fin n → ℝ} (hv : v ≠ 0) : ballRetractionHomotopy n r hr (t, v) ≠ 0 := by
  refine smul_ne_zero (ne_of_gt ?_) hv
  have hs := ballRetraction_scalar_pos hr v
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  rcases h1.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg h0 hs.le)
  · change 0 < (1 - (t : ℝ)) + (t : ℝ) * (r / max ‖v‖ r)
    rw [h, sub_self, zero_add, one_mul]
    exact hs

theorem localDegree_ballRetraction (n : ℕ) (r : ℝ) (hr : 0 < r) :
    localDegree (ballRetraction n r hr) (punctureMap_ballRetraction n r hr) = 1 := by
  rw [← localDegree_eq_of_homotopy (punctureMap_id n) (punctureMap_ballRetraction n r hr)
    (ballRetractionHomotopy n r hr) (fun t v hv => ballRetractionHomotopy_ne_zero hr t hv),
    localDegree_id]

theorem localDegree_eq_of_eqOn_closedBall {n : ℕ} {f g : C(Fin n → ℝ, Fin n → ℝ)}
    (hf : PunctureMap f) (hg : PunctureMap g) {r : ℝ} (hr : 0 < r)
    (h : ∀ v, ‖v‖ ≤ r → f v = g v) : localDegree f hf = localDegree g hg := by
  have e : f.comp (ballRetraction n r hr) = g.comp (ballRetraction n r hr) :=
    ContinuousMap.ext fun v => h _ (norm_ballRetraction_le hr v)
  have hf' := localDegree_comp f _ hf (punctureMap_ballRetraction n r hr)
  have hg' := localDegree_comp g _ hg (punctureMap_ballRetraction n r hr)
  rw [localDegree_ballRetraction, mul_one] at hf' hg'
  rw [← hf', ← hg']
  congr 1

def consMap {n m : ℕ} (f : C(Fin n → ℝ, Fin m → ℝ)) : C(Fin (n + 1) → ℝ, Fin (m + 1) → ℝ) :=
  ⟨fun v => Fin.cons (v 0) (f (Fin.tail v)),
    Continuous.finCons (continuous_apply 0)
      (f.continuous.comp (continuous_pi fun i => continuous_apply i.succ))⟩

theorem punctureMap_consMap {n m : ℕ} {f : C(Fin n → ℝ, Fin m → ℝ)} (hf : PunctureMap f) :
    PunctureMap (consMap f) := by
  intro v hv e
  have e' : (Fin.cons (v 0) (f (Fin.tail v)) : Fin (m + 1) → ℝ) = 0 := e
  have h0 : v 0 = 0 := congrFun e' 0
  have ht : f (Fin.tail v) = 0 := funext fun i => congrFun e' i.succ
  have hv' : Fin.tail v = 0 := by
    by_contra h
    exact hf h ht
  refine hv (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => exact h0
  | succ i => exact congrFun hv' i

theorem localDegree_consMap {n : ℕ} (f : C(Fin n → ℝ, Fin n → ℝ)) (hf : PunctureMap f) :
    localDegree (consMap f) (punctureMap_consMap hf) = localDegree f hf := by
  set d := localDegree f hf with hd
  have key : punctureHomologyMap (consMap f) (punctureMap_consMap hf) (n + 1) (modelClass n) =
      d • modelClass n := by
    have hz := modelChain_cycle n
    have h₁ : (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _
        ((Relative.inducedMap ℤ _ _ f hf).maps_cycles hz) =
        (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _
          (modelChain_smul_cycle n d) := by
      refine Eq.trans (b := d • localStandardClass n) ?_ ?_
      · rw [← punctureHomologyMap_eq_localDegree_smul f hf, ← modelChain_class n]
        rfl
      · rw [← modelChain_class n]
        change _ = (Relative.complex ℤ _).quotientMap n _
        rw [show d • (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _
          (modelChain_cycle n) = (Relative.complex ℤ _).quotientMap n
            (d • ⟨_, modelChain_cycle n⟩) from (map_zsmul _ _ _).symm]
        exact congrArg _ (Subtype.ext (map_zsmul _ d (modelChain n)).symm)
    have hpush : Chains.push ℤ (consMap f) (n + 1)
        (prismOperator (modelHomotopy n) n (modelChain n)) =
        prismOperator (modelHomotopy n) n (Chains.push ℤ f n (modelChain n)) := by
      refine prismOperator_natural (modelHomotopy n) (modelHomotopy n) f (consMap f) ?_ n _
      intro t u
      change (Fin.cons ((Fin.cons ((t : ℝ) / 2 - 1 / 4) u : Fin (n + 1) → ℝ) 0)
        (f (Fin.tail (Fin.cons ((t : ℝ) / 2 - 1 / 4) u : Fin (n + 1) → ℝ))) : Fin (n + 1) → ℝ) =
        Fin.cons ((t : ℝ) / 2 - 1 / 4) (f u)
      rw [Fin.cons_zero, Fin.tail_cons]
    obtain ⟨β, hβ⟩ := ((Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass_eq_iff _ _).mp h₁
    obtain ⟨b, hb⟩ := (Chains.supportedComplex ℤ
      ({0}ᶜ : Set (Fin n → ℝ))).shortExact.surjective (n + 1) β
    set a := Chains.push ℤ f n (modelChain n) - d • modelChain n - Chains.boundary ℤ n b with ha
    have haS : a ∈ Chains.supportedIn ℤ ({0}ᶜ : Set (Fin n → ℝ)) n := by
      refine (Chains.supportedComplex ℤ
        ({0}ᶜ : Set (Fin n → ℝ))).projection_eq_zero_iff.mp ?_
      have e : (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f n
          (Chains.boundary ℤ n b) =
          (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f n
            (Chains.push ℤ f n (modelChain n) - d • modelChain n) := by
        have h₀ : (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f n
            (Chains.boundary ℤ n b) = (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).d n β := by
          rw [← hb]
          exact (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.comm n b
        exact h₀.trans (hβ.trans
          (map_sub ((Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f n) _ _).symm)
      exact (map_sub ((Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f n)
        _ _).trans (sub_eq_zero.mpr e.symm)
    have hlevel (s : ℝ) (hs : s ≠ 0) : Chains.push ℤ (modelLevel n s) (n + 1) b ∈
        Chains.supportedIn ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) (n + 1) :=
      Chains.push_supportedIn ℤ (modelLevel n s) (A := univ)
        (fun u _ => modelLevel_ne_zero n hs u) _ (Chains.mem_supportedIn_univ b)
    have hP := prismHomotopy_boundary (modelHomotopy n) n b
    have haP := prismHomotopy_supportedIn (modelHomotopy n) {0}ᶜ {0}ᶜ (modelHomotopy_ne_zero n)
      n a haS
    set T := prismOperator (modelHomotopy n) n with hT
    have hsplit : T (Chains.push ℤ f n (modelChain n)) =
        d • T (modelChain n) + T (Chains.boundary ℤ n b) + T a := by
      rw [← map_zsmul, ← map_add, ← map_add]
      congr 1
      rw [ha]
      abel
    have hzero : punctureHomologyMap (consMap f) (punctureMap_consMap hf) (n + 1) (modelClass n) -
        d • modelClass n = 0 := by
      have hc₁ : (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).projection.f (n + 1)
          (Chains.push ℤ (consMap f) (n + 1) (T (modelChain n))) ∈
          (Relative.complex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).cycles (n + 1) :=
        (Relative.inducedMap ℤ _ _ (consMap f) (punctureMap_consMap hf)).maps_cycles
          ((Chains.supportedComplex ℤ _).projection_mem_cycles.mpr (modelPrism_boundary_mem n))
      have hc₂ : (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).projection.f (n + 1)
          (d • T (modelChain n)) ∈
          (Relative.complex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).cycles (n + 1) := by
        refine (congrArg (· ∈ (Relative.complex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).cycles (n + 1))
          (map_zsmul ((Chains.supportedComplex ℤ
            ({0}ᶜ : Set (Fin (n + 1) → ℝ))).projection.f (n + 1)) d (T (modelChain n)))).mpr
          (Submodule.smul_mem _ d
            ((Chains.supportedComplex ℤ _).projection_mem_cycles.mpr (modelPrism_boundary_mem n)))
      have e₁ : punctureHomologyMap (consMap f) (punctureMap_consMap hf) (n + 1) (modelClass n) =
          (Relative.complex ℤ _).cycleClass _ hc₁ := ChainMap.homologyMap_cycleClass _ _
      have e₂ : d • modelClass n = (Relative.complex ℤ _).cycleClass _ hc₂ := by
        change d • (Relative.complex ℤ _).quotientMap (n + 1) ⟨_, _⟩ =
          (Relative.complex ℤ _).quotientMap (n + 1) ⟨_, hc₂⟩
        rw [← map_zsmul]
        exact congrArg _ (Subtype.ext (map_zsmul _ d _).symm)
      rw [e₁, e₂]
      have hd' : (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).projection.f (n + 1)
          (Chains.push ℤ (consMap f) (n + 1) (T (modelChain n)) - d • T (modelChain n)) ∈
          (Relative.complex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).cycles (n + 1) := by
        exact (congrArg (· ∈ (Relative.complex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).cycles (n + 1))
          (map_sub ((Chains.supportedComplex ℤ
            ({0}ᶜ : Set (Fin (n + 1) → ℝ))).projection.f (n + 1)) _ _)).mpr
          (Submodule.sub_mem _ hc₁ hc₂)
      change (Relative.complex ℤ _).quotientMap (n + 1) ⟨_, hc₁⟩ -
        (Relative.complex ℤ _).quotientMap (n + 1) ⟨_, hc₂⟩ = 0
      rw [← map_sub]
      have hsub : (⟨_, hc₁⟩ - ⟨_, hc₂⟩ : (Relative.complex ℤ
          ({0}ᶜ : Set (Fin (n + 1) → ℝ))).cycles (n + 1)) = ⟨_, hd'⟩ :=
        Subtype.ext (map_sub ((Chains.supportedComplex ℤ
          ({0}ᶜ : Set (Fin (n + 1) → ℝ))).projection.f (n + 1)) _ _).symm
      rw [hsub]
      refine relative_cycleClass_eq_zero_of_decomposition {0}ᶜ (n + 1) _ hd'
        (-prismOperator (modelHomotopy n) (n + 1) b)
        (Chains.push ℤ (modelLevel n (-(1 / 4))) (n + 1) b -
          Chains.push ℤ (modelLevel n (1 / 4)) (n + 1) b + T a)
        (Submodule.add_mem _ (Submodule.sub_mem _ (hlevel _ (by norm_num))
          (hlevel _ (by norm_num))) haP) ?_
      rw [hpush, hsplit, map_neg, ← hP]
      abel
    exact sub_eq_zero.mp hzero
  refine localDegree_eq_of_apply ?_
  have h := key
  rw [modelClass_eq, map_zsmul, smul_comm] at h
  have h' := congrArg (RealLocalHomology.Cycles.topEquiv (n + 1)) h
  simp only [map_zsmul] at h'
  refine (RealLocalHomology.Cycles.topEquiv (n + 1)).injective ?_
  rw [map_zsmul]
  exact smul_right_injective ℤ (isUnit_collarSign n).ne_zero h'

def coordinatePerm {n : ℕ} (σ : Fin n ≃ Fin n) : C(Fin n → ℝ, Fin n → ℝ) :=
  ⟨fun v i => v (σ i), continuous_pi fun i => continuous_apply (σ i)⟩

theorem punctureMap_coordinatePerm {n : ℕ} (σ : Fin n ≃ Fin n) :
    PunctureMap (coordinatePerm σ) := by
  intro v hv e
  refine hv (funext fun i => ?_)
  have h := congrFun (e : coordinatePerm σ v = 0) (σ.symm i)
  change v (σ (σ.symm i)) = 0 at h
  rwa [σ.apply_symm_apply] at h

theorem localDegree_conj {n : ℕ} (σ : Fin n ≃ Fin n) (f g : C(Fin n → ℝ, Fin n → ℝ))
    (hf : PunctureMap f) (hg : PunctureMap g)
    (h : ∀ v, g v = coordinatePerm σ (f (coordinatePerm σ.symm v))) :
    localDegree g hg = localDegree f hf := by
  have hσ := punctureMap_coordinatePerm σ
  have hσ' := punctureMap_coordinatePerm σ.symm
  have e : g = ((coordinatePerm σ).comp f).comp (coordinatePerm σ.symm) := ContinuousMap.ext h
  have h1 : localDegree (coordinatePerm σ) hσ * localDegree (coordinatePerm σ.symm) hσ' = 1 := by
    rw [← localDegree_comp]
    have e' : (coordinatePerm σ).comp (coordinatePerm σ.symm) = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun v => funext fun i => ?_
      change v (σ.symm (σ i)) = v i
      rw [σ.symm_apply_apply]
    rw [← localDegree_id n]
    congr 1
  subst e
  rw [localDegree_comp _ _ (hσ.comp hf) hσ', localDegree_comp _ _ hσ hf, mul_right_comm, h1,
    one_mul]

theorem localDegree_reindex {n m : ℕ} (σ : Fin n ≃ Fin m) (f : C(Fin m → ℝ, Fin m → ℝ))
    (g : C(Fin n → ℝ, Fin n → ℝ)) (hf : PunctureMap f) (hg : PunctureMap g)
    (h : ∀ v i, g v i = f (fun j => v (σ.symm j)) (σ i)) :
    localDegree g hg = localDegree f hf := by
  obtain rfl : n = m := by simpa using Fintype.card_congr σ
  exact localDegree_conj σ f g hf hg fun v => funext (h v)

def prependId {n : ℕ} (f : C(Fin n → ℝ, Fin n → ℝ)) :
    (m : ℕ) → C(Fin (n + m) → ℝ, Fin (n + m) → ℝ)
  | 0 => f
  | m + 1 => consMap (prependId f m)

theorem punctureMap_prependId {n : ℕ} {f : C(Fin n → ℝ, Fin n → ℝ)} (hf : PunctureMap f) :
    (m : ℕ) → PunctureMap (prependId f m)
  | 0 => hf
  | m + 1 => punctureMap_consMap (punctureMap_prependId hf m)

theorem localDegree_prependId {n : ℕ} (f : C(Fin n → ℝ, Fin n → ℝ)) (hf : PunctureMap f) :
    (m : ℕ) → localDegree (prependId f m) (punctureMap_prependId hf m) = localDegree f hf
  | 0 => rfl
  | m + 1 => (localDegree_consMap _ (punctureMap_prependId hf m)).trans
      (localDegree_prependId f hf m)

theorem prependId_apply {n : ℕ} (f : C(Fin n → ℝ, Fin n → ℝ)) :
    ∀ (m : ℕ) (v : Fin (n + m) → ℝ) (i : Fin (n + m)), prependId f m v i =
      if h : i.val < m then v i
      else f (fun j => v ⟨j.val + m, by omega⟩) ⟨i.val - m, by omega⟩
  | 0, v, i => by
    rw [dite_eq_right (Nat.not_lt_zero _)]
    rfl
  | m + 1, v, i => by
    induction i using Fin.cases with
    | zero =>
      rw [dite_eq_left (show (0 : Fin (n + m + 1)).val < m + 1 from Nat.succ_pos m)]
      rfl
    | succ i =>
      change prependId f m (Fin.tail v) i = _
      rw [prependId_apply f m]
      by_cases h : i.val < m
      · rw [dite_eq_left h, dite_eq_left (show i.succ.val < m + 1 from Nat.succ_lt_succ h)]
        rfl
      · rw [dite_eq_right h, dite_eq_right (show ¬ i.succ.val < m + 1 from
          fun c => h (Nat.lt_of_succ_lt_succ c))]
        exact congrArg₂ (fun a b => f a b) rfl
          (Fin.ext (show i.val - m = i.val + 1 - (m + 1) by omega))

def blockMap {d k : ℕ} (τ : C(Fin d → ℝ, Fin d → ℝ))
    (g : C((Fin d → ℝ) × (Fin k → ℝ), Fin k → ℝ)) : C(Fin (d + k) → ℝ, Fin (d + k) → ℝ) :=
  ⟨fun u => Fin.append (τ fun i => u (Fin.castAdd k i))
      (g (fun i => u (Fin.castAdd k i), fun j => u (Fin.natAdd d j))), by
    refine continuous_pi fun i => ?_
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact (continuous_apply i).comp (τ.continuous.comp
        (continuous_pi fun i => continuous_apply (Fin.castAdd k i)))
    | right j =>
      simp only [Fin.append_right]
      exact (continuous_apply j).comp (g.continuous.comp
        ((continuous_pi fun i => continuous_apply (Fin.castAdd k i)).prodMk
          (continuous_pi fun j => continuous_apply (Fin.natAdd d j))))⟩

def fiberSlice {d k : ℕ} (g : C((Fin d → ℝ) × (Fin k → ℝ), Fin k → ℝ)) (v : Fin d → ℝ) :
    C(Fin k → ℝ, Fin k → ℝ) :=
  g.comp ((ContinuousMap.const _ v).prodMk (ContinuousMap.id _))

theorem append_eq_zero_iff {d k : ℕ} (a : Fin d → ℝ) (b : Fin k → ℝ) :
    Fin.append a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨funext fun i => (Fin.append_left a b i).symm.trans (congrFun h _),
      funext fun j => (Fin.append_right a b j).symm.trans (congrFun h _)⟩
  · rintro ⟨rfl, rfl⟩
    refine funext fun i => ?_
    induction i using Fin.addCases with
    | left i => exact Fin.append_left _ _ i
    | right j => exact Fin.append_right _ _ j

theorem punctureMap_blockMap {d k : ℕ} {τ : C(Fin d → ℝ, Fin d → ℝ)}
    {g : C((Fin d → ℝ) × (Fin k → ℝ), Fin k → ℝ)} (hτ : PunctureMap τ)
    (hg : PunctureMap (fiberSlice g 0)) : PunctureMap (blockMap τ g) := by
  intro u hu e
  obtain ⟨h1, h2⟩ := (append_eq_zero_iff _ _).mp e
  have hv : (fun i => u (Fin.castAdd k i)) = 0 := by
    by_contra c
    exact hτ c h1
  rw [hv] at h2
  have hw : (fun j => u (Fin.natAdd d j)) = 0 := by
    by_contra c
    exact hg c h2
  refine hu (funext fun i => ?_)
  induction i using Fin.addCases with
  | left i => exact congrFun hv i
  | right j => exact congrFun hw j

theorem localDegree_blockMap {d k : ℕ} (τ : C(Fin d → ℝ, Fin d → ℝ))
    (g : C((Fin d → ℝ) × (Fin k → ℝ), Fin k → ℝ)) (hτ : PunctureMap τ)
    (hg : PunctureMap (fiberSlice g 0)) :
    localDegree (blockMap τ g) (punctureMap_blockMap hτ hg) =
      localDegree τ hτ * localDegree (fiberSlice g 0) hg := by
  set g₀ : C((Fin d → ℝ) × (Fin k → ℝ), Fin k → ℝ) := (fiberSlice g 0).comp ContinuousMap.snd
    with hg₀
  have hg₀' : PunctureMap (fiberSlice g₀ 0) := hg
  set S := blockMap (ContinuousMap.id (Fin d → ℝ)) g with hS
  set S₀ := blockMap (ContinuousMap.id (Fin d → ℝ)) g₀ with hS₀
  set A := blockMap τ (ContinuousMap.snd : C((Fin d → ℝ) × (Fin k → ℝ), Fin k → ℝ)) with hA
  have hSp : PunctureMap S := punctureMap_blockMap (punctureMap_id d) hg
  have hS₀p : PunctureMap S₀ := punctureMap_blockMap (punctureMap_id d) hg₀'
  have hAp : PunctureMap A := punctureMap_blockMap hτ (punctureMap_id k)
  have hcomp : blockMap τ g = A.comp S := by
    refine ContinuousMap.ext fun u => ?_
    change Fin.append _ _ = Fin.append (τ fun i => S u (Fin.castAdd k i))
      fun j => S u (Fin.natAdd d j)
    have e1 : (fun i => S u (Fin.castAdd k i)) = fun i => u (Fin.castAdd k i) :=
      funext fun i => Fin.append_left _ _ i
    have e2 : (fun j => S u (Fin.natAdd d j)) =
        g (fun i => u (Fin.castAdd k i), fun j => u (Fin.natAdd d j)) :=
      funext fun j => Fin.append_right _ _ j
    rw [e1, e2]
  have hhom : localDegree S hSp = localDegree S₀ hS₀p := by
    symm
    refine localDegree_eq_of_homotopy hS₀p hSp
      { toFun := fun p => Fin.append (fun i => p.2 (Fin.castAdd k i))
          (g ((p.1 : ℝ) • (fun i => p.2 (Fin.castAdd k i)), fun j => p.2 (Fin.natAdd d j)))
        continuous_toFun := by
          have h1 : Continuous fun p : unitInterval × (Fin (d + k) → ℝ) =>
              fun i => p.2 (Fin.castAdd k i) :=
            continuous_pi fun i => (continuous_apply (Fin.castAdd k i)).comp continuous_snd
          have h2 : Continuous fun p : unitInterval × (Fin (d + k) → ℝ) =>
              g ((p.1 : ℝ) • (fun i => p.2 (Fin.castAdd k i)), fun j => p.2 (Fin.natAdd d j)) :=
            g.continuous.comp (((continuous_subtype_val.comp continuous_fst).smul h1).prodMk
              (continuous_pi fun j => (continuous_apply (Fin.natAdd d j)).comp continuous_snd))
          refine continuous_pi fun i => ?_
          induction i using Fin.addCases with
          | left i =>
            simp only [Fin.append_left]
            exact (continuous_apply i).comp h1
          | right j =>
            simp only [Fin.append_right]
            exact (continuous_apply j).comp h2
        map_zero_left := fun u => by
          change Fin.append _ (g (((0 : unitInterval) : ℝ) • _, _)) = Fin.append _ (g (0, _))
          rw [Set.Icc.coe_zero, zero_smul]
          rfl
        map_one_left := fun u => by
          change Fin.append _ (g (((1 : unitInterval) : ℝ) • _, _)) = Fin.append _ (g (_, _))
          rw [Set.Icc.coe_one, one_smul]
          rfl } ?_
    intro t u hu e
    change Fin.append (fun i => u (Fin.castAdd k i))
      (g ((t : ℝ) • fun i => u (Fin.castAdd k i), fun j => u (Fin.natAdd d j))) = 0 at e
    obtain ⟨h1, h2⟩ := (append_eq_zero_iff _ _).mp e
    rw [h1, smul_zero] at h2
    have hw : (fun j => u (Fin.natAdd d j)) = 0 := by
      by_contra c
      exact hg c h2
    refine hu (funext fun i => ?_)
    induction i using Fin.addCases with
    | left i => exact congrFun h1 i
    | right j => exact congrFun hw j
  have hfib : localDegree S₀ hS₀p = localDegree (fiberSlice g 0) hg := by
    rw [← localDegree_prependId (fiberSlice g 0) hg d]
    refine localDegree_reindex (finCongr (Nat.add_comm d k)) _ _ _ _ fun v i => ?_
    rw [prependId_apply]
    induction i using Fin.addCases with
    | left i =>
      rw [dite_eq_left (show (finCongr (Nat.add_comm d k) (Fin.castAdd k i)).val < d from i.isLt)]
      exact Fin.append_left _ _ i
    | right j =>
      rw [dite_eq_right (show ¬ (finCongr (Nat.add_comm d k) (Fin.natAdd d j)).val < d from
        by simp)]
      refine (Fin.append_right _ _ j).trans ?_
      exact congrArg₂ (fun a b => fiberSlice g 0 a b)
        (funext fun j' => congrArg v (Fin.ext (show d + j'.val = j'.val + d from
          Nat.add_comm _ _)))
        (Fin.ext (show j.val = d + j.val - d by omega))
  have hbase : localDegree A hAp = localDegree τ hτ := by
    set σ : Fin (d + k) ≃ Fin (d + k) :=
      (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin d) (Fin k))).trans
        (finSumFinEquiv.trans (finCongr (Nat.add_comm k d))) with hσ
    have hσl : ∀ i : Fin d, (σ (Fin.castAdd k i)).val = k + i.val := by
      intro i
      simp [hσ, Nat.add_comm]
    have hσr : ∀ j : Fin k, (σ (Fin.natAdd d j)).val = j.val := by
      intro j
      simp [hσ]
    rw [← localDegree_prependId τ hτ k]
    refine localDegree_reindex σ _ _ _ _ fun v i => ?_
    rw [prependId_apply]
    induction i using Fin.addCases with
    | left i =>
      rw [dite_eq_right (show ¬ (σ (Fin.castAdd k i)).val < k by rw [hσl]; omega)]
      refine (Fin.append_left _ _ i).trans ?_
      refine congrArg₂ (fun a b => τ a b) (funext fun i' => congrArg v ?_)
        (Fin.ext (show i.val = (σ (Fin.castAdd k i)).val - k by rw [hσl]; omega))
      refine σ.eq_symm_apply.mpr (Fin.ext ?_)
      rw [hσl]
      exact Nat.add_comm _ _
    | right j =>
      rw [dite_eq_left (show (σ (Fin.natAdd d j)).val < k by rw [hσr]; exact j.isLt)]
      refine (Fin.append_right _ _ j).trans ?_
      change v (Fin.natAdd d j) = v (σ.symm (σ (Fin.natAdd d j)))
      rw [σ.symm_apply_apply]
  rw [← hfib, ← hbase, ← hhom, ← localDegree_comp A S hAp hSp]
  congr 1

structure IsPunctureGermOn {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (r : ℝ) : Prop where
  pos : 0 < r
  continuousOn : ContinuousOn f (Metric.closedBall 0 r)
  eq_zero_iff : ∀ v, ‖v‖ ≤ r → (f v = 0 ↔ v = 0)

def IsPunctureGerm {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) : Prop := ∃ r, IsPunctureGermOn f r

theorem IsPunctureGermOn.mono {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {r s : ℝ}
    (h : IsPunctureGermOn f r) (hs : 0 < s) (hsr : s ≤ r) : IsPunctureGermOn f s :=
  ⟨hs, h.continuousOn.mono (Metric.closedBall_subset_closedBall hsr),
    fun v hv => h.eq_zero_iff v (hv.trans hsr)⟩

def germMap {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {r : ℝ} (h : IsPunctureGermOn f r) :
    C(Fin n → ℝ, Fin n → ℝ) :=
  ⟨fun v => f (ballRetraction n r h.pos v), h.continuousOn.comp_continuous
    (ballRetraction n r h.pos).continuous fun v => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_ballRetraction_le h.pos v⟩

theorem punctureMap_germMap {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {r : ℝ}
    (h : IsPunctureGermOn f r) : PunctureMap (germMap h) := fun v hv e =>
  punctureMap_ballRetraction n r h.pos hv
    ((h.eq_zero_iff _ (norm_ballRetraction_le h.pos v)).mp e)

open scoped Classical in
def germDegree {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) : ℤ :=
  if h : IsPunctureGerm f then
    localDegree (germMap h.choose_spec) (punctureMap_germMap h.choose_spec)
  else 0

theorem germMap_apply_of_le {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {r : ℝ}
    (h : IsPunctureGermOn f r) {v : Fin n → ℝ} (hv : ‖v‖ ≤ r) : germMap h v = f v :=
  congrArg f (ballRetraction_of_norm_le h.pos hv)

theorem germDegree_eq_localDegree_germMap {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {r : ℝ}
    (h : IsPunctureGermOn f r) :
    germDegree f = localDegree (germMap h) (punctureMap_germMap h) := by
  have e : IsPunctureGerm f := ⟨r, h⟩
  rw [germDegree, dite_eq_left e]
  refine localDegree_eq_of_eqOn_closedBall _ _ (lt_min e.choose_spec.pos h.pos) fun v hv => ?_
  rw [germMap_apply_of_le _ (hv.trans (min_le_left _ _)),
    germMap_apply_of_le _ (hv.trans (min_le_right _ _))]

theorem germDegree_eq_localDegree {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (g : C(Fin n → ℝ, Fin n → ℝ)) (hg : PunctureMap g) (h : f =ᶠ[𝓝 0] g)
    (hf : IsPunctureGerm f) : germDegree f = localDegree g hg := by
  obtain ⟨r, hr⟩ := hf
  obtain ⟨ε, hε, he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  have hs : 0 < min r ε := lt_min hr.pos hε
  rw [germDegree_eq_localDegree_germMap (hr.mono hs (min_le_left _ _))]
  refine localDegree_eq_of_eqOn_closedBall _ _ hs fun v hv => ?_
  rw [germMap_apply_of_le _ hv]
  exact he (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hv.trans (min_le_right _ _))

theorem IsPunctureGerm.congr {n : ℕ} {f g : (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsPunctureGerm f)
    (h : f =ᶠ[𝓝 0] g) : IsPunctureGerm g := by
  obtain ⟨r, hr⟩ := hf
  obtain ⟨ε, hε, he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  have hs : 0 < min r ε := lt_min hr.pos hε
  have key (v : Fin n → ℝ) (hv : v ∈ Metric.closedBall (0 : Fin n → ℝ) (min r ε)) : f v = g v :=
    he (Metric.closedBall_subset_closedBall (min_le_right _ _) hv)
  refine ⟨min r ε, hs, (hr.mono hs (min_le_left _ _)).continuousOn.congr
    fun v hv => (key v hv).symm, fun v hv => ?_⟩
  rw [← key v (by rwa [Metric.mem_closedBall, dist_zero_right])]
  exact hr.eq_zero_iff v (hv.trans (min_le_left _ _))

theorem germDegree_congr {n : ℕ} {f g : (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsPunctureGerm f)
    (h : f =ᶠ[𝓝 0] g) : germDegree f = germDegree g := by
  obtain ⟨s, hs⟩ := hf.congr h
  rw [germDegree_eq_localDegree_germMap hs]
  refine germDegree_eq_localDegree _ _ (h.trans ?_) hf
  refine Metric.nhds_basis_closedBall.eventually_iff.mpr ⟨s, hs.pos, fun v hv => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  exact (germMap_apply_of_le hs hv).symm

theorem germMap_eventuallyEq {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {r : ℝ}
    (h : IsPunctureGermOn f r) : f =ᶠ[𝓝 0] germMap h := by
  refine Metric.nhds_basis_closedBall.eventually_iff.mpr ⟨r, h.pos, fun v hv => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  exact (germMap_apply_of_le h hv).symm

theorem IsPunctureGerm.apply_zero {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsPunctureGerm f) : f 0 = 0 := by
  obtain ⟨r, hr⟩ := hf
  exact (hr.eq_zero_iff 0 (by simpa using hr.pos.le)).mpr rfl

theorem IsPunctureGerm.tendsto {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsPunctureGerm f) : Tendsto f (𝓝 0) (𝓝 0) := by
  obtain ⟨r, hr⟩ := hf
  have h : ContinuousAt f 0 := hr.continuousOn.continuousAt (Metric.closedBall_mem_nhds 0 hr.pos)
  have e := h.tendsto
  rwa [IsPunctureGerm.apply_zero ⟨r, hr⟩] at e

theorem isPunctureGerm_comp {n : ℕ} {f g : (Fin n → ℝ) → (Fin n → ℝ)} (hg : IsPunctureGerm g)
    (hf : IsPunctureGerm f) : IsPunctureGerm (g ∘ f) ∧
      germDegree (g ∘ f) = germDegree g * germDegree f := by
  obtain ⟨s, hs⟩ := hg
  obtain ⟨r, hr⟩ := hf
  have hev : ∀ᶠ v in 𝓝 (0 : Fin n → ℝ), ‖f v‖ ≤ s := by
    have h := (IsPunctureGerm.tendsto ⟨r, hr⟩).eventually (Metric.closedBall_mem_nhds 0 hs.pos)
    simpa only [Metric.mem_closedBall, dist_zero_right] using h
  obtain ⟨ε, hε, he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hev
  have ht : 0 < min r ε := lt_min hr.pos hε
  have hbound (v : Fin n → ℝ) (hv : ‖v‖ ≤ min r ε) : ‖f v‖ ≤ s :=
    he (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hv.trans (min_le_right _ _))
  have hc : IsPunctureGermOn (g ∘ f) (min r ε) := by
    refine ⟨ht, hs.continuousOn.comp (hr.mono ht (min_le_left _ _)).continuousOn fun v hv => ?_,
      fun v hv => ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
      exact hbound v hv
    · exact (hs.eq_zero_iff _ (hbound v hv)).trans (hr.eq_zero_iff v (hv.trans (min_le_left _ _)))
  refine ⟨⟨_, hc⟩, ?_⟩
  rw [germDegree_eq_localDegree_germMap hs,
    germDegree_eq_localDegree_germMap (hr.mono ht (min_le_left _ _)),
    ← localDegree_comp]
  refine germDegree_eq_localDegree _ _ ?_ ⟨_, hc⟩
  refine Metric.nhds_basis_closedBall.eventually_iff.mpr ⟨min r ε, ht, fun v hv => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  change g (f v) = germMap hs (germMap (hr.mono ht (min_le_left _ _)) v)
  rw [germMap_apply_of_le _ hv, germMap_apply_of_le hs (hbound v hv)]

theorem isPunctureGerm_id (n : ℕ) : IsPunctureGerm (id : (Fin n → ℝ) → (Fin n → ℝ)) :=
  ⟨1, one_pos, continuousOn_id, fun _ _ => Iff.rfl⟩

theorem germDegree_id (n : ℕ) : germDegree (id : (Fin n → ℝ) → (Fin n → ℝ)) = 1 := by
  exact (germDegree_eq_localDegree (ContinuousMap.id _) (punctureMap_id n)
    (.of_forall fun _ => rfl) (isPunctureGerm_id n)).trans (localDegree_id n)

theorem isPunctureGerm_openPartialHomeomorph {n : ℕ}
    (e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)) (h0 : 0 ∈ e.source) (he : e 0 = 0) :
    IsPunctureGerm e := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds h0)
  refine ⟨r, hr, e.continuousOn.mono hsub, fun v hv => ?_⟩
  have hv' : v ∈ e.source := hsub (by rwa [Metric.mem_closedBall, dist_zero_right])
  refine ⟨fun h => e.injOn hv' h0 (h.trans he.symm), ?_⟩
  rintro rfl
  exact he

theorem germDegree_mul_self {n : ℕ} (e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))
    (h0 : 0 ∈ e.source) (he : e 0 = 0) : germDegree e * germDegree e = 1 := by
  have h0' : (0 : Fin n → ℝ) ∈ e.symm.source := he ▸ e.map_source h0
  have he' : e.symm 0 = 0 := by
    conv_lhs => rw [← he]
    exact e.left_inv h0
  have hf := isPunctureGerm_openPartialHomeomorph e h0 he
  have hg := isPunctureGerm_openPartialHomeomorph e.symm h0' he'
  have hid : (e.symm ∘ e) =ᶠ[𝓝 0] id := e.eventually_left_inverse h0
  have h := (isPunctureGerm_comp hg hf).2
  rw [germDegree_congr (isPunctureGerm_comp hg hf).1 hid, germDegree_id] at h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h.symm with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> rfl

end Novikov
