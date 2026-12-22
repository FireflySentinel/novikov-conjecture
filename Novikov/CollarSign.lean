module

public import Novikov.CollaredBoundaryClass
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

@[expose] public section

namespace Novikov

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Set Module
open scoped Topology
open OAI.Topology.SingularHomology OAI.AlgebraicGeometry.CycleClass.Geometric

theorem prismOperator_natural {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {f g : C(X, Y)} {f' g' : C(X', Y')}
    (T : ContinuousMap.Homotopy f g) (T' : ContinuousMap.Homotopy f' g') (α : C(X, X'))
    (β : C(Y, Y')) (h : ∀ t x, β (T (t, x)) = T' (t, α x)) (n : ℕ) (c : Chains ℤ X n) :
    Chains.push ℤ β (n+1) (prismOperator T n c) =
      prismOperator T' n (Chains.push ℤ α n c) := by
  have key : (Chains.push ℤ β (n+1)).comp (prismOperator T n) =
      (prismOperator T' n).comp (Chains.push ℤ α n) := by
    refine Chains.hom_ext fun w => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Chains.push_generator]
    change Chains.push ℤ β (n+1) ((Prism.realization T).evaluate _ (Chains.generator w)) =
      (Prism.realization T').evaluate _ (Chains.generator (α.comp w))
    rw [CosemisimplicialSpace.Realization.evaluate_generator,
      CosemisimplicialSpace.Realization.evaluate_generator, push_comp]
    have e : β.comp ((Prism.realization T).act w) = (Prism.realization T').act (α.comp w) :=
      ContinuousMap.ext fun p => h p.1 (w p.2)
    rw [e]
  exact DFunLike.congr_fun key c

theorem prismOperator_boundary_mem {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (T : ContinuousMap.Homotopy f g) (V : Set X) (R : Set Y)
    (hf : ∀ x, f x ∈ R) (hg : ∀ x, g x ∈ R)
    (hT : ∀ (t : unitInterval) (x : X), x ∈ V → T (t, x) ∈ R) (n : ℕ) (z : Chains ℤ X n)
    (hz : (Chains.supportedComplex ℤ V).projection.f n z ∈ (Relative.complex ℤ V).cycles n) :
    Chains.boundary ℤ n (prismOperator T n z) ∈ Chains.supportedIn ℤ R n := by
  have hpush (q : C(X, Y)) (hq : ∀ x, q x ∈ R) (m : ℕ) (c : Chains ℤ X m) :
      Chains.push ℤ q m c ∈ Chains.supportedIn ℤ R m :=
    Chains.push_supportedIn ℤ q (A := univ) (fun x _ => hq x) m (Chains.mem_supportedIn_univ c)
  cases n with
  | zero =>
    rw [prismHomotopy_boundary_cycle T 0 z (Complex.mem_cycles_zero _ _)]
    exact Submodule.sub_mem _ (hpush f hf 0 z) (hpush g hg 0 z)
  | succ n =>
    have h := eq_sub_of_add_eq (prismHomotopy_boundary T n z)
    rw [h]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (hpush f hf _ z) (hpush g hg _ z))
      (prismHomotopy_supportedIn T V R hT n _
        ((Chains.supportedComplex ℤ V).projection_mem_cycles.mp hz))

theorem exists_relative_chain {X : Type} [TopologicalSpace X] (U : Set X) (n : ℕ)
    (β : Relative.Homology ℤ U n) :
    ∃ (z : Chains ℤ X n) (h : (Chains.supportedComplex ℤ U).projection.f n z ∈
        (Relative.complex ℤ U).cycles n),
      (Relative.complex ℤ U).cycleClass ((Chains.supportedComplex ℤ U).projection.f n z) h = β := by
  obtain ⟨q, hq, hqβ⟩ := (Relative.complex ℤ U).exists_representative n β
  obtain ⟨z, rfl⟩ := (Chains.supportedComplex ℤ U).shortExact.surjective n q
  exact ⟨z, hq, hqβ⟩

def localStandardClass (n : ℕ) : Relative.Homology ℤ ({0}ᶜ : Set (Fin n → ℝ)) n :=
  (RealLocalHomology.Cycles.topEquiv n).symm 1

def modelChain (n : ℕ) : Chains ℤ (Fin n → ℝ) n :=
  (exists_relative_chain _ n (localStandardClass n)).choose

theorem modelChain_cycle (n : ℕ) :
    (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f n (modelChain n) ∈
      (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycles n :=
  (exists_relative_chain _ n (localStandardClass n)).choose_spec.choose

theorem modelChain_class (n : ℕ) :
    (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass
      ((Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f n (modelChain n))
      (modelChain_cycle n) = localStandardClass n :=
  (exists_relative_chain _ n (localStandardClass n)).choose_spec.choose_spec

theorem modelChain_smul_cycle (n : ℕ) (k : ℤ) :
    (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f n (k • modelChain n) ∈
      (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycles n :=
  (congrArg (· ∈ (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycles n)
    (map_zsmul _ k (modelChain n))).mpr (Submodule.smul_mem _ k (modelChain_cycle n))

def modelLevel (n : ℕ) (s : ℝ) : C(Fin n → ℝ, Fin (n+1) → ℝ) :=
  ⟨fun u => Fin.cons s u, Continuous.finCons continuous_const continuous_id⟩

def modelHomotopy (n : ℕ) :
    ContinuousMap.Homotopy (modelLevel n (-(1/4))) (modelLevel n (1/4)) where
  toFun p := Fin.cons ((p.1 : ℝ) / 2 - 1/4) p.2
  continuous_toFun := Continuous.finCons
    (((continuous_subtype_val.comp continuous_fst).div_const 2).sub continuous_const) continuous_snd
  map_zero_left u := by
    change (Fin.cons (((0 : unitInterval) : ℝ) / 2 - 1/4) u : Fin (n+1) → ℝ) =
      Fin.cons (-(1/4)) u
    rw [show ((0 : unitInterval) : ℝ) / 2 - 1/4 = -(1/4) by norm_num]
  map_one_left u := by
    change (Fin.cons (((1 : unitInterval) : ℝ) / 2 - 1/4) u : Fin (n+1) → ℝ) = Fin.cons (1/4) u
    rw [show ((1 : unitInterval) : ℝ) / 2 - 1/4 = 1/4 by norm_num]

theorem modelLevel_ne_zero (n : ℕ) {s : ℝ} (hs : s ≠ 0) (u : Fin n → ℝ) :
    modelLevel n s u ∈ ({0}ᶜ : Set (Fin (n+1) → ℝ)) :=
  fun e => hs (congrFun (e : (Fin.cons s u : Fin (n+1) → ℝ) = 0) 0)

theorem modelHomotopy_ne_zero (n : ℕ) (t : unitInterval) (u : Fin n → ℝ)
    (hu : u ∈ ({0}ᶜ : Set (Fin n → ℝ))) :
    modelHomotopy n (t, u) ∈ ({0}ᶜ : Set (Fin (n+1) → ℝ)) := by
  intro e
  have e' : (Fin.cons ((t : ℝ) / 2 - 1/4) u : Fin (n+1) → ℝ) = 0 := e
  exact hu (funext fun i => congrFun e' i.succ)

theorem modelPrism_boundary_mem (n : ℕ) :
    Chains.boundary ℤ n (prismOperator (modelHomotopy n) n (modelChain n)) ∈
      Chains.supportedIn ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ)) n :=
  prismOperator_boundary_mem (modelHomotopy n) {0}ᶜ {0}ᶜ
    (modelLevel_ne_zero n (by norm_num)) (modelLevel_ne_zero n (by norm_num))
    (modelHomotopy_ne_zero n) n (modelChain n) (modelChain_cycle n)

def modelClass (n : ℕ) : Relative.Homology ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ)) (n+1) :=
  ManifoldCollar.integralRelativeChainClass (W := TopCat.of (Fin (n+1) → ℝ))
    (prismOperator (modelHomotopy n) n (modelChain n)) {0}ᶜ (modelPrism_boundary_mem n)

def collarSign (n : ℕ) : ℤ := RealLocalHomology.Cycles.topEquiv (n+1) (modelClass n)

theorem modelClass_eq (n : ℕ) : modelClass n = collarSign n • localStandardClass (n+1) := by
  refine (RealLocalHomology.Cycles.topEquiv (n+1)).injective ?_
  rw [map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rfl

theorem mapsTo_compl_point {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (hf : Function.Injective f) (x : X) : MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) :=
  fun _ hy e => hy (hf e)

theorem eventually_supportedIn_compl_image_closedBall {X Y : Type} [TopologicalSpace X]
    [T2Space X] [PseudoMetricSpace Y] (φ : C(Y, X)) (y0 : Y) (n : ℕ) (v : Chains ℤ X n)
    (hv : v ∈ Chains.supportedIn ℤ ({φ y0}ᶜ : Set X) n) :
    ∀ᶠ r in 𝓝 (0 : ℝ), v ∈ Chains.supportedIn ℤ ((φ '' Metric.closedBall y0 r)ᶜ : Set X) n := by
  have h : ∀ g ∈ (v : SingularSimplex X n →₀ ℤ).support,
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t, g t ∉ φ '' Metric.closedBall y0 r := by
    intro g hg
    have hg' : ∀ t, g t ∈ ({φ y0}ᶜ : Set X) := (Finsupp.mem_supported ℤ _).mp hv hg
    have hc : IsClosed (φ ⁻¹' range g) := (isCompact_range g.continuous).isClosed.preimage φ.continuous
    have hy : y0 ∈ (φ ⁻¹' range g)ᶜ := fun ⟨t, ht⟩ => hg' t ht
    obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hc.isOpen_compl.mem_nhds hy)
    filter_upwards [Iio_mem_nhds hρ] with r hr t ⟨y, hy, hyt⟩
    exact hball (Metric.closedBall_subset_closedBall (le_of_lt hr) hy) ⟨t, hyt.symm⟩
  rw [← Finset.eventually_all] at h
  filter_upwards [h] with r hr
  exact (Finsupp.mem_supported ℤ _).mpr fun g hg t => hr g hg t

theorem relative_homologyMap_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (T : ContinuousMap.Homotopy f g) (U : Set X) (V : Set Y)
    (hf : MapsTo f U V) (hg : MapsTo g U V) (hT : ∀ (t : unitInterval) (x : X), x ∈ U → T (t, x) ∈ V)
    (n : ℕ) (b : Relative.Homology ℤ U n) :
    (Relative.inducedMap ℤ U V f hf).homologyMap n b =
      (Relative.inducedMap ℤ U V g hg).homologyMap n b := by
  obtain ⟨z, hz, rfl⟩ := exists_relative_chain U n b
  have hF : (Chains.supportedComplex ℤ V).projection.f n (Chains.push ℤ f n z) ∈
      (Relative.complex ℤ V).cycles n := (Relative.inducedMap ℤ U V f hf).maps_cycles hz
  have hG : (Chains.supportedComplex ℤ V).projection.f n (Chains.push ℤ g n z) ∈
      (Relative.complex ℤ V).cycles n := (Relative.inducedMap ℤ U V g hg).maps_cycles hz
  have eF : (Relative.inducedMap ℤ U V f hf).homologyMap n
      ((Relative.complex ℤ U).cycleClass ((Chains.supportedComplex ℤ U).projection.f n z) hz) =
      (Relative.complex ℤ V).cycleClass _ hF := ChainMap.homologyMap_cycleClass _ _
  have eG : (Relative.inducedMap ℤ U V g hg).homologyMap n
      ((Relative.complex ℤ U).cycleClass ((Chains.supportedComplex ℤ U).projection.f n z) hz) =
      (Relative.complex ℤ V).cycleClass _ hG := ChainMap.homologyMap_cycleClass _ _
  rw [eF, eG]
  refine sub_eq_zero.mp ?_
  have hd : (Chains.supportedComplex ℤ V).projection.f n
      (Chains.push ℤ f n z - Chains.push ℤ g n z) ∈ (Relative.complex ℤ V).cycles n :=
    (congrArg (· ∈ (Relative.complex ℤ V).cycles n) (map_sub _ _ _)).mpr
      (Submodule.sub_mem _ hF hG)
  change (Relative.complex ℤ V).cycleClass
    ((Chains.supportedComplex ℤ V).projection.f n
      (Chains.push ℤ f n z - Chains.push ℤ g n z)) hd = 0
  cases n with
  | zero =>
    refine relative_cycleClass_eq_zero_of_decomposition V 0 _ hd (prismOperator T 0 z) 0
      (Submodule.zero_mem _) ?_
    rw [add_zero, prismHomotopy_boundary_cycle T 0 z (Complex.mem_cycles_zero _ _)]
  | succ n =>
    refine relative_cycleClass_eq_zero_of_decomposition V (n+1) _ hd (prismOperator T (n+1) z)
      (prismOperator T n (Chains.boundary ℤ n z))
      (prismHomotopy_supportedIn T U V hT n _
        ((Chains.supportedComplex ℤ U).projection_mem_cycles.mp hz)) ?_
    exact (prismHomotopy_boundary T n z).symm

def halfCoordinates {X : Type} [TopologicalSpace X] {n : ℕ}
    (f : C(NNReal × (Fin n → ℝ), X)) : C(Fin (n+1) → ℝ, X) :=
  ⟨fun y => f (Real.toNNReal (y 0 + 1/4), Fin.tail y),
    f.continuous.comp ((continuous_real_toNNReal.comp
      ((continuous_apply 0).add continuous_const)).prodMk
        (continuous_pi fun i => continuous_apply i.succ))⟩

theorem halfCoordinates_mapsTo {X : Type} [TopologicalSpace X] {n : ℕ}
    (f : C(NNReal × (Fin n → ℝ), X)) (hf : Function.Injective f) :
    MapsTo (halfCoordinates f) ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({f (1/4, 0)}ᶜ : Set X) := by
  intro y hy e
  apply hy
  have he := hf (show f (Real.toNNReal (y 0 + 1/4), Fin.tail y) = f (1/4, 0) from e)
  have h1 : Fin.tail y = 0 := congrArg Prod.snd he
  have h2 : ((Real.toNNReal (y 0 + 1/4) : NNReal) : ℝ) = 1/4 :=
    (congrArg (fun p : NNReal × (Fin n → ℝ) => (p.1 : ℝ)) he).trans (by norm_num)
  have h3 : y 0 = 0 := by
    rw [Real.coe_toNNReal'] at h2
    rcases le_total (y 0 + 1/4) 0 with h | h
    · rw [max_eq_right h] at h2
      norm_num at h2
    · rw [max_eq_left h] at h2
      linarith
  refine Set.mem_singleton_iff.mpr (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => exact h3
  | succ i => exact congrFun h1 i

theorem notMem_of_halfSpace {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    (f : C(NNReal × (Fin n → ℝ), X)) (hfA : ∀ t u, f (t, u) ∈ A → t = 0) :
    f (1/4, 0) ∉ A := fun h => by
  have h0 := hfA _ _ h
  norm_num at h0

theorem isOpenEmbedding_boundary_of_halfSpace {X : Type} [TopologicalSpace X] {A : Set X}
    {n : ℕ} (f : C(NNReal × (Fin n → ℝ), X)) (hf : Topology.IsOpenEmbedding f)
    (σ : C(Fin n → ℝ, A)) (hσ : ∀ u, (σ u).1 = f (0, u))
    (hfA : ∀ t u, f (t, u) ∈ A → t = 0) : Topology.IsOpenEmbedding σ := by
  have h : Topology.IsEmbedding σ := by
    refine Topology.IsEmbedding.of_comp σ.continuous continuous_subtype_val ?_
    rw [show Subtype.val ∘ σ = f ∘ fun u => (0, u) from funext hσ]
    exact hf.isEmbedding.comp (isEmbedding_prodMkRight 0)
  refine ⟨h, ?_⟩
  have e : range σ = Subtype.val ⁻¹' range f := by
    ext b
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, (hσ u).symm⟩
    · rintro ⟨⟨t, u⟩, htu⟩
      have ht : t = 0 := hfA t u (by rw [htu]; exact b.2)
      refine ⟨u, Subtype.ext ?_⟩
      rw [hσ, ← ht]
      exact htu
  rw [e]
  exact hf.isOpen_range.preimage continuous_subtype_val

theorem exists_decomposition_of_halfSpace {W : Type} [TopologicalSpace W] [T2Space W] {n : ℕ}
    (f : C(NNReal × (Fin n → ℝ), W)) (hf : Topology.IsOpenEmbedding f) (r : ℝ)
    (d : Chains ℤ W (n+1))
    (hd : Chains.boundary ℤ n d ∈ Chains.supportedIn ℤ
      ((f '' (Iic (1/3) ×ˢ Metric.closedBall 0 r))ᶜ : Set W) n) :
    ∃ e : Chains ℤ W (n+2), d - Chains.boundary ℤ (n+1) e ∈ Chains.supportedIn ℤ
      ((f '' (Iic (1/3) ×ˢ Metric.closedBall 0 r))ᶜ : Set W) (n+1) := by
  let C' : Set (NNReal × (Fin n → ℝ)) := Iic (1/3) ×ˢ Metric.closedBall 0 r
  have hC' : IsCompact C' := by
    refine IsCompact.prod ?_ (isCompact_closedBall _ _)
    rw [← Icc_bot]
    exact isCompact_Icc
  have hC : IsClosed (f '' C') := (hC'.image f.continuous).isClosed
  let V : Set (NNReal × (Fin n → ℝ)) := C'ᶜ
  have hshift (s : NNReal) (p : NNReal × (Fin n → ℝ)) (hp : p ∈ V) : (p.1 + s, p.2) ∈ V :=
    fun h => hp ⟨le_trans (le_self_add (a := p.1) (b := s)) h.1, h.2⟩
  have hone (p : NNReal × (Fin n → ℝ)) : (p.1 + 1, p.2) ∈ V := fun h => by
    have h1 : p.1 + 1 ≤ 1/3 := h.1
    have h2 : (1 : NNReal) ≤ 1/3 := le_trans (le_add_self) h1
    have h3 : (1 : ℝ) ≤ 1/3 := by exact_mod_cast h2
    norm_num at h3
  let i : C(V, NNReal × (Fin n → ℝ)) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(NNReal × (Fin n → ℝ), V) :=
    ⟨fun p => ⟨(p.1 + 1, p.2), hone p⟩,
      ((continuous_fst.add continuous_const).prodMk continuous_snd).subtype_mk _⟩
  have hs : Continuous fun s : unitInterval => Real.toNNReal (1 - (s : ℝ)) :=
    continuous_real_toNNReal.comp (continuous_const.sub continuous_subtype_val)
  have hu : (g.comp i).Homotopic (ContinuousMap.id V) := by
    refine ⟨{ toFun := fun q => ⟨(q.2.1.1 + Real.toNNReal (1 - (q.1 : ℝ)), q.2.1.2),
                hshift _ _ q.2.2⟩
              continuous_toFun := ?_
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_ }⟩
    · have hx : Continuous fun q : unitInterval × V => q.2.1 :=
        continuous_subtype_val.comp continuous_snd
      exact (((continuous_fst.comp hx).add (hs.comp continuous_fst)).prodMk
        (continuous_snd.comp hx)).subtype_mk _
    · refine Subtype.ext (Prod.ext ?_ rfl)
      change x.1.1 + Real.toNNReal (1 - 0) = x.1.1 + 1
      rw [sub_zero, Real.toNNReal_one]
    · refine Subtype.ext (Prod.ext ?_ rfl)
      change x.1.1 + Real.toNNReal (1 - 1) = x.1.1
      rw [sub_self, Real.toNNReal_zero, add_zero]
  have hv : (i.comp g).Homotopic (ContinuousMap.id (NNReal × (Fin n → ℝ))) := by
    refine ⟨{ toFun := fun q => (q.2.1 + Real.toNNReal (1 - (q.1 : ℝ)), q.2.2)
              continuous_toFun := ((continuous_fst.comp continuous_snd).add
                (hs.comp continuous_fst)).prodMk (continuous_snd.comp continuous_snd)
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_ }⟩
    · refine Prod.ext ?_ rfl
      change x.1 + Real.toNNReal (1 - 0) = x.1 + 1
      rw [sub_zero, Real.toNNReal_one]
    · refine Prod.ext ?_ rfl
      change x.1 + Real.toNNReal (1 - 1) = x.1
      rw [sub_self, Real.toNNReal_zero, add_zero]
  have hi := Homology.quasiIso_of_homotopy_inverse ℤ i g hu hv
  have hmaps : MapsTo i (univ : Set V) V := fun x _ => x.2
  let ρ : C((univ : Set V), V) := Relative.restrictMap (univ : Set V) V i hmaps
  have hρ : (OAI.Topology.SingularHomology.inducedMap ℤ ρ).QuasiIso := by
    refine Homology.quasiIso_of_homotopy_inverse ℤ ρ
      ⟨fun x => ⟨x, mem_univ x⟩, continuous_id.subtype_mk _⟩ ?_ ?_
    · exact ⟨(ContinuousMap.Homotopy.refl _).cast (ContinuousMap.ext fun _ => rfl) rfl⟩
    · exact ⟨(ContinuousMap.Homotopy.refl _).cast (ContinuousMap.ext fun _ => rfl) rfl⟩
  have hq := Relative.quasiIso_of_pair ℤ (univ : Set V) V i hmaps hi hρ
  have hzero (β : Relative.Homology ℤ (univ : Set V) (n+1)) : β = 0 := by
    obtain ⟨z, hz, rfl⟩ := exists_relative_chain _ _ β
    have h0 : (Chains.supportedComplex ℤ (univ : Set V)).projection.f (n+1) z = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Chains.mem_supportedIn_univ z)
    refine (congrArg ((Relative.complex ℤ (univ : Set V)).quotientMap (n+1))
      (Subtype.ext ?_)).trans (map_zero _)
    exact h0
  have hpre : V = f ⁻¹' ((f '' C')ᶜ) := by
    rw [preimage_compl, hf.injective.preimage_image]
  have hcov : range f ∪ (f '' C')ᶜ = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ f '' C'
    · exact Or.inl (image_subset_range _ _ hx)
    · exact Or.inr hx
  have hmf : MapsTo f V ((f '' C')ᶜ) := fun p hp => by
    rw [hpre] at hp
    exact hp
  have hex := relativeExcision_of_preimage f hpre hmf hC.isOpen_compl hf hcov
  have hW (β : Relative.Homology ℤ ((f '' C')ᶜ : Set W) (n+1)) : β = 0 := by
    obtain ⟨γ, rfl⟩ := (hex (n+1)).2 β
    obtain ⟨δ, rfl⟩ := (hq (n+1)).2 γ
    rw [hzero δ, map_zero, map_zero]
  have hc : (Chains.supportedComplex ℤ ((f '' C')ᶜ : Set W)).projection.f (n+1) d ∈
      (Relative.complex ℤ ((f '' C')ᶜ : Set W)).cycles (n+1) :=
    (Chains.supportedComplex ℤ ((f '' C')ᶜ : Set W)).projection_mem_cycles.mpr hd
  exact decomposition_of_relative_cycleClass_eq_zero _ (n+1) d hc (hW _)

theorem integralRelativeChainClass_halfSpace {W : TopCat.{0}} [T2Space W] {A : Set W} {n : ℕ}
    (f : C(NNReal × (Fin n → ℝ), W)) (hf : Topology.IsOpenEmbedding f)
    (σ : C(Fin n → ℝ, A)) (hσ : ∀ u, (σ u).1 = f (0, u))
    (hfA : ∀ t u, f (t, u) ∈ A → t = 0) (hσi : Function.Injective σ)
    (c : Chains ℤ W (n+1)) (m : Chains ℤ A n) (hm : m ∈ (singularComplex ℤ A).cycles n)
    (hc : Chains.boundary ℤ n c = Chains.push ℤ (Chains.inclusion A) n m) (k : ℤ)
    (hk : pointClass n m hm (σ 0) =
      k • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({σ 0}ᶜ : Set A) σ
        (mapsTo_compl_point σ hσi 0)).homologyMap n (localStandardClass n))
    (hx : Chains.boundary ℤ n c ∈ Chains.supportedIn ℤ ({f (1/4, 0)}ᶜ : Set W) n) :
    ManifoldCollar.integralRelativeChainClass c ({f (1/4, 0)}ᶜ : Set W) hx =
      (k * collarSign n) •
        (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({f (1/4, 0)}ᶜ : Set W)
          (halfCoordinates f) (halfCoordinates_mapsTo f hf.injective)).homologyMap (n+1)
            (localStandardClass (n+1)) := by
  let x : W := f (1/4, 0)
  let level (s : NNReal) : C(Fin n → ℝ, W) :=
    ⟨fun u => f (s, u), f.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let T : ContinuousMap.Homotopy (level 0) (level (1/2)) :=
    { toFun := fun p => f (Real.toNNReal ((p.1 : ℝ) / 2), p.2)
      continuous_toFun := f.continuous.comp ((continuous_real_toNNReal.comp
        ((continuous_subtype_val.comp continuous_fst).div_const 2)).prodMk continuous_snd)
      map_zero_left := fun u => by
        change f (Real.toNNReal (0 / 2), u) = f (0, u)
        rw [zero_div, Real.toNNReal_zero]
      map_one_left := fun u => by
        change f (Real.toNNReal (1 / 2), u) = f (1/2, u)
        rw [show Real.toNNReal (1 / 2) = (1/2 : NNReal) by
          rw [Real.toNNReal_div' (by norm_num), Real.toNNReal_one, Real.toNNReal_ofNat]] }
  have hzpush : (Chains.supportedComplex ℤ ({σ 0}ᶜ : Set A)).projection.f n
      (Chains.push ℤ σ n (k • modelChain n)) ∈ (Relative.complex ℤ ({σ 0}ᶜ : Set A)).cycles n :=
    (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({σ 0}ᶜ : Set A) σ
      (mapsTo_compl_point σ hσi 0)).maps_cycles (modelChain_smul_cycle n k)
  have hclass : pointClass n m hm (σ 0) =
      (Relative.complex ℤ ({σ 0}ᶜ : Set A)).cycleClass _ hzpush := by
    have hs : (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _ (modelChain_smul_cycle n k) =
        k • localStandardClass n := by
      rw [← modelChain_class n]
      exact (congrArg ((Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).quotientMap n)
        (Subtype.ext (map_zsmul _ _ _))).trans (map_zsmul _ k _)
    rw [hk, ← map_zsmul, ← hs]
    exact ChainMap.homologyMap_cycleClass _ _
  have hdiff : (Chains.supportedComplex ℤ ({σ 0}ᶜ : Set A)).projection.f n
      (m - Chains.push ℤ σ n (k • modelChain n)) ∈
        (Relative.complex ℤ ({σ 0}ᶜ : Set A)).cycles n := by
    refine (congrArg (· ∈ (Relative.complex ℤ ({σ 0}ᶜ : Set A)).cycles n)
      (map_sub _ _ _)).mpr (Submodule.sub_mem _ ?_ hzpush)
    exact (Chains.supportedComplex ℤ ({σ 0}ᶜ : Set A)).projection.maps_cycles hm
  have h0 : (Relative.complex ℤ ({σ 0}ᶜ : Set A)).cycleClass
      ((Chains.supportedComplex ℤ ({σ 0}ᶜ : Set A)).projection.f n
        (m - Chains.push ℤ σ n (k • modelChain n))) hdiff = 0 := by
    have e : (Relative.complex ℤ ({σ 0}ᶜ : Set A)).cycleClass
        ((Chains.supportedComplex ℤ ({σ 0}ᶜ : Set A)).projection.f n
          (m - Chains.push ℤ σ n (k • modelChain n))) hdiff =
        pointClass n m hm (σ 0) -
          (Relative.complex ℤ ({σ 0}ᶜ : Set A)).cycleClass _ hzpush := by
      unfold pointClass
      erw [ChainMap.homologyMap_cycleClass]
      exact (congrArg ((Relative.complex ℤ ({σ 0}ᶜ : Set A)).quotientMap n)
        (Subtype.ext (map_sub _ _ _))).trans (map_sub _ _ _)
    rw [e, hclass, sub_self]
  obtain ⟨w, hw⟩ := decomposition_of_relative_cycleClass_eq_zero _ n _ hdiff h0
  obtain ⟨e, he⟩ : ∃ e, e = m - Chains.push ℤ σ n (k • modelChain n) - Chains.boundary ℤ n w :=
    ⟨_, rfl⟩
  rw [← he] at hw
  have hball : ∀ᶠ r in 𝓝 (0 : ℝ),
      e ∈ Chains.supportedIn ℤ ((σ '' Metric.closedBall 0 r)ᶜ : Set A) n ∧
      ∀ q, n = q + 1 → Chains.boundary ℤ q (k • modelChain (q+1)) ∈
        Chains.supportedIn ℤ ((Metric.closedBall 0 r)ᶜ : Set (Fin (q+1) → ℝ)) q := by
    refine (eventually_supportedIn_compl_image_closedBall σ 0 n e hw).and ?_
    cases n with
    | zero => exact Filter.Eventually.of_forall fun r q hq => absurd hq (by omega)
    | succ n =>
      have hb : Chains.boundary ℤ n (k • modelChain (n+1)) ∈
          Chains.supportedIn ℤ ({ContinuousMap.id (Fin (n+1) → ℝ) 0}ᶜ : Set (Fin (n+1) → ℝ)) n :=
        (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ))).projection_mem_cycles.mp
          (modelChain_smul_cycle (n+1) k)
      filter_upwards [eventually_supportedIn_compl_image_closedBall
        (ContinuousMap.id (Fin (n+1) → ℝ)) 0 n _ hb] with r hr q hq
      obtain rfl : q = n := by omega
      simpa using hr
  obtain ⟨r, ⟨her, hbr⟩, hr⟩ := ((hball.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  let S : Set W := (f '' (Iic (1/3) ×ˢ Metric.closedBall 0 r))ᶜ
  have hxS : S ⊆ ({x}ᶜ : Set W) := fun y hy e' => by
    refine hy ⟨(1/4, 0), ⟨?_, Metric.mem_closedBall_self (le_of_lt hr)⟩, e'.symm⟩
    change (1/4 : NNReal) ≤ 1/3
    rw [← NNReal.coe_le_coe]
    norm_num
  have hlevel (u : Fin n → ℝ) : level (1/2) u ∈ S := by
    rintro ⟨p, hp, hpu⟩
    have h1 : p.1 = 1/2 := congrArg Prod.fst (hf.injective hpu)
    have h2 : p.1 ≤ 1/3 := hp.1
    rw [h1, ← NNReal.coe_le_coe] at h2
    norm_num at h2
  have hAS : MapsTo (Chains.inclusion (X := W) A) ((σ '' Metric.closedBall 0 r)ᶜ : Set A) S := by
    intro b hb hC
    obtain ⟨⟨t, u⟩, hp, htu⟩ := hC
    have htu' : f (t, u) = b.1 := htu
    have ht : t = 0 := hfA t u (by rw [htu']; exact b.2)
    exact hb ⟨u, hp.2, Subtype.ext (by rw [hσ, ← ht]; exact htu')⟩
  have hTS (t : unitInterval) (u : Fin n → ℝ) (hu : u ∈ ((Metric.closedBall 0 r)ᶜ : Set _)) :
      T (t, u) ∈ S := by
    rintro ⟨p, hp, hpu⟩
    have h1 : p.2 = u := congrArg Prod.snd (hf.injective hpu)
    exact hu (h1 ▸ hp.2)
  have hpush (q : C(Fin n → ℝ, W)) (s : ℕ) (v : Chains ℤ (Fin n → ℝ) s) (hq : ∀ u, q u ∈ S) :
      Chains.push ℤ q s v ∈ Chains.supportedIn ℤ S s :=
    Chains.push_supportedIn ℤ q (A := univ) (fun u _ => hq u) s (Chains.mem_supportedIn_univ v)
  let P := prismOperator T n (k • modelChain n)
  have h00 : Chains.push ℤ (level 0) n (k • modelChain n) =
      Chains.push ℤ (Chains.inclusion (X := W) A) n (Chains.push ℤ σ n (k • modelChain n)) := by
    rw [push_comp]
    exact congrArg (fun q => Chains.push ℤ q n (k • modelChain n))
      (ContinuousMap.ext fun u => (hσ u).symm)
  have hinc : Chains.push ℤ (Chains.inclusion (X := W) A) n m =
      Chains.push ℤ (level 0) n (k • modelChain n) +
        Chains.push ℤ (Chains.inclusion (X := W) A) n (Chains.boundary ℤ n w) +
          Chains.push ℤ (Chains.inclusion (X := W) A) n e := by
    rw [h00, ← map_add, ← map_add, he]
    exact congrArg _ (by abel)
  have heS : Chains.push ℤ (Chains.inclusion (X := W) A) n e ∈ Chains.supportedIn ℤ S n :=
    Chains.push_supportedIn ℤ _ hAS n her
  have hd : Chains.boundary ℤ n
      (c - P - Chains.push ℤ (Chains.inclusion (X := W) A) (n+1) w) ∈
        Chains.supportedIn ℤ S n := by
    rw [map_sub, map_sub, ← Chains.push_boundary, hc, hinc]
    have hP : ∃ q ∈ Chains.supportedIn ℤ S n, Chains.boundary ℤ n P =
        Chains.push ℤ (level 0) n (k • modelChain n) + q := by
      have hbq := hbr
      clear hinc heS h00 hdiff h0 he hw hclass hzpush hk
      cases n with
      | zero =>
        refine ⟨-(Chains.push ℤ (level (1/2)) 0 (k • modelChain 0)),
          Submodule.neg_mem _ (hpush _ _ _ hlevel), ?_⟩
        exact (prismHomotopy_boundary_cycle T 0 _ (Complex.mem_cycles_zero _ _)).trans
          (sub_eq_add_neg _ _)
      | succ n =>
        refine ⟨-(Chains.push ℤ (level (1/2)) (n+1) (k • modelChain (n+1))) -
            prismOperator T n (Chains.boundary ℤ n (k • modelChain (n+1))),
          Submodule.sub_mem _ (Submodule.neg_mem _ (hpush _ _ _ hlevel))
            (prismHomotopy_supportedIn T _ S hTS n _ (hbq n rfl)), ?_⟩
        exact (eq_sub_of_add_eq (prismHomotopy_boundary T n (k • modelChain (n+1)))).trans
          (by abel)
    obtain ⟨q, hq, hPq⟩ := hP
    rw [hPq]
    have e' : Chains.push ℤ (level 0) n (k • modelChain n) +
        Chains.push ℤ (Chains.inclusion (X := W) A) n (Chains.boundary ℤ n w) +
          Chains.push ℤ (Chains.inclusion (X := W) A) n e -
        (Chains.push ℤ (level 0) n (k • modelChain n) + q) -
        Chains.push ℤ (Chains.inclusion (X := W) A) n (Chains.boundary ℤ n w) =
        Chains.push ℤ (Chains.inclusion (X := W) A) n e - q := by abel
    rw [e']
    exact Submodule.sub_mem _ heS hq
  obtain ⟨e', he'⟩ := exists_decomposition_of_halfSpace f hf r _ hd
  have hw' : Chains.push ℤ (Chains.inclusion (X := W) A) (n+1) w ∈
      Chains.supportedIn ℤ ({x}ᶜ : Set W) (n+1) := by
    refine Chains.push_supportedIn ℤ _ (A := univ) (fun b _ => ?_) _
      (Chains.mem_supportedIn_univ w)
    intro (h : b.1 = x)
    exact notMem_of_halfSpace f hfA (by rw [← show b.1 = f (1/4, 0) from h]; exact b.2)
  have hPc : (Chains.supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (n+1)
      (Chains.push ℤ (halfCoordinates f) (n+1)
        (prismOperator (modelHomotopy n) n (modelChain n))) ∈
          (Relative.complex ℤ ({x}ᶜ : Set W)).cycles (n+1) :=
    (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({x}ᶜ : Set W) (halfCoordinates f)
      (halfCoordinates_mapsTo f hf.injective)).maps_cycles
        ((Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ))).projection_mem_cycles.mpr
          (modelPrism_boundary_mem n))
  have hPP : P = k • Chains.push ℤ (halfCoordinates f) (n+1)
      (prismOperator (modelHomotopy n) n (modelChain n)) := by
    have hnat := prismOperator_natural (modelHomotopy n) T (ContinuousMap.id (Fin n → ℝ))
      (halfCoordinates f) (fun t u => by
        change f (Real.toNNReal (((t : ℝ) / 2 - 1/4) + 1/4),
          Fin.tail (Fin.cons ((t : ℝ) / 2 - 1/4) u : Fin (n+1) → ℝ)) = f _
        rw [sub_add_cancel, Fin.tail_cons]
        rfl) n (modelChain n)
    rw [push_id] at hnat
    rw [hnat]
    exact map_zsmul (prismOperator T n) k (modelChain n)
  have h2 : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({x}ᶜ : Set W)
      (halfCoordinates f) (halfCoordinates_mapsTo f hf.injective)).homologyMap (n+1) (modelClass n) =
      (Relative.complex ℤ ({x}ᶜ : Set W)).cycleClass _ hPc :=
    ChainMap.homologyMap_cycleClass _ _
  rw [mul_smul, ← map_zsmul, ← modelClass_eq, h2]
  have hcx : (Chains.supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (n+1) c ∈
      (Relative.complex ℤ ({x}ᶜ : Set W)).cycles (n+1) :=
    (Chains.supportedComplex ℤ ({x}ᶜ : Set W)).projection_mem_cycles.mpr hx
  have hPx : (Chains.supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (n+1) P ∈
      (Relative.complex ℤ ({x}ᶜ : Set W)).cycles (n+1) := by
    refine (congrArg (fun v => (Chains.supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (n+1) v ∈
      (Relative.complex ℤ ({x}ᶜ : Set W)).cycles (n+1)) hPP).mpr ?_
    exact (congrArg (· ∈ (Relative.complex ℤ ({x}ᶜ : Set W)).cycles (n+1)) (map_zsmul _ _ _)).mpr
      (Submodule.smul_mem _ k hPc)
  have h3 : (Relative.complex ℤ ({x}ᶜ : Set W)).cycleClass _ hcx =
      (Relative.complex ℤ ({x}ᶜ : Set W)).cycleClass _ hPx := by
    refine sub_eq_zero.mp ?_
    have hdc : (Chains.supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (n+1) (c - P) ∈
        (Relative.complex ℤ ({x}ᶜ : Set W)).cycles (n+1) :=
      (congrArg (· ∈ (Relative.complex ℤ ({x}ᶜ : Set W)).cycles (n+1)) (map_sub _ _ _)).mpr
        (Submodule.sub_mem _ hcx hPx)
    change (Relative.complex ℤ ({x}ᶜ : Set W)).cycleClass
      ((Chains.supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (n+1) (c - P)) hdc = 0
    refine relative_cycleClass_eq_zero_of_decomposition _ (n+1) _ hdc e'
      (Chains.push ℤ (Chains.inclusion (X := W) A) (n+1) w +
        (c - P - Chains.push ℤ (Chains.inclusion (X := W) A) (n+1) w -
          Chains.boundary ℤ (n+1) e'))
      (Submodule.add_mem _ hw' (Finsupp.supported_mono (show
        {g : SingularSimplex W (n+1) | ∀ t, g t ∈ S} ⊆ {g | ∀ t, g t ∈ ({x}ᶜ : Set W)} from
          fun g hg t => hxS (hg t)) he')) (by abel)
  unfold ManifoldCollar.integralRelativeChainClass
  refine h3.trans ((congrArg ((Relative.complex ℤ ({x}ᶜ : Set W)).quotientMap (n+1))
    (Subtype.ext ?_)).trans (map_zsmul _ k (⟨_, hPc⟩ :
      (Relative.complex ℤ ({x}ᶜ : Set W)).cycles (n+1))))
  exact (congrArg ((Chains.supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (n+1)) hPP).trans
    (map_zsmul ((Chains.supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (n+1)) k _)


abbrev BallSpace (n : ℕ) : TopCat.{0} :=
  TopCat.of (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1)

def ballBoundary (n : ℕ) : Set (BallSpace n) :=
  {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1 | ‖x.1‖ = 1}

def sphereToBoundary (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 ≃ₜ ballBoundary n where
  toFun s := ⟨⟨s.1, Metric.sphere_subset_closedBall s.2⟩, mem_sphere_zero_iff_norm.mp s.2⟩
  invFun a := ⟨a.1.1, mem_sphere_zero_iff_norm.mpr a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def ballCarrier (n : ℕ) : Set (BallSpace n) :=
  {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1 | 1/2 ≤ ‖x.1‖}

theorem norm_collar_point {n : ℕ} (a : ballBoundary n) (t : unitInterval) :
    ‖(1 - (t : ℝ)/2) • a.1.1‖ = 1 - (t : ℝ)/2 := by
  have h : 0 ≤ 1 - (t : ℝ)/2 := by
    have := t.2.2
    linarith
  rw [norm_smul, Real.norm_of_nonneg h, show ‖a.1.1‖ = 1 from a.2, mul_one]

def ballChart (n : ℕ) : (ballBoundary n × unitInterval) ≃ₜ ballCarrier n where
  toFun p := ⟨⟨(1 - (p.2 : ℝ)/2) • p.1.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_collar_point]
      have := p.2.2.1
      linarith)⟩, by
    change 1/2 ≤ ‖(1 - (p.2 : ℝ)/2) • p.1.1.1‖
    rw [norm_collar_point]
    have := p.2.2.2
    linarith⟩
  invFun x :=
    (⟨⟨‖x.1.1‖⁻¹ • x.1.1, mem_closedBall_zero_iff.mpr (by
        have h : 1/2 ≤ ‖x.1.1‖ := x.2
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)])⟩, by
      have h : 1/2 ≤ ‖x.1.1‖ := x.2
      change ‖‖x.1.1‖⁻¹ • x.1.1‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]⟩,
    ⟨2 * (1 - ‖x.1.1‖), by
      have h : ‖x.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.1.2
      linarith, by
      have h : 1/2 ≤ ‖x.1.1‖ := x.2
      linarith⟩)
  left_inv p := by
    have h : (1 : ℝ) - (p.2 : ℝ)/2 ≠ 0 := by
      have := p.2.2.2
      linarith
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext ?_)
    · change ‖(1 - (p.2 : ℝ)/2) • p.1.1.1‖⁻¹ • ((1 - (p.2 : ℝ)/2) • p.1.1.1) = p.1.1.1
      rw [norm_collar_point, inv_smul_smul₀ h]
    · change 2 * (1 - ‖(1 - (p.2 : ℝ)/2) • p.1.1.1‖) = (p.2 : ℝ)
      rw [norm_collar_point]
      ring
  right_inv x := by
    have h : 1/2 ≤ ‖x.1.1‖ := x.2
    refine Subtype.ext (Subtype.ext ?_)
    change (1 - 2 * (1 - ‖x.1.1‖) / 2) • (‖x.1.1‖⁻¹ • x.1.1) = x.1.1
    rw [show 1 - 2 * (1 - ‖x.1.1‖) / 2 = ‖x.1.1‖ by ring, smul_inv_smul₀ (by linarith)]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2)).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  continuous_invFun := by
    have hv : Continuous fun x : ballCarrier n => x.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have hn : ∀ x : ballCarrier n, ‖x.1.1‖ ≠ 0 := fun x => by
      have h : 1/2 ≤ ‖x.1.1‖ := x.2
      linarith
    refine Continuous.prodMk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _)
      (Continuous.subtype_mk ?_ _)
    · exact (hv.norm.inv₀ hn).smul hv
    · exact continuous_const.mul (continuous_const.sub hv.norm)

def ballCollar (n : ℕ) : ManifoldCollar (BallSpace n) (ballBoundary n) where
  carrier := ballCarrier n
  closed_carrier := isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
  chart := ballChart n
  zero_apply a := by
    refine Subtype.ext ?_
    change (1 - ((0 : unitInterval) : ℝ)/2) • a.1.1 = a.1.1
    rw [show 1 - ((0 : unitInterval) : ℝ)/2 = 1 by norm_num, one_smul]
  open_initial := by
    have e : (Subtype.val ∘ ballChart n) ''
          {p : ballBoundary n × unitInterval | (p.2 : ℝ) < 1} =
        {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1 | 1/2 < ‖x.1‖} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        change 1/2 < ‖(1 - (p.2 : ℝ)/2) • p.1.1.1‖
        rw [norm_collar_point]
        have h : (p.2 : ℝ) < 1 := hp
        linarith
      · intro hx
        have hx' : 1/2 < ‖x.1‖ := hx
        refine ⟨(ballChart n).symm ⟨x, le_of_lt hx'⟩, ?_, ?_⟩
        · change 2 * (1 - ‖x.1‖) < 1
          linarith
        · exact congrArg Subtype.val ((ballChart n).apply_symm_apply ⟨x, le_of_lt hx'⟩)
    rw [e]
    exact isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)

def ballInteriorMap (n : ℕ) (x : ↥((ballBoundary n)ᶜ)) : Fin (n+1) → ℝ :=
  WithLp.ofLp x.1.1

theorem isOpenEmbedding_ballInteriorMap (n : ℕ) :
    Topology.IsOpenEmbedding (ballInteriorMap n) := by
  have h : Topology.IsEmbedding (ballInteriorMap n) :=
    (PiLp.homeomorph 2 (fun _ : Fin (n+1) => ℝ)).isEmbedding.comp
      (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
  refine ⟨h, ?_⟩
  have e : range (ballInteriorMap n) = {u : Fin (n+1) → ℝ | ‖WithLp.toLp 2 u‖ < 1} := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.1.2) x.2
    · intro hu
      have hu' : ‖WithLp.toLp 2 u‖ < 1 := hu
      exact ⟨⟨⟨WithLp.toLp 2 u, mem_closedBall_zero_iff.mpr hu'.le⟩, ne_of_lt hu'⟩, rfl⟩
  rw [e]
  exact isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 _)) continuous_const

instance nonempty_ballInterior (n : ℕ) : Nonempty ↥((ballBoundary n)ᶜ) :=
  ⟨⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, fun h => by
    have h' : ‖(0 : EuclideanSpace ℝ (Fin (n+1)))‖ = 1 := h
    rw [norm_zero] at h'
    exact zero_ne_one h'⟩⟩

def ballInteriorChart (n : ℕ) :
    OpenPartialHomeomorph ↥((ballBoundary n)ᶜ) (Fin (n+1) → ℝ) :=
  (isOpenEmbedding_ballInteriorMap n).toOpenPartialHomeomorph (ballInteriorMap n)

@[instance_reducible]
def ballInteriorCharted (n : ℕ) : ChartedSpace (Fin (n+1) → ℝ) ↥((ballBoundary n)ᶜ) :=
  (ballInteriorChart n).singletonChartedSpace
    ((isOpenEmbedding_ballInteriorMap n).toOpenPartialHomeomorph_source _)

theorem ballInterior_positivelyOriented (n : ℕ) :
    letI := ballInteriorCharted n
    PositivelyOriented (n+1) ↥((ballBoundary n)ᶜ) := by
  let := ballInteriorCharted n
  have hs : (ballInteriorChart n).source = univ :=
    (isOpenEmbedding_ballInteriorMap n).toOpenPartialHomeomorph_source _
  intro e he e' he' z hz
  rw [(ballInteriorChart n).singletonChartedSpace_mem_atlas_eq hs e he,
    (ballInteriorChart n).singletonChartedSpace_mem_atlas_eq hs e' he'] at hz ⊢
  have h : ⇑((ballInteriorChart n).symm.trans (ballInteriorChart n)) =ᶠ[𝓝 z] id := by
    have ht : z ∈ (ballInteriorChart n).target := hz.1
    filter_upwards [(ballInteriorChart n).open_target.mem_nhds ht] with w hw
    exact (ballInteriorChart n).right_inv hw
  rw [h.fderiv_eq, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
    LinearMap.det_id]
  exact zero_lt_one

def sphereParametrization (n : ℕ) : C(Fin n → ℝ, ballBoundary n) :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  haveI : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let e := stereographic' (E := EuclideanSpace ℝ (Fin (n+1))) n (Classical.choice inferInstance)
  ⟨fun u => sphereToBoundary n (e.symm (WithLp.toLp 2 u)), by
    refine (sphereToBoundary n).continuous.comp ?_
    exact e.continuousOn_symm.comp_continuous (PiLp.continuous_toLp 2 _)
      (fun u => by rw [stereographic'_target]; exact mem_univ _)⟩

theorem isOpenEmbedding_sphereParametrization (n : ℕ) :
    Topology.IsOpenEmbedding (sphereParametrization n) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let e := stereographic' (E := EuclideanSpace ℝ (Fin (n+1))) n (Classical.choice inferInstance)
  have he : Topology.IsOpenEmbedding e.symm :=
    e.symm.isOpenEmbedding (by rw [e.symm_source, stereographic'_target])
  exact ((sphereToBoundary n).isOpenEmbedding.comp he).comp
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.isOpenEmbedding

def halfLineMap (t : NNReal) : unitInterval :=
  ⟨(t : ℝ) / (1 + t), div_nonneg t.coe_nonneg (by have := t.coe_nonneg; linarith),
    (div_le_one (by have := t.coe_nonneg; linarith)).mpr (by linarith)⟩

theorem halfLineMap_lt_one (t : NNReal) : (halfLineMap t : ℝ) < 1 :=
  (div_lt_one (by have := t.coe_nonneg; linarith)).mpr (by linarith)

theorem isOpenEmbedding_halfLineMap : Topology.IsOpenEmbedding halfLineMap := by
  let e : NNReal ≃ₜ {q : unitInterval // (q : ℝ) < 1} :=
    { toFun := fun t => ⟨halfLineMap t, halfLineMap_lt_one t⟩
      invFun := fun q => ⟨(q.1 : ℝ) / (1 - q.1), div_nonneg q.1.2.1 (by
        have := q.2
        linarith)⟩
      left_inv := fun t => by
        refine NNReal.coe_injective ?_
        change ((t : ℝ) / (1 + t)) / (1 - (t : ℝ) / (1 + t)) = t
        have h : (1 : ℝ) + t ≠ 0 := by
          have := t.coe_nonneg
          positivity
        field_simp
        ring
      right_inv := fun q => by
        refine Subtype.ext (Subtype.ext ?_)
        have h : (1 : ℝ) - q.1.1 ≠ 0 := by
          have h' : q.1.1 < 1 := q.2
          linarith
        change (q.1.1 / (1 - q.1.1)) / (1 + q.1.1 / (1 - q.1.1)) = q.1.1
        field_simp
        ring
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
          fun t : NNReal => ne_of_gt (show (0 : ℝ) < 1 + t by positivity)
      continuous_invFun := by
        have hq : Continuous fun q : {q : unitInterval // (q : ℝ) < 1} => (q.1 : ℝ) :=
          continuous_subtype_val.comp continuous_subtype_val
        refine Continuous.subtype_mk (hq.div (continuous_const.sub hq)
          fun q : {q : unitInterval // (q : ℝ) < 1} => sub_ne_zero.mpr (ne_of_gt q.2)) _ }
  have hop : IsOpen {q : unitInterval | (q : ℝ) < 1} :=
    isOpen_lt continuous_subtype_val continuous_const
  exact hop.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

theorem isUnit_collarSign (n : ℕ) : IsUnit (collarSign n) := by
  let := ballInteriorCharted n
  have : CompactSpace (BallSpace n) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
  have hA : IsClosed (ballBoundary n) :=
    isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
  obtain ⟨D, hD⟩ := (ballCollar n).exists_collaredFundamentalCycle hA n
    (ballInterior_positivelyOriented n)
  have hu : D.edge ∈ (singularComplex ℤ (ballBoundary n)).cycles n := by
    cases n with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ m =>
      change Chains.boundary ℤ m D.edge = 0
      apply Chains.injective_push ℤ (Chains.inclusion (ballBoundary (m+1))) Subtype.val_injective m
      rw [map_zero, Chains.push_boundary, ← D.edge_eq]
      exact (singularComplex ℤ (BallSpace (m+1))).d_sq m D.chain
  obtain ⟨σ, hσ⟩ : ∃ σ : C(Fin n → ℝ, ballBoundary n), Topology.IsOpenEmbedding σ :=
    ⟨_, isOpenEmbedding_sphereParametrization n⟩
  obtain ⟨φ, hφ, hφ1, hφ0⟩ : ∃ φ : NNReal → unitInterval, Topology.IsOpenEmbedding φ ∧
      (∀ t, ((φ t : unitInterval) : ℝ) < 1) ∧ φ 0 = 0 :=
    ⟨halfLineMap, isOpenEmbedding_halfLineMap, halfLineMap_lt_one, Subtype.ext
      (show ((0 : NNReal) : ℝ) / (1 + ((0 : NNReal) : ℝ)) = 0 by
        rw [NNReal.coe_zero, zero_div])⟩
  let S : Set (ballBoundary n × unitInterval) := {p | (p.2 : ℝ) < 1}
  have hS : IsOpen S := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hE : Topology.IsOpenEmbedding fun p : S => (ballCollar n).embed p.1 := by
    refine ⟨Topology.IsEmbedding.subtypeVal.comp ((ballCollar n).chart.isEmbedding.comp
      Topology.IsEmbedding.subtypeVal), ?_⟩
    have e : range (fun p : S => (ballCollar n).embed p.1) = (ballCollar n).embed '' S := by
      rw [image_eq_range]
    rw [e]
    exact (ballCollar n).open_initial
  let g : NNReal × (Fin n → ℝ) → S := fun p => ⟨(σ p.2, φ p.1), hφ1 p.1⟩
  have hg : Topology.IsOpenEmbedding g := by
    refine (hS.isOpenEmbedding_subtypeVal.of_comp_iff g).mp ?_
    have e : Subtype.val ∘ g = Prod.map σ φ ∘ Prod.swap := rfl
    rw [e]
    exact (hσ.prodMap hφ).comp (Homeomorph.prodComm _ _).isOpenEmbedding
  let f : C(NNReal × (Fin n → ℝ), BallSpace n) :=
    ⟨fun p => (ballCollar n).embed (g p).1, (hE.comp hg).continuous⟩
  have hf : Topology.IsOpenEmbedding f := hE.comp hg
  have hfσ (u : Fin n → ℝ) : (σ u).1 = f (0, u) := by
    change (σ u).1 = (ballCollar n).embed (σ u, φ 0)
    rw [hφ0]
    exact ((ballCollar n).zero_apply (σ u)).symm
  have hfA (t : NNReal) (u : Fin n → ℝ) (h : f (t, u) ∈ ballBoundary n) : t = 0 := by
    have h' : φ t = 0 := ((ballCollar n).embed_mem_boundary_iff (σ u, φ t)).mp h
    exact hφ.injective (h'.trans hφ0.symm)
  have hσ0 := mapsTo_compl_point σ hσ.injective 0
  have hpre : ({0}ᶜ : Set (Fin n → ℝ)) = σ ⁻¹' ({σ 0}ᶜ : Set (ballBoundary n)) := by
    ext v
    exact ⟨fun hv => hσ0 hv, fun hv e => hv (congrArg σ e)⟩
  have hcov : range σ ∪ ({σ 0}ᶜ : Set (ballBoundary n)) = univ := by
    refine eq_univ_of_forall fun b => ?_
    by_cases hb : b = σ 0
    · exact Or.inl ⟨0, hb.symm⟩
    · exact Or.inr hb
  have hq := relativeExcision_of_preimage σ hpre hσ0 isOpen_compl_singleton hσ hcov
  obtain ⟨y, hy⟩ := (hq n).2 (pointClass n D.edge hu (σ 0))
  let k : ℤ := RealLocalHomology.Cycles.topEquiv n y
  have hyk : y = k • localStandardClass n := by
    refine (RealLocalHomology.Cycles.topEquiv n).injective ?_
    rw [map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hpoint : pointClass n D.edge hu (σ 0) =
      k • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({σ 0}ᶜ : Set (ballBoundary n)) σ
        hσ0).homologyMap n (localStandardClass n) := by
    rw [← hy, hyk, map_zsmul]
  have hx : f (1/4, 0) ∉ ballBoundary n := notMem_of_halfSpace f hfA
  have h1 := integralRelativeChainClass_halfSpace f hf σ hfσ hfA hσ.injective D.chain D.edge hu
    D.edge_eq k hpoint
      (ManifoldCollar.integralRelativeChainClass_cycle D.chain D.edge D.edge_eq _ hx)
  have h2 := (hD _ hx).symm.trans h1
  obtain ⟨e, he⟩ := ManifoldCollar.interiorClass_generator hA n (f (1/4, 0)) hx
  have h3 := congrArg e h2
  rw [he, map_zsmul, smul_eq_mul, mul_comm k, mul_assoc] at h3
  exact IsUnit.of_mul_eq_one _ h3.symm

def orientationSign (p : ℕ) : ℤ := ∏ q ∈ Finset.range p, -collarSign q

theorem orientationSign_succ (p : ℕ) :
    orientationSign (p+1) = orientationSign p * -collarSign p :=
  Finset.prod_range_succ _ _

theorem isUnit_orientationSign (p : ℕ) : IsUnit (orientationSign p) :=
  IsUnit.prod_iff.mpr fun q _ => (isUnit_collarSign q).neg

theorem relativeEquivChains_eq_local (X : TopCat.{0}) (x : X) (n : ℕ)
    (a : LocalHomology.Cycles.localSingularHomology X x n) :
    relativeEquivChains X ({x}ᶜ : Set X) n a =
      RealLocalHomology.Cycles.localEquivRelative X x n a := by
  have h : (relativeChainsIso X ({x}ᶜ : Set X)).hom =
      (RealLocalHomology.Cycles.localChainsIso X x).hom ≫ (integralLocalChainOAI_iso X x).hom := by
    refine (cancel_epi (LocalHomology.Cycles.relativeChainProjection X ({x}ᶜ : Set X))).mp ?_
    rw [relativeChainsIso_projection, ← Category.assoc]
    have h1 : LocalHomology.Cycles.relativeChainProjection X ({x}ᶜ : Set X) ≫
        (RealLocalHomology.Cycles.localChainsIso X x).hom =
          RealLocalHomology.Cycles.coefficientIso.hom.app X ≫
            cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)) := by
      exact cokernel.π_desc _ _ _
    have h2 : cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)) ≫
        (integralLocalChainOAI_iso X x).hom =
          (integralSingularOAI_iso X).hom ≫ oaiIntegralRelativeProjection X ({x}ᶜ : Set X) :=
      integralLocalChainOAI_iso_projection X x
    rw [h1]
    exact (Category.assoc _ _ _).trans
      ((congrArg (RealLocalHomology.Cycles.coefficientIso.hom.app X ≫ ·) h2.symm).trans
        (Category.assoc _ _ _).symm)
  change oaiIntegralHomologyEquiv (Relative.complex ℤ ({x}ᶜ : Set X)) n
      (HomologicalComplex.homologyMap (relativeChainsIso X ({x}ᶜ : Set X)).hom n a) =
    oaiIntegralHomologyEquiv (Relative.complex ℤ ({x}ᶜ : Set X)) n
      (HomologicalComplex.homologyMap (integralLocalChainOAI_iso X x).hom n
        (HomologicalComplex.homologyMap (RealLocalHomology.Cycles.localChainsIso X x).hom n a))
  refine congrArg _ ?_
  rw [h, HomologicalComplex.homologyMap_comp]
  rfl

theorem injectiveLocalHomologyMap_retraction {X Y : TopCat.{0}} (f : X ⟶ Y) (s : Y ⟶ X)
    (hf : Function.Injective f) (hs : Function.Injective s) (hfs : f ≫ s = 𝟙 X) (x : X)
    (h : s (f x) = x) (n : ℕ) :
    LocalChartMaps.Cycles.injectiveLocalHomologyMap f hf x n ≫
      LocalChartMaps.Cycles.injectiveLocalHomologyMap s hs (f x) n ≫
        (LocalChartMaps.Cycles.localPointEqIso h n).hom = 𝟙 _ := by
  rw [← Category.assoc, LocalChartMaps.Cycles.injectiveLocalHomologyMap_comp,
    LocalChartMaps.Cycles.injectiveLocalHomologyMap_pointEq]
  exact (LocalChartMaps.Cycles.relativeSingularHomologyMap_congr (A := ({x}ᶜ : Set X))
    (B := ({x}ᶜ : Set X)) hfs _ (fun _ hz => hz) n).trans
      (LocalHomology.Cycles.relativeSingularHomologyMap_id X ({x}ᶜ : Set X) n)

theorem relativeEquivChains_chartLocalClass {M : Type} [TopologicalSpace M] [T1Space M] (d : ℕ)
    (g : C(Fin d → ℝ, M)) (hg : Topology.IsOpenEmbedding g)
    (h : MapsTo g ({0}ᶜ : Set (Fin d → ℝ)) ({g 0}ᶜ : Set M))
    (hx : g 0 ∈ (hg.toOpenPartialHomeomorph g).symm.source) :
    relativeEquivChains (TopCat.of M) ({g 0}ᶜ : Set M) d
        (chartLocalClass d (hg.toOpenPartialHomeomorph g).symm (g 0) hx) =
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin d → ℝ)) ({g 0}ᶜ : Set M) g h).homologyMap d
        ((RealLocalHomology.Cycles.topEquiv d).symm 1) := by
  let e := (hg.toOpenPartialHomeomorph g).symm
  have hsrc (u : Fin d → ℝ) : g u ∈ e.source := by
    change g u ∈ (hg.toOpenPartialHomeomorph g).target
    rw [hg.toOpenPartialHomeomorph_target]
    exact mem_range_self u
  have hinv (u : Fin d → ℝ) : e (g u) = u := hg.toOpenPartialHomeomorph_left_inv g
  let G : TopCat.of (Fin d → ℝ) ⟶ TopCat.of M := TopCat.ofHom g
  let g' : TopCat.of (Fin d → ℝ) ⟶ TopCat.of e.source :=
    TopCat.ofHom ⟨fun u => ⟨g u, hsrc u⟩, g.continuous.subtype_mk _⟩
  have hg' : Function.Injective g' := fun a b hab =>
    hg.injective (congrArg (fun z : e.source => z.val) hab)
  have hc : centeredChart d e (g 0) = e := by
    refine OpenPartialHomeomorph.ext _ _ (fun y => ?_) (fun y => ?_) rfl
    · change e y + -(e (g 0)) = e y
      rw [hinv, neg_zero, add_zero]
    · change e.symm (y + -(-(e (g 0)))) = e.symm y
      rw [hinv, neg_zero, neg_zero, add_zero]
  have key : LocalChartMaps.Cycles.injectiveLocalHomologyMap G hg.injective 0 d ≫
      (chartIso d e (g 0) hx d).hom = 𝟙 _ := by
    have h1 : LocalChartMaps.Cycles.injectiveLocalHomologyMap G hg.injective 0 d =
        LocalChartMaps.Cycles.injectiveLocalHomologyMap g' hg' 0 d ≫
          HomologicalComplex.homologyMap
            (LocalExcision.Cycles.localExcisionChainMap (TopCat.of M) e.source (g 0) hx) d := by
      rw [LocalChartMaps.Cycles.localExcisionHomologyMap_eq_injective]
      exact (LocalChartMaps.Cycles.injectiveLocalHomologyMap_comp g'
        (LocalHomology.Cycles.subspaceInclusion (TopCat.of M) e.source) hg'
        Subtype.val_injective 0 d).symm
    have h2 : (chartIso d e (g 0) hx d).hom =
        (LocalHomologyCharts.Cycles.openPartialHomeomorphLocalHomologyIso
          (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) e (g 0) hx d).hom ≫
            (LocalChartMaps.Cycles.localPointEqIso (X := TopCat.of (Fin d → ℝ)) (hinv 0) d).hom := by
      change (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
        (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) (centeredChart d e (g 0)) (g 0) 0 hx
          (centeredChart_at_point d e (g 0)) d).hom = _
      refine (congrArg Iso.hom (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_congr
        (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) hc (g 0) 0 _ hx _ (hinv 0) d)).trans ?_
      rfl
    have h3 := LocalChartMaps.Cycles.openPartialLocalHomology_source
      (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) e (g 0) hx d
    have hid : g' ≫ LocalChartMaps.Cycles.openPartialSourceMap
        (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) e = 𝟙 _ := by
      refine TopCat.hom_ext (ContinuousMap.ext fun u => ?_)
      exact hinv u
    rw [h1, h2, Category.assoc, reassoc_of% h3]
    exact injectiveLocalHomologyMap_retraction g'
      (LocalChartMaps.Cycles.openPartialSourceMap (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) e)
      hg' (LocalChartMaps.Cycles.openPartialSourceMap_injective
        (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) e) hid 0 (hinv 0) d
  have hmap : chartLocalClass d e (g 0) hx =
      LocalChartMaps.Cycles.injectiveLocalHomologyMap G hg.injective 0 d
        ((RealLocalHomology.Cycles.topIso d).inv (1 : ℤ)) := by
    have h := ConcreteCategory.congr_hom key ((RealLocalHomology.Cycles.topIso d).inv (1 : ℤ))
    unfold chartLocalClass
    refine (congrArg (chartIso d e (g 0) hx d).inv h.symm).trans ?_
    exact ConcreteCategory.congr_hom (chartIso d e (g 0) hx d).hom_inv_id _
  rw [hmap]
  refine (relativeEquivChains_natural G h d _).trans
    (congrArg ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin d → ℝ)) ({g 0}ᶜ : Set M) g h).homologyMap d) ?_)
  refine (relativeEquivChains_eq_local _ _ _ _).trans ?_
  exact (RealLocalHomology.Cycles.localEquivRelative (TopCat.of (Fin d → ℝ)) 0 d).apply_symm_apply _

theorem exists_nhds_pointClass_eq_zero_iff {M : Type} [TopologicalSpace M] [T2Space M] (n : ℕ)
    [ChartedSpace (Fin n → ℝ) M] (u : Chains ℤ M n)
    (hu : u ∈ (singularComplex ℤ M).cycles n) (x0 : M) :
    ∃ N ∈ 𝓝 x0, ∀ y ∈ N, (pointClass n u hu y = 0 ↔ pointClass n u hu x0 = 0) := by
  let c := chartAt (Fin n → ℝ) x0
  have h0 : c x0 ∈ c.target := c.map_source (mem_chart_source _ x0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp c.open_target _ h0
  let b := OpenPartialHomeomorph.univBall (c x0) ρ
  have hb (v : Fin n → ℝ) : b v ∈ c.target := by
    apply hball
    rw [← OpenPartialHomeomorph.univBall_target (c x0) hρ]
    exact b.map_source (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ _)
  have hbe : Topology.IsOpenEmbedding b :=
    b.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hge : Topology.IsOpenEmbedding (c.symm ∘ b) := by
    have h1 : Topology.IsOpenEmbedding (fun v => (⟨b v, hb v⟩ : c.target)) := by
      refine (c.open_target.isOpenEmbedding_subtypeVal.of_comp_iff _).mp ?_
      exact hbe
    have h2 : Topology.IsOpenEmbedding (fun w : c.target => c.symm w) :=
      c.symm.isOpenEmbedding_restrict
    exact h2.comp h1
  let g : C(Fin n → ℝ, M) := ⟨c.symm ∘ b, hge.continuous⟩
  have hg : Topology.IsOpenEmbedding g := hge
  have hg0 : g 0 = x0 := by
    change c.symm (b 0) = x0
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact c.left_inv (mem_chart_source _ x0)
  let B : Set (Fin n → ℝ) := Metric.closedBall 0 1
  have hgB : IsClosed (g '' B) := ((isCompact_closedBall _ _).image g.continuous).isClosed
  have hBm : MapsTo g Bᶜ (g '' B)ᶜ := fun v hv ⟨w, hw, hwv⟩ => hv (hg.injective hwv ▸ hw)
  have hpre : Bᶜ = g ⁻¹' (g '' B)ᶜ := by rw [preimage_compl, hg.injective.preimage_image]
  have hcov : range g ∪ (g '' B)ᶜ = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ g '' B
    · exact Or.inl (image_subset_range _ _ hy)
    · exact Or.inr hy
  have hex := relativeExcision_of_preimage g hpre hBm hgB.isOpen_compl hg hcov
  obtain ⟨β, hβ⟩ := (hex n).2
    ((Chains.supportedComplex ℤ ((g '' B)ᶜ : Set M)).projection.homologyMap n
      ((singularComplex ℤ M).cycleClass u hu))
  have hres (v : Fin n → ℝ) (hv : v ∈ B) :
      pointClass n u hu (g v) = 0 ↔
        (Relative.inducedMap ℤ Bᶜ ({0}ᶜ : Set (Fin n → ℝ))
          ⟨fun w => w - 0, continuous_id.sub continuous_const⟩
          (fun w hw e => hw (by
            rw [show w = 0 from sub_eq_zero.mp e]
            exact Metric.mem_closedBall_self zero_le_one))).homologyMap n β = 0 := by
    have hBv : Bᶜ ⊆ ({v}ᶜ : Set (Fin n → ℝ)) := fun w hw e => hw (by
      rw [show w = v from e]
      exact hv)
    have hsub : MapsTo (ContinuousMap.id (Fin n → ℝ)) Bᶜ ({v}ᶜ : Set (Fin n → ℝ)) :=
      fun w hw => hBv hw
    have hgv : MapsTo g ({v}ᶜ : Set (Fin n → ℝ)) ({g v}ᶜ : Set M) := mapsTo_compl_point g hg.injective v
    have hMv : MapsTo (ContinuousMap.id M) (g '' B)ᶜ ({g v}ᶜ : Set M) :=
      fun y hy (e : y = g v) => hy ⟨v, hv, e.symm⟩
    have e1 : pointClass n u hu (g v) =
        (Relative.inducedMap ℤ (g '' B)ᶜ ({g v}ᶜ : Set M) (ContinuousMap.id M) hMv).homologyMap n
          ((Chains.supportedComplex ℤ ((g '' B)ᶜ : Set M)).projection.homologyMap n
            ((singularComplex ℤ M).cycleClass u hu)) := by
      unfold pointClass
      erw [ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass]
      refine congrArg ((Relative.complex ℤ ({g v}ᶜ : Set M)).quotientMap n) (Subtype.ext ?_)
      change (Chains.supportedComplex ℤ ({g v}ᶜ : Set M)).projection.f n u =
        (Chains.supportedComplex ℤ ({g v}ᶜ : Set M)).projection.f n
          (Chains.push ℤ (ContinuousMap.id M) n u)
      rw [push_id]
    have e2 : pointClass n u hu (g v) =
        (Relative.inducedMap ℤ ({v}ᶜ : Set (Fin n → ℝ)) ({g v}ᶜ : Set M) g hgv).homologyMap n
          ((Relative.inducedMap ℤ Bᶜ ({v}ᶜ : Set (Fin n → ℝ)) (ContinuousMap.id _)
            hsub).homologyMap n β) := by
      rw [e1, ← hβ]
      rw [relativeInducedMap_comp, relativeInducedMap_comp]
      rfl
    have hinj : Function.Injective
        ((Relative.inducedMap ℤ ({v}ᶜ : Set (Fin n → ℝ)) ({g v}ᶜ : Set M) g hgv).homologyMap n) := by
      have hpv : ({v}ᶜ : Set (Fin n → ℝ)) = g ⁻¹' ({g v}ᶜ : Set M) := by
        ext w
        exact ⟨fun hw => hgv hw, fun hw e => hw (congrArg g e)⟩
      have hcv : range g ∪ ({g v}ᶜ : Set M) = univ := by
        refine eq_univ_of_forall fun y => ?_
        by_cases hy : y = g v
        · exact Or.inl ⟨v, hy.symm⟩
        · exact Or.inr hy
      exact (relativeExcision_of_preimage g hpv hgv isOpen_compl_singleton hg hcv n).1
    let τ : C(Fin n → ℝ, Fin n → ℝ) := ⟨fun w => w + v, continuous_id.add continuous_const⟩
    have hτ : MapsTo τ ({0}ᶜ : Set (Fin n → ℝ)) ({v}ᶜ : Set (Fin n → ℝ)) :=
      fun w hw e => hw (show w = 0 from add_right_cancel (b := v)
        ((show w + v = v from e).trans (zero_add v).symm))
    let ρ : C(Fin n → ℝ, Fin n → ℝ) := ⟨fun w => w - v, continuous_id.sub continuous_const⟩
    have hρ : MapsTo ρ ({v}ᶜ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ)) :=
      fun w hw e => hw (show w = v from sub_eq_zero.mp e)
    have hBρ : MapsTo ρ Bᶜ ({0}ᶜ : Set (Fin n → ℝ)) := fun w hw => hρ (hBv hw)
    have hfac (γ : Relative.Homology ℤ Bᶜ n) :
        (Relative.inducedMap ℤ Bᶜ ({v}ᶜ : Set (Fin n → ℝ)) (ContinuousMap.id _)
          hsub).homologyMap n γ =
        (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({v}ᶜ : Set (Fin n → ℝ)) τ
          hτ).homologyMap n
            ((Relative.inducedMap ℤ Bᶜ ({0}ᶜ : Set (Fin n → ℝ)) ρ hBρ).homologyMap n γ) := by
      have aux (q : C(Fin n → ℝ, Fin n → ℝ)) (hq : MapsTo q Bᶜ ({v}ᶜ : Set (Fin n → ℝ)))
          (e : q = ContinuousMap.id _) :
          (Relative.inducedMap ℤ Bᶜ ({v}ᶜ : Set (Fin n → ℝ)) (ContinuousMap.id _)
            hsub).homologyMap n γ =
            (Relative.inducedMap ℤ Bᶜ ({v}ᶜ : Set (Fin n → ℝ)) q hq).homologyMap n γ := by
        subst e
        rfl
      rw [relativeInducedMap_comp]
      exact aux _ _ (ContinuousMap.ext fun w => sub_add_cancel w v)
    have hτi : Function.Injective
        ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({v}ᶜ : Set (Fin n → ℝ)) τ
          hτ).homologyMap n) := by
      have hpτ : ({0}ᶜ : Set (Fin n → ℝ)) = τ ⁻¹' ({v}ᶜ : Set (Fin n → ℝ)) := by
        ext w
        exact ⟨fun hw => hτ hw, fun hw e => hw (show w + v = v by
          rw [show w = 0 from e, zero_add])⟩
      have hτe : Topology.IsOpenEmbedding τ := (Homeomorph.addRight v).isOpenEmbedding
      have hcτ : range τ ∪ ({v}ᶜ : Set (Fin n → ℝ)) = univ := by
        refine eq_univ_of_forall fun y => Or.inl ⟨y - v, ?_⟩
        exact sub_add_cancel y v
      exact (relativeExcision_of_preimage τ hpτ hτ isOpen_compl_singleton hτe hcτ n).1
    have hhom : (Relative.inducedMap ℤ Bᶜ ({0}ᶜ : Set (Fin n → ℝ)) ρ hBρ).homologyMap n β =
        (Relative.inducedMap ℤ Bᶜ ({0}ᶜ : Set (Fin n → ℝ))
          ⟨fun w => w - 0, continuous_id.sub continuous_const⟩
          (fun w hw e => hw (by
            rw [show w = 0 from sub_eq_zero.mp e]
            exact Metric.mem_closedBall_self zero_le_one))).homologyMap n β := by
      refine relative_homologyMap_eq_of_homotopy
        { toFun := fun q => q.2 - (1 - (q.1 : ℝ)) • v
          continuous_toFun := continuous_snd.sub ((continuous_const.sub
            (continuous_subtype_val.comp continuous_fst)).smul continuous_const)
          map_zero_left := fun w => by
            change w - (1 - 0 : ℝ) • v = w - v
            rw [sub_zero, one_smul]
          map_one_left := fun w => by
            change w - (1 - 1 : ℝ) • v = w - 0
            rw [sub_self, zero_smul] } Bᶜ ({0}ᶜ : Set (Fin n → ℝ)) _ _ (fun t w hw e => hw ?_) n β
      have e' : w = (1 - (t : ℝ)) • v := sub_eq_zero.mp e
      rw [e']
      refine mem_closedBall_zero_iff.mpr ?_
      have ht : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
      have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      rw [norm_smul, Real.norm_of_nonneg ht]
      exact (mul_le_mul (show 1 - (t : ℝ) ≤ 1 by linarith [t.2.1]) hv1 (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    rw [e2, map_eq_zero_iff _ hinj, hfac, map_eq_zero_iff _ hτi, hhom]
  refine ⟨g '' Metric.ball 0 1, ?_, ?_⟩
  · rw [← hg0]
    exact hg.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds _ one_pos)
  · rintro y ⟨v, hv, rfl⟩
    have h1 := hres v (Metric.ball_subset_closedBall hv)
    have h2 := hres 0 (Metric.mem_closedBall_self zero_le_one)
    rw [hg0] at h2
    exact h1.trans h2.symm

theorem pointClass_eq_zero_of_dense {M : Type} [TopologicalSpace M] [T2Space M] (n : ℕ)
    [ChartedSpace (Fin n → ℝ) M] (u : Chains ℤ M n)
    (hu : u ∈ (singularComplex ℤ M).cycles n) (S : Set M) (hS : Dense S)
    (h : ∀ x ∈ S, pointClass n u hu x = 0) (x : M) : pointClass n u hu x = 0 := by
  have local_const := exists_nhds_pointClass_eq_zero_iff n u hu
  let Z : Set M := {y | pointClass n u hu y = 0}
  have hZo : IsOpen Z := isOpen_iff_mem_nhds.mpr fun x0 hx0 => by
    obtain ⟨N, hN, hc⟩ := local_const x0
    exact Filter.mem_of_superset hN fun y hy => (hc y hy).mpr hx0
  have hZc : IsOpen Zᶜ := isOpen_iff_mem_nhds.mpr fun x0 hx0 => by
    obtain ⟨N, hN, hc⟩ := local_const x0
    exact Filter.mem_of_superset hN fun y hy hy0 => hx0 ((hc y hy).mp hy0)
  have hclosed : IsClosed Z := isOpen_compl_iff.mp hZc
  have : Z = univ := by
    rw [← hclosed.closure_eq]
    exact (hS.mono h).closure_eq
  exact (show x ∈ Z from this ▸ mem_univ x)

theorem ManifoldCollar.exists_collaredFundamentalCycle_of_halfSpaces_of_compatible {W : TopCat.{0}} {A : Set W}
    (K : ManifoldCollar W A) [T2Space W] [CompactSpace W] (hA : IsClosed A) (n : ℕ)
    [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))]
    (o : ∀ x : ↥(Aᶜ), Relative.Homology ℤ ({x}ᶜ : Set (↥(Aᶜ))) (n+1))
    (ho : CompatibleLocalClasses (n+1) o)
    (hgen : ∀ x : ↥(Aᶜ), ∃ e : Relative.Homology ℤ ({x}ᶜ : Set (↥(Aᶜ))) (n+1) ≃ₗ[ℤ] ℤ,
      e (o x) = 1)
    [ChartedSpace (Fin n → ℝ) A] (m : Chains ℤ A n) (hm : m ∈ (singularComplex ℤ A).cycles n)
    (S : Set A) (hS : Dense S)
    (h : ∀ a ∈ S, ∃ f : C(NNReal × (Fin n → ℝ), W), ∃ hf : Topology.IsOpenEmbedding f,
      ∃ σ : C(Fin n → ℝ, A), ∃ hσi : Function.Injective σ, (∀ u, (σ u).1 = f (0, u)) ∧
      ∃ hfA : ∀ t u, f (t, u) ∈ A → t = 0, σ 0 = a ∧ ∃ k : ℤ,
        pointClass n m hm (σ 0) =
          k • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({σ 0}ᶜ : Set A) σ
            (mapsTo_compl_point σ hσi 0)).homologyMap n (localStandardClass n) ∧
        ManifoldCollar.pushedClass n (f (1/4, 0)) (notMem_of_halfSpace f hfA)
          (o ⟨f (1/4, 0), notMem_of_halfSpace f hfA⟩) =
          (k * collarSign n) •
            (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({f (1/4, 0)}ᶜ : Set W)
              (halfCoordinates f) (halfCoordinates_mapsTo f hf.injective)).homologyMap (n+1)
                (localStandardClass (n+1))) :
    ∃ D : ManifoldCollar.CollaredFundamentalCycle (W := W) (A := A) n, D.edge = m ∧
      ∀ (x : W) (hx : x ∉ A),
        ManifoldCollar.integralRelativeChainClass D.chain ({x}ᶜ : Set W)
          (ManifoldCollar.integralRelativeChainClass_cycle D.chain D.edge D.edge_eq x hx) =
            ManifoldCollar.pushedClass n x hx (o ⟨x, hx⟩) := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  obtain ⟨D, hD⟩ := K.exists_collaredFundamentalCycle_of_compatible hA n o ho hgen
  have hu : D.edge ∈ (singularComplex ℤ A).cycles n := by
    cases n with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ k =>
      change Chains.boundary ℤ k D.edge = 0
      apply Chains.injective_push ℤ (Chains.inclusion A) Subtype.val_injective k
      rw [map_zero, Chains.push_boundary, ← D.edge_eq]
      exact (singularComplex ℤ W).d_sq k D.chain
  have hmu : m - D.edge ∈ (singularComplex ℤ A).cycles n := Submodule.sub_mem _ hm hu
  have hsubclass (y : A) : pointClass n (m - D.edge) hmu y =
      pointClass n m hm y - pointClass n D.edge hu y := by
    unfold pointClass
    rw [show (singularComplex ℤ A).cycleClass (m - D.edge) hmu =
      (singularComplex ℤ A).cycleClass m hm - (singularComplex ℤ A).cycleClass D.edge hu from rfl,
      map_sub]
  have hzero : ∀ a ∈ S, pointClass n (m - D.edge) hmu a = 0 := by
    intro a ha
    obtain ⟨f, hf, σ, hσi, hσ, hfA, rfl, k, h1, h2⟩ := h a ha
    have hσo := isOpenEmbedding_boundary_of_halfSpace f hf σ hσ hfA
    have hσ0 := mapsTo_compl_point σ hσi 0
    have hpre : ({0}ᶜ : Set (Fin n → ℝ)) = σ ⁻¹' ({σ 0}ᶜ : Set A) := by
      ext v
      exact ⟨fun hv => hσ0 hv, fun hv e => hv (congrArg σ e)⟩
    have hcov : range σ ∪ ({σ 0}ᶜ : Set A) = univ := by
      refine eq_univ_of_forall fun b => ?_
      by_cases hb : b = σ 0
      · exact Or.inl ⟨0, hb.symm⟩
      · exact Or.inr hb
    have hq := relativeExcision_of_preimage σ hpre hσ0 isOpen_compl_singleton hσo hcov
    obtain ⟨y, hy⟩ := (hq n).2 (pointClass n D.edge hu (σ 0))
    let k' : ℤ := RealLocalHomology.Cycles.topEquiv n y
    have hyk : y = k' • localStandardClass n := by
      refine (RealLocalHomology.Cycles.topEquiv n).injective ?_
      rw [map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    have hpoint : pointClass n D.edge hu (σ 0) =
        k' • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({σ 0}ᶜ : Set A) σ
          hσ0).homologyMap n (localStandardClass n) := by
      rw [← hy, hyk, map_zsmul]
    have hx : f (1/4, 0) ∉ A := notMem_of_halfSpace f hfA
    have h3 := integralRelativeChainClass_halfSpace f hf σ hσ hfA hσi D.chain D.edge hu
      D.edge_eq k' hpoint
        (ManifoldCollar.integralRelativeChainClass_cycle D.chain D.edge D.edge_eq _ hx)
    have h4 := h2.symm.trans ((hD _ hx).symm.trans h3)
    obtain ⟨e, he⟩ := ManifoldCollar.pushedClass_generator hA n (f (1/4, 0)) hx _ (hgen _)
    have h5 := congrArg e h4
    have h6 := congrArg e h2
    rw [he, map_zsmul, smul_eq_mul] at h6
    rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at h5
    have hk : k = k' := by
      have h7 : k * (collarSign n) = k' * collarSign n :=
        mul_right_cancel₀ (right_ne_zero_of_mul (h6 ▸ one_ne_zero)) h5
      exact mul_right_cancel₀ (isUnit_collarSign n).ne_zero h7
    rw [hsubclass, h1, hpoint, hk, sub_self]
  have hall := pointClass_eq_zero_of_dense n (m - D.edge) hmu S hS hzero
  obtain ⟨w, hw⟩ := exists_boundary_of_pointClass_eq n m D.edge hm hu fun y =>
    sub_eq_zero.mp ((hsubclass y).symm.trans (hall y))
  have hedge : Chains.boundary ℤ n (D.chain + Chains.push ℤ (Chains.inclusion A) (n+1) w) =
      Chains.push ℤ (Chains.inclusion A) n m := by
    rw [map_add, D.edge_eq, ← Chains.push_boundary, ← map_add, ← hw]
  have hclass (x : W) (hx : x ∉ A) :
      ManifoldCollar.integralRelativeChainClass
        (D.chain + Chains.push ℤ (Chains.inclusion A) (n+1) w) ({x}ᶜ : Set W)
          (ManifoldCollar.integralRelativeChainClass_cycle _ m hedge x hx) =
        ManifoldCollar.integralRelativeChainClass D.chain ({x}ᶜ : Set W)
          (ManifoldCollar.integralRelativeChainClass_cycle D.chain D.edge D.edge_eq x hx) := by
    unfold ManifoldCollar.integralRelativeChainClass
    refine congrArg ((Relative.complex ℤ ({x}ᶜ : Set W)).quotientMap (n+1)) (Subtype.ext ?_)
    have h0 : (Chains.supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (n+1)
        (Chains.push ℤ (Chains.inclusion A) (n+1) w) = 0 := by
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      refine Chains.push_supportedIn ℤ (Chains.inclusion A) (A := univ) (fun b _ => ?_) (n+1)
        (Chains.mem_supportedIn_univ w)
      intro (e : b.val = x)
      exact hx (by
        rw [← e]
        exact b.property)
    change (Chains.supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (n+1)
      (D.chain + Chains.push ℤ (Chains.inclusion A) (n+1) w) = _
    exact (LinearMap.map_add _ _ _).trans (by rw [h0, add_zero])
  refine ⟨⟨hA, _, m, hedge, fun x hx => ?_⟩, rfl, fun x hx => (hclass x hx).trans (hD x hx)⟩
  obtain ⟨e, he⟩ := D.localOrientation x hx
  exact ⟨e, (congrArg e (hclass x hx)).trans he⟩

theorem ManifoldCollar.exists_collaredFundamentalCycle_of_halfSpaces {W : TopCat.{0}} {A : Set W}
    (K : ManifoldCollar W A) [T2Space W] [CompactSpace W] (hA : IsClosed A) (n : ℕ)
    [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))] (hpos : PositivelyOriented (n+1) (↥(Aᶜ)))
    [ChartedSpace (Fin n → ℝ) A] (m : Chains ℤ A n) (hm : m ∈ (singularComplex ℤ A).cycles n)
    (S : Set A) (hS : Dense S)
    (h : ∀ a ∈ S, ∃ f : C(NNReal × (Fin n → ℝ), W), ∃ hf : Topology.IsOpenEmbedding f,
      ∃ σ : C(Fin n → ℝ, A), ∃ hσi : Function.Injective σ, (∀ u, (σ u).1 = f (0, u)) ∧
      ∃ hfA : ∀ t u, f (t, u) ∈ A → t = 0, σ 0 = a ∧ ∃ k : ℤ,
        pointClass n m hm (σ 0) =
          k • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({σ 0}ᶜ : Set A) σ
            (mapsTo_compl_point σ hσi 0)).homologyMap n (localStandardClass n) ∧
        ManifoldCollar.interiorClass n (f (1/4, 0)) (notMem_of_halfSpace f hfA) =
          (k * collarSign n) •
            (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({f (1/4, 0)}ᶜ : Set W)
              (halfCoordinates f) (halfCoordinates_mapsTo f hf.injective)).homologyMap (n+1)
                (localStandardClass (n+1))) :
    ∃ D : ManifoldCollar.CollaredFundamentalCycle (W := W) (A := A) n, D.edge = m ∧
      ∀ (x : W) (hx : x ∉ A),
        ManifoldCollar.integralRelativeChainClass D.chain ({x}ᶜ : Set W)
          (ManifoldCollar.integralRelativeChainClass_cycle D.chain D.edge D.edge_eq x hx) =
            ManifoldCollar.interiorClass n x hx :=
  K.exists_collaredFundamentalCycle_of_halfSpaces_of_compatible hA n _
    (compatibleLocalClasses_oriented (n+1) hpos)
    (fun x => ⟨orientedChainCoordinate (n+1) x, orientedChainCoordinate_class (n+1) x⟩)
    m hm S hS h

end

end Novikov
