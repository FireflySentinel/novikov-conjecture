module

public import Novikov.WallSurgery.Odd.LagrangianForm
public import Novikov.WallSurgery.Odd.LagrangianExteriorDuality
public import Novikov.WallSurgery.Odd.LagrangianEven

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (inversion inversion_single rightActionHom kernelChains kernelChains_single exists_kernelEquiv exists_coneBoundary_of_cocycle
  UniversalCover Cover surgeryKernel IsPoincarePair EquivariantChains
  toEquivariant sphereClass chainBoundary chainPush ChainSurjective
  ChainInjective coneModule coneBoundary chainCycles)

universe u

section

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]
  [DecidableEq ι] 

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ k z)
  (f : ι → FramedTube U P.map k)

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "π" => Multiplicative (Fin d → ℤ)

local notation "R" => MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))

local notation "Λ" => OrientedGroupRing w

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem coreClass_eq_cycleClass (i : ι)
    (h : (toEquivariant π (Cover U P.map) k).symm (coreChain P f i) ∈
      (singularComplex ℤ (Cover U P.map)).cycles k) :
    coreClass f i = (singularComplex ℤ (Cover U P.map)).cycleClass _ h := by
  obtain ⟨hc, e⟩ := sphereChain_spec k
  unfold coreClass sphereImage
  rw [← e]
  refine (ChainMap.homologyMap_cycleClass _ hc).trans ?_
  congr 1
  exact (push_comp ℤ (coreSphere k) (f i) k (sphereChain k)).symm

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem exists_filling (hs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f))) (i : ι) :
    ∃ b : EquivariantChains π U.space (k + 1),
      chainBoundary k b = chainPush (Cover.map U P.map) (coverMap_smul P) k (coreChain P f i) := by
  have hmem : coreClass f i ∈ surgeryKernel w U P.map k := by
    rw [hs]
    exact Submodule.subset_span (mem_range_self i)
  have hc := core_chain_cycle P f i
  change (inducedMap ℤ (Cover.map U P.map)).homologyMap k (coreClass f i) = 0 at hmem
  rw [coreClass_eq_cycleClass P f i hc] at hmem
  obtain ⟨b, hb⟩ := (OAI.Topology.SingularHomology.Complex.cycleClass_eq_zero_iff _ _).1
    ((ChainMap.homologyMap_cycleClass _ hc).symm.trans hmem)
  exact ⟨b, hb⟩

theorem kernelChains_smul {Y' M : Type u} [TopologicalSpace Y'] [TopologicalSpace M]
    (U' : UniversalCover π Y') (φ : C(M, Y')) (hf' : ∀ (g : π) (x : Cover U' φ),
      Cover.map U' φ (g • x) = g • Cover.map U' φ x) (j : ℕ) (a : R)
    (c : chainCycles (coneBoundary (Cover.map U' φ) hf') (j + 1)) :
    kernelChains (Cover.map U' φ) hf' j (a • c) =
      inversion w a • (kernelChains (Cover.map U' φ) hf' j c : Homology ℤ (Cover U' φ) j) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
  | add a b ha hb => rw [add_smul, map_add, map_add, add_smul, ha, hb]
  | single g m =>
    have h1 : (MonoidAlgebra.single g m : R) = m • MonoidAlgebra.single g 1 := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1, smul_assoc, map_zsmul, map_zsmul, smul_assoc, inversion_single, kernelChains_single]
    refine congrArg (m • ·) ?_
    change _ = (rightActionHom w U' φ j
      (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g⁻¹ 1))).unop _
    change _ = (MonoidAlgebra.lift ℤ (Module.End ℤ (Homology ℤ (Cover U' φ) j))ᵐᵒᵖ π _
      (MonoidAlgebra.single g⁻¹ 1)).unop _
    rw [MonoidAlgebra.lift_single, one_smul]
    change _ = (inducedMap ℤ (translate π (g⁻¹)⁻¹)).homologyMap j (kernelChains _ hf' j c)
    rw [inv_inv]

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem exists_core_decomposition (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z) (hP : IsConnectedMap k P.map)
    (hs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)))
    (filling : ι → EquivariantChains π U.space (k + 1))
    (hfill : ∀ i, chainBoundary k (filling i) =
      chainPush (Cover.map U P.map) (coverMap_smul P) k (coreChain P f i))
    (v : coneModule π (Cover U P.map) U.space (k + 1))
    (hv : v ∈ chainCycles (coneBoundary (Cover.map U P.map) (coverMap_smul P)) (k + 1)) :
    ∃ a : ι → R, v - ∑ i, a i • (show coneModule π (Cover U P.map) U.space (k + 1) from
        (coreChain P f i, -filling i)) ∈
      LinearMap.range (coneBoundary (Cover.map U P.map) (coverMap_smul P) (k + 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hc : ∀ i, (show coneModule π (Cover U P.map) U.space (j + 1 + 1) from
      (coreChain P f i, -filling i)) ∈
        chainCycles (coneBoundary (Cover.map U P.map) (coverMap_smul P)) (j + 1 + 1) := by
    intro i
    change coneBoundary (Cover.map U P.map) (coverMap_smul P) (j + 1)
      (show coneModule π (Cover U P.map) U.space (j + 1 + 1) from
        (coreChain P f i, -filling i)) = 0
    refine Prod.ext ?_ ?_
    · change -(chainBoundary j (coreChain P f i)) = 0
      exact neg_eq_zero.2 (core_chain_cycle P f i)
    · change chainPush (Cover.map U P.map) (coverMap_smul P) (j + 1) (coreChain P f i) +
        chainBoundary (j + 1) (-filling i) = 0
      rw [map_neg, hfill, add_neg_cancel]
  set c : ι → chainCycles (coneBoundary (Cover.map U P.map) (coverMap_smul P)) (j + 1 + 1) :=
    fun i => ⟨_, hc i⟩ with hcdef
  have hcore : ∀ i, kernelChains (Cover.map U P.map) (coverMap_smul P) (j + 1) (c i) =
      coreClass f i := fun i =>
    (coreClass_eq_cycleClass P f i (core_chain_cycle P f i)).symm
  have htotal := total_kernel_vanishing P hk hX hP
  obtain ⟨e, he⟩ := exists_kernelEquiv (Cover.map U P.map) (coverMap_smul P) (k := j + 1) htotal.1
  have hmem : (e (Submodule.Quotient.mk ⟨v, hv⟩)).1 ∈
      surgeryKernel w U P.map (j + 1) := (e (Submodule.Quotient.mk ⟨v, hv⟩)).2
  rw [hs] at hmem
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
  set a : ι → R := fun i => (inversion w).symm (b i) with ha
  refine ⟨a, ?_⟩
  set r : chainCycles (coneBoundary (Cover.map U P.map) (coverMap_smul P)) (j + 1 + 1) :=
    ⟨v, hv⟩ - ∑ i, a i • c i with hr
  have hr0 : kernelChains (Cover.map U P.map) (coverMap_smul P) (j + 1) r = 0 := by
    have h1 : kernelChains (Cover.map U P.map) (coverMap_smul P) (j + 1) ⟨v, hv⟩ =
        ∑ i, b i • coreClass f i := by
      rw [← he ⟨v, hv⟩]
      exact hb.symm
    have h2 : ∀ i, kernelChains (Cover.map U P.map) (coverMap_smul P) (j + 1) (a i • c i) =
        b i • coreClass f i := fun i => by
      rw [kernelChains_smul, ha, RingEquiv.apply_symm_apply, hcore]
    rw [hr, map_sub, map_sum, h1, Finset.sum_congr rfl fun i _ => h2 i, sub_self]
  have h0 : e (Submodule.Quotient.mk r) = 0 := Subtype.ext ((he r).trans hr0)
  have h3 := (Submodule.Quotient.mk_eq_zero _).1 (e.injective (h0.trans (map_zero e).symm))
  have h4 : (r : coneModule π (Cover U P.map) U.space (j + 1 + 1)) =
      v - ∑ i, a i • (c i : coneModule π (Cover U P.map) U.space (j + 1 + 1)) := by
    rw [hr, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
    rfl
  change (r : coneModule π (Cover U P.map) U.space (j + 1 + 1)) ∈
    LinearMap.range (coneBoundary (Cover.map U P.map) (coverMap_smul P) (j + 1 + 1)) at h3
  rw [h4] at h3
  exact h3

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem exists_sequenceData (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z) (hP : IsConnectedMap k P.map)
    (hf : P.IsTubeSystem f)
    (hs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f))) :
    ∃ D : SequenceData (Cover.map U P.map) (coverMap_smul P) (exteriorCover P f)
        (smul_mem_exteriorCover P f) ι k,
      D.core = coreChain P f ∧ D.meridian = meridianChain P f ∧
        D.parallel = parallelChain P f ∧ D.disc = discTubeChain P f ∧
          D.collar = collarTubeChain P f := by
  choose filling hfill using exists_filling P f hs
  have htotal := total_kernel_vanishing P hk hX hP
  refine ⟨{
    core := coreChain P f
    parallel := parallelChain P f
    meridian := meridianChain P f
    disc := discTubeChain P f
    collar := collarTubeChain P f
    filling := filling
    parallel_mem := parallelChain_mem P f hf
    meridian_mem := meridianChain_mem P f hf
    core_cycle := core_chain_cycle P f
    boundary_disc := chainBoundary_discTubeChain P f hk
    boundary_collar := chainBoundary_collarTubeChain P f
    boundary_filling := hfill
    relative := exists_disc_decomposition P f hk hf
    unique := disc_coefficients_eq_zero P f hk hf
    injective_off := exteriorChains_injective_off P f hk hX hP hf hs
    surjective_off := exteriorChains_surjective_off P f hk hX hP hf hs
    surjective := htotal.1
    injective := htotal.2.1
    generated := exists_core_decomposition P f hk hX hP hs filling hfill
    cocycle := fun i hi t ht => exists_coneBoundary_of_cocycle (Cover.map U P.map) (coverMap_smul P)
      (k := k + 1) htotal.2.2.1 htotal.2.2.2 i hi t ht
    cocycle_off := exteriorChains_cocycle_off P f hk hX hP hf hs }, rfl, rfl, rfl, rfl, rfl⟩

def groupRingEquiv : Λ ≃+* R where
  toFun a := (inversion w).symm (op a)
  invFun b := (inversion w b).unop
  left_inv a := by
    change (inversion w ((inversion w).symm (op a))).unop = a
    rw [RingEquiv.apply_symm_apply, MulOpposite.unop_op]
  right_inv b := by
    change (inversion w).symm (op (inversion w b).unop) = b
    rw [MulOpposite.op_unop, RingEquiv.symm_apply_apply]
  map_add' a b := by rw [op_add, map_add]
  map_mul' a b := by rw [mul_comm a b, op_mul, map_mul]

theorem unop_orientedBar_eq_bar (b : R) : (OrientedGroupRing.bar w b).unop = bar b := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, MulOpposite.unop_zero]
  | add x y hx hy => rw [map_add, map_add, MulOpposite.unop_add, hx, hy]
  | single g n =>
    rw [OrientedGroupRing.bar_single, MulOpposite.unop_op, MonoidHom.one_apply, Units.val_one,
      one_mul, bar_single]

theorem groupRingEquiv_star (a : Λ) :
    groupRingEquiv (d := d) (star a) = bar (groupRingEquiv (d := d) a) := by
  change (OrientedGroupRing.bar w (OrientedGroupRing.bar w
    (OrientedGroupRing.toGroupRing a)).unop).unop =
      bar (OrientedGroupRing.bar w (OrientedGroupRing.toGroupRing a)).unop
  rw [unop_orientedBar_eq_bar, unop_orientedBar_eq_bar]

theorem exists_stablyFree_of_ringEquiv {S T κ : Type*} [Ring S] [Ring T] (e : S ≃+* T)
    (hS : ∀ a b : S, a * b = b * a) (K : Submodule Sᵐᵒᵖ (κ → S)) (L : Submodule T (κ → T))
    (hKL : ∀ x, x ∈ K ↔ (fun t => e (x t)) ∈ L)
    (hfree : ∃ p q : ℕ, Nonempty ((L × (Fin p → T)) ≃ₗ[T] (Fin q → T))) :
    ∃ p q : ℕ, Nonempty ((K × (Fin p → S)) ≃ₗ[Sᵐᵒᵖ] (Fin q → S)) := by
  obtain ⟨p, q, ⟨F⟩⟩ := hfree
  have hL' : ∀ x : κ → T, x ∈ L → (fun t => e.symm (x t)) ∈ K := fun x hx => by
    rw [hKL]
    simpa only [e.apply_symm_apply] using hx
  let G : (K × (Fin p → S)) ≃+ (L × (Fin p → T)) :=
    { toFun := fun x => (⟨fun t => e (x.1.1 t), (hKL _).1 x.1.2⟩, fun j => e (x.2 j))
      invFun := fun x => (⟨fun t => e.symm (x.1.1 t), hL' _ x.1.2⟩, fun j => e.symm (x.2 j))
      left_inv := fun x => Prod.ext (Subtype.ext (funext fun t => e.symm_apply_apply _))
        (funext fun j => e.symm_apply_apply _)
      right_inv := fun x => Prod.ext (Subtype.ext (funext fun t => e.apply_symm_apply _))
        (funext fun j => e.apply_symm_apply _)
      map_add' := fun x y => Prod.ext (Subtype.ext (funext fun t => map_add e _ _))
        (funext fun j => map_add e _ _) }
  have he : ∀ a b : S, e (a * b) = e b * e a := fun a b => by rw [hS, map_mul]
  have hsm : ∀ (c : Sᵐᵒᵖ) x, G (c • x) = e c.unop • G x := fun c x =>
    Prod.ext (Subtype.ext (funext fun t => he _ _)) (funext fun j => he _ _)
  refine ⟨p, q, ⟨{
    toFun := fun x i => e.symm (F (G x) i)
    invFun := fun v => G.symm (F.symm fun i => e (v i))
    left_inv := fun x => by
      have h : (fun i => e (e.symm (F (G x) i))) = F (G x) := funext fun i => e.apply_symm_apply _
      change G.symm (F.symm fun i => e (e.symm (F (G x) i))) = x
      rw [h, F.symm_apply_apply, G.symm_apply_apply]
    right_inv := fun v => by
      funext i
      change e.symm (F (G (G.symm (F.symm fun i => e (v i)))) i) = v i
      rw [G.apply_symm_apply, F.apply_symm_apply, e.symm_apply_apply]
    map_add' := fun x y => by
      funext i
      change e.symm (F (G (x + y)) i) = e.symm (F (G x) i) + e.symm (F (G y) i)
      rw [map_add, map_add, Pi.add_apply, map_add]
    map_smul' := fun c x => by
      funext i
      change e.symm (F (G (c • x)) i) = e.symm (F (G x) i) * c.unop
      rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, e.symm_apply_apply, hS] }⟩⟩

theorem exists_coefficients_of_ringEquiv {S T ι : Type*} [Ring S] [Ring T] [Fintype ι]
    (e : S ≃+* T) (hS : ∀ a b : S, a * b = b * a) (K : Submodule Sᵐᵒᵖ (ι ⊕ ι → S))
    (L : Submodule T (ι ⊕ ι → T)) (hKL : ∀ x, x ∈ K ↔ (fun t => e (x t)) ∈ L)
    (hext : ∀ g : L →ₗ[T] T, ∃ α β : ι → T, ∀ x : L,
      g x = (∑ i, α i * x.1 (.inl i)) + ∑ i, β i * x.1 (.inr i))
    (g : K →ₗ[Sᵐᵒᵖ] S) :
    ∃ α β : ι → S, ∀ x : K,
      (∑ i, α i * x.1 (.inl i)) + ∑ i, β i * x.1 (.inr i) = g x := by
  have hL' : ∀ x : ι ⊕ ι → T, x ∈ L → (fun t => e.symm (x t)) ∈ K := fun x hx => by
    rw [hKL]
    simpa only [e.apply_symm_apply] using hx
  let τ : L → K := fun x => ⟨fun t => e.symm (x.1 t), hL' _ x.2⟩
  have hadd : ∀ a b, τ (a + b) = τ a + τ b := fun a b =>
    Subtype.ext (funext fun t => map_add e.symm _ _)
  have hsm : ∀ (c : T) a, τ (c • a) = op (e.symm c) • τ a := fun c a =>
    Subtype.ext (funext fun t => by
      change e.symm (c * a.1 t) = e.symm (a.1 t) * e.symm c
      rw [map_mul, hS])
  have he : ∀ a b : S, e (a * b) = e b * e a := fun a b => by rw [hS, map_mul]
  let g' : L →ₗ[T] T :=
    { toFun := fun x => e (g (τ x))
      map_add' := fun a b => by rw [hadd, map_add, map_add]
      map_smul' := fun c a => by
        rw [hsm, map_smul, RingHom.id_apply, op_smul_eq_mul, he, e.apply_symm_apply,
          smul_eq_mul] }
  obtain ⟨α, β, hαβ⟩ := hext g'
  refine ⟨fun i => e.symm (α i), fun i => e.symm (β i), fun x => ?_⟩
  have hx : τ ⟨fun t => e (x.1 t), (hKL _).1 x.2⟩ = x :=
    Subtype.ext (funext fun t => e.symm_apply_apply _)
  have h := hαβ ⟨fun t => e (x.1 t), (hKL _).1 x.2⟩
  change e (g (τ _)) = _ at h
  rw [hx] at h
  apply e.injective
  rw [h, map_add, map_sum, map_sum]
  simp only [map_mul, e.apply_symm_apply]

theorem relations_isLagrangian_of_tubes (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z) (hP : IsConnectedMap k P.map)
    (hf : P.IsTubeSystem f)
    (hs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f))) :
    (∀ x ∈ hf.relations, ∀ y ∈ hf.relations, (planes w k ι).pairing x y = 0) ∧
      (∀ x ∈ hf.relations, (planes w k ι).selfInt x = 0) ∧
      (∀ y, (∀ x ∈ hf.relations, (planes w k ι).pairing x y = 0) → y ∈ hf.relations) ∧
      (∃ p q : ℕ, Nonempty ((hf.relations × (Fin p → Λ)) ≃ₗ[Λᵐᵒᵖ] (Fin q → Λ))) ∧
      ∃ p q : ℕ,
        Nonempty ((((ι ⊕ ι → Λ) ⧸ hf.relations) × (Fin p → Λ)) ≃ₗ[Λᵐᵒᵖ] (Fin q → Λ)) := by
  obtain ⟨D, hcore, hmeridian, hparallel, hdisc, hcollar⟩ :=
    exists_sequenceData P f hk hX hP hf hs
  set e : Λ ≃+* R := groupRingEquiv with he
  set τ : (ι ⊕ ι → Λ) → (ι ⊕ ι → R) := fun x t => e (x t) with hτ
  set τ' : (ι ⊕ ι → R) → (ι ⊕ ι → Λ) := fun x t => e.symm (x t) with hτ'
  have hττ' : ∀ x, τ (τ' x) = x := fun x => funext fun t => e.apply_symm_apply (x t)
  have hτ'τ : ∀ x, τ' (τ x) = x := fun x => funext fun t => e.symm_apply_apply (x t)
  have hmem : ∀ x, x ∈ hf.relations ↔ τ x ∈ tubeRelations P f := fun x =>
    mem_relations_iff_mem_tubeRelations hf x
  have hrel : tubeRelations P f = D.relations := by
    refine Submodule.ext fun x => ?_
    change (∃ s ∈ exteriorChains P f (k + 1), _ = chainBoundary k s) ↔
      (∃ s ∈ exteriorChains P f (k + 1), _ = chainBoundary k s)
    rw [hmeridian, hparallel]
  have hpair : ∀ x y, e ((planes w k ι).pairing x y) = chainPairing k (τ x) (τ y) := by
    intro x y
    rw [planes_pairing, map_add, map_zsmul, map_sum, map_sum, chainPairing]
    have h : ∀ a b : Λ, e (star a * b) = bar (e a) * e b := fun a b => by
      rw [map_mul, he, groupRingEquiv_star]
    simp only [h, hτ]
  have hzero : ∀ x y, (planes w k ι).pairing x y = 0 ↔ chainPairing k (τ x) (τ y) = 0 := by
    intro x y
    rw [← hpair, map_eq_zero_iff e e.injective]
  have hKL : ∀ x, x ∈ hf.relations ↔ τ x ∈ D.relations := fun x => hrel ▸ hmem x
  have hfreeU := U.eq_one_of_smul_eq
  have hfreeC : ∀ (g : π) (x : Cover U P.map), g • x = x → g = 1 := fun g x h =>
    hfreeU g x.1.2 (congrArg (fun y : Cover U P.map => y.1.2) h)
  obtain ⟨hfree, hext⟩ := D.exists_coefficients hfreeC hfreeU
  have hS : ∀ a b : Λ, a * b = b * a := fun a b => mul_comm a b
  refine isLagrangian_of_perfect hf.relations ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy
    rw [hzero]
    exact chainPairing_eq_zero_of_mem_tubeRelations P f hk hf _ ((hmem x).1 hx) _
      ((hmem y).1 hy)
  · intro y hy
    rw [hmem]
    refine mem_tubeRelations_of_chainPairing_eq_zero P f hk hX hP hf D hcore hmeridian
      hparallel hdisc hcollar _ fun x hx => ?_
    have hx' : τ' x ∈ hf.relations := by
      rw [hmem, hττ']
      exact hx
    have h := (hzero _ _).1 (hy _ hx')
    rwa [hττ'] at h
  · intro g
    obtain ⟨α, β, hαβ⟩ := exists_coefficients_of_ringEquiv e hS hf.relations D.relations hKL
      hext g
    set y : ι ⊕ ι → Λ := Sum.elim (fun i => star (β i)) (fun i => star (Wall.sign k • α i)) with hy
    refine ⟨y, fun x => ?_⟩
    have h3 : (planes w k ι).pairing y x.1 =
        (∑ i, α i * x.1 (.inl i)) + ∑ i, β i * x.1 (.inr i) := by
      rw [planes_pairing]
      have e1 : ∀ i, star (y (.inl i)) * x.1 (.inr i) = β i * x.1 (.inr i) := fun i => by
        rw [hy, Sum.elim_inl, star_star]
      have e2 : ∀ i, star (y (.inr i)) * x.1 (.inl i) =
          Wall.sign k • (α i * x.1 (.inl i)) := fun i => by
        rw [hy, Sum.elim_inr, star_star, smul_mul_assoc]
      simp only [e1, e2, ← Finset.smul_sum, smul_smul]
      have hsign : Wall.sign k * Wall.sign k = 1 := by
        rw [Wall.sign, ← mul_pow]
        simp
      rw [hsign, one_smul, add_comm]
    exact h3.trans (hαβ x)
  · exact exists_stablyFree_of_ringEquiv e hS hf.relations D.relations hKL hfree
  · intro hodd x hx
    exact even_coeff_of_mem_relations hk hodd hX P hP f hf hs x hx

end

end Novikov.WallSurgery.Odd
