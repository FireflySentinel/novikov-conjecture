module

public import Novikov.WallSurgery.Even.Defs
public import Novikov.LefschetzDuality.Statements
public import Novikov.LefschetzDuality.Vanishing
public import Novikov.CollaredFundamentalClass
public import Novikov.HomotopySphere.EvenSurgery.Kronecker

@[expose] public section

noncomputable section

open Set Function Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Analysis

namespace Novikov.WallSurgery.Tori

open Novikov.LefschetzDuality
open Novikov.HomotopySphere.EvenSurgery (pathSimplex boundary_pathSimplex supportedIn_empty_eq_bot
  compactCochains_empty)
open _root_.Novikov.WallSurgery.Even (UniversalCover IsDualityPair twistRelations twistedCap
  IsTwistedCycle twistedDeckSum)

section Lift

variable {π : Type} [Group π] {Y : Type} [TopologicalSpace Y] (U : UniversalCover π Y)

def simplexLift (n : ℕ) : Chains ℤ Y n →ₗ[ℤ] Chains ℤ U.space n :=
  linearExtend fun σ => generator (exists_lift_simplex U.isQuotientCoveringMap σ).choose

theorem push_simplexLift (n : ℕ) (c : Chains ℤ Y n) :
    push ℤ U.proj n (simplexLift U n c) = c := by
  refine DFunLike.congr_fun (show (push ℤ U.proj n).comp (simplexLift U n) = LinearMap.id from
    hom_ext fun σ => ?_) c
  rw [LinearMap.comp_apply, simplexLift, linearExtend_generator, push_generator,
    (exists_lift_simplex U.isQuotientCoveringMap σ).choose_spec, LinearMap.id_apply]

theorem simplexLift_supported (n : ℕ) {A : Set Y} {c : Chains ℤ Y n}
    (hc : c ∈ supportedIn ℤ A n) : simplexLift U n c ∈ supportedIn ℤ (U.proj ⁻¹' A) n := by
  refine (show supportedIn ℤ A n ≤
    (supportedIn ℤ (U.proj ⁻¹' A) n).comap (simplexLift U n) from
      supported_le fun σ hσ => ?_) hc
  change simplexLift U n (generator σ) ∈ supportedIn ℤ (U.proj ⁻¹' A) n
  rw [simplexLift, linearExtend_generator]
  refine generator_mem_supported fun t => ?_
  have h := DFunLike.congr_fun (exists_lift_simplex U.isQuotientCoveringMap σ).choose_spec t
  change U.proj ((exists_lift_simplex U.isQuotientCoveringMap σ).choose t) ∈ A
  rw [show U.proj ((exists_lift_simplex U.isQuotientCoveringMap σ).choose t) = σ t from h]
  exact hσ t

theorem sub_simplexLift_mem (n : ℕ) (c : Chains ℤ U.space n) :
    c - simplexLift U n (push ℤ U.proj n c) ∈ twistRelations (1 : π →* ℤˣ) n := by
  induction c using Chains.induction with
  | z => simp only [map_zero, sub_zero, zero_mem]
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx hy
  | unit τ r =>
    rw [map_smul, map_smul, ← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    rw [push_generator, simplexLift, linearExtend_generator]
    obtain ⟨g, hg⟩ := comp_eq_iff_translate U.isQuotientCoveringMap
      (τ := τ) (τ' := (exists_lift_simplex U.isQuotientCoveringMap (U.proj.comp τ)).choose)
      (exists_lift_simplex U.isQuotientCoveringMap (U.proj.comp τ)).choose_spec.symm
    refine Submodule.subset_span
      ⟨(g, generator (exists_lift_simplex U.isQuotientCoveringMap (U.proj.comp τ)).choose), ?_⟩
    change push ℤ (translate π g) n (generator _) - ((1 : π →* ℤˣ) g : ℤ) • generator _ = _
    rw [push_generator, ← hg, MonoidHom.one_apply, Units.val_one, one_smul]

theorem mem_twistRelations_of_push_eq_zero (n : ℕ) (c : Chains ℤ U.space n)
    (hc : push ℤ U.proj n c = 0) : c ∈ twistRelations (1 : π →* ℤˣ) n := by
  have h := sub_simplexLift_mem U n c
  rwa [hc, map_zero, sub_zero] at h

theorem twistedCap_one {E : Type} [TopologicalSpace E] [MulAction π E] [ContinuousConstSMul π E]
    (p q r : ℕ) (h : p + q = r) (ψ : Chains ℤ E q →ₗ[ℤ] MonoidAlgebra ℤ π) :
    twistedCap (1 : π →* ℤˣ) p q r h ψ = groupCapAt ℤ π p q r h ψ := by
  have e : twistedDeckSum (E := E) (1 : π →* ℤˣ) p = deckSum ℤ π p := by
    unfold twistedDeckSum deckSum
    simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  unfold twistedCap groupCapAt
  rw [e]

theorem isDualityPair_of_collared [T2Space Y] [CompactSpace Y] {A : Set Y} {m : ℕ}
    (hY : IsCollaredManifold m A) {z₀ : Chains ℤ Y (m + 1)} (hz₀ : IsFundamentalChain A m z₀)
    (z : Chains ℤ U.space (m + 1)) (hz : push ℤ U.proj (m + 1) z = z₀) :
    IsDualityPair (1 : π →* ℤˣ) U A (m + 1) z where
  isTwistedCycle := by
    change boundary ℤ m z ∈ supportedIn ℤ (U.proj ⁻¹' A) m ⊔ twistRelations (1 : π →* ℤˣ) m
    refine Submodule.mem_sup.2 ⟨simplexLift U m (boundary ℤ m z₀),
      simplexLift_supported U m hz₀.boundary_mem,
      boundary ℤ m z - simplexLift U m (boundary ℤ m z₀), ?_, add_sub_cancel _ _⟩
    have h := sub_simplexLift_mem U m (boundary ℤ m z)
    rwa [push_boundary, hz] at h
  vanishing p hp := subsingleton_above ℤ hY hz₀ U.isQuotientCoveringMap p hp
  absolute p q h := by
    obtain ⟨D, hD⟩ := exists_groupRingDuality_absolute ℤ hY hz₀ U.proj
      U.isQuotientCoveringMap z hz p q h
    refine ⟨D, fun ψ => ?_⟩
    have e : intCast ℤ (m + 1) z = z := Finsupp.ext fun _ => rfl
    have h' := hD ψ
    rw [e] at h'
    rw [twistedCap_one]
    exact h'
  relative p q h := by
    obtain ⟨D, hD⟩ := exists_groupRingDuality_relative ℤ hY hz₀ U.proj
      U.isQuotientCoveringMap z hz p q h
    refine ⟨D, fun ψ => ?_⟩
    have e : intCast ℤ (m + 1) z = z := Finsupp.ext fun _ => rfl
    have h' := hD ψ
    rw [e] at h'
    rw [twistedCap_one]
    exact h'

end Lift

section Zero

variable {X : Type} [TopologicalSpace X]

theorem augment_comp_boundary :
    (augment ℤ : Chains ℤ X 0 →ₗ[ℤ] ℤ).comp (boundary ℤ 0) = 0 := by
  refine hom_ext fun σ => ?_
  rw [LinearMap.comp_apply, boundary_generator, map_sum, LinearMap.zero_apply,
    Fin.sum_univ_two]
  simp only [map_smul, augment_generator, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    smul_eq_mul, mul_one, add_neg_cancel]

theorem cocycle_zero_apply [PathConnectedSpace X] (φ : Cochain ℤ X 0)
    (hφ : coboundary ℤ 0 φ = 0) (x : X) (σ : SingularSimplex X 0) :
    φ (generator σ) = φ (generator (ContinuousMap.const (Simplex 0) x)) := by
  have : Subsingleton (Simplex 0) :=
    inferInstanceAs (Subsingleton (↥(FunctionSimplex.stdSimplex ℝ (Fin 1))))
  have e : σ = ContinuousMap.const (Simplex 0) (σ (vertex 0)) :=
    ContinuousMap.ext fun s => congrArg σ (Subsingleton.elim _ _)
  have h : φ (boundary ℤ 0 (generator
      (pathSimplex (PathConnectedSpace.somePath x (σ (vertex 0)))))) = 0 :=
    LinearMap.congr_fun hφ _
  rw [boundary_pathSimplex, map_sub, sub_eq_zero] at h
  rw [← h, ← e]

theorem capAt_zero_cocycle [PathConnectedSpace X] (φ : Cochain ℤ X 0)
    (hφ : coboundary ℤ 0 φ = 0) (x : X) (n : ℕ) (c : Chains ℤ X n) :
    capAt ℤ n 0 n rfl φ c = φ (generator (ContinuousMap.const (Simplex 0) x)) • c := by
  refine DFunLike.congr_fun (show capAt ℤ n 0 n rfl φ =
    φ (generator (ContinuousMap.const (Simplex 0) x)) • LinearMap.id from hom_ext fun σ => ?_) c
  have f : σ.comp (frontFace n n le_rfl) = σ := by
    refine ContinuousMap.ext fun a => congrArg σ ?_
    have e : (Fin.castLE (le_refl (n + 1)) : Fin (n + 1) → Fin (n + 1)) = id :=
      funext fun i => Fin.ext rfl
    change FunctionSimplex.stdSimplex.map _ a = a
    rw [e]
    exact FunctionSimplex.stdSimplex.map_id_apply a
  simp only [capAt, linearExtend_generator, LinearMap.smul_apply, LinearMap.id_apply, f,
    cocycle_zero_apply φ hφ x]

structure IsGeneratingCycle (d : ℕ) (c : Chains ℤ X d) : Prop where
  mem_cycles : c ∈ (singularComplex ℤ X).cycles d
  generates : ∀ y : Chains ℤ X d, y ∈ (singularComplex ℤ X).cycles d →
    ∃ k : ℤ, y - k • c ∈ (singularComplex ℤ X).boundaries d
  eq_zero : ∀ k : ℤ, k • c ∈ (singularComplex ℤ X).boundaries d → k = 0

theorem isGeneratingCycle_of_closed [T2Space X] [CompactSpace X] [PathConnectedSpace X] {m : ℕ}
    (hX : IsCollaredManifold m (∅ : Set X)) {c : Chains ℤ X (m + 1)}
    (hc : IsFundamentalChain ∅ m c) : IsGeneratingCycle (m + 1) c := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨D, hD⟩ := exists_lefschetzDuality_relative ℤ hX hc (m + 1) 0 (by omega)
  have e : intCast ℤ (m + 1) c = c := Finsupp.ext fun _ => rfl
  have hcyc : c ∈ (singularComplex ℤ X).cycles (m + 1) := by
    refine ((singularComplex ℤ X).mem_cycles_succ m c).2 ?_
    have h := hc.boundary_mem
    rw [supportedIn_empty_eq_bot, Submodule.mem_bot] at h
    exact h
  have hcap : ∀ φ : compactCocycles ℤ (∅ : Set X) 0,
      ∃ h : φ.1 (generator (ContinuousMap.const (Simplex 0) x)) • c ∈
          (singularComplex ℤ X).cycles (m + 1),
        D (compactClass ℤ φ) = (singularComplex ℤ X).cycleClass _ h := by
    intro φ
    obtain ⟨h, hφ⟩ := hD φ
    have k : capAt ℤ (m + 1) 0 (m + 1) rfl φ.1 (intCast ℤ (m + 1) c) =
        φ.1 (generator (ContinuousMap.const (Simplex 0) x)) • c := by
      rw [e]
      exact capAt_zero_cocycle φ.1 (LinearMap.mem_ker.1 φ.2.2) x (m + 1) c
    refine ⟨Submodule.smul_mem _ _ hcyc, hφ.trans ?_⟩
    exact congrArg _ (Subtype.ext k)
  refine ⟨hcyc, fun y hy => ?_, fun k hk => ?_⟩
  · obtain ⟨cls, hcls⟩ := D.surjective ((singularComplex ℤ X).cycleClass y hy)
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ cls
    obtain ⟨h, hφ⟩ := hcap φ
    exact ⟨_, ((singularComplex ℤ X).cycleClass_eq_iff hy h).1 (hcls.symm.trans hφ)⟩
  · have hco : coboundary ℤ 0 (k • (augment ℤ : Chains ℤ X 0 →ₗ[ℤ] ℤ)) = 0 := by
      have h0 : coboundary ℤ 0 (augment ℤ : Chains ℤ X 0 →ₗ[ℤ] ℤ) = 0 := augment_comp_boundary
      rw [map_smul, h0, smul_zero]
    have hm : k • (augment ℤ : Chains ℤ X 0 →ₗ[ℤ] ℤ) ∈ compactCocycles ℤ (∅ : Set X) 0 := by
      refine ⟨?_, LinearMap.mem_ker.2 hco⟩
      rw [compactCochains_empty]
      trivial
    obtain ⟨h, hφ⟩ := hcap ⟨_, hm⟩
    have hv : (k • (augment ℤ : Chains ℤ X 0 →ₗ[ℤ] ℤ))
        (generator (ContinuousMap.const (Simplex 0) x)) = k := by
      rw [LinearMap.smul_apply, augment_generator, smul_eq_mul, mul_one]
    have h0 : D (compactClass ℤ ⟨_, hm⟩) = 0 := by
      rw [hφ]
      refine ((singularComplex ℤ X).cycleClass_eq_zero_iff h).2 ?_
      exact (congrArg (fun a : ℤ => a • c) hv).symm ▸ hk
    have h1 := (Submodule.Quotient.mk_eq_zero _).1 (D.map_eq_zero_iff.1 h0)
    have h2 : k • (augment ℤ : Chains ℤ X 0 →ₗ[ℤ] ℤ) = 0 := (Submodule.mem_bot ℤ).1 h1
    rw [← hv, h2, LinearMap.zero_apply]

theorem isGeneratingCycle_point [Unique X] :
    IsGeneratingCycle 0 (generator (ContinuousMap.const (Simplex 0) (default : X)) :
      Chains ℤ X 0) := by
  have h : ∀ y : Chains ℤ X 0,
      y = augment ℤ y • generator (ContinuousMap.const (Simplex 0) (default : X)) := by
    intro y
    refine DFunLike.congr_fun (show (LinearMap.id : Chains ℤ X 0 →ₗ[ℤ] Chains ℤ X 0) =
      (augment ℤ).smulRight (generator (ContinuousMap.const (Simplex 0) (default : X))) from
        hom_ext fun σ => ?_) y
    rw [LinearMap.id_apply, LinearMap.smulRight_apply, augment_generator, one_smul]
    exact congrArg generator (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
  refine ⟨(singularComplex ℤ X).mem_cycles_zero _, fun y _ => ⟨augment ℤ y, ?_⟩,
    fun k hk => ?_⟩
  · rw [← h y, sub_self]
    exact zero_mem _
  · obtain ⟨w, hw⟩ := hk
    have e := LinearMap.congr_fun (augment_comp_boundary (X := X)) w
    change augment ℤ ((singularComplex ℤ X).d 0 w) = 0 at e
    rw [hw, map_smul, augment_generator, smul_eq_mul, mul_one] at e
    exact e

end Zero

section Boundary

variable {W : Type} [TopologicalSpace W] {ι : Type} [Fintype ι] {K : ι → Type}
  [∀ i, TopologicalSpace (K i)] (f : ∀ i, C(K i, W))

theorem eq_zero_of_sum_push (hf : ∀ i, Injective (f i))
    (hd : Pairwise (Disjoint on fun i => range (f i))) (n : ℕ) (b : ∀ i, Chains ℤ (K i) n)
    (h : ∑ i, push ℤ (f i) n (b i) = 0) (i : ι) : b i = 0 := by
  classical
  have hs : ∀ j, push ℤ (f j) n (b j) ∈ supportedIn ℤ (range (f j)) n := fun j =>
    push_supportedIn ℤ (f j) (A := univ) (fun _ _ => mem_range_self _) n
      (mem_supportedIn_univ _)
  have hz : ∀ j (σ : SingularSimplex W n), σ (vertex 0) ∉ range (f j) →
      (push ℤ (f j) n (b j)) σ = 0 := by
    intro j σ hσ
    by_contra hne
    exact hσ (((Finsupp.mem_supported ℤ _).1 (hs j) (Finsupp.mem_support_iff.2 hne)) (vertex 0))
  have h0 : push ℤ (f i) n (b i) = 0 := by
    refine Finsupp.ext fun σ => ?_
    change (push ℤ (f i) n (b i)) σ = 0
    by_cases hσ : σ (vertex 0) ∈ range (f i)
    · have e := DFunLike.congr_fun h σ
      rw [Finsupp.finsetSum_apply] at e
      rw [Finset.sum_eq_single i (fun j _ hj => hz j σ fun hj' =>
        (hd hj).le_bot ⟨hj', hσ⟩) (fun hi => (hi (Finset.mem_univ i)).elim)] at e
      exact e
    · exact hz i σ hσ
  exact injective_push ℤ (f i) (hf i) n (h0.trans (map_zero _).symm)

theorem exists_sum_push (hf : ∀ i, IsEmbedding (f i)) (hc : ∀ i, IsClosed (range (f i)))
    (hd : Pairwise (Disjoint on fun i => range (f i))) {A : Set W} (hA : A ⊆ ⋃ i, range (f i))
    (n : ℕ) (a : Chains ℤ W n) (ha : a ∈ supportedIn ℤ A n) :
    ∃ b : ∀ i, Chains ℤ (K i) n, ∑ i, push ℤ (f i) n (b i) = a := by
  classical
  let T : (∀ i, Chains ℤ (K i) n) →ₗ[ℤ] Chains ℤ W n :=
    ∑ i, (push ℤ (f i) n).comp (LinearMap.proj i)
  have hT : ∀ b, T b = ∑ i, push ℤ (f i) n (b i) := fun b => by
    simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  suffices a ∈ LinearMap.range T by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, (hT b).symm.trans hb⟩
  refine (show supportedIn ℤ A n ≤ LinearMap.range T from supported_le fun σ hσ => ?_) ha
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hA (hσ (vertex 0)))
  have hsub : ∀ t, σ t ∈ range (f i) := by
    have : PreconnectedSpace (Simplex n) :=
      isPreconnected_iff_preconnectedSpace.1
        (FunctionSimplex.convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
    set D := ⋃ j ∈ ({i}ᶜ : Set ι), range (f j) with hD
    have hDc : IsClosed D := (toFinite _).isClosed_biUnion fun j _ => hc j
    have hcl : IsClopen (σ ⁻¹' range (f i)) := by
      refine ⟨(hc i).preimage σ.continuous, ?_⟩
      have e : σ ⁻¹' range (f i) = (σ ⁻¹' D)ᶜ := by
        ext t
        constructor
        · intro ht hD'
          obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 hD'
          exact (hd (show j ≠ i from hj)).le_bot ⟨h, ht⟩
        · intro ht
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hA (hσ t))
          by_cases e : j = i
          · exact e ▸ hj
          · exact (ht (mem_iUnion₂.2 ⟨j, e, hj⟩)).elim
      rw [e]
      exact (hDc.preimage σ.continuous).isOpen_compl
    intro t
    have := hcl.eq_univ ⟨vertex 0, hi⟩
    exact this.ge (mem_univ t)
  obtain ⟨τ, -, hτ⟩ := exists_simplex_lift (A := univ) (f i) (hf i).isInducing σ hsub
    (image_univ (f := f i)).ge
  refine ⟨Pi.single i (generator τ), ?_⟩
  rw [hT, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
    (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same, push_generator, hτ]

theorem exists_sub_smul_mem_of_relCycle [T2Space W] [CompactSpace W] [PathConnectedSpace W]
    {A : Set W} {m : ℕ} (hW : IsCollaredManifold m A) {z : Chains ℤ W (m + 1)}
    (hz : IsFundamentalChain A m z) (y : Chains ℤ W (m + 1))
    (hy : boundary ℤ m y ∈ supportedIn ℤ A m) :
    ∃ k : ℤ, ∃ w : Chains ℤ W (m + 1 + 1),
      y - k • z - boundary ℤ (m + 1) w ∈ supportedIn ℤ A (m + 1) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty W)
  obtain ⟨D, hD⟩ := exists_lefschetzDuality_absolute ℤ hW hz (m + 1) 0 (by omega)
  have e : intCast ℤ (m + 1) z = z := Finsupp.ext fun _ => rfl
  set P := (supportedComplex ℤ A).projection
  have hyc : P.f (m + 1) y ∈ (Relative.complex ℤ A).cycles (m + 1) :=
    (Subcomplex.projection_mem_cycles _).2 hy
  obtain ⟨cls, hcls⟩ := D.surjective ((Relative.complex ℤ A).cycleClass _ hyc)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ cls
  obtain ⟨h, hφ⟩ := hD φ
  have k : capAt ℤ (m + 1) 0 (m + 1) rfl φ.1 (intCast ℤ (m + 1) z) =
      φ.1 (generator (ContinuousMap.const (Simplex 0) x)) • z := by
    rw [e]
    exact capAt_zero_cocycle φ.1 (LinearMap.mem_ker.1 φ.2.2) x (m + 1) z
  have hb := ((Relative.complex ℤ A).cycleClass_eq_iff hyc h).1 (hcls.symm.trans hφ)
  obtain ⟨q, hq⟩ := hb
  obtain ⟨w : Chains ℤ W (m + 1 + 1), rfl⟩ := Submodule.mkQ_surjective _ q
  have key : ∀ w : Chains ℤ W (m + 1 + 1),
      (Relative.complex ℤ A).d (m + 1) (P.f (m + 1 + 1) w) =
        P.f (m + 1) (boundary ℤ (m + 1) w) := fun w => P.comm (m + 1) w
  have hq' : (Relative.complex ℤ A).d (m + 1) (P.f (m + 1 + 1) w) =
      P.f (m + 1) y -
        P.f (m + 1) (φ.1 (generator (ContinuousMap.const (Simplex 0) x)) • z) := by
    rw [← k]
    exact hq
  have h3 := (key w).symm.trans hq'
  refine ⟨φ.1 (generator (ContinuousMap.const (Simplex 0) x)), w, ?_⟩
  refine (supportedComplex ℤ A).projection_eq_zero_iff.1 ?_
  exact (map_sub (P.f (m + 1)) _ _).trans
    (sub_eq_zero.2 ((map_sub (P.f (m + 1)) _ _).trans h3.symm))

theorem exists_boundary_comparison [T2Space W] [CompactSpace W] [PathConnectedSpace W]
    [Nonempty ι] {A : Set W} {m : ℕ} (hW : IsCollaredManifold m A) {z : Chains ℤ W (m + 1)}
    (hz : IsFundamentalChain A m z) (hf : ∀ i, IsEmbedding (f i))
    (hc : ∀ i, IsClosed (range (f i))) (hd : Pairwise (Disjoint on fun i => range (f i)))
    (hA : ⋃ i, range (f i) = A) (c : ∀ i, Chains ℤ (K i) m)
    (hg : ∀ i, IsGeneratingCycle m (c i)) (s : ι → ℤ) (hs : ∀ i, s i * s i = 1)
    (y : Chains ℤ W (m + 1)) (hy : boundary ℤ m y = ∑ i, push ℤ (f i) m (s i • c i)) :
    ∃ ε : ℤ, ε * ε = 1 ∧ ∃ a ∈ supportedIn ℤ A (m + 1),
      boundary ℤ m z - ∑ i, push ℤ (f i) m ((ε * s i) • c i) = boundary ℤ m a := by
  have hin : ∀ (i : ι) (n : ℕ) (b : Chains ℤ (K i) n), push ℤ (f i) n b ∈ supportedIn ℤ A n :=
    fun i n b => push_supportedIn ℤ (f i) (A := univ)
      (fun t _ => hA ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩) n (mem_supportedIn_univ _)
  have hyA : boundary ℤ m y ∈ supportedIn ℤ A m := by
    rw [hy]
    exact sum_mem fun i _ => hin i m _
  obtain ⟨k, w, hw⟩ := exists_sub_smul_mem_of_relCycle hW hz y hyA
  set a' := y - k • z - boundary ℤ (m + 1) w with ha'
  have hbb : boundary ℤ m (boundary ℤ (m + 1) w) = 0 := (singularComplex ℤ W).d_sq m w
  have h₁ : ∑ i, push ℤ (f i) m (s i • c i) = k • boundary ℤ m z + boundary ℤ m a' := by
    rw [ha', map_sub, map_sub, map_smul, hbb, hy, sub_zero, add_sub_cancel]
  obtain ⟨e, he⟩ := exists_sum_push f hf hc hd hA.ge m (boundary ℤ m z) hz.boundary_mem
  obtain ⟨a, ha⟩ := exists_sum_push f hf hc hd hA.ge (m + 1) a' hw
  have h₂ : ∀ i, s i • c i = k • e i + boundary ℤ m (a i) := by
    intro i
    refine sub_eq_zero.1 (eq_zero_of_sum_push f (fun j => (hf j).injective) hd m
      (fun j => s j • c j - (k • e j + boundary ℤ m (a j))) ?_ i)
    simp only [map_sub, map_add, map_smul, push_boundary, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [he, ← map_sum (boundary ℤ m), ha, sub_eq_zero]
    simpa only [map_smul] using h₁
  have h₃ : ∀ i, e i ∈ (singularComplex ℤ (K i)).cycles m := by
    have key : ∀ (n : ℕ) (b : ∀ i, Chains ℤ (K i) n),
        ∑ i, push ℤ (f i) n (b i) ∈ (singularComplex ℤ W).cycles n →
          ∀ i, b i ∈ (singularComplex ℤ (K i)).cycles n := by
      intro n b hb i
      cases n with
      | zero => exact (singularComplex ℤ (K i)).mem_cycles_zero _
      | succ n =>
        refine ((singularComplex ℤ (K i)).mem_cycles_succ n _).2 ?_
        refine eq_zero_of_sum_push f (fun j => (hf j).injective) hd n
          (fun j => boundary ℤ n (b j)) ?_ i
        simp only [push_boundary]
        rw [← map_sum (boundary ℤ n)]
        exact hb
    refine key m e ?_
    rw [he]
    exact (singularComplex ℤ W).d_mem_cycles m z
  choose kk hkk using fun i => (hg i).generates (e i) (h₃ i)
  have hkk' : ∀ i, ∃ b : Chains ℤ (K i) (m + 1), boundary ℤ m b = e i - kk i • c i := hkk
  choose b hb' using hkk'
  have h₄ : ∀ i, s i = k * kk i := by
    intro i
    refine sub_eq_zero.1 ((hg i).eq_zero _ ⟨k • b i + a i, ?_⟩)
    change boundary ℤ m (k • b i + a i) = (s i - k * kk i) • c i
    rw [map_add, map_smul, hb', sub_smul, h₂ i, smul_sub, smul_smul]
    abel
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hk : k * k = 1 := by
    have h : k ∣ 1 := (Dvd.intro _ (h₄ i₀).symm).trans (Dvd.intro _ (hs i₀))
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one h) with h | h <;> rw [h] <;> norm_num
  have h₅ : ∀ i, kk i = k * s i := by
    intro i
    rw [h₄ i, ← mul_assoc, hk, one_mul]
  refine ⟨k, hk, ∑ i, push ℤ (f i) (m + 1) (b i), sum_mem fun i _ => hin i _ _, ?_⟩
  rw [map_sum, ← he, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← push_boundary, hb', map_sub, h₅ i]

end Boundary

section Atlas

variable {d : ℕ}

def IsPositiveTransition {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (e e' : OpenPartialHomeomorph X V) : Prop :=
  ∀ z ∈ (e.symm.trans e').source, ∃ D : V →L[ℝ] V,
    HasFDerivAt (e.symm.trans e') D z ∧ 0 < D.det

theorem exists_positivelyOriented_atlas {X : Type} [TopologicalSpace X] (S : Set X)
    (hS : IsOpen S) {ι : Type*} (e : ι → OpenPartialHomeomorph X (Fin d → ℝ))
    (cover : ∀ x ∈ S, ∃ i, x ∈ (e i).source)
    (pos : ∀ i i', IsPositiveTransition (e i) (e i')) :
    ∃ _ : ChartedSpace (Fin d → ℝ) S, PositivelyOriented d S := by
  choose i hi using fun x : S => cover x.1 x.2
  let c : S → OpenPartialHomeomorph S (Fin d → ℝ) := fun x =>
    (e (i x)).subtypeRestr (s := ⟨S, hS⟩) ⟨x⟩
  have hsrc : ∀ x, (c x).source = Subtype.val ⁻¹' (e (i x)).source := fun x =>
    OpenPartialHomeomorph.subtypeRestr_source _ _
  have hcoe : ∀ x (y : S), c x y = e (i x) y.1 := fun x y => rfl
  have hsymm : ∀ x, ∀ w ∈ (c x).target,
      (e (i x)).symm w = ((c x).symm w).1 ∧ w ∈ (e (i x)).target := by
    intro x w hw
    have h₁ : ((c x).symm w).1 ∈ (e (i x)).source := by
      have h := (c x).map_target hw
      rwa [hsrc] at h
    have h₂ : e (i x) ((c x).symm w).1 = w := (hcoe x _).symm.trans ((c x).right_inv hw)
    exact ⟨((congrArg (e (i x)).symm h₂).symm.trans ((e (i x)).left_inv h₁)),
      h₂ ▸ (e (i x)).map_source h₁⟩
  let cs : ChartedSpace (Fin d → ℝ) S :=
    { atlas := range c
      chartAt := c
      mem_chart_source := fun x => by
        rw [hsrc]
        exact hi x
      chart_mem_atlas := fun x => mem_range_self x }
  refine ⟨cs, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ z hz
  have hmem : ∀ w ∈ ((c x).symm.trans (c x')).source,
      w ∈ ((e (i x)).symm.trans (e (i x'))).source ∧
        (c x).symm.trans (c x') w = (e (i x)).symm.trans (e (i x')) w := by
    intro w hw
    have h₁ : w ∈ (c x).target := hw.1
    have h₂ : (c x).symm w ∈ (c x').source := hw.2
    obtain ⟨e₁, e₂⟩ := hsymm x w h₁
    rw [hsrc] at h₂
    refine ⟨⟨e₂, ?_⟩, ?_⟩
    · change (e (i x)).symm w ∈ (e (i x')).source
      rw [e₁]
      exact h₂
    · change e (i x') ((c x).symm w).1 = e (i x') ((e (i x)).symm w)
      rw [e₁]
  obtain ⟨D, hD, hdet⟩ := pos (i x) (i x') z (hmem z hz).1
  have h : HasFDerivAt ((c x).symm.trans (c x')) D z :=
    hD.congr_of_eventuallyEq <| Filter.eventually_of_mem
      (((c x).symm.trans (c x')).open_source.mem_nhds hz) fun w hw => (hmem w hw).2
  rw [h.fderiv]
  exact hdet

theorem IsPositiveTransition.prod {X₁ X₂ V₁ V₂ V : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {e₁ e₁' : OpenPartialHomeomorph X₁ V₁}
    {e₂ e₂' : OpenPartialHomeomorph X₂ V₂} (h₁ : IsPositiveTransition e₁ e₁')
    (h₂ : IsPositiveTransition e₂ e₂') (L : (V₁ × V₂) ≃L[ℝ] V) :
    IsPositiveTransition ((e₁.prod e₂).transHomeomorph L.toHomeomorph)
      ((e₁'.prod e₂').transHomeomorph L.toHomeomorph) := by
  intro z hz
  have hz₁ : (L.symm z).1 ∈ (e₁.symm.trans e₁').source := ⟨hz.1.1, hz.2.1⟩
  have hz₂ : (L.symm z).2 ∈ (e₂.symm.trans e₂').source := ⟨hz.1.2, hz.2.2⟩
  obtain ⟨D₁, d₁, p₁⟩ := h₁ _ hz₁
  obtain ⟨D₂, d₂, p₂⟩ := h₂ _ hz₂
  refine ⟨(L : (V₁ × V₂) →L[ℝ] V).comp ((D₁.prodMap D₂).comp (L.symm : V →L[ℝ] V₁ × V₂)),
    ?_, ?_⟩
  · have h := L.hasFDerivAt.comp z ((HasFDerivAt.prodMap (L.symm z) d₁ d₂).comp z
      L.symm.hasFDerivAt)
    exact h
  · have e : ((L : (V₁ × V₂) →L[ℝ] V).comp ((D₁.prodMap D₂).comp
        (L.symm : V →L[ℝ] V₁ × V₂))).det = D₁.det * D₂.det := by
      change LinearMap.det ((L.toLinearEquiv : (V₁ × V₂) →ₗ[ℝ] V) ∘ₗ
        ((D₁ : V₁ →ₗ[ℝ] V₁).prodMap (D₂ : V₂ →ₗ[ℝ] V₂)) ∘ₗ
          (L.toLinearEquiv.symm : V →ₗ[ℝ] V₁ × V₂)) = _
      rw [LinearMap.det_conj, LinearMap.det_prodMap]
    rw [e]
    exact mul_pos p₁ p₂

theorem exists_fundamentalChain_of_atlas {W : Type} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] {A : Set W} {m : ℕ} (c : A × unitInterval → W) (hc : IsClosedEmbedding c)
    (h₀ : ∀ a : A, c (a, 0) = a) (ho : IsOpen (c '' {p | (p.2 : ℝ) < 1}))
    {ι : Type*} (e : ι → OpenPartialHomeomorph W (Fin (m + 1) → ℝ))
    (cover : ∀ x ∈ Aᶜ, ∃ i, x ∈ (e i).source)
    (pos : ∀ i i', IsPositiveTransition (e i) (e i'))
    (bs : Nonempty (ChartedSpace (Fin m → ℝ) A)) :
    IsCollaredManifold m A ∧ ∃ z : Chains ℤ W (m + 1), IsFundamentalChain A m z := by
  have hA : IsClosed A := by
    have e : A = c '' (univ ×ˢ {0}) := by
      refine Subset.antisymm (fun x hx => ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, rfl⟩, h₀ ⟨x, hx⟩⟩) ?_
      rintro _ ⟨⟨a, s⟩, ⟨-, hs⟩, rfl⟩
      rw [show s = 0 from mem_singleton_iff.mp hs, h₀]
      exact a.2
    rw [e]
    exact hc.isClosedMap _ (isClosed_univ.prod isClosed_singleton)
  obtain ⟨cs, hpos⟩ := exists_positivelyOriented_atlas Aᶜ hA.isOpen_compl e cover pos
  have hcol : IsCollaredManifold m A := ⟨⟨c, hc, h₀, ho⟩, ⟨cs⟩, bs⟩
  refine ⟨hcol, ?_⟩
  let K : ManifoldCollar (TopCat.of W) A :=
    { carrier := range c
      closed_carrier := hc.isClosed_range
      chart := hc.isEmbedding.toHomeomorph
      zero_apply := h₀
      open_initial := ho }
  let := cs
  obtain ⟨D, -⟩ := K.exists_collaredFundamentalCycle_of_compatible hA m
    (orientedChainClass (m + 1) (M := (Aᶜ : Set W)))
    (compatibleLocalClasses_oriented (m + 1) hpos)
    (fun x => ⟨orientedChainCoordinate (m + 1) x, orientedChainCoordinate_class (m + 1) x⟩)
  refine ⟨D.chain, ?_, fun x hx => ?_⟩
  · have h : boundary ℤ m D.chain = push ℤ (inclusion A) m D.edge := D.edge_eq
    rw [h]
    exact push_inclusion_mem ℤ A D.edge
  · exact ⟨(supportedComplex ℤ ({x}ᶜ : Set W)).projection_mem_cycles.mpr
      (ManifoldCollar.integralRelativeChainClass_cycle (W := TopCat.of W) D.chain D.edge
        D.edge_eq x hx), D.localOrientation x hx⟩

end Atlas

section Point

variable {π : Type} [Group π] {Y : Type} [TopologicalSpace Y] (U : UniversalCover π Y)
  [Unique U.space] [Unique π]

theorem isDualityPair_point (ε : ℤ) (hε : ε * ε = 1) :
    IsDualityPair (1 : π →* ℤˣ) U ∅ 0
      (ε • generator (ContinuousMap.const (Simplex 0) (default : U.space))) := by
  set σ : ∀ q, SingularSimplex U.space q := fun q => ContinuousMap.const (Simplex q) default
  have huniq : ∀ (q : ℕ) (τ : SingularSimplex U.space q), τ = σ q := fun q τ =>
    ContinuousMap.ext fun _ => Subsingleton.elim _ _
  have hchain : ∀ (q : ℕ) (c : Chains ℤ U.space q), ∃ r : ℤ, c = r • generator (σ q) := by
    intro q c
    induction c using Chains.induction with
    | z => exact ⟨0, (zero_smul _ _).symm⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (add_smul _ _ _).symm⟩
    | unit τ r => exact ⟨r, by rw [huniq q τ]⟩
  have hbd : ∀ q, boundary ℤ q (generator (σ (q + 1))) =
      (if Even q then 0 else 1 : ℤ) • (generator (σ q) : Chains ℤ U.space q) := by
    intro q
    rw [boundary_generator]
    simp only [huniq q]
    rw [← Finset.sum_smul, Fin.sum_neg_one_pow]
    simp only [Nat.even_add_one, not_not]
  have hbd0 : ∀ q, Even q → ∀ c : Chains ℤ U.space (q + 1), boundary ℤ q c = 0 := by
    intro q hq c
    obtain ⟨r, rfl⟩ := hchain _ c
    rw [map_smul, hbd, ite_eq_left hq, zero_smul, smul_zero]
  have hbd1 : ∀ q, ¬Even q → boundary ℤ q (generator (σ (q + 1))) =
      (generator (σ q) : Chains ℤ U.space q) := by
    intro q hq
    rw [hbd, ite_eq_right hq, one_smul]
  have hne : ∀ q, (generator (σ q) : Chains ℤ U.space q) ≠ 0 := fun q =>
    Finsupp.single_ne_zero.2 one_ne_zero
  have hcyc : ∀ (k : ℕ) (c : Chains ℤ U.space (k + 1)), boundary ℤ k c = 0 →
      ∃ w : Chains ℤ U.space (k + 1 + 1), boundary ℤ (k + 1) w = c := by
    intro k c hc
    obtain ⟨r, rfl⟩ := hchain _ c
    by_cases hk : Even k
    · refine ⟨r • generator (σ (k + 1 + 1)), ?_⟩
      rw [map_smul, hbd1 (k + 1) (by simpa [Nat.even_add_one] using hk)]
    · rw [map_smul, hbd1 k hk, smul_eq_zero] at hc
      rw [hc.resolve_right (hne k), zero_smul]
      exact ⟨0, map_zero _⟩
  have hempty : ∀ (m : ℕ) (c : Chains ℤ U.space m), c ∈ supportedIn ℤ (U.proj ⁻¹' ∅) m →
      c = 0 := by
    intro m c hc
    rw [preimage_empty, supportedIn_empty_eq_bot] at hc
    exact (Submodule.mem_bot ℤ).1 hc
  have hempty' : ∀ (m : ℕ) (c : Chains ℤ U.space m), c ∈ supportedIn ℤ (∅ : Set U.space) m →
      c = 0 := by
    intro m c hc
    rw [supportedIn_empty_eq_bot] at hc
    exact (Submodule.mem_bot ℤ).1 hc
  have htr : translate (E := U.space) π (1 : π) = ContinuousMap.id U.space :=
    ContinuousMap.ext fun x => one_smul π x
  have heqv : ∀ (S : Set U.space) (q : ℕ) (χ : Chains ℤ U.space q →ₗ[ℤ] MonoidAlgebra ℤ π),
      (∀ c ∈ supportedIn ℤ S q, c = 0) → χ ∈ equivariantCochains ℤ π S q := by
    intro S q χ hS
    refine ⟨fun g c => ?_, fun c hc => by rw [hS c hc, map_zero]⟩
    rw [Subsingleton.elim g 1, htr, push_id, ← MonoidAlgebra.one_def, one_mul]
  have hdeck : ∀ (a : MonoidAlgebra ℤ π) (c : Chains ℤ U.space 0),
      deckSum ℤ π 0 a c = a.coeff 1 • c := by
    intro a c
    have e : a.coeff = Finsupp.single (1 : π) (a.coeff 1) := by
      rw [Subsingleton.elim (1 : π) default]
      exact Finsupp.unique_single _
    change (Finsupp.linearCombination ℤ fun g : π => push ℤ (translate (E := U.space) π g⁻¹) 0)
      a.coeff c = _
    conv_lhs => rw [e]
    rw [Finsupp.linearCombination_single, inv_one, htr, LinearMap.smul_apply, push_id]
  have hzero : ∀ a : MonoidAlgebra ℤ π, a.coeff 1 = 0 → a = 0 := by
    intro a ha
    refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
    rw [Subsingleton.elim g 1, ha]
    rfl
  let L : (Chains ℤ U.space 0 →ₗ[ℤ] MonoidAlgebra ℤ π) →ₗ[ℤ] Chains ℤ U.space 0 :=
    { toFun := fun ψ => (ε * (ψ (generator (σ 0))).coeff 1) • generator (σ 0)
      map_add' := fun a b => by
        simp only [LinearMap.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add,
          add_smul]
      map_smul' := fun r a => by
        simp only [LinearMap.smul_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          smul_eq_mul, RingHom.id_apply, smul_smul]
        rw [mul_left_comm] }
  have hL : ∀ ψ : Chains ℤ U.space 0 →ₗ[ℤ] MonoidAlgebra ℤ π,
      L ψ = (ε * (ψ (generator (σ 0))).coeff 1) • generator (σ 0) := fun _ => rfl
  have hcap : ∀ (h : 0 + 0 = 0) (ψ : Chains ℤ U.space 0 →ₗ[ℤ] MonoidAlgebra ℤ π),
      twistedCap (1 : π →* ℤˣ) 0 0 0 h ψ (ε • generator (σ 0)) = L ψ := by
    intro h ψ
    rw [twistedCap_one, map_smul]
    unfold groupCapAt
    rw [linearExtend_generator, hdeck, huniq 0 ((σ 0).comp _), huniq 0 ((σ 0).comp _), smul_smul]
    rfl
  have hLinj : ∀ ψ : Chains ℤ U.space 0 →ₗ[ℤ] MonoidAlgebra ℤ π, L ψ = 0 → ψ = 0 := by
    intro ψ h
    have h' : (ε * (ψ (generator (σ 0))).coeff 1) • generator (σ 0) =
        (0 : Chains ℤ U.space 0) := h
    have h1 := (smul_eq_zero.1 h').resolve_right (hne 0)
    have h2 : (ψ (generator (σ 0))).coeff 1 = 0 := by
      have := congrArg (ε * ·) h1
      rwa [← mul_assoc, hε, one_mul, mul_zero] at this
    refine hom_ext fun τ => ?_
    rw [huniq 0 τ, hzero _ h2, LinearMap.zero_apply]
  have hLsurj : ∀ c : Chains ℤ U.space 0,
      ∃ ψ : Chains ℤ U.space 0 →ₗ[ℤ] MonoidAlgebra ℤ π, L ψ = c := by
    intro c
    obtain ⟨r, rfl⟩ := hchain _ c
    refine ⟨linearExtend fun _ => MonoidAlgebra.single 1 (ε * r), ?_⟩
    rw [hL, linearExtend_generator, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      ← mul_assoc, hε, one_mul]
  have hco : ∀ (S : Set U.space), (∀ (m : ℕ) (c : Chains ℤ U.space m),
      c ∈ supportedIn ℤ S m → c = 0) → ∀ p, 0 < p →
      Subsingleton (EquivariantCohomology ℤ π S p) := by
    intro S hS p hp
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    refine subsingleton_of_forall_eq 0 fun a => ?_
    obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective _ a
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have hψ : ψ.1 (boundary ℤ (k + 1) (generator (σ (k + 1 + 1)))) = 0 :=
      LinearMap.congr_fun ψ.2.2 _
    by_cases hk : Even k
    · rw [hbd1 (k + 1) (by simpa [Nat.even_add_one] using hk)] at hψ
      have e : ψ.1 = 0 := hom_ext fun τ => by
        rw [huniq _ τ, hψ, LinearMap.zero_apply]
      have e' : ψ = 0 := Subtype.ext e
      rw [e']
      exact zero_mem _
    · refine ⟨linearExtend fun _ => ψ.1 (generator (σ (k + 1))), heqv S k _ (hS k), ?_⟩
      refine hom_ext fun τ => ?_
      have h1 : linearExtend (fun _ : SingularSimplex U.space k => ψ.1 (generator (σ (k + 1))))
          (boundary ℤ k (generator τ)) = ψ.1 (generator τ) := by
        rw [huniq _ τ, hbd1 k hk, linearExtend_generator]
      exact h1
  refine ⟨trivial, fun p hp => ?_, fun p q h => ?_, fun p q h => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have hsing : ∀ c ∈ (singularComplex ℤ U.space).cycles (k + 1),
        c ∈ (singularComplex ℤ U.space).boundaries (k + 1) := fun c hc =>
      hcyc k c (((singularComplex ℤ U.space).mem_cycles_succ k c).1 hc)
    refine ⟨((singularComplex ℤ U.space).subsingleton_homology_iff (k + 1)).2 hsing,
      ((Relative.complex ℤ (U.proj ⁻¹' ∅)).subsingleton_homology_iff (k + 1)).2 fun c hc => ?_,
      hco ∅ hempty' _ (by omega), hco _ hempty _ (by omega)⟩
    obtain ⟨c : Chains ℤ U.space (k + 1), rfl⟩ := Submodule.mkQ_surjective _ c
    refine (Subcomplex.projection_mem_boundaries (C := singularComplex ℤ U.space) _).2 ?_
    have h1 : boundary ℤ k c = 0 :=
      hempty _ _ ((Subcomplex.projection_mem_cycles _).1 hc)
    obtain ⟨w, hw⟩ := hcyc k c h1
    refine ⟨w, ?_⟩
    have e : (singularComplex ℤ U.space).d (k + 1) w = c := hw
    exact (sub_eq_zero.2 e.symm).symm ▸ zero_mem _
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    set P := (supportedComplex ℤ (U.proj ⁻¹' ∅)).projection
    let T : equivariantCocycles ℤ π (∅ : Set U.space) 0 →ₗ[ℤ]
        (Relative.complex ℤ (U.proj ⁻¹' ∅)).cycles 0 :=
      ((P.f 0).comp (L.comp (equivariantCocycles ℤ π (∅ : Set U.space) 0).subtype)).codRestrict _
        fun _ => (Relative.complex ℤ (U.proj ⁻¹' ∅)).mem_cycles_zero _
    let D : EquivariantCohomology ℤ π (∅ : Set U.space) 0 →ₗ[ℤ]
        Relative.Homology ℤ (U.proj ⁻¹' ∅) 0 :=
      Submodule.liftQ _ (((Relative.complex ℤ (U.proj ⁻¹' ∅)).quotientMap 0).comp T) <| by
        intro a ha
        have e : a = 0 := Subtype.ext ((Submodule.mem_bot ℤ).1 ha)
        exact e ▸ zero_mem _
    have hD : Bijective D := by
      constructor
      · refine (injective_iff_map_eq_zero D).2 fun a ha => ?_
        obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective _ a
        have h1 := ((Relative.complex ℤ (U.proj ⁻¹' ∅)).cycleClass_eq_zero_iff (T ψ).2).1 ha
        obtain ⟨b, hb⟩ := h1
        obtain ⟨w : Chains ℤ U.space 1, rfl⟩ := Submodule.mkQ_surjective _ b
        have h2 : P.f 0 (boundary ℤ 0 w - L ψ.1) = 0 := by
          have c : P.f 0 (boundary ℤ 0 w) =
              (Relative.complex ℤ (U.proj ⁻¹' ∅)).d 0 (P.f 1 w) := (P.comm 0 w).symm
          exact (map_sub (P.f 0) _ _).trans (sub_eq_zero.2 (c.trans hb))
        have h3 := hempty _ _ ((supportedComplex ℤ (U.proj ⁻¹' ∅)).projection_eq_zero_iff.1 h2)
        rw [hbd0 0 Even.zero, zero_sub, neg_eq_zero] at h3
        have e : ψ = 0 := Subtype.ext (hLinj _ h3)
        exact (congrArg _ e).trans (map_zero _)
      · intro x
        obtain ⟨c, hc, rfl⟩ := (Relative.complex ℤ (U.proj ⁻¹' ∅)).exists_representative 0 x
        obtain ⟨c' : Chains ℤ U.space 0, rfl⟩ := Submodule.mkQ_surjective _ c
        obtain ⟨ψ, hψ⟩ := hLsurj c'
        have hm : ψ ∈ equivariantCocycles ℤ π (∅ : Set U.space) 0 := by
          refine ⟨heqv ∅ 0 ψ (hempty' 0), LinearMap.mem_ker.2 (hom_ext fun τ => ?_)⟩
          change ψ (boundary ℤ 0 (generator τ)) = 0
          rw [hbd0 0 Even.zero, map_zero]
        refine ⟨equivariantClass ℤ π ⟨ψ, hm⟩, ?_⟩
        change (Relative.complex ℤ (U.proj ⁻¹' ∅)).cycleClass (P.f 0 (L ψ)) _ = _
        refine ((Relative.complex ℤ (U.proj ⁻¹' ∅)).cycleClass_eq_iff
          ((Relative.complex ℤ (U.proj ⁻¹' ∅)).mem_cycles_zero _) hc).2 ?_
        have e : P.f 0 (L ψ) = ((supportedComplex ℤ (U.proj ⁻¹' ∅)).chains 0).mkQ c' :=
          congrArg (P.f 0) hψ
        exact (sub_eq_zero.2 e).symm ▸ zero_mem _
    refine ⟨LinearEquiv.ofBijective D hD, fun ψ => ?_⟩
    have e := hcap h ψ.1
    refine ⟨(Relative.complex ℤ (U.proj ⁻¹' ∅)).mem_cycles_zero _, ?_⟩
    exact congrArg ((Relative.complex ℤ (U.proj ⁻¹' ∅)).quotientMap 0)
      (Subtype.ext (congrArg (P.f 0) e).symm)
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    let T : equivariantCocycles ℤ π (U.proj ⁻¹' ∅) 0 →ₗ[ℤ]
        (singularComplex ℤ U.space).cycles 0 :=
      (L.comp (equivariantCocycles ℤ π (U.proj ⁻¹' ∅) 0).subtype).codRestrict _
        fun _ => (singularComplex ℤ U.space).mem_cycles_zero _
    let D : EquivariantCohomology ℤ π (U.proj ⁻¹' ∅) 0 →ₗ[ℤ] Homology ℤ U.space 0 :=
      Submodule.liftQ _ (((singularComplex ℤ U.space).quotientMap 0).comp T) <| by
        intro a ha
        have e : a = 0 := Subtype.ext ((Submodule.mem_bot ℤ).1 ha)
        exact e ▸ zero_mem _
    have hD : Bijective D := by
      constructor
      · refine (injective_iff_map_eq_zero D).2 fun a ha => ?_
        obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective _ a
        have h1 := ((singularComplex ℤ U.space).cycleClass_eq_zero_iff (T ψ).2).1 ha
        obtain ⟨w : Chains ℤ U.space 1, hw⟩ := h1
        have h3 : L ψ.1 = 0 := hw.symm.trans (hbd0 0 Even.zero w)
        have e : ψ = 0 := Subtype.ext (hLinj _ h3)
        exact (congrArg _ e).trans (map_zero _)
      · intro x
        obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ U.space).exists_representative 0 x
        obtain ⟨ψ, hψ⟩ := hLsurj c
        have hm : ψ ∈ equivariantCocycles ℤ π (U.proj ⁻¹' ∅) 0 := by
          refine ⟨heqv _ 0 ψ (hempty 0), LinearMap.mem_ker.2 (hom_ext fun τ => ?_)⟩
          change ψ (boundary ℤ 0 (generator τ)) = 0
          rw [hbd0 0 Even.zero, map_zero]
        refine ⟨equivariantClass ℤ π ⟨ψ, hm⟩, ?_⟩
        exact congrArg ((singularComplex ℤ U.space).quotientMap 0) (Subtype.ext hψ)
    refine ⟨LinearEquiv.ofBijective D hD, fun ψ => ?_⟩
    refine ⟨(singularComplex ℤ U.space).mem_cycles_zero _, ?_⟩
    exact congrArg ((singularComplex ℤ U.space).quotientMap 0) (Subtype.ext (hcap h ψ.1).symm)

end Point

theorem push_sub_push_mem_boundaries {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) (c : Chains ℤ X n)
    (hc : c ∈ (singularComplex ℤ X).cycles n) :
    push ℤ f n c - push ℤ g n c ∈ (singularComplex ℤ Y).boundaries n := by
  have e := LinearMap.congr_fun (OAI.Topology.SingularHomology.Homology.map_eq_of_homotopic ℤ h n)
    ((singularComplex ℤ X).cycleClass c hc)
  exact ((singularComplex ℤ Y).cycleClass_eq_iff ((inducedMap ℤ f).maps_cycles hc)
    ((inducedMap ℤ g).maps_cycles hc)).1 e

theorem nonempty_chartedSpace_of_cover {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    {ι : Type*} (e : ι → OpenPartialHomeomorph X H) (cover : ∀ x, ∃ i, x ∈ (e i).source) :
    Nonempty (ChartedSpace H X) := by
  choose i hi using cover
  exact ⟨{ atlas := range fun x => e (i x), chartAt := fun x => e (i x), mem_chart_source := hi,
           chart_mem_atlas := fun x => mem_range_self x }⟩

theorem exists_closed_piece {G : Type} [Group G] {K : Type} [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [PathConnectedSpace K] (V : UniversalCover G K) (m : ℕ)
    {ι : Type*} (e : ι → OpenPartialHomeomorph K (Fin m → ℝ)) (cover : ∀ x, ∃ i, x ∈ (e i).source)
    (pos : ∀ i i', IsPositiveTransition (e i) (e i'))
    (hpoint : m = 0 → Nonempty (Unique K) ∧ Nonempty (Unique V.space) ∧ Nonempty (Unique G)) :
    ∃ c : Chains ℤ K m, IsGeneratingCycle m c ∧
      (∀ m', ∀ h : m = m' + 1, IsFundamentalChain (∅ : Set K) m' (h ▸ c)) ∧
      ∀ ε : ℤ, ε * ε = 1 → ∀ c' : Chains ℤ V.space m, push ℤ V.proj m c' = ε • c →
        IsDualityPair (1 : G →* ℤˣ) V ∅ m c' := by
  cases m with
  | zero =>
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩⟩ := hpoint rfl
    refine ⟨_, isGeneratingCycle_point, fun m' h => by omega, fun ε hε c' hc' => ?_⟩
    have e : c' = ε • generator (ContinuousMap.const (Simplex 0) (default : V.space)) := by
      have hp : push ℤ V.proj 0
          (ε • generator (ContinuousMap.const (Simplex 0) (default : V.space))) =
            ε • generator (ContinuousMap.const (Simplex 0) (default : K)) := by
        rw [map_smul, push_generator]
        exact congrArg (ε • generator ·) (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
      have inj : Injective V.proj := fun a b _ => Subsingleton.elim _ _
      exact injective_push ℤ V.proj inj 0 (hc'.trans hp.symm)
    rw [e]
    exact isDualityPair_point V ε hε
  | succ m =>
    have : IsEmpty (∅ : Set K) := Set.isEmpty_coe_sort.2 rfl
    have bs : Nonempty (ChartedSpace (Fin m → ℝ) (∅ : Set K)) :=
      ⟨{ atlas := ∅, chartAt := fun x => (this.false x).elim,
         mem_chart_source := fun x => (this.false x).elim,
         chart_mem_atlas := fun x => (this.false x).elim }⟩
    have hc : IsClosedEmbedding fun p : (∅ : Set K) × unitInterval => (p.1 : K) := by
      refine IsClosedEmbedding.of_continuous_injective_isClosedMap
        (continuous_subtype_val.comp continuous_fst) (fun p => (this.false p.1).elim)
        fun s _ => ?_
      rw [show s = ∅ from eq_empty_of_forall_notMem fun p _ => this.false p.1, image_empty]
      exact isClosed_empty
    have ho : IsOpen
        ((fun p : (∅ : Set K) × unitInterval => (p.1 : K)) '' {p | (p.2 : ℝ) < 1}) := by
      rw [show {p : (∅ : Set K) × unitInterval | (p.2 : ℝ) < 1} = ∅ from
        eq_empty_of_forall_notMem fun p _ => this.false p.1, image_empty]
      exact isOpen_empty
    obtain ⟨hcol, c, hfc⟩ := exists_fundamentalChain_of_atlas
      (fun p : (∅ : Set K) × unitInterval => (p.1 : K)) hc (fun a => rfl) ho e
      (fun x _ => cover x) pos bs
    refine ⟨c, isGeneratingCycle_of_closed hcol hfc, fun m' h => ?_, fun ε hε c' hc' => ?_⟩
    · obtain rfl : m = m' := by omega
      exact hfc
    · have hfε : IsFundamentalChain (∅ : Set K) m (ε • c) := by
        refine ⟨?_, fun x hx => ?_⟩
        · rw [map_smul]
          exact Submodule.smul_mem _ _ hfc.boundary_mem
        · obtain ⟨h, f, hf⟩ := hfc.isLocalGenerator x hx
          have h' : (supportedComplex ℤ ({x}ᶜ : Set K)).projection.f (m + 1) (ε • c) =
              ε • (supportedComplex ℤ ({x}ᶜ : Set K)).projection.f (m + 1) c :=
            map_smul ((supportedComplex ℤ ({x}ᶜ : Set K)).projection.f (m + 1)) ε c
          have hε1 : ε = 1 ∨ ε = -1 := by
            rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one ε hε) with h | h
            · exact Or.inl h
            · exact Or.inr h
          rcases hε1 with rfl | rfl
          · rw [one_smul]
            exact ⟨h, f, hf⟩
          · have hn : (supportedComplex ℤ ({x}ᶜ : Set K)).projection.f (m + 1) ((-1 : ℤ) • c) =
                -(supportedComplex ℤ ({x}ᶜ : Set K)).projection.f (m + 1) c := by
              rw [neg_one_zsmul]
              exact map_neg ((supportedComplex ℤ ({x}ᶜ : Set K)).projection.f (m + 1)) c
            have hm := Submodule.neg_mem _ h
            refine ⟨hn ▸ hm, f.trans (LinearEquiv.neg ℤ), ?_⟩
            have ec : (Relative.complex ℤ ({x}ᶜ : Set K)).cycleClass _ (hn ▸ hm) =
                -(Relative.complex ℤ ({x}ᶜ : Set K)).cycleClass _ h :=
              (congrArg ((Relative.complex ℤ ({x}ᶜ : Set K)).quotientMap (m + 1))
                (show (⟨_, hn ▸ hm⟩ : (Relative.complex ℤ ({x}ᶜ : Set K)).cycles (m + 1)) =
                  -⟨_, h⟩ from Subtype.ext hn)).trans (map_neg _ _)
            rw [ec, map_neg, LinearEquiv.trans_apply, hf]
            exact neg_neg (1 : ℤ)
      exact isDualityPair_of_collared V hcol hfε c' hc'

def transportCover {G : Type} [Group G] {K K' : Type} [TopologicalSpace K]
    [TopologicalSpace K'] (V : UniversalCover G K) (h : K ≃ₜ K') : UniversalCover G K' where
  space := V.space
  proj := (h : C(K, K')).comp V.proj
  isQuotientCoveringMap :=
    { toIsQuotientMap := h.isQuotientMap.comp V.isQuotientCoveringMap.toIsQuotientMap
      continuous_const_smul := V.isQuotientCoveringMap.continuous_const_smul
      apply_eq_iff_mem_orbit :=
        h.injective.eq_iff.trans V.isQuotientCoveringMap.apply_eq_iff_mem_orbit
      disjoint := V.isQuotientCoveringMap.disjoint }

theorem exists_isPoincarePair_of_pieces {π : Type} [Group π] {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [PathConnectedSpace Y] (U : UniversalCover π Y) {A : Set Y} {m : ℕ}
    (cl : A × unitInterval → Y) (hcl : IsClosedEmbedding cl) (h₀ : ∀ a : A, cl (a, 0) = a)
    (ho : IsOpen (cl '' {p | (p.2 : ℝ) < 1}))
    {α : Type*} (e : α → OpenPartialHomeomorph Y (Fin (m + 1) → ℝ))
    (cover : ∀ x ∈ Aᶜ, ∃ i, x ∈ (e i).source) (pos : ∀ i i', IsPositiveTransition (e i) (e i'))
    {ι : Type} [Fintype ι] [Nonempty ι] {K : ι → Type} [∀ i, TopologicalSpace (K i)]
    [∀ i, T2Space (K i)] [∀ i, CompactSpace (K i)] (f : ∀ i, C(K i, Y)) (hf : ∀ i, Injective (f i))
    (hd : Pairwise (Disjoint on fun i => range (f i))) (hA : ⋃ i, range (f i) = A)
    (charts : Nonempty (ChartedSpace (Fin m → ℝ) A))
    {G : ι → Type} [∀ i, Group (G i)] (V : ∀ i, UniversalCover (G i) (K i))
    (hom : ∀ i, G i →* π) (lift : ∀ i, C((V i).space, U.space))
    (proj_lift : ∀ i x, U.proj (lift i x) = f i ((V i).proj x))
    (lift_smul : ∀ i (g : G i) x, lift i (g • x) = hom i g • lift i x)
    (c : ∀ i, Chains ℤ (K i) m) (hg : ∀ i, IsGeneratingCycle m (c i))
    (hdual : ∀ i, ∀ ε : ℤ, ε * ε = 1 → ∀ c' : Chains ℤ (V i).space m,
      push ℤ (V i).proj m c' = ε • c i → IsDualityPair (1 : G i →* ℤˣ) (V i) ∅ m c')
    (s : ι → ℤ) (hs : ∀ i, s i * s i = 1) (y : Chains ℤ Y (m + 1))
    (hy : boundary ℤ m y = ∑ i, push ℤ (f i) m (s i • c i)) :
    ∃ z : Chains ℤ U.space (m + 1),
      _root_.Novikov.WallSurgery.Even.IsPoincarePair (1 : π →* ℤˣ) U A m z := by
  have hemb : ∀ i, IsEmbedding (f i) := fun i =>
    ((f i).continuous.isClosedEmbedding (hf i)).isEmbedding
  have hclosed : ∀ i, IsClosed (range (f i)) := fun i =>
    (isCompact_range (f i).continuous).isClosed
  obtain ⟨hcol, z₀, hz₀⟩ := exists_fundamentalChain_of_atlas cl hcl h₀ ho e cover pos charts
  have hz : push ℤ U.proj (m + 1) (simplexLift U (m + 1) z₀) = z₀ := push_simplexLift U _ _
  set z := simplexLift U (m + 1) z₀
  obtain ⟨ε, hε, a, ha, hcmp⟩ := exists_boundary_comparison f hcol hz₀ hemb hclosed hd hA c hg
    s hs y hy
  have hεs : ∀ i, (ε * s i) * (ε * s i) = 1 := fun i => by
    rw [mul_mul_mul_comm, hε, hs i, one_mul]
  let c' : ∀ i, Chains ℤ (V i).space m := fun i => simplexLift (V i) m ((ε * s i) • c i)
  have hc' : ∀ i, push ℤ (V i).proj m (c' i) = (ε * s i) • c i := fun i => push_simplexLift _ _ _
  let H : ∀ i, K i ≃ₜ range (f i) := fun i => (hemb i).toHomeomorph
  refine ⟨z, isDualityPair_of_collared U hcol hz₀ z hz,
    ι, inferInstance, fun i => range (f i), fun i => ?_, hd, hA, fun i => ?_, ?_⟩
  · refine
      { group := G i
        cover := transportCover (V i) (H i)
        hom := hom i
        lift := lift i
        proj_lift := proj_lift i
        lift_smul := lift_smul i
        chain := c' i
        isDualityPair := ?_ }
    rw [MonoidHom.one_comp]
    have h := hdual i _ (hεs i) (c' i) (hc' i)
    exact ⟨h.isTwistedCycle, h.vanishing, h.absolute, h.relative⟩
  · refine ⟨(⋃ j ∈ ({i}ᶜ : Set ι), range (f j))ᶜ,
      ((toFinite _).isClosed_biUnion fun j _ => hclosed j).isOpen_compl, ?_⟩
    ext x
    constructor
    · intro hx
      refine ⟨hA ▸ mem_iUnion.2 ⟨i, hx⟩, fun h => ?_⟩
      obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
      exact (hd (show j ≠ i from hj)).le_bot ⟨h, hx⟩
    · rintro ⟨hxA, hx⟩
      rw [← hA] at hxA
      obtain ⟨j, hj⟩ := mem_iUnion.1 hxA
      by_cases e : j = i
      · exact e ▸ hj
      · exact (hx (mem_iUnion₂.2 ⟨j, e, hj⟩)).elim
  · set ã := simplexLift U (m + 1) a
    have hcomp : ∀ i, push ℤ U.proj m (push ℤ (lift i) m (c' i)) =
        push ℤ (f i) m ((ε * s i) • c i) := by
      intro i
      have e : U.proj.comp (lift i) = (f i).comp (V i).proj :=
        ContinuousMap.ext (proj_lift i)
      rw [push_comp, e, ← push_comp, hc']
    have h0 : push ℤ U.proj m
        (∑ i, push ℤ (lift i) m (c' i) - boundary ℤ m z + boundary ℤ m ã) = 0 := by
      rw [map_add, map_sub, map_sum, push_boundary, push_boundary, hz, push_simplexLift]
      simp only [hcomp]
      rw [← hcmp]
      abel
    have ht := mem_twistRelations_of_push_eq_zero U m _ h0
    refine Submodule.mem_sup.2 ⟨boundary ℤ m (-ã), LinearMap.mem_range_self _ _, _, ht, ?_⟩
    change boundary ℤ m (-ã) +
      (∑ i, push ℤ (lift i) m (c' i) - boundary ℤ m z + boundary ℤ m ã) =
        ∑ i, push ℤ (lift i) m (c' i) - boundary ℤ m z
    rw [map_neg]
    abel

end Novikov.WallSurgery.Tori
