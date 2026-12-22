module

public import Novikov.WallSurgery.Even.Degree
public import Novikov.WallSurgery.Even.Algebra

@[expose] public section

noncomputable section

open Set Function Topology MulOpposite LinearMap
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Even

open Novikov.Wall Novikov.LefschetzDuality Novikov.WhiteheadGroup

universe u

section Chains

variable (π : Type) [CommGroup π] (E : Type u) [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E]

def EquivariantChains (π : Type) [CommGroup π] (E : Type u) [TopologicalSpace E]
    [MulAction π E] [ContinuousConstSMul π E] (n : ℕ) : Type u := Chains ℤ E n

instance (n : ℕ) : AddCommGroup (EquivariantChains π E n) :=
  inferInstanceAs (AddCommGroup (Chains ℤ E n))

def chainAction (n : ℕ) : π →* Module.End ℤ (Chains ℤ E n) where
  toFun g := push ℤ (translate π g) n
  map_one' := by
    rw [show (translate π (1 : π) : C(E, E)) = ContinuousMap.id E from
      ContinuousMap.ext fun x => one_smul π x]
    exact LinearMap.ext fun c => push_id ℤ n c
  map_mul' g h := LinearMap.ext fun c => (push_translate_push ℤ π n g h c).symm

instance (n : ℕ) : Module (MonoidAlgebra ℤ π) (EquivariantChains π E n) :=
  Module.compHom (Chains ℤ E n)
    (MonoidAlgebra.lift ℤ (Module.End ℤ (Chains ℤ E n)) π (chainAction π E n)).toRingHom

def toEquivariant (n : ℕ) : Chains ℤ E n ≃+ EquivariantChains π E n := AddEquiv.refl _

variable {π E}

theorem single_smul_chains (n : ℕ) (g : π) (m : ℤ) (c : EquivariantChains π E n) :
    (MonoidAlgebra.single g m : MonoidAlgebra ℤ π) • c =
      toEquivariant π E n (m • push ℤ (translate π g) n ((toEquivariant π E n).symm c)) := by
  change MonoidAlgebra.lift ℤ (Module.End ℤ (Chains ℤ E n)) π (chainAction π E n)
    (MonoidAlgebra.single g m) ((toEquivariant π E n).symm c) = _
  rw [MonoidAlgebra.lift_single]
  rfl

def equivariantMap {E' : Type u} [TopologicalSpace E'] [MulAction π E']
    [ContinuousConstSMul π E'] {m n : ℕ} (L : Chains ℤ E m →ₗ[ℤ] Chains ℤ E' n)
    (h : ∀ (g : π) c, L (push ℤ (translate π g) m c) = push ℤ (translate π g) n (L c)) :
    EquivariantChains π E m →ₗ[MonoidAlgebra ℤ π] EquivariantChains π E' n where
  toFun c := toEquivariant π E' n (L ((toEquivariant π E m).symm c))
  map_add' a b := by
    change L ((toEquivariant π E m).symm a + (toEquivariant π E m).symm b) = _
    rw [map_add]
    rfl
  map_smul' a c := by
    rw [RingHom.id_apply]
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      rw [zero_smul, zero_smul]
      change L 0 = 0
      exact map_zero L
    | add a b ha hb =>
      rw [add_smul, add_smul, ← ha, ← hb]
      change L ((toEquivariant π E m).symm (a • c) + (toEquivariant π E m).symm (b • c)) = _
      rw [map_add]
      rfl
    | single g r =>
      rw [single_smul_chains, single_smul_chains]
      change L (r • push ℤ (translate π g) m ((toEquivariant π E m).symm c)) = _
      rw [map_zsmul, h]
      rfl

def equivariantCochainMap {n : ℕ} (ψ : Chains ℤ E n →ₗ[ℤ] MonoidAlgebra ℤ π)
    (h : IsEquivariantCochain ψ) :
    EquivariantChains π E n →ₗ[MonoidAlgebra ℤ π] MonoidAlgebra ℤ π where
  toFun c := ψ ((toEquivariant π E n).symm c)
  map_add' a b := by
    change ψ ((toEquivariant π E n).symm a + (toEquivariant π E n).symm b) = _
    rw [map_add]
  map_smul' a c := by
    rw [RingHom.id_apply]
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      rw [zero_smul, zero_smul]
      exact map_zero ψ
    | add a b ha hb =>
      rw [add_smul, add_smul, ← ha, ← hb]
      change ψ ((toEquivariant π E n).symm (a • c) + (toEquivariant π E n).symm (b • c)) = _
      rw [map_add]
    | single g r =>
      rw [single_smul_chains]
      change ψ (r • push ℤ (translate π g) n ((toEquivariant π E n).symm c)) = _
      rw [map_zsmul, h]
      rw [smul_eq_mul, ← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

def underlyingCochain {n : ℕ}
    (α : EquivariantChains π E n →ₗ[MonoidAlgebra ℤ π] MonoidAlgebra ℤ π) :
    Chains ℤ E n →ₗ[ℤ] MonoidAlgebra ℤ π :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun c => α (toEquivariant π E n c)
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun a b => by rw [map_add, map_add] }

theorem underlyingCochain_equivariant {n : ℕ}
    (α : EquivariantChains π E n →ₗ[MonoidAlgebra ℤ π] MonoidAlgebra ℤ π) :
    IsEquivariantCochain (underlyingCochain α) := by
  intro g c
  change α (toEquivariant π E n (push ℤ (translate π g) n c)) =
    MonoidAlgebra.single g 1 * α (toEquivariant π E n c)
  rw [← smul_eq_mul, ← map_smul, single_smul_chains, one_smul]
  rfl

theorem projective_equivariantChains (hfree : ∀ (g : π) (x : E), g • x = x → g = 1) (n : ℕ) :
    Module.Projective (MonoidAlgebra ℤ π) (EquivariantChains π E n) := by
  classical
  let Ω := Quotient (MulAction.orbitRel π (SingularSimplex E n))
  let rep : Ω → SingularSimplex E n := Quotient.out
  have hex : ∀ σ : SingularSimplex E n, ∃ g : π, g • rep (Quotient.mk _ σ) = σ := by
    intro σ
    have h : MulAction.orbitRel π (SingularSimplex E n) (rep (Quotient.mk _ σ)) σ :=
      Quotient.mk_out (s := MulAction.orbitRel π (SingularSimplex E n)) σ
    obtain ⟨g, hg⟩ := h
    change g • σ = rep (Quotient.mk _ σ) at hg
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  choose γ hγ using hex
  have huniq : ∀ (g h : π) (σ : SingularSimplex E n), g • σ = h • σ → g = h := by
    intro g h σ e
    have h1 : (h⁻¹ * g) • σ = σ := by rw [mul_smul, e, inv_smul_smul]
    have h2 := hfree (h⁻¹ * g) (σ (vertex 0)) (DFunLike.congr_fun h1 (vertex 0))
    exact (inv_mul_eq_one.1 h2).symm
  let b : (Ω →₀ MonoidAlgebra ℤ π) →ₗ[MonoidAlgebra ℤ π] EquivariantChains π E n :=
    Finsupp.linearCombination (MonoidAlgebra ℤ π)
      fun ω => toEquivariant π E n (generator (rep ω))
  let inv : Chains ℤ E n →ₗ[ℤ] (Ω →₀ MonoidAlgebra ℤ π) :=
    linearExtend fun σ => Finsupp.single (Quotient.mk _ σ) (MonoidAlgebra.single (γ σ) 1)
  have hsm : ∀ (g : π) (σ : SingularSimplex E n),
      (MonoidAlgebra.single g 1 : MonoidAlgebra ℤ π) • toEquivariant π E n (generator σ) =
        toEquivariant π E n (generator (g • σ)) := by
    intro g σ
    rw [single_smul_chains, one_smul, AddEquiv.symm_apply_apply, push_generator]
    rfl
  have hinv : ∀ (ω : Ω) (a : MonoidAlgebra ℤ π),
      inv ((toEquivariant π E n).symm (b (Finsupp.single ω a))) = Finsupp.single ω a := by
    intro ω a
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [Finsupp.single_zero, map_zero, map_zero, map_zero]
    | add x y hx hy =>
      rw [Finsupp.single_add, map_add, map_add, map_add, hx, hy]
    | single g m =>
      have e : b (Finsupp.single ω (MonoidAlgebra.single g m)) =
          toEquivariant π E n (m • generator (g • rep ω)) := by
        change Finsupp.linearCombination (MonoidAlgebra ℤ π)
          (fun ω => toEquivariant π E n (generator (rep ω)))
            (Finsupp.single ω (MonoidAlgebra.single g m)) = _
        rw [Finsupp.linearCombination_single, single_smul_chains, AddEquiv.symm_apply_apply,
          push_generator]
        rfl
      have hω : (Quotient.mk _ (g • rep ω) : Ω) = ω := by
        refine (Quotient.sound ?_).trans ω.out_eq
        exact ⟨g, rfl⟩
      have hg : γ (g • rep ω) = g := by
        refine huniq _ _ (rep ω) ?_
        have := hγ (g • rep ω)
        rwa [hω] at this
      rw [e, AddEquiv.symm_apply_apply, map_zsmul]
      change m • linearExtend _ (generator (g • rep ω)) = _
      rw [linearExtend_generator, hω, hg, Finsupp.smul_single, MonoidAlgebra.smul_single,
        smul_eq_mul, mul_one]
  have hb : Bijective b := by
    refine ⟨fun x y e => ?_, fun c => ?_⟩
    · have key : ∀ x, inv ((toEquivariant π E n).symm (b x)) = x := by
        intro x
        induction x using Finsupp.induction_linear with
        | zero => rw [map_zero, map_zero, map_zero]
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
        | single ω a => exact hinv ω a
      rw [← key x, ← key y, e]
    · have hgen : ∀ σ : SingularSimplex E n,
          toEquivariant π E n (generator σ) ∈ LinearMap.range b := by
        intro σ
        refine ⟨Finsupp.single (Quotient.mk _ σ) (MonoidAlgebra.single (γ σ) 1), ?_⟩
        change Finsupp.linearCombination (MonoidAlgebra ℤ π)
          (fun ω => toEquivariant π E n (generator (rep ω))) (Finsupp.single _ _) = _
        rw [Finsupp.linearCombination_single, hsm, hγ]
      obtain ⟨c, rfl⟩ := (toEquivariant π E n).surjective c
      change toEquivariant π E n c ∈ LinearMap.range b
      induction c using Finsupp.induction_linear with
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add x y hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      | single σ m =>
        have e : toEquivariant π E n (Finsupp.single σ m) =
            (MonoidAlgebra.single 1 m : MonoidAlgebra ℤ π) •
              toEquivariant π E n (generator σ) := by
          rw [single_smul_chains, AddEquiv.symm_apply_apply,
            show (translate π (1 : π) : C(E, E)) = ContinuousMap.id E from
              ContinuousMap.ext fun x => one_smul π x, push_id]
          congr 1
          exact (Finsupp.smul_single_one σ m).symm
        rw [e]
        exact Submodule.smul_mem _ _ (hgen σ)
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective b hb)

end Chains

section Cone

variable {π : Type} [CommGroup π] {E E' : Type u} [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E] [TopologicalSpace E'] [MulAction π E'] [ContinuousConstSMul π E']

def chainBoundary (n : ℕ) :
    EquivariantChains π E (n + 1) →ₗ[MonoidAlgebra ℤ π] EquivariantChains π E n :=
  equivariantMap (boundary ℤ n) fun g c => (push_boundary ℤ (translate π g) n c).symm

variable (f : C(E, E')) (hf : ∀ (g : π) x, f (g • x) = g • f x)

def chainPush (n : ℕ) :
    EquivariantChains π E n →ₗ[MonoidAlgebra ℤ π] EquivariantChains π E' n :=
  equivariantMap (push ℤ f n) fun g c => push_translate_comm f hf g n c

theorem chainPush_boundary (n : ℕ) (x : EquivariantChains π E (n + 1)) :
    chainPush f hf n (chainBoundary n x) = chainBoundary n (chainPush f hf (n + 1) x) :=
  push_boundary ℤ f n x

theorem chainBoundary_boundary (n : ℕ) (x : EquivariantChains π E (n + 2)) :
    chainBoundary n (chainBoundary (n + 1) x) = 0 :=
  (singularComplex ℤ E).d_sq n x

def coneObj (π : Type) [CommGroup π] (E E' : Type u) [TopologicalSpace E] [MulAction π E]
    [ContinuousConstSMul π E] [TopologicalSpace E'] [MulAction π E']
    [ContinuousConstSMul π E'] : ℕ → ModuleCat.{u} (MonoidAlgebra ℤ π)
  | 0 => ModuleCat.of _ (EquivariantChains π E' 0)
  | n + 1 => ModuleCat.of _ (EquivariantChains π E n × EquivariantChains π E' (n + 1))

abbrev coneModule (π : Type) [CommGroup π] (E E' : Type u) [TopologicalSpace E] [MulAction π E]
    [ContinuousConstSMul π E] [TopologicalSpace E'] [MulAction π E']
    [ContinuousConstSMul π E'] (n : ℕ) : Type u :=
  coneObj π E E' n

def coneBoundary : ∀ n, coneModule π E E' (n + 1) →ₗ[MonoidAlgebra ℤ π] coneModule π E E' n
  | 0 => (chainPush f hf 0).coprod (chainBoundary 0)
  | n + 1 => (-(chainBoundary n) ∘ₗ LinearMap.fst _ _ _).prod
      ((chainPush f hf (n + 1)).coprod (chainBoundary (n + 1)))

theorem coneBoundary_boundary (n : ℕ) :
    coneBoundary f hf n ∘ₗ coneBoundary f hf (n + 1) = 0 := by
  cases n with
  | zero =>
    refine LinearMap.ext fun ⟨x, y⟩ => ?_
    change chainPush f hf 0 (-(chainBoundary 0 x)) +
      chainBoundary 0 (chainPush f hf 1 x + chainBoundary 1 y) = 0
    rw [map_neg, map_add, chainPush_boundary, chainBoundary_boundary, add_zero, neg_add_cancel]
  | succ n =>
    refine LinearMap.ext fun ⟨x, y⟩ => Prod.ext ?_ ?_
    · change -(chainBoundary n (-(chainBoundary (n + 1) x))) = 0
      rw [map_neg, neg_neg, chainBoundary_boundary]
    · change chainPush f hf (n + 1) (-(chainBoundary (n + 1) x)) +
        chainBoundary (n + 1) (chainPush f hf (n + 2) x + chainBoundary (n + 2) y) = 0
      rw [map_neg, map_add, chainPush_boundary, chainBoundary_boundary, add_zero,
        neg_add_cancel]

def ChainSurjective (n : ℕ) : Prop :=
  ∀ y ∈ (singularComplex ℤ E').cycles n, ∃ x ∈ (singularComplex ℤ E).cycles n,
    ∃ b : Chains ℤ E' (n + 1), y = push ℤ f n x + boundary ℤ n b

def ChainInjective (n : ℕ) : Prop :=
  ∀ x ∈ (singularComplex ℤ E).cycles n, ∀ b : Chains ℤ E' (n + 1),
    push ℤ f n x = boundary ℤ n b → ∃ a : Chains ℤ E (n + 1), x = boundary ℤ n a

theorem exists_coneBoundary_eq (m : ℕ) (hs : ChainSurjective f (m + 1))
    (x : EquivariantChains π E m) (y : EquivariantChains π E' (m + 1))
    (a : EquivariantChains π E (m + 1)) (ha : x = chainBoundary m a)
    (hy : chainPush f hf m x + chainBoundary m y = 0) :
    ∃ t : coneObj π E E' (m + 2), coneBoundary f hf (m + 1) t = (x, y) := by
  have hcyc : chainBoundary m (chainPush f hf (m + 1) a + y) = 0 := by
    rw [map_add, ← chainPush_boundary, ← ha, hy]
  obtain ⟨c, hc, e, he⟩ := hs (chainPush f hf (m + 1) a + y) hcyc
  set c' : EquivariantChains π E (m + 1) := c with hc'
  set e' : EquivariantChains π E' (m + 2) := e with he'
  have hc0 : chainBoundary m c' = 0 := hc
  have he0 : chainPush f hf (m + 1) a + y =
      chainPush f hf (m + 1) c' + chainBoundary (m + 1) e' := he
  refine ⟨(c' - a, e'), Prod.ext ?_ ?_⟩
  · change -(chainBoundary m (c' - a)) = x
    rw [map_sub, hc0, zero_sub, neg_neg, ha]
  · change chainPush f hf (m + 1) (c' - a) + chainBoundary (m + 1) e' = y
    rw [map_sub, sub_add_eq_add_sub, ← he0, add_sub_cancel_left]

theorem chainCycles_le_range_of_degree (i : ℕ) (hs : ∀ n, ChainSurjective f n)
    (hi : ∀ n, n + 1 = i → ChainInjective f n) :
    chainCycles (coneBoundary f hf) i ≤ LinearMap.range (coneBoundary f hf i) := by
  cases i with
  | zero =>
    intro y _
    obtain ⟨x, -, b, hb⟩ := hs 0 ((toEquivariant π E' 0).symm y) trivial
    exact ⟨(toEquivariant π E 0 x, toEquivariant π E' 1 b), hb.symm⟩
  | succ m =>
    rintro ⟨x, y⟩ h
    change coneBoundary f hf m (x, y) = 0 at h
    have hx : (toEquivariant π E m).symm x ∈ (singularComplex ℤ E).cycles m ∧
        chainPush f hf m x + chainBoundary m y = 0 := by
      cases m with
      | zero => exact ⟨trivial, h⟩
      | succ m =>
        have h1 : -(chainBoundary m x) = 0 := congrArg Prod.fst h
        exact ⟨neg_eq_zero.1 h1, congrArg Prod.snd h⟩
    obtain ⟨a, ha⟩ := hi m rfl _ hx.1 (-(toEquivariant π E' (m + 1)).symm y) (by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hx.2)
    exact exists_coneBoundary_eq f hf m (hs (m + 1)) x y (toEquivariant π E (m + 1) a) ha hx.2

theorem chainCycles_le_range {k : ℕ} (hs : ∀ n, ChainSurjective f n)
    (hi : ∀ n ≠ k, ChainInjective f n) :
    ∀ i ≠ k + 1, chainCycles (coneBoundary f hf) i ≤ LinearMap.range (coneBoundary f hf i) :=
  fun i hik => chainCycles_le_range_of_degree f hf i hs fun n hn => hi n (by omega)

theorem exists_coneBoundary_of_cocycle {k : ℕ}
    (hinj : ∀ q, ∀ β : Chains ℤ E' q →ₗ[ℤ] MonoidAlgebra ℤ π, IsEquivariantCochain β →
      β ∘ₗ boundary ℤ q = 0 → β ∘ₗ push ℤ f q ∈ equivariantCoboundaries ℤ π (∅ : Set E) q →
        β ∈ equivariantCoboundaries ℤ π (∅ : Set E') q)
    (hsurj : ∀ q, k + 1 ≤ q → ∀ α : Chains ℤ E q →ₗ[ℤ] MonoidAlgebra ℤ π,
      IsEquivariantCochain α → α ∘ₗ boundary ℤ q = 0 →
        ∃ δ : Chains ℤ E' q →ₗ[ℤ] MonoidAlgebra ℤ π, IsEquivariantCochain δ ∧
          δ ∘ₗ boundary ℤ q = 0 ∧
            α - δ ∘ₗ push ℤ f q ∈ equivariantCoboundaries ℤ π (∅ : Set E) q)
    (i : ℕ) (hi : k + 1 ≤ i)
    (t : coneModule π E E' (i + 1) →ₗ[MonoidAlgebra ℤ π] MonoidAlgebra ℤ π)
    (ht : t ∘ₗ coneBoundary f hf (i + 1) = 0) :
    ∃ g : coneModule π E E' i →ₗ[MonoidAlgebra ℤ π] MonoidAlgebra ℤ π,
      g ∘ₗ coneBoundary f hf i = t := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  change EquivariantChains π E (m + 1) × EquivariantChains π E' (m + 2)
    →ₗ[MonoidAlgebra ℤ π] MonoidAlgebra ℤ π at t
  set α : EquivariantChains π E (m + 1) →ₗ[MonoidAlgebra ℤ π] MonoidAlgebra ℤ π :=
    t ∘ₗ LinearMap.inl _ _ _ with hα
  set β : EquivariantChains π E' (m + 2) →ₗ[MonoidAlgebra ℤ π] MonoidAlgebra ℤ π :=
    t ∘ₗ LinearMap.inr _ _ _ with hβ
  have hsplit : ∀ x y, t (x, y) = α x + β y := fun x y => by
    change t (x, y) = t (x, 0) + t (0, y)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hrel : ∀ (x : EquivariantChains π E (m + 2)) (y : EquivariantChains π E' (m + 3)),
      -(α (chainBoundary (m + 1) x)) +
        β (chainPush f hf (m + 2) x + chainBoundary (m + 2) y) = 0 := by
    intro x y
    have h := LinearMap.congr_fun ht (x, y)
    change t (-(chainBoundary (m + 1) x),
      chainPush f hf (m + 2) x + chainBoundary (m + 2) y) = 0 at h
    rwa [hsplit, map_neg] at h
  have hβc : ∀ y, β (chainBoundary (m + 2) y) = 0 := fun y => by
    have h := hrel 0 y
    rwa [map_zero, map_zero, neg_zero, zero_add, map_zero, zero_add] at h
  have hαβ : ∀ x, α (chainBoundary (m + 1) x) = β (chainPush f hf (m + 2) x) := fun x => by
    have h := hrel x 0
    rw [map_zero, add_zero] at h
    exact neg_add_eq_zero.1 h
  have hβmem : underlyingCochain β ∈ equivariantCoboundaries ℤ π (∅ : Set E') (m + 2) := by
    refine hinj (m + 2) _ (underlyingCochain_equivariant β)
      (LinearMap.ext fun y => hβc (toEquivariant π E' (m + 3) y)) ?_
    refine ⟨underlyingCochain α, ⟨underlyingCochain_equivariant α, fun c hc => ?_⟩, ?_⟩
    · have h0 : supportedIn ℤ (∅ : Set E) (m + 1) ≤ ⊥ :=
        supported_le fun σ hσ => (hσ (vertex 0)).elim
      rw [(Submodule.mem_bot ℤ).1 (h0 hc), map_zero]
    · exact LinearMap.ext fun x => hαβ (toEquivariant π E (m + 2) x)
  obtain ⟨γ, hγ, hγe⟩ := hβmem
  set γ' := equivariantCochainMap γ hγ.1 with hγ'
  have hγβ : ∀ y, γ' (chainBoundary (m + 1) y) = β y := fun y =>
    LinearMap.congr_fun hγe ((toEquivariant π E' (m + 2)).symm y)
  have hαγ : underlyingCochain (α - γ' ∘ₗ chainPush f hf (m + 1)) ∘ₗ boundary ℤ (m + 1) =
      0 := by
    refine LinearMap.ext fun x => ?_
    change α (chainBoundary (m + 1) (toEquivariant π E (m + 2) x)) -
      γ' (chainPush f hf (m + 1) (chainBoundary (m + 1) (toEquivariant π E (m + 2) x))) = 0
    rw [chainPush_boundary, hγβ, hαβ, sub_self]
  obtain ⟨δ, hδ, hδc, ε, hε, hεe⟩ := hsurj (m + 1) hi _ (underlyingCochain_equivariant _) hαγ
  set δ' := equivariantCochainMap δ hδ with hδ'
  set ε' := equivariantCochainMap ε hε.1 with hε'
  have hdec : ∀ x, α x - γ' (chainPush f hf (m + 1) x) =
      δ' (chainPush f hf (m + 1) x) + ε' (chainBoundary m x) := fun x => by
    have h := LinearMap.congr_fun hεe ((toEquivariant π E (m + 1)).symm x)
    change ε' (chainBoundary m x) = (α x - γ' (chainPush f hf (m + 1) x)) -
      δ' (chainPush f hf (m + 1) x) at h
    rw [h]
    ring
  have hδ0 : ∀ y, δ' (chainBoundary (m + 1) y) = 0 := fun y =>
    LinearMap.congr_fun hδc ((toEquivariant π E' (m + 2)).symm y)
  refine ⟨((-ε') ∘ₗ LinearMap.fst _ (EquivariantChains π E m) _ +
    (γ' + δ') ∘ₗ LinearMap.snd _ _ (EquivariantChains π E' (m + 1)) :
      EquivariantChains π E m × EquivariantChains π E' (m + 1)
        →ₗ[MonoidAlgebra ℤ π] MonoidAlgebra ℤ π), LinearMap.ext fun ⟨x, y⟩ => ?_⟩
  change -(ε' (-(chainBoundary m x))) +
    (γ' (chainPush f hf (m + 1) x + chainBoundary (m + 1) y) +
      δ' (chainPush f hf (m + 1) x + chainBoundary (m + 1) y)) = t (x, y)
  rw [map_neg, neg_neg, map_add, map_add, hγβ, hδ0, add_zero, hsplit,
    show α x = γ' (chainPush f hf (m + 1) x) + δ' (chainPush f hf (m + 1) x) +
      ε' (chainBoundary m x) by rw [add_assoc, ← hdec]; ring]
  ring

def kernelChains (k : ℕ) : chainCycles (coneBoundary f hf) (k + 1) →+
    Homology ℤ E k where
  toFun c := (singularComplex ℤ E).cycleClass
    ((toEquivariant π E k).symm (show EquivariantChains π E k ×
      EquivariantChains π E' (k + 1) from c.1).1) (by
    have h : coneBoundary f hf k c.1 = 0 := c.2
    cases k with
    | zero => trivial
    | succ k =>
      have h1 := congrArg Prod.fst h
      exact neg_eq_zero.1 h1)
  map_zero' := OAI.Topology.SingularHomology.Complex.cycleClass_zero _ _ _
  map_add' _ _ := OAI.Topology.SingularHomology.Complex.cycleClass_add _ _ _

theorem exists_kernelEquiv {k : ℕ} (hs : ∀ n, ChainSurjective f n) :
    ∃ e : chainHomology (coneBoundary f hf) (k + 1) ≃+
        LinearMap.ker ((inducedMap ℤ f).homologyMap k),
      ∀ c : chainCycles (coneBoundary f hf) (k + 1),
        (e (Submodule.Quotient.mk c)).1 = kernelChains f hf k c := by
  have hmem : ∀ c, kernelChains f hf k c ∈ LinearMap.ker ((inducedMap ℤ f).homologyMap k) := by
    intro c
    refine LinearMap.mem_ker.2 ((ChainMap.homologyMap_cycleClass (inducedMap ℤ f) _).trans
      ((OAI.Topology.SingularHomology.Complex.cycleClass_eq_zero_iff _ _).2 ?_))
    have h : coneBoundary f hf k c.1 = 0 := c.2
    set p := (show EquivariantChains π E k × EquivariantChains π E' (k + 1) from c.1) with hp
    have h2 : chainPush f hf k p.1 + chainBoundary k p.2 = 0 := by
      cases k with
      | zero => exact h
      | succ k => exact congrArg Prod.snd h
    refine ⟨-(toEquivariant π E' (k + 1)).symm p.2, ?_⟩
    change boundary ℤ k (-(toEquivariant π E' (k + 1)).symm p.2) = _
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left h2).symm
  set F : chainCycles (coneBoundary f hf) (k + 1) →+
      LinearMap.ker ((inducedMap ℤ f).homologyMap k) :=
    (kernelChains f hf k).codRestrict _ hmem with hF
  have hsurj : Surjective F := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := (singularComplex ℤ E).exists_representative k y
    have h0 := (ChainMap.homologyMap_cycleClass (inducedMap ℤ f) hx).symm.trans
      (LinearMap.mem_ker.1 hy)
    obtain ⟨b, hb⟩ := (OAI.Topology.SingularHomology.Complex.cycleClass_eq_zero_iff _ _).1 h0
    let x' : Chains ℤ E k := x
    let b' : Chains ℤ E' (k + 1) := b
    have hb' : boundary ℤ k b' = push ℤ f k x' := hb
    let c : EquivariantChains π E k × EquivariantChains π E' (k + 1) :=
      (toEquivariant π E k x', toEquivariant π E' (k + 1) (-b'))
    have h2 : chainPush f hf k c.1 + chainBoundary k c.2 = 0 := by
      have h3 : push ℤ f k x' + boundary ℤ k (-b') = 0 := by
        rw [map_neg, hb', add_neg_cancel]
      exact h3
    have hc : coneBoundary f hf k c = 0 := by
      cases k with
      | zero => exact h2
      | succ k =>
        refine Prod.ext ?_ h2
        change -(chainBoundary k c.1) = 0
        exact neg_eq_zero.2 (show chainBoundary k c.1 = 0 from hx)
    exact ⟨⟨c, hc⟩, Subtype.ext rfl⟩
  have hker : ∀ c, F c = 0 ↔ (c : coneModule π E E' (k + 1)) ∈
      LinearMap.range (coneBoundary f hf (k + 1)) := by
    intro c
    rw [show F c = 0 ↔ kernelChains f hf k c = 0 from Subtype.ext_iff]
    refine (OAI.Topology.SingularHomology.Complex.cycleClass_eq_zero_iff _ _).trans ?_
    set p := (show EquivariantChains π E k × EquivariantChains π E' (k + 1) from c.1) with hp
    have h : coneBoundary f hf k c.1 = 0 := c.2
    have h2 : chainPush f hf k p.1 + chainBoundary k p.2 = 0 := by
      cases k with
      | zero => exact h
      | succ k => exact congrArg Prod.snd h
    constructor
    · rintro ⟨a, ha⟩
      exact exists_coneBoundary_eq f hf k (hs (k + 1)) p.1 p.2 (toEquivariant π E (k + 1) a)
        ha.symm h2
    · rintro ⟨⟨x, y⟩, e⟩
      have h1 : -(chainBoundary k x) = p.1 := congrArg Prod.fst e
      refine ⟨-(toEquivariant π E (k + 1)).symm x, ?_⟩
      change boundary ℤ k (-(toEquivariant π E (k + 1)).symm x) = _
      rw [map_neg]
      exact h1
  have hle : ((LinearMap.range (coneBoundary f hf (k + 1))).comap
      (chainCycles (coneBoundary f hf) (k + 1)).subtype).toAddSubgroup = F.ker := by
    ext c
    exact (hker c).symm
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hle).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective F hsurj), fun c => rfl⟩

theorem kernelChains_single (k : ℕ) (g : π)
    (c : chainCycles (coneBoundary f hf) (k + 1)) :
    kernelChains f hf k ((MonoidAlgebra.single g 1 : MonoidAlgebra ℤ π) • c) =
      (inducedMap ℤ (translate π g)).homologyMap k (kernelChains f hf k c) := by
  refine Eq.trans ?_ (ChainMap.homologyMap_cycleClass (inducedMap ℤ (translate π g)) _).symm
  have h : ∀ x : EquivariantChains π E k, (toEquivariant π E k).symm
      ((MonoidAlgebra.single g 1 : MonoidAlgebra ℤ π) • x) =
        push ℤ (translate π g) k ((toEquivariant π E k).symm x) := fun x => by
    rw [single_smul_chains, one_smul, AddEquiv.symm_apply_apply]
  change (singularComplex ℤ E).cycleClass _ _ = (singularComplex ℤ E).cycleClass _ _
  congr 1
  exact h _

end Cone

section Orientation

variable {π : Type} [CommGroup π] (w : π →* ℤˣ)

def inversion : MonoidAlgebra ℤ π ≃+* (OrientedGroupRing w)ᵐᵒᵖ where
  toFun a := op (OrientedGroupRing.toGroupRing.symm
    (OrientedGroupRing.bar (1 : π →* ℤˣ) a).unop)
  invFun b := (OrientedGroupRing.bar (1 : π →* ℤˣ)
    (OrientedGroupRing.toGroupRing b.unop)).unop
  left_inv a := OrientedGroupRing.unop_bar_unop_bar 1 a
  right_inv b := by
    change op (OrientedGroupRing.toGroupRing.symm (OrientedGroupRing.bar (1 : π →* ℤˣ)
      (OrientedGroupRing.bar (1 : π →* ℤˣ) (OrientedGroupRing.toGroupRing b.unop)).unop).unop) = b
    rw [OrientedGroupRing.unop_bar_unop_bar]
    rfl
  map_add' a b := by
    rw [map_add, MulOpposite.unop_add, map_add, MulOpposite.op_add]
  map_mul' a b := by
    rw [map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.op_mul]

theorem inversion_single (g : π) :
    inversion w (MonoidAlgebra.single g 1) =
      op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g⁻¹ 1)) := by
  change op (OrientedGroupRing.toGroupRing.symm
    (OrientedGroupRing.bar (1 : π →* ℤˣ) (MonoidAlgebra.single g 1)).unop) = _
  rw [OrientedGroupRing.bar_single, MulOpposite.unop_op, MonoidHom.one_apply, Units.val_one, one_mul]

end Orientation

theorem UniversalCover.eq_one_of_smul_eq {π : Type} [Group π] {Y : Type*} [TopologicalSpace Y]
    (U : UniversalCover π Y) (g : π) (x : U.space) (h : g • x = x) : g = 1 := by
  obtain ⟨V, hV, hd⟩ := U.isQuotientCoveringMap.disjoint x
  exact hd g ⟨x, ⟨x, mem_of_mem_nhds hV, h⟩, mem_of_mem_nhds hV⟩

section Kernel

variable {r : ℕ} (w : Multiplicative (Fin r → ℤ) →* ℤˣ) {Y M : Type u} [TopologicalSpace Y]
  [TopologicalSpace M] (U : UniversalCover (Multiplicative (Fin r → ℤ)) Y) (φ : C(M, Y))

local notation "π" => Multiplicative (Fin r → ℤ)

theorem exists_stablyFree_kernel_of_vanishing (k : ℕ)
    (hs : ∀ n, ChainSurjective (Cover.map U φ) n)
    (hi : ∀ n ≠ k, ChainInjective (Cover.map U φ) n)
    (hinj : ∀ q, ∀ β : Chains ℤ U.space q →ₗ[ℤ] MonoidAlgebra ℤ π, IsEquivariantCochain β →
      β ∘ₗ boundary ℤ q = 0 → β ∘ₗ push ℤ (Cover.map U φ) q ∈
        equivariantCoboundaries ℤ π (∅ : Set (Cover U φ)) q →
          β ∈ equivariantCoboundaries ℤ π (∅ : Set U.space) q)
    (hsurj : ∀ q, k + 1 ≤ q → ∀ α : Chains ℤ (Cover U φ) q →ₗ[ℤ] MonoidAlgebra ℤ π,
      IsEquivariantCochain α → α ∘ₗ boundary ℤ q = 0 →
        ∃ δ : Chains ℤ U.space q →ₗ[ℤ] MonoidAlgebra ℤ π, IsEquivariantCochain δ ∧
          δ ∘ₗ boundary ℤ q = 0 ∧ α - δ ∘ₗ push ℤ (Cover.map U φ) q ∈
            equivariantCoboundaries ℤ π (∅ : Set (Cover U φ)) q)
    [Module.Finite (OrientedGroupRing w)ᵐᵒᵖ (surgeryKernel w U φ k)] :
    ∃ p q : ℕ, Nonempty ((surgeryKernel w U φ k × (Fin p → OrientedGroupRing w))
      ≃ₗ[(OrientedGroupRing w)ᵐᵒᵖ] (Fin q → OrientedGroupRing w)) := by
  have hf : ∀ (g : π) (x : Cover U φ), Cover.map U φ (g • x) = g • Cover.map U φ x :=
    fun _ _ => rfl
  have hfreeU := U.eq_one_of_smul_eq
  have hfreeC : ∀ (g : π) (x : Cover U φ), g • x = x → g = 1 := fun g x h =>
    hfreeU g x.1.2 (congrArg (fun y : Cover U φ => y.1.2) h)
  have hP : ∀ i, Module.Projective (MonoidAlgebra ℤ π)
      (coneModule π (Cover U φ) U.space i) := by
    intro i
    have h1 := fun n => projective_equivariantChains (E := Cover U φ) hfreeC n
    have h2 := fun n => projective_equivariantChains (E := U.space) hfreeU n
    cases i with
    | zero => exact h2 0
    | succ i =>
      have := h1 i
      have := h2 (i + 1)
      exact inferInstanceAs (Module.Projective (MonoidAlgebra ℤ π)
        (EquivariantChains π (Cover U φ) i × EquivariantChains π U.space (i + 1)))
  have hreg := regular_freeAbelian r
  have := hreg.noetherian
  set d := coneBoundary (Cover.map U φ) hf with hd
  obtain ⟨e, he⟩ := exists_kernelEquiv (Cover.map U φ) hf (k := k) hs
  set σ := inversion w with hσ
  have : RingHomInvPair (σ.toRingHom) (σ.symm.toRingHom) := RingHomInvPair.of_ringEquiv σ
  have : RingHomInvPair (σ.symm.toRingHom) (σ.toRingHom) := RingHomInvPair.symm _ _
  have hsm : ∀ (a : MonoidAlgebra ℤ π) (x : chainHomology d (k + 1)),
      (e (a • x) : Homology ℤ (Cover U φ) k) =
        σ a • (e x : Homology ℤ (Cover U φ) k) := by
    intro a x
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [zero_smul, map_zero, map_zero, zero_smul]; rfl
    | add a b ha hb =>
      rw [add_smul, map_add, map_add, add_smul, ← ha, ← hb]
      rfl
    | single g m =>
      have h1 : (MonoidAlgebra.single g m : MonoidAlgebra ℤ π) =
          m • MonoidAlgebra.single g 1 := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h1, smul_assoc, map_zsmul, map_zsmul, smul_assoc, inversion_single]
      refine congrArg (m • ·) ?_
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change (e (Submodule.Quotient.mk ((MonoidAlgebra.single g 1 : MonoidAlgebra ℤ π) • c))).1 =
        _
      rw [he, kernelChains_single, he]
      change _ = (rightActionHom w U φ k
        (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g⁻¹ 1))).unop _
      change _ = (MonoidAlgebra.lift ℤ (Module.End ℤ (Homology ℤ (Cover U φ) k))ᵐᵒᵖ π _
        (MonoidAlgebra.single g⁻¹ 1)).unop _
      rw [MonoidAlgebra.lift_single, one_smul]
      change _ = (inducedMap ℤ (translate π (g⁻¹)⁻¹)).homologyMap k (kernelChains _ hf k c)
      rw [inv_inv]
  let E : chainHomology d (k + 1) ≃ₛₗ[σ.toRingHom] surgeryKernel w U φ k :=
    { toFun := fun x => ⟨(e x).1, (e x).2⟩
      invFun := fun y => e.symm ⟨y.1, y.2⟩
      left_inv := fun x => e.symm_apply_apply x
      right_inv := fun y => Subtype.ext (congrArg Subtype.val (e.apply_symm_apply ⟨y.1, y.2⟩))
      map_add' := fun x y => Subtype.ext (congrArg Subtype.val (map_add e x y))
      map_smul' := fun a x => Subtype.ext (hsm a x) }
  have hfin : Module.Finite (MonoidAlgebra ℤ π) (chainHomology d (k + 1)) := by
    obtain ⟨s, hs'⟩ := Module.Finite.fg_top (R := (OrientedGroupRing w)ᵐᵒᵖ)
      (M := surgeryKernel w U φ k)
    classical
    refine ⟨⟨s.image E.symm, eq_top_iff.2 fun x _ => ?_⟩⟩
    have hx : E x ∈ Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (s : Set (surgeryKernel w U φ k)) :=
      hs' ▸ Submodule.mem_top
    have h : ∀ y ∈ Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (s : Set (surgeryKernel w U φ k)),
        E.symm y ∈ Submodule.span (MonoidAlgebra ℤ π) (s.image E.symm :
          Set (chainHomology d (k + 1))) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        exact Submodule.subset_span (Finset.mem_image_of_mem _ hy)
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add a b _ _ ha hb =>
        rw [map_add]
        exact Submodule.add_mem _ ha hb
      | smul a y _ hy =>
        rw [E.symm.map_smulₛₗ]
        exact Submodule.smul_mem _ _ hy
    have := h _ hx
    rwa [E.symm_apply_apply] at this
  have hproj : Module.Projective (MonoidAlgebra ℤ π) (chainHomology d (k + 1)) := by
    refine projective_homology_of_dual_exact d hreg.globalDimension (coneBoundary_boundary _ hf)
      (chainCycles_le_range _ hf hs hi) (fun i hik t ht => ?_)
    exact exists_coneBoundary_of_cocycle _ hf hinj hsurj i hik t ht
  have hsf : Module.IsStablyFree (MonoidAlgebra ℤ π) (chainHomology d (k + 1)) :=
    isStablyFree_of_projective_of_finite hreg.stablyFree _
  obtain ⟨F, _, _, _, _, _⟩ :=
    Module.IsStablyFree.exist_free_prod (MonoidAlgebra ℤ π) (chainHomology d (k + 1))
  obtain ⟨p, ⟨bF⟩⟩ : ∃ p, Nonempty (F ≃ₗ[MonoidAlgebra ℤ π] (Fin p → MonoidAlgebra ℤ π)) :=
    ⟨_, ⟨(Module.finBasis (MonoidAlgebra ℤ π) F).equivFun⟩⟩
  obtain ⟨q, ⟨bT⟩⟩ : ∃ q, Nonempty ((chainHomology d (k + 1) × F) ≃ₗ[MonoidAlgebra ℤ π]
      (Fin q → MonoidAlgebra ℤ π)) :=
    ⟨_, ⟨(Module.finBasis (MonoidAlgebra ℤ π) (chainHomology d (k + 1) × F)).equivFun⟩⟩
  let G := (LinearEquiv.prodCongr (LinearEquiv.refl _ _) bF.symm).trans bT
  have hco : ∀ (a : (OrientedGroupRing w)ᵐᵒᵖ) (v : OrientedGroupRing w),
      σ.symm (op ((a.unop) * v)) = σ.symm (op (a.unop)) * σ.symm (op v) := by
    intro a v
    rw [MulOpposite.op_mul, map_mul]
    exact mul_comm _ _
  refine ⟨p, q, ⟨?_⟩⟩
  let toP : (Fin p → OrientedGroupRing w) → (Fin p → MonoidAlgebra ℤ π) :=
    fun v i => σ.symm (op (v i))
  let ofQ : (Fin q → MonoidAlgebra ℤ π) → (Fin q → OrientedGroupRing w) :=
    fun v i => (σ (v i)).unop
  have hc : ∀ x y : OrientedGroupRing w, x * y = y * x := fun x y =>
    @mul_comm (MonoidAlgebra ℤ π) _ x y
  refine
    { toFun := fun x => ofQ (G (E.symm x.1, toP x.2))
      invFun := fun y => (E (G.symm fun i => σ.symm (op (y i))).1,
        fun i => (σ ((G.symm fun i => σ.symm (op (y i))).2 i)).unop)
      left_inv := ?li
      right_inv := ?ri
      map_add' := ?ma
      map_smul' := ?ms }
  case li =>
    intro x
    have h : (fun i => σ.symm (op (ofQ (G (E.symm x.1, toP x.2)) i))) =
        G (E.symm x.1, toP x.2) := funext fun i => σ.symm_apply_apply _
    change (E (G.symm _).1, fun i => (σ ((G.symm _).2 i)).unop) = x
    rw [h, G.symm_apply_apply]
    refine Prod.ext (E.apply_symm_apply x.1) (funext fun i => ?_)
    change (σ (σ.symm (op (x.2 i)))).unop = x.2 i
    rw [σ.apply_symm_apply, MulOpposite.unop_op]
  case ri =>
    intro y
    set t := G.symm fun i => σ.symm (op (y i)) with ht
    have h2 : toP (fun i => (σ (t.2 i)).unop) = t.2 := funext fun i => σ.symm_apply_apply _
    change ofQ (G (E.symm (E t.1), toP fun i => (σ (t.2 i)).unop)) = y
    rw [E.symm_apply_apply, h2, Prod.mk.eta, ht, G.apply_symm_apply]
    funext i
    change (σ (σ.symm (op (y i)))).unop = y i
    rw [σ.apply_symm_apply, MulOpposite.unop_op]
  case ma =>
    intro x y
    have h2 : toP (x.2 + y.2) = toP x.2 + toP y.2 := funext fun i => by
      change σ.symm (op (x.2 i + y.2 i)) = σ.symm (op (x.2 i)) + σ.symm (op (y.2 i))
      rw [MulOpposite.op_add, map_add]
    change ofQ (G (E.symm (x.1 + y.1), toP (x.2 + y.2))) = _
    rw [map_add, h2, ← Prod.mk_add_mk, map_add]
    funext i
    change (σ (_ + _)).unop = _
    rw [map_add, MulOpposite.unop_add]
    rfl
  case ms =>
    intro a x
    have h1 : E.symm (a • x.1) = σ.symm a • E.symm x.1 := E.symm.map_smulₛₗ a x.1
    have h2 : toP (a • x.2) = σ.symm a • toP x.2 := funext fun i => by
      change σ.symm (op (x.2 i * a.unop)) = σ.symm a * σ.symm (op (x.2 i))
      rw [hc (x.2 i), show a = op a.unop from rfl]
      exact hco a (x.2 i)
    change ofQ (G (E.symm (a • x.1), toP (a • x.2))) = a • ofQ (G (E.symm x.1, toP x.2))
    rw [h1, h2, ← Prod.smul_mk, map_smul]
    funext i
    change (σ (σ.symm a * _)).unop = _ * a.unop
    rw [map_mul, σ.apply_symm_apply, MulOpposite.unop_mul]

end Kernel

end Novikov.WallSurgery.Even
