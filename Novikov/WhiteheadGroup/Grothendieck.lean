module

public import Novikov.WhiteheadGroup.Syzygy
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

noncomputable section

namespace Novikov

open TensorProduct Module CategoryTheory

universe u

def StablyFreeProjectives (R : Type u) [CommRing R] : Prop :=
  ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P],
    Module.IsStablyFree R P

theorem isStablyFree_of_prod {R M N F : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F] [Module.Finite R F]
    [Module.Free R F] [Module.IsStablyFree R N] (e : (M × N) ≃ₗ[R] F) :
    Module.IsStablyFree R M := by
  obtain ⟨G, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod R N
  have : Module.Finite R N :=
    Module.Finite.of_surjective (LinearMap.snd R M N ∘ₗ e.symm.toLinearMap)
      (Prod.snd_surjective.comp e.symm.surjective)
  have : Module.Free R (M × (N × G)) :=
    Module.Free.of_equiv ((e.symm.prodCongr (LinearEquiv.refl R G)).trans
      (LinearEquiv.prodAssoc R M N G))
  exact Module.IsStablyFree.of_free_prod R M (N × G)

theorem isStablyFree_of_exact {R K F M : Type u} [CommRing R] [AddCommGroup K] [Module R K]
    [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M] [Module.Finite R F]
    [Module.Free R F] [Module.Projective R M] (i : K →ₗ[R] F) (g : F →ₗ[R] M)
    (hi : Function.Injective i) (hg : Function.Surjective g) (hig : Function.Exact i g) :
    Module.Finite R K ∧ Module.Projective R K ∧
      (Module.IsStablyFree R K → Module.IsStablyFree R M) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hgs (x : M) : g (s x) = x := LinearMap.congr_fun hs x
  have hbij : Function.Bijective (i.coprod s) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, y⟩ h
      change i x + s y = 0 at h
      have hy : y = 0 := by
        simpa [hgs, hig.apply_apply_eq_zero] using congrArg g h
      subst hy
      rw [map_zero, add_zero] at h
      rw [hi (h.trans (map_zero i).symm)]
      rfl
    · intro p
      obtain ⟨x, hx⟩ := (hig (p - s (g p))).1 (by rw [map_sub, hgs, sub_self])
      exact ⟨(x, g p), by
        change i x + s (g p) = p
        rw [hx, sub_add_cancel]⟩
  let e := LinearEquiv.ofBijective (i.coprod s) hbij
  let r : F →ₗ[R] K := LinearMap.fst R K M ∘ₗ e.symm.toLinearMap
  have hr (x : K) : r (i x) = x := by
    have : e (x, 0) = i x := by
      change i x + s 0 = i x
      rw [map_zero, add_zero]
    change (e.symm (i x)).1 = x
    rw [← this, e.symm_apply_apply]
  refine ⟨Module.Finite.of_surjective r fun x => ⟨i x, hr x⟩,
    Module.Projective.of_split i r (LinearMap.ext hr), fun _ => ?_⟩
  exact isStablyFree_of_prod ((LinearEquiv.prodComm R M K).trans e)

theorem isStablyFree_baseChange (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.IsStablyFree R M] :
    Module.IsStablyFree S (S ⊗[R] M) := by
  obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod R M
  have : Module.Free S ((S ⊗[R] M) × (S ⊗[R] N)) :=
    Module.Free.of_equiv (TensorProduct.prodRight R S S M N)
  exact Module.IsStablyFree.of_free_prod S (S ⊗[R] M) (S ⊗[R] N)

section Augmented

variable {A B K : Type u} [CommRing A] [CommRing B] [Algebra A B] (ε : B →+* A)
  (hε : ∀ a, ε (algebraMap A B a) = a) [AddCommGroup K] [Module A K] [Module B K]
  [IsScalarTower A B K]

include hε

theorem sub_algebraMap_mem_ker (p : B) : p - algebraMap A B (ε p) ∈ RingHom.ker ε := by
  rw [RingHom.mem_ker, map_sub, hε, sub_self]

theorem mkQ_smul_eq_smul (p : B) (v : K) :
    ((RingHom.ker ε • (⊤ : Submodule B K)).restrictScalars A).mkQ (p • v) =
      ε p • ((RingHom.ker ε • (⊤ : Submodule B K)).restrictScalars A).mkQ v := by
  rw [← map_smul, ← algebraMap_smul B (ε p) v]
  refine (Submodule.Quotient.eq _).2 ?_
  have h := Submodule.smul_mem_smul (N := (⊤ : Submodule B K)) (sub_algebraMap_mem_ker ε hε p)
    (Submodule.mem_top (x := v))
  rwa [sub_smul] at h

theorem finite_projective_augmented [Module.Finite B K] [Module.Projective B K] :
    Module.Finite A (K ⧸ (RingHom.ker ε • (⊤ : Submodule B K)).restrictScalars A) ∧
      Module.Projective A (K ⧸ (RingHom.ker ε • (⊤ : Submodule B K)).restrictScalars A) := by
  let N' := (RingHom.ker ε • (⊤ : Submodule B K)).restrictScalars A
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' B K
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hfs (x : K) : f (s x) = x := LinearMap.congr_fun hs x
  have hsA (a : A) (x : K) (j : Fin m) : ε (s (a • x) j) = a * ε (s x j) := by
    rw [← algebraMap_smul B a x, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, hε]
  let t : K →ₗ[A] (Fin m → A) :=
    { toFun := fun x j => ε (s x j)
      map_add' := fun x y => funext fun j => by
        change ε (s (x + y) j) = ε (s x j) + ε (s y j)
        rw [map_add, Pi.add_apply, map_add]
      map_smul' := fun a x => funext fun j => hsA a x j }
  let up (w : Fin m → A) : Fin m → B := fun j => algebraMap A B (w j)
  have hN : N' ≤ LinearMap.ker t := by
    intro x hx
    have hx' : x ∈ RingHom.ker ε • (⊤ : Submodule B K) := (Submodule.restrictScalars_mem A _ _).1 hx
    refine Submodule.smul_induction_on (p := fun x => t x = 0) hx' (fun p hp y _ => ?_)
      fun x y hx hy => by rw [map_add, hx, hy, add_zero]
    funext i
    change ε (s (p • y) i) = 0
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.mem_ker.1 hp, zero_mul]
  let i : (K ⧸ N') →ₗ[A] (Fin m → A) := N'.liftQ t hN
  let r : (Fin m → A) →ₗ[A] (K ⧸ N') :=
    { toFun := fun w => N'.mkQ (f (up w))
      map_add' := fun v w => by
        have : up (v + w) = up v + up w := funext fun j => map_add _ _ _
        rw [this, map_add, map_add]
      map_smul' := fun a w => by
        have : up (a • w) = algebraMap A B a • up w := funext fun j => by
          change algebraMap A B (a * w j) = algebraMap A B a * algebraMap A B (w j)
          rw [map_mul]
        rw [this, map_smul, algebraMap_smul, map_smul]
        rfl }
  have hri (q : K ⧸ N') : r (i q) = q := by
    obtain ⟨x, rfl⟩ := N'.mkQ_surjective q
    change N'.mkQ (f (up (t x))) = N'.mkQ x
    refine (Submodule.Quotient.eq N').2 ?_
    change f (up (t x)) - x ∈ RingHom.ker ε • (⊤ : Submodule B K)
    have : f (up (t x)) - x = f (up (t x) - s x) := by rw [map_sub, hfs]
    rw [this, pi_eq_sum_univ (up (t x) - s x), map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem_smul ?_ trivial
    rw [← neg_mem_iff, Pi.sub_apply, neg_sub]
    exact sub_algebraMap_mem_ker ε hε (s x j)
  exact ⟨Module.Finite.of_surjective r fun q => ⟨i q, hri q⟩,
    Module.Projective.of_split i r (LinearMap.ext hri)⟩

theorem ker_le_smul_augmented [Module.Projective B K]
    (h : B ⊗[A] (K ⧸ (RingHom.ker ε • (⊤ : Submodule B K)).restrictScalars A) →ₗ[B] K)
    (hsurj : Function.Surjective h)
    (hh : ∀ q, ((RingHom.ker ε • (⊤ : Submodule B K)).restrictScalars A).mkQ (h (1 ⊗ₜ q)) = q) :
    LinearMap.ker h ≤ RingHom.ker ε • LinearMap.ker h := by
  let I := RingHom.ker ε
  let N' := (RingHom.ker ε • (⊤ : Submodule B K)).restrictScalars A
  let Q := K ⧸ N'
  let T := B ⊗[A] Q
  obtain ⟨τ, hτ⟩ := Module.projective_lifting_property h LinearMap.id hsurj
  have hhτ (v : K) : h (τ v) = v := LinearMap.congr_fun hτ v
  let κ : T →ₗ[B] T := LinearMap.id - τ ∘ₗ h
  have hκ (x : T) (hx : x ∈ LinearMap.ker h) : κ x = x := by
    change x - τ (h x) = x
    rw [LinearMap.mem_ker.1 hx, map_zero, sub_zero]
  have hκker (x : T) : κ x ∈ LinearMap.ker h := by
    change h (x - τ (h x)) = 0
    rw [map_sub, hhτ, sub_self]
  let ρ : T →ₗ[A] Q :=
    { toFun := fun x => N'.mkQ (h x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun a x => by
        rw [← algebraMap_smul B a x, map_smul, algebraMap_smul, map_smul]
        rfl }
  have hρ (p : B) (q : Q) : ρ (p ⊗ₜ q) = ε p • q := by
    have : p ⊗ₜ[A] q = p • ((1 : B) ⊗ₜ[A] q) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    change N'.mkQ (h (p ⊗ₜ q)) = _
    rw [this, map_smul, mkQ_smul_eq_smul ε hε, hh]
  have hsplit (x : T) : x - 1 ⊗ₜ ρ x ∈ I • (⊤ : Submodule B T) := by
    induction x using TensorProduct.inductionOn with
    | tmul p q =>
      have : p ⊗ₜ[A] q - 1 ⊗ₜ ρ (p ⊗ₜ q) = (p - algebraMap A B (ε p)) • ((1 : B) ⊗ₜ[A] q) := by
        rw [hρ, ← smul_tmul, ← sub_tmul, smul_tmul', smul_eq_mul, mul_one,
          Algebra.algebraMap_eq_smul_one]
      rw [this]
      exact Submodule.smul_mem_smul (sub_algebraMap_mem_ker ε hε p) trivial
    | add x y hx hy =>
      rw [map_add, tmul_add, add_sub_add_comm]
      exact add_mem hx hy
  have hle : LinearMap.ker h ≤ I • LinearMap.ker h := by
    intro x hx
    have hx0 : ρ x = 0 := by
      change N'.mkQ (h x) = 0
      rw [LinearMap.mem_ker.1 hx, map_zero]
    have hxI : x ∈ I • (⊤ : Submodule B T) := by
      have := hsplit x
      rwa [hx0, tmul_zero, sub_zero] at this
    have := Submodule.mem_map_of_mem (f := κ) hxI
    rw [Submodule.map_smul'', hκ x hx] at this
    refine Submodule.smul_mono le_rfl (fun y hy => ?_) this
    obtain ⟨z, _, rfl⟩ := hy
    exact hκker z
  exact hle

end Augmented

section Graded

open MvPolynomial

variable {A : Type u} [CommRing A]

theorem homogeneousComponent_mul_of_isHomogeneous {σ : Type*} {p q : MvPolynomial σ A} {e : ℕ}
    (hp : p.IsHomogeneous e) (n : ℕ) :
    homogeneousComponent n (p * q) =
      if e ≤ n then p * homogeneousComponent (n - e) q else 0 := by
  have h (k : ℕ) : homogeneousComponent n (p * homogeneousComponent k q) =
      if n = e + k then p * homogeneousComponent k q else 0 :=
    homogeneousComponent_of_mem (hp.mul (homogeneousComponent_isHomogeneous k q))
  conv_lhs => rw [← sum_homogeneousComponent q, Finset.mul_sum, map_sum]
  simp only [h]
  split_ifs with hn
  · have (k : ℕ) : n = e + k ↔ n - e = k := by omega
    simp only [this, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · rw [homogeneousComponent_eq_zero _ _ (by omega), mul_zero]
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)

def component {n : ℕ} (δ : Fin n → ℕ) (d : ℕ) :
    (Fin n → MvPolynomial (Fin 2) A) →ₗ[A] (Fin n → MvPolynomial (Fin 2) A) :=
  LinearMap.pi fun i =>
    if δ i ≤ d then homogeneousComponent (d - δ i) ∘ₗ LinearMap.proj i else 0

theorem component_apply {n : ℕ} (δ : Fin n → ℕ) (d : ℕ) (v : Fin n → MvPolynomial (Fin 2) A)
    (i : Fin n) :
    component δ d v i = if δ i ≤ d then homogeneousComponent (d - δ i) (v i) else 0 := by
  simp only [component, LinearMap.pi_apply]
  split_ifs <;> rfl

theorem sum_component {n : ℕ} (δ : Fin n → ℕ) (v : Fin n → MvPolynomial (Fin 2) A) {D : ℕ}
    (hD : ∀ i, δ i + (v i).totalDegree < D) : ∑ d ∈ Finset.range D, component δ d v = v := by
  funext i
  rw [Finset.sum_apply]
  have hi := hD i
  simp only [component_apply]
  rw [← Finset.sum_range_add_sum_Ico _ (show δ i ≤ D by omega),
    Finset.sum_eq_zero fun d hd => ite_eq_right (by rw [Finset.mem_range] at hd; omega),
    zero_add, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
  conv_rhs => rw [← sum_homogeneousComponent (v i)]
  exact (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk =>
    homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at hk; omega)).symm

theorem exists_sum_component {n : ℕ} (δ : Fin n → ℕ) (v : Fin n → MvPolynomial (Fin 2) A) :
    ∃ D, ∑ d ∈ Finset.range D, component δ d v = v :=
  ⟨Finset.univ.sup (fun i => δ i + (v i).totalDegree) + 1, sum_component δ v fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => δ i + (v i).totalDegree) (Finset.mem_univ i))⟩

theorem component_smul {n : ℕ} {δ : Fin n → ℕ} {k d : ℕ} {g : Fin n → MvPolynomial (Fin 2) A}
    (hg : component δ k g = g) (p : MvPolynomial (Fin 2) A) :
    component δ d (p • g) = (if k ≤ d then homogeneousComponent (d - k) p else 0) • g := by
  funext i
  rw [component_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hi := congrFun hg i
  rw [component_apply] at hi
  split_ifs at hi with h1
  · have hh : (g i).IsHomogeneous (k - δ i) := hi ▸ homogeneousComponent_isHomogeneous _ _
    by_cases h2 : k ≤ d
    · rw [ite_eq_left h2, ite_eq_left (h1.trans h2), mul_comm p,
        homogeneousComponent_mul_of_isHomogeneous hh, ite_eq_left (by omega), mul_comm,
        show d - δ i - (k - δ i) = d - k by omega]
    · rw [ite_eq_right h2, zero_mul]
      split_ifs with h3
      · rw [mul_comm, homogeneousComponent_mul_of_isHomogeneous hh, ite_eq_right (by omega)]
      · rfl
  · simp [← hi]

theorem component_component {n : ℕ} (δ : Fin n → ℕ) (d e : ℕ)
    (v : Fin n → MvPolynomial (Fin 2) A) :
    component δ d (component δ e v) = if d = e then component δ e v else 0 := by
  funext i
  split_ifs with h
  · subst h
    simp only [component_apply]
    split_ifs
    · rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous _ _), ite_eq_left rfl]
    · rfl
  · simp only [component_apply, Pi.zero_apply]
    split_ifs with h1 h2
    · rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous _ _),
        ite_eq_right (by omega)]
    · rw [map_zero]
    · rfl

def IsGraded {n : ℕ} (δ : Fin n → ℕ)
    (K : Submodule (MvPolynomial (Fin 2) A) (Fin n → MvPolynomial (Fin 2) A)) : Prop :=
  ∀ v ∈ K, ∀ d, component δ d v ∈ K

theorem isGraded_span {n : ℕ} {δ : Fin n → ℕ} {ι : Type*} {g : ι → Fin n → MvPolynomial (Fin 2) A}
    {k : ι → ℕ} (hg : ∀ j, component δ (k j) (g j) = g j) :
    IsGraded δ (Submodule.span (MvPolynomial (Fin 2) A) (Set.range g)) := by
  intro v hv d
  induction hv using Submodule.closure_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul_mem p x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [component_smul (hg j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem exists_homogeneous_generators [IsNoetherianRing A] {n : ℕ} {δ : Fin n → ℕ}
    {K : Submodule (MvPolynomial (Fin 2) A) (Fin n → MvPolynomial (Fin 2) A)}
    (hK : IsGraded δ K) :
    ∃ (m : ℕ) (g : Fin m → Fin n → MvPolynomial (Fin 2) A) (k : Fin m → ℕ),
      (∀ j, component δ (k j) (g j) = g j) ∧
        Submodule.span (MvPolynomial (Fin 2) A) (Set.range g) = K := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian K
  choose D hD using fun v : Fin n → MvPolynomial (Fin 2) A => exists_sum_component δ v
  let J := Σ v : s, Fin (D v.1)
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun j => component δ (e j).2 (e j).1.1, fun j => (e j).2,
    fun j => by rw [component_component, ite_eq_left rfl], le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hK _ (hs ▸ Submodule.subset_span (e j).1.2) _
  · rw [← hs, Submodule.span_le]
    intro v hv
    rw [SetLike.mem_coe, ← hD v, ← Fin.sum_univ_eq_sum_range (fun d => component δ d v)]
    refine Submodule.sum_mem _ fun d _ => Submodule.subset_span ⟨e.symm ⟨⟨v, hv⟩, d⟩, ?_⟩
    exact congrArg (fun j : J => component δ j.2 j.1.1) (e.apply_symm_apply ⟨⟨v, hv⟩, d⟩)

def dehomogenize : MvPolynomial (Fin 2) A →+* Polynomial A :=
  eval₂Hom Polynomial.C ![Polynomial.X, 1]

theorem dehomogenize_C (a : A) : dehomogenize (MvPolynomial.C a) = Polynomial.C a :=
  eval₂Hom_C _ _ _

theorem dehomogenize_X_one : dehomogenize (MvPolynomial.X 1 : MvPolynomial (Fin 2) A) = 1 :=
  eval₂Hom_X' _ _ _

theorem dehomogenize_surjective : Function.Surjective (dehomogenize (A := A)) := fun p => by
  refine ⟨Polynomial.aeval (MvPolynomial.X 0) p, ?_⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow, dehomogenize_C,
      show dehomogenize (MvPolynomial.X 0 : MvPolynomial (Fin 2) A) = Polynomial.X from
        eval₂Hom_X' _ _ _, Polynomial.C_mul_X_pow_eq_monomial]

instance : RingHomSurjective (dehomogenize (A := A)) := ⟨dehomogenize_surjective⟩

theorem eq_zero_of_dehomogenize_eq_zero {q : MvPolynomial (Fin 2) A} {e : ℕ}
    (hq : q.IsHomogeneous e) (h : dehomogenize q = 0) : q = 0 := by
  classical
  refine MvPolynomial.ext _ _ fun m => ?_
  change q.coeff m = 0
  by_contra hm
  have hsum (m' : Fin 2 →₀ ℕ) (hm' : q.coeff m' ≠ 0) : m' 0 + m' 1 = e := by
    have := hq hm'
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this

  have := congrArg (fun p => p.coeff (m 0)) h
  simp only [dehomogenize, coe_eval₂Hom, eval₂_eq', Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single m] at this
  · rw [ite_eq_left rfl] at this
    exact hm this
  · intro m' hm' hne
    refine ite_eq_right fun h0 => hne ?_
    have h1 := hsum m' (MvPolynomial.mem_support_iff.1 hm')
    have h2 := hsum m hm
    ext i
    revert i
    rw [Fin.forall_fin_two]
    omega
  · exact fun h => absurd (MvPolynomial.mem_support_iff.2 hm) h

def dehomogenizeVec (n : ℕ) :
    (Fin n → MvPolynomial (Fin 2) A) →ₛₗ[dehomogenize (A := A)] (Fin n → Polynomial A) where
  toFun v i := dehomogenize (v i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_mul _ _ _

theorem eq_zero_of_dehomogenizeVec_eq_zero {n : ℕ} {δ : Fin n → ℕ} {d : ℕ}
    {v : Fin n → MvPolynomial (Fin 2) A} (hv : component δ d v = v)
    (h : dehomogenizeVec n v = 0) : v = 0 := by
  funext i
  have hi := congrFun hv i
  rw [component_apply] at hi
  split_ifs at hi with h1
  · exact eq_zero_of_dehomogenize_eq_zero (e := d - δ i)
      (hi ▸ homogeneousComponent_isHomogeneous _ _) (congrFun h i)
  · exact hi.symm

theorem exists_homogenize {n : ℕ} (δ : Fin n → ℕ) (x : Fin n → Polynomial A) :
    ∃ (d : ℕ) (v : Fin n → MvPolynomial (Fin 2) A),
      component δ d v = v ∧ dehomogenizeVec n v = x := by
  let d := Finset.univ.sup fun i => δ i + (x i).natDegree
  have hd (i : Fin n) : δ i + (x i).natDegree ≤ d :=
    Finset.le_sup (f := fun i => δ i + (x i).natDegree) (Finset.mem_univ i)
  let v (i : Fin n) : MvPolynomial (Fin 2) A :=
    ∑ k ∈ Finset.range (d - δ i + 1),
      MvPolynomial.C ((x i).coeff k) * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (d - δ i - k)
  have hv (i : Fin n) : (v i).IsHomogeneous (d - δ i) := by
    refine IsHomogeneous.sum _ _ _ fun k hk => ?_
    have := ((isHomogeneous_C (Fin 2) ((x i).coeff k)).mul (isHomogeneous_X_pow 0 k)).mul
      (isHomogeneous_X_pow (R := A) 1 (d - δ i - k))
    rwa [show 0 + k + (d - δ i - k) = d - δ i by rw [Finset.mem_range] at hk; omega] at this
  refine ⟨d, v, funext fun i => ?_, funext fun i => ?_⟩
  · have := hd i
    rw [component_apply, ite_eq_left (by omega),
      homogeneousComponent_of_mem (hv i), ite_eq_left rfl]
  · change dehomogenize (v i) = x i
    have := hd i
    rw [map_sum]
    conv_rhs => rw [(x i).as_sum_range_C_mul_X_pow' (show (x i).natDegree < d - δ i + 1 by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, dehomogenize_C, dehomogenize_X_one, one_pow, mul_one,
      show dehomogenize (MvPolynomial.X 0 : MvPolynomial (Fin 2) A) = Polynomial.X from
        eval₂Hom_X' _ _ _]

theorem exact_dehomogenize {n m : ℕ} {δ : Fin n → ℕ} {g : Fin m → Fin n → MvPolynomial (Fin 2) A}
    {k : Fin m → ℕ} (hg : ∀ j, component δ (k j) (g j) = g j) :
    IsGraded k (LinearMap.ker (Fintype.linearCombination (MvPolynomial (Fin 2) A) g)) ∧
      ∀ x : Fin m → Polynomial A,
        Fintype.linearCombination (Polynomial A) (fun j => dehomogenizeVec n (g j)) x = 0 →
          x ∈ (LinearMap.ker (Fintype.linearCombination (MvPolynomial (Fin 2) A) g)).map
            (dehomogenizeVec m) := by
  let G := Fintype.linearCombination (MvPolynomial (Fin 2) A) g
  have hG (d : ℕ) (x : Fin m → MvPolynomial (Fin 2) A) :
      component δ d (G x) = G (component k d x) := by
    simp only [G, Fintype.linearCombination_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [component_smul (hg j), component_apply]
  refine ⟨fun x hx d => ?_, fun x hx => ?_⟩
  · change G (component k d x) = 0
    rw [← hG, show G x = 0 from hx, map_zero]
  · obtain ⟨d, v, hv, rfl⟩ := exists_homogenize k x
    refine ⟨v, ?_, rfl⟩
    change G v = 0
    refine eq_zero_of_dehomogenizeVec_eq_zero (δ := δ) (d := d) (by rw [hG, hv]) ?_
    rw [← hx]
    simp only [G, Fintype.linearCombination_apply, map_sum, map_smulₛₗ]
    rfl

theorem exists_dehomogenize_tensorEquiv {n : ℕ} {δ : Fin n → ℕ}
    {K : Submodule (MvPolynomial (Fin 2) A) (Fin n → MvPolynomial (Fin 2) A)}
    (hK : IsGraded δ K) :
    letI := (dehomogenize (A := A)).toAlgebra
    Nonempty ((Polynomial A ⊗[MvPolynomial (Fin 2) A] K) ≃ₗ[Polynomial A]
      K.map (dehomogenizeVec n)) := by
  let := (dehomogenize (A := A)).toAlgebra
  let f : K →ₗ[MvPolynomial (Fin 2) A] K.map (dehomogenizeVec n) :=
    { toFun := fun v => ⟨dehomogenizeVec n v.1, v.1, v.2, rfl⟩
      map_add' := fun x y => Subtype.ext (map_add (dehomogenizeVec n) x.1 y.1)
      map_smul' := fun p x => Subtype.ext (map_smulₛₗ (dehomogenizeVec n) p x.1) }
  let F := LinearMap.liftBaseChange (Polynomial A) f
  have htmul (z : Polynomial A ⊗[MvPolynomial (Fin 2) A] K) : ∃ v : K, z = 1 ⊗ₜ v := by
    induction z using TensorProduct.inductionOn with
    | tmul p v =>
      obtain ⟨q, rfl⟩ := dehomogenize_surjective p
      refine ⟨q • v, ?_⟩
      rw [← smul_tmul]
      congr 1
      rw [Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      obtain ⟨v, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      exact ⟨v + w, (tmul_add _ _ _).symm⟩
  have hF (v : K) : F (1 ⊗ₜ v) = f v := by
    change (1 : Polynomial A) • f v = f v
    exact one_smul _ _
  refine ⟨LinearEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨v, rfl⟩ := htmul z
    rw [hF] at hz
    have hv : dehomogenizeVec n v.1 = 0 := congrArg Subtype.val hz
    let s : MvPolynomial (Fin 2) A := MvPolynomial.X 1
    obtain ⟨D, hD⟩ := exists_sum_component δ v.1
    let w : K := ∑ d ∈ Finset.range D, s ^ (D - d) • ⟨component δ d v.1, hK _ v.2 d⟩
    have hw : (w : Fin n → MvPolynomial (Fin 2) A) =
        ∑ d ∈ Finset.range D, s ^ (D - d) • component δ d v.1 := by
      simp only [w, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    have hdiff : v - w ∈ Ideal.span {s - 1} • (⊤ : Submodule (MvPolynomial (Fin 2) A) K) := by
      have : v - w = ∑ d ∈ Finset.range D,
          (1 - s ^ (D - d)) • (⟨component δ d v.1, hK _ v.2 d⟩ : K) := by
        refine Subtype.ext ?_
        rw [AddSubgroupClass.coe_sub, hw, AddSubmonoidClass.coe_finsetSum]
        conv_lhs => arg 1; rw [← hD]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ => by
          rw [SetLike.val_smul, sub_smul, one_smul]
      rw [this]
      refine Submodule.sum_mem _ fun d _ => Submodule.smul_mem_smul ?_ trivial
      rw [Ideal.mem_span_singleton, ← neg_sub (s ^ (D - d)), dvd_neg]
      simpa using sub_dvd_pow_sub_pow s 1 (D - d)
    have hzero : (1 : Polynomial A) ⊗ₜ[MvPolynomial (Fin 2) A] (v - w) = 0 := by
      refine Submodule.smul_induction_on hdiff (fun p hp u _ => ?_) fun x y hx hy => ?_
      · have : dehomogenize p = 0 := by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
          rw [map_mul, map_sub, dehomogenize_X_one, map_one, sub_self, zero_mul]
        rw [← smul_tmul, show p • (1 : Polynomial A) = 0 by
          rw [Algebra.smul_def, mul_one]; exact this, zero_tmul]
      · rw [tmul_add, hx, hy, add_zero]
    have hwz : w = 0 := by
      refine Subtype.ext (eq_zero_of_dehomogenizeVec_eq_zero (δ := δ) (d := D) ?_ ?_)
      · rw [hw, map_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_range] at hd
        have hs : (s ^ (D - d)).IsHomogeneous (D - d) := isHomogeneous_X_pow 1 _
        rw [component_smul (component_component δ d d v.1 ▸ ite_eq_left rfl),
          ite_eq_left (by omega), show D - d = D - d from rfl,
          homogeneousComponent_of_mem hs, ite_eq_left rfl]
      · rw [hw, map_sum]
        conv_rhs => rw [← hv, ← hD, map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [map_smulₛₗ, map_pow, dehomogenize_X_one, one_pow, one_smul]
    rwa [hwz, sub_zero] at hzero
  · rintro ⟨_, v, hv, rfl⟩
    exact ⟨1 ⊗ₜ ⟨v, hv⟩, hF _⟩

theorem mem_ker_constantCoeff_smul_component {n : ℕ} {δ : Fin n → ℕ}
    {K : Submodule (MvPolynomial (Fin 2) A) (Fin n → MvPolynomial (Fin 2) A)}
    (hK : IsGraded δ K) (p : MvPolynomial (Fin 2) A) (v : K) (d : ℕ) :
    (⟨component δ d (p • v.1), hK _ (K.smul_mem p v.2) d⟩ : K) -
        (MvPolynomial.C (constantCoeff p) : MvPolynomial (Fin 2) A) •
          (⟨component δ d v.1, hK _ v.2 d⟩ : K) ∈
      RingHom.ker (constantCoeff (R := A) (σ := Fin 2)) • (⊤ : Submodule (MvPolynomial (Fin 2) A) K) := by
  let I := RingHom.ker (constantCoeff (R := A) (σ := Fin 2))
  have key (q : MvPolynomial (Fin 2) A) (e : ℕ) (hq : q.IsHomogeneous e) :
      component δ d (q • v.1) = if e ≤ d then q • component δ (d - e) v.1 else 0 := by
    funext i
    have hr : component δ d (q • v.1) i =
        if δ i ≤ d then homogeneousComponent (d - δ i) (q * v.1 i) else 0 :=
      component_apply _ _ _ _
    rw [hr]
    by_cases he : e ≤ d
    · rw [ite_eq_left he, Pi.smul_apply, component_apply, smul_eq_mul]
      by_cases h1 : δ i ≤ d
      · rw [ite_eq_left h1, homogeneousComponent_mul_of_isHomogeneous hq]
        by_cases h2 : δ i ≤ d - e
        · rw [ite_eq_left (by omega), ite_eq_left h2,
            show d - δ i - e = d - e - δ i by omega]
        · rw [ite_eq_right (by omega), ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, ite_eq_right (by omega), mul_zero]
    · rw [ite_eq_right he, Pi.zero_apply]
      split_ifs with h1
      · rw [homogeneousComponent_mul_of_isHomogeneous hq, ite_eq_right (by omega)]
      · rfl
  have hsum : component δ d (p • v.1) =
      ∑ e ∈ Finset.range (p.totalDegree + 1),
        component δ d (homogeneousComponent e p • v.1) := by
    conv_lhs => rw [← sum_homogeneousComponent p, Finset.sum_smul, map_sum]
  have h0 : homogeneousComponent 0 p = MvPolynomial.C (constantCoeff p) := by
    rw [homogeneousComponent_zero, constantCoeff_eq]
  have : (⟨component δ d (p • v.1), hK _ (K.smul_mem p v.2) d⟩ : K) -
        (MvPolynomial.C (constantCoeff p) : MvPolynomial (Fin 2) A) •
          (⟨component δ d v.1, hK _ v.2 d⟩ : K) =
      ∑ e ∈ Finset.range p.totalDegree,
        if e + 1 ≤ d then homogeneousComponent (e + 1) p •
          (⟨component δ (d - (e + 1)) v.1, hK _ v.2 _⟩ : K) else 0 := by
    refine Subtype.ext ?_
    rw [AddSubgroupClass.coe_sub, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum]
    change component δ d (p • v.1) -
      (MvPolynomial.C (constantCoeff p) : MvPolynomial (Fin 2) A) • component δ d v.1 = _
    rw [hsum, Finset.sum_range_succ', key _ _ (homogeneousComponent_isHomogeneous 0 p),
      ite_eq_left (Nat.zero_le _), Nat.sub_zero, h0, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [key _ _ (homogeneousComponent_isHomogeneous (e + 1) p)]
    split_ifs <;> rfl
  rw [this]
  refine Submodule.sum_mem _ fun e _ => ?_
  split_ifs
  · refine Submodule.smul_mem_smul (RingHom.mem_ker.2 ?_) trivial
    rw [constantCoeff_eq]
    exact (homogeneousComponent_isHomogeneous (e + 1) p).coeff_eq_zero (by simp)
  · exact zero_mem _

theorem isStablyFree_map_of_projective [IsNoetherianRing A] (hA : StablyFreeProjectives A) {n : ℕ} {δ : Fin n → ℕ}
    {K : Submodule (MvPolynomial (Fin 2) A) (Fin n → MvPolynomial (Fin 2) A)}
    (hK : IsGraded δ K) [Module.Projective (MvPolynomial (Fin 2) A) K] :
    Module.IsStablyFree (Polynomial A) (K.map (dehomogenizeVec n)) := by
  let B := MvPolynomial (Fin 2) A
  let ε : B →+* A := constantCoeff
  have hε (a : A) : ε (algebraMap A B a) = a := constantCoeff_C _ a
  let I := RingHom.ker ε
  let N := I • (⊤ : Submodule B K)
  let N' : Submodule A K := N.restrictScalars A
  let Q := K ⧸ N'
  let pr : K →ₗ[A] Q := N'.mkQ
  have hpr : Function.Surjective pr := N'.mkQ_surjective
  obtain ⟨_, _⟩ : Module.Finite A Q ∧ Module.Projective A Q :=
    finite_projective_augmented (K := K) ε hε
  have hQ : Module.IsStablyFree A Q := hA Q
  have hNd (d : ℕ) : N' ≤
      N'.comap
        ((component δ d).restrict (p := K.restrictScalars A) (q := K.restrictScalars A)
          fun v hv => hK v hv d) := by
    intro x hx
    have hx' : x ∈ N := (Submodule.restrictScalars_mem A _ _).1 hx
    refine Submodule.smul_induction_on
      (p := fun x => (⟨component δ d x.1, hK _ x.2 d⟩ : K) ∈ N) hx' (fun p hp y _ => ?_)
      fun x y hx hy => ?_
    · have := mem_ker_constantCoeff_smul_component hK p y d
      rwa [RingHom.mem_ker.1 hp, map_zero, zero_smul, sub_zero] at this
    · have : (⟨component δ d (x + y : K).1, hK _ (x + y).2 d⟩ : K) =
          ⟨component δ d x.1, hK _ x.2 d⟩ + ⟨component δ d y.1, hK _ y.2 d⟩ :=
        Subtype.ext (map_add (component δ d) x.1 y.1)
      rw [this]
      exact add_mem hx hy
  let cQ (d : ℕ) : Q →ₗ[A] Q := N'.mapQ N' _ (hNd d)
  have hcQ (d : ℕ) (v : K) : cQ d (pr v) = pr ⟨component δ d v.1, hK _ v.2 d⟩ := rfl
  have hcQcQ (d e : ℕ) (q : Q) : cQ d (cQ e q) = if d = e then cQ e q else 0 := by
    obtain ⟨v, rfl⟩ := hpr q
    rw [hcQ, hcQ]
    split_ifs with h
    · exact congrArg pr (Subtype.ext (by
        change component δ d (component δ e v.1) = component δ e v.1
        rw [component_component, ite_eq_left h]))
    · refine (congrArg pr (Subtype.ext ?_)).trans (map_zero pr)
      change component δ d (component δ e v.1) = 0
      rw [component_component, ite_eq_right h]
  obtain ⟨m, g, k, hg, hspan⟩ := exists_homogeneous_generators hK
  have hsumK (v : K) : ∃ D₀, ∀ D, D₀ ≤ D →
      ∑ d ∈ Finset.range D, (⟨component δ d v.1, hK _ v.2 d⟩ : K) = v := by
    refine ⟨Finset.univ.sup (fun i => δ i + (v.1 i).totalDegree) + 1, fun D hD => Subtype.ext ?_⟩
    rw [AddSubmonoidClass.coe_finsetSum]
    refine sum_component δ v.1 fun i => lt_of_lt_of_le (Nat.lt_succ_of_le ?_) hD
    exact Finset.le_sup (f := fun i => δ i + (v.1 i).totalDegree) (Finset.mem_univ i)
  obtain ⟨D, hD, hcQ0⟩ : ∃ D, (∀ q : Q, ∑ d ∈ Finset.range D, cQ d q = q) ∧
      ∀ d, D ≤ d → ∀ q : Q, cQ d q = 0 := by
    let D := Finset.univ.sup k + 1
    have hvan (d : ℕ) (hd : D ≤ d) (q : Q) : cQ d q = 0 := by
      obtain ⟨v, rfl⟩ := hpr q
      rw [hcQ]
      refine (Submodule.Quotient.mk_eq_zero N').2 ?_
      change (⟨component δ d v.1, hK _ v.2 d⟩ : K) ∈ N
      have hv : v.1 ∈ Submodule.span B (Set.range g) := hspan.symm ▸ v.2
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hv
      have hgK (j : Fin m) : g j ∈ K := hspan ▸ Submodule.subset_span ⟨j, rfl⟩
      have : (⟨component δ d v.1, hK _ v.2 d⟩ : K) =
          ∑ j, (if k j ≤ d then homogeneousComponent (d - k j) (c j) else 0) • ⟨g j, hgK j⟩ := by
        refine Subtype.ext ?_
        rw [AddSubmonoidClass.coe_finsetSum]
        change component δ d v.1 = _
        rw [← hc, map_sum]
        exact Finset.sum_congr rfl fun j _ => component_smul (hg j) (c j)
      rw [this]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul ?_ trivial
      have hj : k j < d :=
        lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))) hd
      rw [ite_eq_left hj.le, RingHom.mem_ker, constantCoeff_eq]
      exact (homogeneousComponent_isHomogeneous (d - k j) (c j)).coeff_eq_zero
        (by simp; omega)
    refine ⟨D, fun q => ?_, hvan⟩
    obtain ⟨v, rfl⟩ := hpr q
    obtain ⟨D₀, h₀⟩ := hsumK v
    have h1 : ∑ d ∈ Finset.range (max D D₀), cQ d (pr v) = pr v := by
      simp only [hcQ, ← map_sum]
      rw [h₀ _ (le_max_right _ _)]
    conv_rhs => rw [← h1]
    exact Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun d _ hd =>
      hvan d (by simpa using hd) _
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property pr LinearMap.id hpr
  have hprσ (q : Q) : pr (σ q) = q := LinearMap.congr_fun hσ q
  let cK (d : ℕ) : K →ₗ[A] K :=
    (component δ d).restrict (p := K.restrictScalars A) (q := K.restrictScalars A)
      fun v hv => hK v hv d
  have hcKpr (d : ℕ) (v : K) : pr (cK d v) = cQ d (pr v) := rfl
  let γ : Q →ₗ[A] K := ∑ d ∈ Finset.range D, cK d ∘ₗ σ ∘ₗ cQ d
  have hγ (q : Q) : γ q = ∑ d ∈ Finset.range D, cK d (σ (cQ d q)) := by
    simp only [γ, LinearMap.sum_apply, LinearMap.comp_apply]
  have hprγ (q : Q) : pr (γ q) = q := by
    rw [hγ, map_sum]
    conv_rhs => rw [← hD q]
    exact Finset.sum_congr rfl fun d _ => by
      rw [hcKpr, hprσ, hcQcQ, ite_eq_left rfl]
  have hγhom (d : ℕ) (q : Q) (hq : cQ d q = q) : component δ d (γ q).1 = (γ q).1 := by
    have : γ q = ∑ e ∈ Finset.range D, if e = d then cK d (σ q) else 0 := by
      rw [hγ]
      refine Finset.sum_congr rfl fun e _ => ?_
      conv_lhs => rw [← hq, hcQcQ]
      split_ifs with h
      · rw [h, hq]
      · rw [map_zero, map_zero]
    rw [this, Finset.sum_ite_eq' (Finset.range D) d]
    split_ifs
    · change component δ d (component δ d (σ q).1) = component δ d (σ q).1
      rw [component_component, ite_eq_left rfl]
    · exact map_zero _
  let h : B ⊗[A] Q →ₗ[B] K := LinearMap.liftBaseChange B γ
  have h_tmul (p : B) (q : Q) : h (p ⊗ₜ q) = p • γ q := rfl
  have hsurj : Function.Surjective h := by
    have hom (d : ℕ) : ∀ v : K, component δ d v.1 = v.1 → v ∈ LinearMap.range h := by
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro v hv
        have hq : cQ d (pr v) = pr v := by
          rw [hcQ]
          exact congrArg pr (Subtype.ext hv)
        let w := v - γ (pr v)
        have hw : component δ d w.1 = w.1 := by
          change component δ d (v.1 - (γ (pr v)).1) = v.1 - (γ (pr v)).1
          rw [map_sub, hv, hγhom d _ hq]
        have hwN : w ∈ N := by
          change w ∈ N'
          refine (Submodule.Quotient.mk_eq_zero N').1 ?_
          change pr (v - γ (pr v)) = 0
          rw [map_sub, hprγ, sub_self]
        have hmem : (⟨component δ d w.1, hK _ w.2 d⟩ : K) ∈ LinearMap.range h := by
          refine Submodule.smul_induction_on
            (p := fun x => (⟨component δ d x.1, hK _ x.2 d⟩ : K) ∈ LinearMap.range h) hwN
            (fun p hp y _ => ?_) fun x y hx hy => ?_
          · have key : (⟨component δ d (p • y.1), hK _ (K.smul_mem p y.2) d⟩ : K) =
                ∑ e ∈ Finset.range p.totalDegree,
                  if e + 1 ≤ d then homogeneousComponent (e + 1) p •
                    (⟨component δ (d - (e + 1)) y.1, hK _ y.2 _⟩ : K) else 0 := by
              have hp0 : homogeneousComponent 0 p = 0 := by
                rw [homogeneousComponent_zero, ← constantCoeff_eq, RingHom.mem_ker.1 hp,
                  map_zero]
              have hsm (q : B) (j : ℕ) (hq : q.IsHomogeneous j) :
                  component δ d (q • y.1) =
                    if j ≤ d then q • component δ (d - j) y.1 else 0 := by
                funext i
                have hr : component δ d (q • y.1) i =
                    if δ i ≤ d then homogeneousComponent (d - δ i) (q * y.1 i) else 0 :=
                  component_apply _ _ _ _
                rw [hr]
                by_cases he : j ≤ d
                · rw [ite_eq_left he, Pi.smul_apply, component_apply, smul_eq_mul]
                  by_cases h1 : δ i ≤ d
                  · rw [ite_eq_left h1, homogeneousComponent_mul_of_isHomogeneous hq]
                    by_cases h2 : δ i ≤ d - j
                    · rw [ite_eq_left (by omega), ite_eq_left h2,
                        show d - δ i - j = d - j - δ i by omega]
                    · rw [ite_eq_right (by omega), ite_eq_right h2, mul_zero]
                  · rw [ite_eq_right h1, ite_eq_right (by omega), mul_zero]
                · rw [ite_eq_right he, Pi.zero_apply]
                  split_ifs with h1
                  · rw [homogeneousComponent_mul_of_isHomogeneous hq, ite_eq_right (by omega)]
                  · rfl
              refine Subtype.ext ?_
              rw [AddSubmonoidClass.coe_finsetSum]
              change component δ d (p • y.1) = _
              conv_lhs => rw [← sum_homogeneousComponent p, Finset.sum_smul, map_sum]
              rw [Finset.sum_range_succ', hp0, zero_smul, map_zero, add_zero]
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [hsm _ _ (homogeneousComponent_isHomogeneous (e + 1) p)]
              split_ifs <;> rfl
            change (⟨component δ d (p • y.1), _⟩ : K) ∈ LinearMap.range h
            rw [key]
            refine Submodule.sum_mem _ fun e _ => ?_
            split_ifs with he
            · refine Submodule.smul_mem _ _ (ih (d - (e + 1)) (by omega) _ ?_)
              change component δ (d - (e + 1)) (component δ (d - (e + 1)) y.1) = _
              rw [component_component, ite_eq_left rfl]
            · exact zero_mem _
          · have : (⟨component δ d (x + y : K).1, hK _ (x + y).2 d⟩ : K) =
                ⟨component δ d x.1, hK _ x.2 d⟩ + ⟨component δ d y.1, hK _ y.2 d⟩ :=
              Subtype.ext (map_add (component δ d) x.1 y.1)
            rw [this]
            exact add_mem hx hy
        have hwr : w ∈ LinearMap.range h := by
          rwa [show (⟨component δ d w.1, hK _ w.2 d⟩ : K) = w from Subtype.ext hw] at hmem
        have : v = w + h (1 ⊗ₜ pr v) := by
          rw [h_tmul, one_smul, sub_add_cancel]
        rw [this]
        exact add_mem hwr (LinearMap.mem_range_self _ _)
    intro v
    obtain ⟨D₀, h₀⟩ := hsumK v
    have : v ∈ LinearMap.range h := by
      rw [← h₀ D₀ le_rfl]
      refine Submodule.sum_mem _ fun d _ => hom d _ ?_
      change component δ d (component δ d v.1) = _
      rw [component_component, ite_eq_left rfl]
    exact this
  let τ (d : ℕ) : B ⊗[A] Q →ₗ[A] B ⊗[A] Q :=
    ∑ e ∈ Finset.range (d + 1), TensorProduct.map (homogeneousComponent e) (cQ (d - e))
  have hτ (d : ℕ) (p : B) (q : Q) :
      τ d (p ⊗ₜ q) = ∑ e ∈ Finset.range (d + 1), homogeneousComponent e p ⊗ₜ cQ (d - e) q := by
    simp only [τ, LinearMap.sum_apply, TensorProduct.map_tmul]
  have hγj (d j : ℕ) (q : Q) :
      component δ d (γ (cQ j q)).1 = if d = j then (γ (cQ j q)).1 else 0 := by
    have hj : component δ j (γ (cQ j q)).1 = (γ (cQ j q)).1 :=
      hγhom j _ (by rw [hcQcQ, ite_eq_left rfl])
    conv_lhs => rw [← hj]
    rw [component_component, hj]
  have hhτ (d : ℕ) (z : B ⊗[A] Q) : (h (τ d z)).1 = component δ d (h z).1 := by
    induction z using TensorProduct.inductionOn with
    | tmul p q =>
      let M := max D (d + 1)
      have hγq : γ q = ∑ j ∈ Finset.range M, γ (cQ j q) := by
        rw [← map_sum]
        conv_lhs => rw [← hD q]
        exact congrArg γ (Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hj =>
          hcQ0 j (by simpa using hj) q)
      have hr : component δ d (h (p ⊗ₜ q)).1 = ∑ j ∈ Finset.range M,
          (if j ≤ d then homogeneousComponent (d - j) p else 0) • (γ (cQ j q)).1 := by
        rw [h_tmul, SetLike.val_smul, hγq, AddSubmonoidClass.coe_finsetSum, Finset.smul_sum,
          map_sum]
        refine Finset.sum_congr rfl fun j _ => component_smul ?_ p
        exact hγhom j _ (by rw [hcQcQ, ite_eq_left rfl])
      have hl : (h (τ d (p ⊗ₜ q))).1 = ∑ j ∈ Finset.range (d + 1),
          homogeneousComponent (d - j) p • (γ (cQ j q)).1 := by
        rw [hτ, map_sum, AddSubmonoidClass.coe_finsetSum]
        rw [← Finset.sum_range_reflect (fun j => homogeneousComponent (d - j) p • (γ (cQ j q)).1)]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.mem_range] at he
        rw [h_tmul, SetLike.val_smul, show d + 1 - 1 - e = d - e by omega,
          show d - (d - e) = e by omega]
      rw [hl, hr]
      refine (Finset.sum_congr rfl fun j hj => ?_).trans
        (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj => ?_)
      · rw [Finset.mem_range] at hj
        rw [ite_eq_left (by omega)]
      · rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega), zero_smul]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add, map_add, hx, hy]
  have hτsum (z : B ⊗[A] Q) : ∃ M₀, ∀ M, M₀ ≤ M → ∑ d ∈ Finset.range M, τ d z = z := by
    induction z using TensorProduct.inductionOn with
    | tmul p q =>
      refine ⟨p.totalDegree + D + 1, fun M hM => ?_⟩
      simp only [hτ]
      rw [Finset.sum_range_diag_flip M fun e j => homogeneousComponent e p ⊗ₜ[A] cQ j q]
      have inner (e : ℕ) : ∑ j ∈ Finset.range (M - e), homogeneousComponent e p ⊗ₜ[A] cQ j q =
          homogeneousComponent e p ⊗ₜ[A] q := by
        by_cases he : e ≤ p.totalDegree
        · rw [← tmul_sum]
          congr 1
          conv_rhs => rw [← hD q]
          exact (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj =>
            hcQ0 j (by simpa using hj) q).symm
        · rw [homogeneousComponent_eq_zero _ _ (by omega)]
          simp only [zero_tmul, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl fun e _ => inner e, ← sum_tmul]
      congr 1
      conv_rhs => rw [← sum_homogeneousComponent p]
      exact (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj =>
        homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at hj; omega)).symm
    | add x y hx hy =>
      obtain ⟨M₁, h₁⟩ := hx
      obtain ⟨M₂, h₂⟩ := hy
      refine ⟨max M₁ M₂, fun M hM => ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [h₁ M (le_trans (le_max_left _ _) hM), h₂ M (le_trans (le_max_right _ _) hM)]
  have hτsmul (d a : ℕ) (p : B) (hp : p.IsHomogeneous a) (z : B ⊗[A] Q) :
      τ d (p • z) = if a ≤ d then p • τ (d - a) z else 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul p' q =>
      rw [smul_tmul', smul_eq_mul, hτ, hτ]
      simp only [homogeneousComponent_mul_of_isHomogeneous hp]
      split_ifs with had
      · rw [← Finset.sum_range_add_sum_Ico _ (show a ≤ d + 1 by omega),
          Finset.sum_eq_zero fun e he => by
            rw [Finset.mem_range] at he
            rw [ite_eq_right (by omega), zero_tmul], zero_add, Finset.sum_Ico_eq_sum_range,
          show d + 1 - a = d - a + 1 by omega, Finset.smul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, smul_tmul', smul_eq_mul,
          Nat.sub_add_eq]
      · refine Finset.sum_eq_zero fun e he => ?_
        rw [Finset.mem_range] at he
        rw [ite_eq_right (by omega), zero_tmul]
    | add x y hx hy =>
      rw [smul_add, map_add, hx, hy, map_add]
      split_ifs
      · rw [smul_add]
      · rw [add_zero]
  have hker : LinearMap.ker h ≤ I • LinearMap.ker h :=
    ker_le_smul_augmented ε hε h hsurj fun q => by
      change pr (h (1 ⊗ₜ q)) = q
      rw [h_tmul, one_smul, hprγ]
  have hinj : Function.Injective h := by
    have hmem (d : ℕ) (x : B ⊗[A] Q) (hx : x ∈ LinearMap.ker h) : τ d x ∈ LinearMap.ker h := by
      refine LinearMap.mem_ker.2 (Subtype.ext ?_)
      rw [hhτ, LinearMap.mem_ker.1 hx, ZeroMemClass.coe_zero, map_zero]
    have hzero (d : ℕ) : ∀ x ∈ LinearMap.ker h, τ d x = 0 := by
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro x hx
        refine Submodule.smul_induction_on (p := fun x => τ d x = 0) (hker hx)
          (fun p hp y hy => ?_) fun x y hx hy => by rw [map_add, hx, hy, add_zero]
        have hp0 : homogeneousComponent 0 p = 0 := by
          rw [homogeneousComponent_zero, ← constantCoeff_eq, RingHom.mem_ker.1 hp, map_zero]
        conv_lhs => rw [← sum_homogeneousComponent p, Finset.sum_smul, map_sum]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [hτsmul d a _ (homogeneousComponent_isHomogeneous a p)]
        split_ifs with had
        · cases a with
          | zero => rw [hp0, zero_smul]
          | succ a => rw [ih (d - (a + 1)) (by omega) y hy, smul_zero]
        · rfl
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨M₀, h₀⟩ := hτsum x
    rw [← h₀ M₀ le_rfl]
    exact Finset.sum_eq_zero fun d _ => hzero d x hx
  let := (dehomogenize (A := A)).toAlgebra
  have : IsScalarTower A B (Polynomial A) :=
    IsScalarTower.of_algebraMap_eq fun a => (dehomogenize_C a).symm
  obtain ⟨e⟩ := exists_dehomogenize_tensorEquiv hK
  have := isStablyFree_baseChange A (Polynomial A) Q
  exact Module.IsStablyFree.equiv
    (((TensorProduct.AlgebraTensorModule.cancelBaseChange A B (Polynomial A) (Polynomial A)
      Q).symm.trans
        ((LinearEquiv.ofBijective h ⟨hinj, hsurj⟩).baseChange B (Polynomial A))).trans e)

theorem isStablyFree_map_of_isGraded [IsNoetherianRing A] (hA : StablyFreeProjectives A) (d : ℕ) :
    ∀ {n : ℕ} {δ : Fin n → ℕ}
      {K : Submodule (MvPolynomial (Fin 2) A) (Fin n → MvPolynomial (Fin 2) A)},
      IsGraded δ K →
      HasProjectiveDimensionLT (ModuleCat.of (MvPolynomial (Fin 2) A) K) d →
      Module.Projective (Polynomial A) (K.map (dehomogenizeVec n)) →
        Module.IsStablyFree (Polynomial A) (K.map (dehomogenizeVec n)) := by
  have low {n : ℕ} {δ : Fin n → ℕ}
      {K : Submodule (MvPolynomial (Fin 2) A) (Fin n → MvPolynomial (Fin 2) A)}
      (hK : IsGraded δ K)
      (h : HasProjectiveDimensionLT (ModuleCat.of (MvPolynomial (Fin 2) A) K) 1) :
      Module.IsStablyFree (Polynomial A) (K.map (dehomogenizeVec n)) := by
    have := projective_iff_hasProjectiveDimensionLT_one.2 h
    have : Module.Projective (MvPolynomial (Fin 2) A) K :=
      (IsProjective.iff_projective (R := MvPolynomial (Fin 2) A) K).2 this
    exact isStablyFree_map_of_projective hA hK
  induction d with
  | zero =>
    intro n δ K hK h _
    exact low hK (hasProjectiveDimensionLT_of_ge (ModuleCat.of _ K) 0 1 (by omega))
  | succ d ih =>
    intro n δ K hK h hproj
    cases d with
    | zero => exact low hK h
    | succ d =>
      obtain ⟨m, g, k, hg, hspan⟩ := exists_homogeneous_generators hK
      let G := Fintype.linearCombination (MvPolynomial (Fin 2) A) g
      have hGK : LinearMap.range G = K := by
        rw [Fintype.range_linearCombination, hspan]
      obtain ⟨hK', hex⟩ := exact_dehomogenize hg
      let GK : (Fin m → MvPolynomial (Fin 2) A) →ₗ[MvPolynomial (Fin 2) A] K :=
        G.codRestrict K fun x => hGK ▸ LinearMap.mem_range_self G x
      have hGKs : Function.Surjective GK := fun y => by
        have : y.1 ∈ LinearMap.range G := hGK.symm ▸ y.2
        obtain ⟨x, hx⟩ := this
        exact ⟨x, Subtype.ext hx⟩
      have hker : LinearMap.ker GK = LinearMap.ker G := LinearMap.ker_codRestrict _ _ _
      have hS := GK.shortExact_shortComplexKer hGKs
      have : CategoryTheory.Projective GK.shortComplexKer.X₂ :=
        (IsProjective.iff_projective (R := MvPolynomial (Fin 2) A)
          (Fin m → MvPolynomial (Fin 2) A)).1 inferInstance
      have hd : HasProjectiveDimensionLT
          (ModuleCat.of (MvPolynomial (Fin 2) A) (LinearMap.ker G)) (d + 1) := by
        have : HasProjectiveDimensionLT GK.shortComplexKer.X₁ (d + 1) :=
          (hS.hasProjectiveDimensionLT_X₃_iff d this).1 h
        exact hasProjectiveDimensionLT_of_iso
          (LinearEquiv.ofEq _ _ hker).toModuleIso (d + 1)
      let i := ((LinearMap.ker G).map (dehomogenizeVec m)).subtype
      let gD : (Fin m → Polynomial A) →ₗ[Polynomial A] K.map (dehomogenizeVec n) :=
        (Fintype.linearCombination (Polynomial A) fun j => dehomogenizeVec n (g j)).codRestrict _
          fun x => by
            obtain ⟨v, rfl⟩ : ∃ v : Fin m → MvPolynomial (Fin 2) A, dehomogenizeVec m v = x := by
              obtain ⟨_, v, _, hv⟩ := exists_homogenize k x
              exact ⟨v, hv⟩
            refine ⟨G v, hGK ▸ LinearMap.mem_range_self G v, ?_⟩
            simp only [G, Fintype.linearCombination_apply, map_sum, map_smulₛₗ]
            rfl
      have hcomm (v : Fin m → MvPolynomial (Fin 2) A) :
          (gD (dehomogenizeVec m v)).1 = dehomogenizeVec n (G v) := by
        change Fintype.linearCombination (Polynomial A) (fun j => dehomogenizeVec n (g j))
          (dehomogenizeVec m v) = _
        simp only [G, Fintype.linearCombination_apply, map_sum, map_smulₛₗ]
        rfl
      have hgD : Function.Surjective gD := by
        rintro ⟨_, w, hw, rfl⟩
        obtain ⟨v, rfl⟩ : w ∈ LinearMap.range G := hGK.symm ▸ hw
        exact ⟨dehomogenizeVec m v, Subtype.ext (hcomm v)⟩
      have hexD : Function.Exact i gD := by
        intro x
        constructor
        · intro hx
          exact ⟨⟨x, hex x (congrArg Subtype.val hx)⟩, rfl⟩
        · rintro ⟨⟨_, v, hv, rfl⟩, rfl⟩
          refine Subtype.ext ((hcomm v).trans ?_)
          rw [show G v = 0 from hv, map_zero]
          rfl
      obtain ⟨_, hP, hSF⟩ := isStablyFree_of_exact i gD Subtype.val_injective hgD hexD
      exact hSF (ih hK' hd hP)

theorem globalDimensionLT_mvPolynomial_two {N : ℕ} (hA : GlobalDimensionLT A N) :
    GlobalDimensionLT (MvPolynomial (Fin 2) A) (N + 1 + 1) :=
  hA.polynomial.polynomial.of_ringEquiv
    ((Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv A (Fin 1)).symm.toRingEquiv).trans
      (MvPolynomial.finSuccEquiv A 1).symm.toRingEquiv)

theorem stablyFreeProjectives_polynomial [IsNoetherianRing A] (hA : StablyFreeProjectives A) {N : ℕ}
    (hN : GlobalDimensionLT A N) : StablyFreeProjectives (Polynomial A) := by
  intro P _ _ _ _
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (Polynomial A) P
  obtain ⟨m, l, hl⟩ : ∃ (m : ℕ) (l : Fin m → Fin n → Polynomial A),
      Submodule.span (Polynomial A) (Set.range l) = LinearMap.ker f :=
    Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian _)
  choose k v hv hvl using fun j => exists_homogenize (fun _ : Fin n => 0) (l j)
  let K := Submodule.span (MvPolynomial (Fin 2) A) (Set.range v)
  have hK : IsGraded (fun _ => 0) K := isGraded_span hv
  have hmap : K.map (dehomogenizeVec n) = LinearMap.ker f := by
    rw [Submodule.map_span, ← Set.range_comp, ← hl]
    exact congrArg _ (congrArg Set.range (funext hvl))
  obtain ⟨_, hP, hSF⟩ := isStablyFree_of_exact (K.map (dehomogenizeVec n)).subtype f
    Subtype.val_injective hf (hmap ▸ LinearMap.exact_subtype_ker_map f)
  exact hSF (isStablyFree_map_of_isGraded hA (N + 1 + 1) hK
    (globalDimensionLT_mvPolynomial_two hN _) hP)

end Graded

section Localization

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [IsNoetherianRing R]

theorem isStablyFree_baseChange_of_stablyFreeProjectives (hR : StablyFreeProjectives R) (d : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLT (ModuleCat.of R M) d → Module.Projective S (S ⊗[R] M) →
        Module.IsStablyFree S (S ⊗[R] M) := by
  have low (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
      (h : HasProjectiveDimensionLT (ModuleCat.of R M) 1) :
      Module.IsStablyFree S (S ⊗[R] M) := by
    have := projective_iff_hasProjectiveDimensionLT_one.2 h
    have : Module.Projective R M := (IsProjective.iff_projective (R := R) M).2 this
    have := hR M
    exact isStablyFree_baseChange R S M
  induction d with
  | zero =>
    intro M _ _ _ h _
    exact low M (hasProjectiveDimensionLT_of_ge (ModuleCat.of _ M) 0 1 (by omega))
  | succ d ih =>
    intro M _ _ _ h hproj
    cases d with
    | zero => exact low M h
    | succ d =>
      obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' R M
      have hS := g.shortExact_shortComplexKer hg
      have : CategoryTheory.Projective g.shortComplexKer.X₂ :=
        (IsProjective.iff_projective (R := R) (Fin m → R)).1 inferInstance
      have hd : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker g)) (d + 1) :=
        (hS.hasProjectiveDimensionLT_X₃_iff d this).1 h
      have hi : Function.Injective ((LinearMap.ker g).subtype.baseChange S) := by
        rw [LinearMap.baseChange_eq_lTensor]
        exact Module.Flat.lTensor_preserves_injective_linearMap (M := S) _ Subtype.val_injective
      have hsurj : Function.Surjective (g.baseChange S) := by
        rw [LinearMap.baseChange_eq_lTensor]
        exact LinearMap.lTensor_surjective S hg
      have hex : Function.Exact ((LinearMap.ker g).subtype.baseChange S) (g.baseChange S) := by
        rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
        exact Module.Flat.lTensor_exact S (N := LinearMap.ker g) (N' := Fin m → R) (N'' := M)
          (LinearMap.exact_subtype_ker_map g)
      obtain ⟨_, hP, hSF⟩ := isStablyFree_of_exact _ _ hi hsurj hex
      exact hSF (ih (LinearMap.ker g) hd hP)

end Localization

theorem stablyFreeProjectives_laurentPolynomial {A : Type u} [CommRing A] [IsNoetherianRing A]
    (hA : StablyFreeProjectives A) {N : ℕ} (hN : GlobalDimensionLT A N) :
    StablyFreeProjectives (LaurentPolynomial A) := by
  intro P _ _ _ _
  let : Module (Polynomial A) P :=
    Module.compHom P (algebraMap (Polynomial A) (LaurentPolynomial A))
  have : IsScalarTower (Polynomial A) (LaurentPolynomial A) P :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat (Polynomial A) (LaurentPolynomial A) :=
    IsLocalization.flat (LaurentPolynomial A) (Submonoid.powers (Polynomial.X : Polynomial A))
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := LaurentPolynomial A) (M := P)
  let M := Submodule.span (Polynomial A) (s : Set P)
  have : Module.Finite (Polynomial A) M := Module.Finite.span_of_finite _ s.finite_toSet
  let g : LaurentPolynomial A ⊗[Polynomial A] M →ₗ[LaurentPolynomial A] P :=
    LinearMap.liftBaseChange (LaurentPolynomial A) M.subtype
  have := isLocalizedModule_id (Submonoid.powers (Polynomial.X : Polynomial A)) P
    (LaurentPolynomial A)
  have hP : IsBaseChange (LaurentPolynomial A) (LinearMap.id : P →ₗ[Polynomial A] P) :=
    IsLocalizedModule.isBaseChange (Submonoid.powers (Polynomial.X : Polynomial A)) _ _
  have hg : Function.Bijective g := by
    have : g = hP.equiv.toLinearMap ∘ₗ M.subtype.baseChange (LaurentPolynomial A) := by
      refine LinearMap.ext fun z => ?_
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        change c • (x : P) = hP.equiv (c ⊗ₜ (x : P))
        rw [hP.equiv_tmul]
        rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    refine ⟨?_, ?_⟩
    · rw [this]
      refine hP.equiv.injective.comp ?_
      rw [LinearMap.baseChange_eq_lTensor]
      exact Module.Flat.lTensor_preserves_injective_linearMap (M := LaurentPolynomial A) _
        Subtype.val_injective
    · have : Submodule.span (LaurentPolynomial A) (s : Set P) ≤ LinearMap.range g :=
        Submodule.span_le.2 fun x hx =>
          ⟨1 ⊗ₜ ⟨x, Submodule.subset_span hx⟩, one_smul _ _⟩
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hs]
      exact this
  let e := LinearEquiv.ofBijective g hg
  have : Module.Projective (LaurentPolynomial A) (LaurentPolynomial A ⊗[Polynomial A] M) :=
    Module.Projective.of_equiv e.symm
  have := isStablyFree_baseChange_of_stablyFreeProjectives (S := LaurentPolynomial A)
    (stablyFreeProjectives_polynomial hA hN) (N + 1) M (hN.polynomial _) this
  exact Module.IsStablyFree.equiv e

end Novikov
