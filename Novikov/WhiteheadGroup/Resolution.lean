module

public import Novikov.WhiteheadGroup.Automorphism
public import Novikov.WhiteheadGroup.Syzygy
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory Module

section Kernel

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def kerEquiv (g : M →ₗ[R] N) (e : M ≃ₗ[R] M) (e' : N ≃ₗ[R] N) (h : ∀ x, g (e x) = e' (g x)) :
    LinearMap.ker g ≃ₗ[R] LinearMap.ker g :=
  (e.submoduleMap (LinearMap.ker g)).trans <| LinearEquiv.ofEq _ _ <| by
    refine Submodule.ext fun y => ⟨?_, fun hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      change g (e x) = 0
      rw [h, LinearMap.mem_ker.1 hx, map_zero]
    · refine LinearMap.mem_ker.2 (e'.injective ?_)
      rw [← h, e.apply_symm_apply, LinearMap.mem_ker.1 hy, map_zero]

end Kernel

namespace WhiteheadGroup

universe u

variable {π : Type u} [CommGroup π]

structure Resolution {M : Type u} [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M]
    (α : M ≃ₗ[MonoidAlgebra ℤ π] M) where
  X : ℕ → ModuleCat.{u} (MonoidAlgebra ℤ π)
  finite : ∀ n, Module.Finite (MonoidAlgebra ℤ π) (X n)
  projective : ∀ n, Module.Projective (MonoidAlgebra ℤ π) (X n)
  d : ∀ n, X (n + 1) →ₗ[MonoidAlgebra ℤ π] X n
  ε : X 0 →ₗ[MonoidAlgebra ℤ π] M
  β : ∀ n, X n ≃ₗ[MonoidAlgebra ℤ π] X n
  surjective : Function.Surjective ε
  exact_zero : Function.Exact (d 0) ε
  exact : ∀ n, Function.Exact (d (n + 1)) (d n)
  d_β : ∀ n x, d n (β (n + 1) x) = β n (d n x)
  ε_β : ∀ x, ε (β 0 x) = α (ε x)
  length : ℕ
  subsingleton : ∀ n, length ≤ n → Subsingleton (X n)

attribute [instance] Resolution.finite Resolution.projective

namespace Resolution

variable {M M' : Type u} [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M] [AddCommGroup M']
  [Module (MonoidAlgebra ℤ π) M'] {α : M ≃ₗ[MonoidAlgebra ℤ π] M}
  {α' : M' ≃ₗ[MonoidAlgebra ℤ π] M'}

def euler (R : Resolution α) : WhiteheadGroup π :=
  ∑ n ∈ Finset.range R.length, (-1 : ℤ) ^ n • projClass (R.β n)

theorem euler_eq_sum (R : Resolution α) {N : ℕ} (h : R.length ≤ N) :
    R.euler = ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n • projClass (R.β n) := by
  refine Finset.sum_subset (Finset.range_mono h) fun n _ hn => ?_
  have := R.subsingleton n (by simpa using hn)
  rw [projClass_subsingleton, smul_zero]

structure Hom (R' : Resolution α') (R : Resolution α) (f : M' →ₗ[MonoidAlgebra ℤ π] M) where
  map : ∀ n, R'.X n →ₗ[MonoidAlgebra ℤ π] R.X n
  d_map : ∀ n x, R.d n (map (n + 1) x) = map n (R'.d n x)
  ε_map : ∀ x, R.ε (map 0 x) = f (R'.ε x)
  β_map : ∀ n x, R.β n (map n x) = map n (R'.β n x)

def reset (R : Resolution α) : Resolution (LinearEquiv.refl (MonoidAlgebra ℤ π) M) :=
  { R with
    β := fun _ => LinearEquiv.refl _ _
    d_β := fun _ _ => rfl
    ε_β := fun _ => rfl }

theorem euler_reset (R : Resolution α) : R.reset.euler = 0 := by
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [show projClass (R.reset.β n) = 0 from projClass_one, smul_zero]

def congr (R : Resolution α) (e : M ≃ₗ[MonoidAlgebra ℤ π] M') (h : ∀ x, α' (e x) = e (α x)) :
    Resolution α' :=
  { R with
    ε := e.toLinearMap ∘ₗ R.ε
    surjective := e.surjective.comp R.surjective
    exact_zero := fun x => (show e (R.ε x) = 0 ↔ R.ε x = 0 from e.map_eq_zero_iff).trans
      (R.exact_zero x)
    ε_β := fun x => by
      change e (R.ε (R.β 0 x)) = α' (e (R.ε x))
      rw [R.ε_β, h] }

def trivial [Module.Finite (MonoidAlgebra ℤ π) M] [Module.Projective (MonoidAlgebra ℤ π) M]
    (α : M ≃ₗ[MonoidAlgebra ℤ π] M) : Resolution α where
  X n := match n with
    | 0 => ModuleCat.of _ M
    | _ + 1 => ModuleCat.of _ PUnit.{u + 1}
  finite n := match n with
    | 0 => inferInstanceAs (Module.Finite (MonoidAlgebra ℤ π) M)
    | _ + 1 => inferInstanceAs (Module.Finite (MonoidAlgebra ℤ π) PUnit.{u + 1})
  projective n := match n with
    | 0 => inferInstanceAs (Module.Projective (MonoidAlgebra ℤ π) M)
    | _ + 1 => inferInstanceAs (Module.Projective (MonoidAlgebra ℤ π) PUnit.{u + 1})
  d n := 0
  ε := LinearMap.id
  β n := match n with
    | 0 => α
    | _ + 1 => LinearEquiv.refl (MonoidAlgebra ℤ π) PUnit.{u + 1}
  surjective := Function.surjective_id
  exact_zero x := ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  exact n x := by
    have : Subsingleton (match n + 1 with
        | 0 => ModuleCat.of (MonoidAlgebra ℤ π) M
        | _ + 1 => ModuleCat.of (MonoidAlgebra ℤ π) PUnit.{u + 1}) :=
      inferInstanceAs (Subsingleton PUnit.{u + 1})
    exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩
  d_β n x := by
    change 0 = _
    exact (map_zero _).symm
  ε_β _ := rfl
  length := 1
  subsingleton n hn := by
    cases n with
    | zero => omega
    | succ n => exact inferInstanceAs (Subsingleton PUnit.{u + 1})

theorem euler_trivial [Module.Finite (MonoidAlgebra ℤ π) M]
    [Module.Projective (MonoidAlgebra ℤ π) M] (α : M ≃ₗ[MonoidAlgebra ℤ π] M) :
    (Resolution.trivial α).euler = projClass α := by
  change ∑ n ∈ Finset.range 1, (-1 : ℤ) ^ n • projClass ((Resolution.trivial α).β n) = _
  rw [Finset.sum_range_one, pow_zero, one_smul]
  rfl

theorem euler_eq_zero [Subsingleton M] (R : Resolution α) : R.euler = 0 := by
  suffices ∀ N, ∀ (M : Type u) [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M] [Subsingleton M]
      (α : M ≃ₗ[MonoidAlgebra ℤ π] M) (R : Resolution α), R.length ≤ N → R.euler = 0 from
    this R.length M α R le_rfl
  intro N
  induction N with
  | zero =>
    intro M _ _ _ α R hR
    rw [R.euler_eq_sum hR, Finset.sum_range_zero]
  | succ N ih =>
    intro M _ _ _ α R hR
    have hd : Function.Surjective (R.d 0) := fun x => (R.exact_zero x).1 (Subsingleton.elim _ _)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (R.d 0) LinearMap.id hd
    have hds (x : R.X 0) : R.d 0 (s x) = x := LinearMap.congr_fun hs x
    let r : R.X 1 →ₗ[MonoidAlgebra ℤ π] LinearMap.ker (R.d 0) :=
      (LinearMap.id - s ∘ₗ R.d 0).codRestrict _ fun x => by simp [hds]
    have hr (x : LinearMap.ker (R.d 0)) : r x.1 = x := Subtype.ext <| by
      change x.1 - s (R.d 0 x.1) = x.1
      rw [LinearMap.mem_ker.1 x.2, map_zero, sub_zero]
    have hfin : Module.Finite (MonoidAlgebra ℤ π) (LinearMap.ker (R.d 0)) :=
      Module.Finite.of_surjective r fun x => ⟨x.1, hr x⟩
    have hproj : Module.Projective (MonoidAlgebra ℤ π) (LinearMap.ker (R.d 0)) :=
      Module.Projective.of_split (LinearMap.ker (R.d 0)).subtype r (LinearMap.ext hr)
    let e : LinearMap.ker (R.d 0) ≃ₗ[MonoidAlgebra ℤ π] LinearMap.ker (R.d 0) :=
      kerEquiv (R.d 0) (R.β 1) (R.β 0) (R.d_β 0)
    let T : Resolution (LinearEquiv.refl (MonoidAlgebra ℤ π) PUnit.{u + 1}) :=
      { X := fun n => match n with
          | 0 => ModuleCat.of _ (LinearMap.ker (R.d 0))
          | n + 1 => R.X (n + 2)
        finite := fun n => match n with
          | 0 => hfin
          | n + 1 => R.finite (n + 2)
        projective := fun n => match n with
          | 0 => hproj
          | n + 1 => R.projective (n + 2)
        d := fun n => match n with
          | 0 => (R.d 1).codRestrict (LinearMap.ker (R.d 0))
              fun x => (R.exact 0).apply_apply_eq_zero x
          | n + 1 => R.d (n + 2)
        ε := 0
        β := fun n => match n with
          | 0 => e
          | n + 1 => R.β (n + 2)
        surjective := fun x => ⟨0, Subsingleton.elim _ _⟩
        exact_zero := fun x => by
          refine ⟨fun _ => ?_, fun _ => rfl⟩
          obtain ⟨y, hy⟩ := (R.exact 0 x.1).1 x.2
          exact ⟨y, Subtype.ext hy⟩
        exact := fun n => match n with
          | 0 => fun x => Subtype.ext_iff.trans (R.exact 1 x)
          | n + 1 => R.exact (n + 2)
        d_β := fun n => match n with
          | 0 => fun x => Subtype.ext (R.d_β 1 x)
          | n + 1 => R.d_β (n + 2)
        ε_β := fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _
        length := N
        subsingleton := fun n hn => match n with
          | 0 => by
            have := R.subsingleton 1 (by omega)
            exact inferInstanceAs (Subsingleton (LinearMap.ker (R.d 0)))
          | n + 1 => R.subsingleton (n + 2) (by omega) }
    have hT : T.euler = 0 := ih PUnit _ T le_rfl
    have h1 : projClass (R.β 1) = projClass e + projClass (R.β 0) :=
      projClass_exact (LinearMap.ker (R.d 0)).subtype (R.d 0) Subtype.val_injective hd
        (LinearMap.exact_subtype_ker_map _) e (R.β 1) (R.β 0) (fun _ => rfl) (R.d_β 0)
    have key : R.euler = -T.euler := by
      rw [R.euler_eq_sum (show R.length ≤ N + 2 by omega),
        T.euler_eq_sum (show T.length ≤ N + 1 from Nat.le_succ N), Finset.sum_range_succ',
        Finset.sum_range_succ', Finset.sum_range_succ' _ N]
      have h2 (n : ℕ) : (-1 : ℤ) ^ (n + 1 + 1) • projClass (R.β (n + 1 + 1)) =
          -((-1 : ℤ) ^ (n + 1) • projClass (T.β (n + 1))) := by
        rw [pow_succ (-1 : ℤ) (n + 1), mul_neg_one, neg_smul]
      rw [Finset.sum_congr rfl fun n _ => h2 n, Finset.sum_neg_distrib]
      change _ + (-1 : ℤ) ^ (0 + 1) • projClass (R.β 1) + (-1 : ℤ) ^ 0 • projClass (R.β 0) =
        -(_ + (-1 : ℤ) ^ 0 • projClass e)
      simp only [h1, zero_add, pow_one, pow_zero, neg_smul, one_smul]
      abel
    rw [key, hT, neg_zero]

section Cone

variable {M'' : Type u} [AddCommGroup M''] [Module (MonoidAlgebra ℤ π) M'']
  {α'' : M'' ≃ₗ[MonoidAlgebra ℤ π] M''} {R' : Resolution α'} {R : Resolution α}
  {i : M' →ₗ[MonoidAlgebra ℤ π] M} {j : M →ₗ[MonoidAlgebra ℤ π] M''}

def cone (F : Hom R' R i) (hi : Function.Injective i) (hj : Function.Surjective j)
    (hij : Function.Exact i j) (hα : ∀ x, α'' (j x) = j (α x)) : Resolution α'' where
  X n := match n with
    | 0 => R.X 0
    | n + 1 => ModuleCat.of _ (R'.X n × R.X (n + 1))
  finite n := match n with
    | 0 => R.finite 0
    | n + 1 => inferInstanceAs (Module.Finite (MonoidAlgebra ℤ π) (R'.X n × R.X (n + 1)))
  projective n := match n with
    | 0 => R.projective 0
    | n + 1 => inferInstanceAs (Module.Projective (MonoidAlgebra ℤ π) (R'.X n × R.X (n + 1)))
  d n := match n with
    | 0 => (F.map 0).coprod (R.d 0)
    | n + 1 => (-(R'.d n) ∘ₗ LinearMap.fst (MonoidAlgebra ℤ π) (R'.X (n + 1)) (R.X (n + 2))).prod
        (F.map (n + 1) ∘ₗ LinearMap.fst (MonoidAlgebra ℤ π) (R'.X (n + 1)) (R.X (n + 2)) +
          R.d (n + 1) ∘ₗ LinearMap.snd (MonoidAlgebra ℤ π) (R'.X (n + 1)) (R.X (n + 2)))
  ε := j ∘ₗ R.ε
  β n := match n with
    | 0 => R.β 0
    | n + 1 => (R'.β n).prodCongr (R.β (n + 1))
  surjective := hj.comp R.surjective
  exact_zero x := by
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := (hij _).1 hx
      obtain ⟨y, hy⟩ := R'.surjective m
      obtain ⟨z, hz⟩ := (R.exact_zero (x - F.map 0 y)).1 (by
        rw [map_sub, F.ε_map, hy, hm, sub_self])
      exact ⟨(y, z), by
        change F.map 0 y + R.d 0 z = x
        rw [hz, add_sub_cancel]⟩
    · rintro ⟨⟨y, z⟩, rfl⟩
      change j (R.ε (F.map 0 y + R.d 0 z)) = 0
      rw [map_add, R.exact_zero.apply_apply_eq_zero, add_zero, F.ε_map, hij.apply_apply_eq_zero]
  exact n := match n with
    | 0 => by
      rintro ⟨y, z⟩
      constructor
      · intro h
        change F.map 0 y + R.d 0 z = 0 at h
        have hy : R'.ε y = 0 := hi <| by
          have := congrArg R.ε h
          rwa [map_add, map_zero, R.exact_zero.apply_apply_eq_zero, add_zero, F.ε_map,
            ← map_zero i] at this
        obtain ⟨y', hy'⟩ := (R'.exact_zero y).1 hy
        obtain ⟨z', hz'⟩ := (R.exact 0 (F.map 1 y' + z)).1 (by
          rw [map_add, F.d_map, hy', h])
        refine ⟨(-y', z'), Prod.ext ?_ ?_⟩
        · change -(R'.d 0 (-y')) = y
          rw [map_neg, neg_neg, hy']
        · change F.map 1 (-y') + R.d 1 z' = z
          rw [hz', map_neg, neg_add_cancel_left]
      · rintro ⟨⟨y', z'⟩, h⟩
        rw [← h]
        change F.map 0 (-(R'.d 0 y')) + R.d 0 (F.map 1 y' + R.d 1 z') = 0
        rw [map_neg, map_add, F.d_map, (R.exact 0).apply_apply_eq_zero, add_zero, neg_add_cancel]
    | n + 1 => by
      rintro ⟨y, z⟩
      constructor
      · intro h
        have h1 : -(R'.d n y) = 0 := congrArg Prod.fst h
        have h2 : F.map (n + 1) y + R.d (n + 1) z = 0 := congrArg Prod.snd h
        obtain ⟨y', hy'⟩ := (R'.exact n y).1 (neg_eq_zero.1 h1)
        obtain ⟨z', hz'⟩ := (R.exact (n + 1) (F.map (n + 2) y' + z)).1 (by
          rw [map_add, F.d_map, hy', h2])
        refine ⟨(-y', z'), Prod.ext ?_ ?_⟩
        · change -(R'.d (n + 1) (-y')) = y
          rw [map_neg, neg_neg, hy']
        · change F.map (n + 2) (-y') + R.d (n + 2) z' = z
          rw [hz', map_neg, neg_add_cancel_left]
      · rintro ⟨⟨y', z'⟩, h⟩
        rw [← h]
        refine Prod.ext ?_ ?_
        · change -(R'.d n (-(R'.d (n + 1) y'))) = 0
          rw [map_neg, neg_neg, (R'.exact n).apply_apply_eq_zero]
        · change F.map (n + 1) (-(R'.d (n + 1) y')) +
              R.d (n + 1) (F.map (n + 2) y' + R.d (n + 2) z') = 0
          rw [map_neg, map_add, F.d_map, (R.exact (n + 1)).apply_apply_eq_zero, add_zero,
            neg_add_cancel]
  d_β n := match n with
    | 0 => fun x => by
      change F.map 0 (R'.β 0 x.1) + R.d 0 (R.β 1 x.2) = R.β 0 (F.map 0 x.1 + R.d 0 x.2)
      rw [map_add, F.β_map, R.d_β]
    | n + 1 => fun x => by
      refine Prod.ext ?_ ?_
      · change -(R'.d n (R'.β (n + 1) x.1)) = R'.β n (-(R'.d n x.1))
        rw [R'.d_β, map_neg]
      · change F.map (n + 1) (R'.β (n + 1) x.1) + R.d (n + 1) (R.β (n + 2) x.2) =
          R.β (n + 1) (F.map (n + 1) x.1 + R.d (n + 1) x.2)
        rw [map_add, F.β_map, R.d_β]
  ε_β x := by
    change j (R.ε (R.β 0 x)) = α'' (j (R.ε x))
    rw [R.ε_β, hα]
  length := max R.length (R'.length + 1)
  subsingleton n hn := by
    cases n with
    | zero => exact R.subsingleton 0 (by omega)
    | succ n =>
      have := R'.subsingleton n (by omega)
      have := R.subsingleton (n + 1) (by omega)
      exact inferInstanceAs (Subsingleton (R'.X n × R.X (n + 1)))

theorem euler_cone (F : Hom R' R i) (hi : Function.Injective i) (hj : Function.Surjective j)
    (hij : Function.Exact i j) (hα : ∀ x, α'' (j x) = j (α x)) :
    (cone F hi hj hij hα).euler = R.euler - R'.euler := by
  let N := max R.length R'.length
  rw [(cone F hi hj hij hα).euler_eq_sum (N := N + 1)
      (show max R.length (R'.length + 1) ≤ N + 1 by omega),
    R.euler_eq_sum (N := N + 1) (by omega), R'.euler_eq_sum (N := N) (by omega),
    Finset.sum_range_succ', Finset.sum_range_succ' _ N]
  have h (n : ℕ) : (-1 : ℤ) ^ (n + 1) • projClass ((cone F hi hj hij hα).β (n + 1)) =
      (-1 : ℤ) ^ (n + 1) • projClass (R.β (n + 1)) - (-1 : ℤ) ^ n • projClass (R'.β n) := by
    rw [show projClass ((cone F hi hj hij hα).β (n + 1)) =
        projClass (R'.β n) + projClass (R.β (n + 1)) from projClass_prod _ _, pow_succ,
      mul_neg_one, neg_smul, neg_smul, smul_add]
    abel
  rw [Finset.sum_congr rfl fun n _ => h n, Finset.sum_sub_distrib]
  change _ - _ + (-1 : ℤ) ^ 0 • projClass (R.β 0) = _
  abel

end Cone

def prod {M₁ : Type u} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ π) M₁]
    {α₁ : M₁ ≃ₗ[MonoidAlgebra ℤ π] M₁} (R : Resolution α) (S : Resolution α₁) :
    Resolution (α.prodCongr α₁) where
  X n := ModuleCat.of _ (R.X n × S.X n)
  finite n := inferInstanceAs (Module.Finite (MonoidAlgebra ℤ π) (R.X n × S.X n))
  projective n := inferInstanceAs (Module.Projective (MonoidAlgebra ℤ π) (R.X n × S.X n))
  d n := (R.d n).prodMap (S.d n)
  ε := R.ε.prodMap S.ε
  β n := (R.β n).prodCongr (S.β n)
  surjective := R.surjective.prodMap S.surjective
  exact_zero x := by
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (R.exact_zero x.1).1 (congrArg Prod.fst h)
      obtain ⟨z, hz⟩ := (S.exact_zero x.2).1 (congrArg Prod.snd h)
      exact ⟨(y, z), Prod.ext hy hz⟩
    · rintro ⟨y, rfl⟩
      exact Prod.ext (R.exact_zero.apply_apply_eq_zero _) (S.exact_zero.apply_apply_eq_zero _)
  exact n x := by
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (R.exact n x.1).1 (congrArg Prod.fst h)
      obtain ⟨z, hz⟩ := (S.exact n x.2).1 (congrArg Prod.snd h)
      exact ⟨(y, z), Prod.ext hy hz⟩
    · rintro ⟨y, rfl⟩
      exact Prod.ext ((R.exact n).apply_apply_eq_zero _) ((S.exact n).apply_apply_eq_zero _)
  d_β n x := Prod.ext (R.d_β n x.1) (S.d_β n x.2)
  ε_β x := Prod.ext (R.ε_β x.1) (S.ε_β x.2)
  length := max R.length S.length
  subsingleton n hn := by
    have := R.subsingleton n (by omega)
    have := S.subsingleton n (by omega)
    exact inferInstanceAs (Subsingleton (R.X n × S.X n))

section Splice

variable {P : Type u} [AddCommGroup P] [Module (MonoidAlgebra ℤ π) P]
  [Module.Finite (MonoidAlgebra ℤ π) P] [Module.Projective (MonoidAlgebra ℤ π) P]
  (ε : P →ₗ[MonoidAlgebra ℤ π] M) (β : P ≃ₗ[MonoidAlgebra ℤ π] P)
  (hε : Function.Surjective ε) (hβ : ∀ x, ε (β x) = α (ε x))

def splice (T : Resolution (kerEquiv ε β α hβ)) : Resolution α where
  X n := match n with
    | 0 => ModuleCat.of _ P
    | n + 1 => T.X n
  finite n := match n with
    | 0 => inferInstanceAs (Module.Finite (MonoidAlgebra ℤ π) P)
    | n + 1 => T.finite n
  projective n := match n with
    | 0 => inferInstanceAs (Module.Projective (MonoidAlgebra ℤ π) P)
    | n + 1 => T.projective n
  d n := match n with
    | 0 => (LinearMap.ker ε).subtype ∘ₗ T.ε
    | n + 1 => T.d n
  ε := ε
  β n := match n with
    | 0 => β
    | n + 1 => T.β n
  surjective := hε
  exact_zero x := by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := T.surjective ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact (T.ε y).2
  exact n := match n with
    | 0 => fun x => (show (T.ε x).1 = 0 ↔ T.ε x = 0 from ZeroMemClass.coe_eq_zero).trans
        (T.exact_zero x)
    | n + 1 => T.exact n
  d_β n := match n with
    | 0 => fun x => congrArg Subtype.val (T.ε_β x)
    | n + 1 => T.d_β n
  ε_β := hβ
  length := T.length + 1
  subsingleton n hn := by
    cases n with
    | zero => omega
    | succ n => exact T.subsingleton n (by omega)

end Splice

variable [IsNoetherianRing (MonoidAlgebra ℤ π)]

def tail (R : Resolution α) : Resolution (kerEquiv R.ε (R.β 0) α R.ε_β) where
  X n := R.X (n + 1)
  finite n := R.finite (n + 1)
  projective n := R.projective (n + 1)
  d n := R.d (n + 1)
  ε := (R.d 0).codRestrict (LinearMap.ker R.ε) fun x => R.exact_zero.apply_apply_eq_zero x
  β n := R.β (n + 1)
  surjective x :=
    have ⟨y, hy⟩ := (R.exact_zero x.1).1 x.2
    ⟨y, Subtype.ext hy⟩
  exact_zero x := Subtype.ext_iff.trans (R.exact 0 x)
  exact n := R.exact (n + 1)
  d_β n := R.d_β (n + 1)
  ε_β x := Subtype.ext (R.d_β 0 x)
  length := R.length - 1
  subsingleton n hn := R.subsingleton (n + 1) (by omega)

end Resolution

variable [IsNoetherianRing (MonoidAlgebra ℤ π)]

theorem exists_resolution_of_hasProjectiveDimensionLT (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M]
      [Module.Finite (MonoidAlgebra ℤ π) M] (α : M ≃ₗ[MonoidAlgebra ℤ π] M),
      HasProjectiveDimensionLT (ModuleCat.of (MonoidAlgebra ℤ π) M) n →
        Nonempty (Resolution α) := by
  have low (M : Type u) [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M]
      [Module.Finite (MonoidAlgebra ℤ π) M] (α : M ≃ₗ[MonoidAlgebra ℤ π] M)
      (h : HasProjectiveDimensionLT (ModuleCat.of (MonoidAlgebra ℤ π) M) 1) :
      Nonempty (Resolution α) := by
    have := projective_iff_hasProjectiveDimensionLT_one.2 h
    have : Module.Projective (MonoidAlgebra ℤ π) M :=
      (IsProjective.iff_projective (R := MonoidAlgebra ℤ π) M).2 this
    exact ⟨Resolution.trivial α⟩
  induction n with
  | zero =>
    intro M _ _ _ α h
    exact low M α (hasProjectiveDimensionLT_of_ge (ModuleCat.of _ M) 0 1 (by omega))
  | succ n ih =>
    intro M _ _ _ α h
    cases n with
    | zero => exact low M α h
    | succ n =>
      obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' (MonoidAlgebra ℤ π) M
      let Q := Fin m → MonoidAlgebra ℤ π
      obtain ⟨a, ha⟩ := Module.projective_lifting_property g (α.toLinearMap ∘ₗ g) hg
      obtain ⟨b, hb⟩ := Module.projective_lifting_property g (α.symm.toLinearMap ∘ₗ g) hg
      have ha' (x : Q) : g (a x) = α (g x) := LinearMap.congr_fun ha x
      have hb' (x : Q) : g (b x) = α.symm (g x) := LinearMap.congr_fun hb x
      let w : (Q × Q) ≃ₗ[MonoidAlgebra ℤ π] (Q × Q) :=
        (LinearEquiv.prodComm (MonoidAlgebra ℤ π) Q Q).trans
          ((LinearEquiv.neg (MonoidAlgebra ℤ π)).prodCongr (LinearEquiv.refl _ Q))
      let low' : (Q × Q) ≃ₗ[MonoidAlgebra ℤ π] (Q × Q) :=
        (LinearEquiv.prodComm (MonoidAlgebra ℤ π) Q Q).trans
          ((shear (-b)).trans (LinearEquiv.prodComm (MonoidAlgebra ℤ π) Q Q))
      let β : (Q × Q) ≃ₗ[MonoidAlgebra ℤ π] (Q × Q) :=
        w.trans ((shear a).trans (low'.trans (shear a)))
      let ε := g ∘ₗ LinearMap.fst (MonoidAlgebra ℤ π) Q Q
      have hε : Function.Surjective ε := hg.comp Prod.fst_surjective
      have hβ (x : Q × Q) : ε (β x) = α (ε x) := by
        change g ((-x.2 + a x.1) + a (x.1 + (-b) (-x.2 + a x.1))) = α (g x.1)
        simp only [LinearMap.neg_apply, map_add, map_neg, ha', hb', α.apply_symm_apply,
          α.symm_apply_apply]
        abel
      have hS := ε.shortExact_shortComplexKer hε
      have : Projective ε.shortComplexKer.X₂ :=
        (IsProjective.iff_projective (R := MonoidAlgebra ℤ π) (Q × Q)).1 inferInstance
      have hK : HasProjectiveDimensionLT
          (ModuleCat.of (MonoidAlgebra ℤ π) (LinearMap.ker ε)) (n + 1) :=
        (hS.hasProjectiveDimensionLT_X₃_iff n this).1 h
      obtain ⟨T⟩ := ih (LinearMap.ker ε) (kerEquiv ε β α hβ) hK
      exact ⟨Resolution.splice ε β hε hβ T⟩

variable (hpd : ∀ (M : Type u) [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M]
  [Module.Finite (MonoidAlgebra ℤ π) M],
    ∃ n, HasProjectiveDimensionLT (ModuleCat.of (MonoidAlgebra ℤ π) M) n)

include hpd

theorem exists_resolution {M : Type u} [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M]
    [Module.Finite (MonoidAlgebra ℤ π) M] (α : M ≃ₗ[MonoidAlgebra ℤ π] M) :
    Nonempty (Resolution α) :=
  have ⟨n, hn⟩ := hpd M
  exists_resolution_of_hasProjectiveDimensionLT n M α hn

theorem exists_lift {M : Type u} [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M]
    {α : M ≃ₗ[MonoidAlgebra ℤ π] M} (R : Resolution α) {M' : Type u} [AddCommGroup M']
    [Module (MonoidAlgebra ℤ π) M'] [Module.Finite (MonoidAlgebra ℤ π) M']
    {α' : M' ≃ₗ[MonoidAlgebra ℤ π] M'} (f : M' →ₗ[MonoidAlgebra ℤ π] M)
    (hf : ∀ x, f (α' x) = α (f x)) :
    ∃ R' : Resolution α', Nonempty (Resolution.Hom R' R f) := by
  suffices ∀ N, ∀ (M : Type u) [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M]
      (α : M ≃ₗ[MonoidAlgebra ℤ π] M) (R : Resolution α), R.length ≤ N →
      ∀ (M' : Type u) [AddCommGroup M'] [Module (MonoidAlgebra ℤ π) M']
        [Module.Finite (MonoidAlgebra ℤ π) M'] (α' : M' ≃ₗ[MonoidAlgebra ℤ π] M')
        (f : M' →ₗ[MonoidAlgebra ℤ π] M), (∀ x, f (α' x) = α (f x)) →
          ∃ R' : Resolution α', Nonempty (Resolution.Hom R' R f) from
    this R.length M α R le_rfl M' α' f hf
  intro N
  induction N with
  | zero =>
    intro M _ _ α R hR M' _ _ _ α' f _
    have := R.subsingleton 0 hR
    have : Subsingleton M := R.surjective.subsingleton
    obtain ⟨R'⟩ := exists_resolution hpd α'
    exact ⟨R', ⟨{
      map := fun _ => 0
      d_map := fun _ _ => map_zero _
      ε_map := fun _ => Subsingleton.elim _ _
      β_map := fun n _ => map_zero (R.β n) }⟩⟩
  | succ N ih =>
    intro M _ _ α R hR M' _ _ _ α' f hf
    let φ := R.ε.coprod (-f)
    have hφ (x : R.X 0 × M') : φ (((R.β 0).prodCongr α') x) = α (φ x) := by
      change R.ε (R.β 0 x.1) + -(f (α' x.2)) = α (R.ε x.1 + -(f x.2))
      rw [R.ε_β, hf, map_add, map_neg]
    obtain ⟨S⟩ := exists_resolution hpd (kerEquiv φ ((R.β 0).prodCongr α') α hφ)
    let ε' : S.X 0 →ₗ[MonoidAlgebra ℤ π] M' :=
      LinearMap.snd (MonoidAlgebra ℤ π) (R.X 0) M' ∘ₗ (LinearMap.ker φ).subtype ∘ₗ S.ε
    let f0 : S.X 0 →ₗ[MonoidAlgebra ℤ π] R.X 0 :=
      LinearMap.fst (MonoidAlgebra ℤ π) (R.X 0) M' ∘ₗ (LinearMap.ker φ).subtype ∘ₗ S.ε
    have hsq (x : S.X 0) : R.ε (f0 x) = f (ε' x) := by
      have h : R.ε (f0 x) + -(f (ε' x)) = 0 := (S.ε x).2
      rwa [← sub_eq_add_neg, sub_eq_zero] at h
    have hε' : Function.Surjective ε' := fun m => by
      obtain ⟨x, hx⟩ := R.surjective (f m)
      have : (x, m) ∈ LinearMap.ker φ := by
        change R.ε x + -(f m) = 0
        rw [hx, add_neg_cancel]
      obtain ⟨y, hy⟩ := S.surjective ⟨_, this⟩
      exact ⟨y, congrArg (fun z : LinearMap.ker φ => z.1.2) hy⟩
    have hβ' (x : S.X 0) : ε' (S.β 0 x) = α' (ε' x) :=
      congrArg (fun z : LinearMap.ker φ => z.1.2) (S.ε_β x)
    have hβ0 (x : S.X 0) : R.β 0 (f0 x) = f0 (S.β 0 x) :=
      (congrArg (fun z : LinearMap.ker φ => z.1.1) (S.ε_β x)).symm
    let fK : LinearMap.ker ε' →ₗ[MonoidAlgebra ℤ π] LinearMap.ker R.ε :=
      (f0 ∘ₗ (LinearMap.ker ε').subtype).codRestrict _ fun x => by
        change R.ε (f0 x.1) = 0
        rw [hsq, LinearMap.mem_ker.1 x.2, map_zero]
    obtain ⟨T, ⟨G⟩⟩ := ih (LinearMap.ker R.ε) _ R.tail
      (show R.length - 1 ≤ N by omega) (LinearMap.ker ε') (kerEquiv ε' (S.β 0) α' hβ') fK
      (fun x => Subtype.ext (hβ0 x.1).symm)
    exact ⟨Resolution.splice ε' (S.β 0) hε' hβ' T, ⟨{
      map := fun n => match n with
        | 0 => f0
        | n + 1 => G.map n
      d_map := fun n => match n with
        | 0 => fun x => congrArg Subtype.val (G.ε_map x)
        | n + 1 => G.d_map n
      ε_map := hsq
      β_map := fun n => match n with
        | 0 => hβ0
        | n + 1 => G.β_map n }⟩⟩

theorem euler_eq_of_resolution {M : Type u} [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M]
    [Module.Finite (MonoidAlgebra ℤ π) M] {α : M ≃ₗ[MonoidAlgebra ℤ π] M}
    (R S : Resolution α) : R.euler = S.euler := by
  obtain ⟨T, ⟨G⟩⟩ := exists_lift hpd (R.prod S) (α' := α) (LinearMap.id.prod LinearMap.id)
    (fun _ => rfl)
  have key (U : Resolution α) (F : Resolution.Hom T U LinearMap.id) : U.euler = T.euler := by
    have h := Resolution.euler_cone F (j := (0 : M →ₗ[MonoidAlgebra ℤ π] PUnit.{u + 1}))
      (α'' := LinearEquiv.refl _ PUnit.{u + 1}) Function.injective_id
      (fun _ => ⟨0, Subsingleton.elim _ _⟩)
      (fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => Subsingleton.elim _ _⟩)
      (fun _ => Subsingleton.elim _ _)
    rw [Resolution.euler_eq_zero] at h
    exact sub_eq_zero.1 h.symm
  rw [key R {
      map := fun n => LinearMap.fst _ _ _ ∘ₗ G.map n
      d_map := fun n x => congrArg Prod.fst (G.d_map n x)
      ε_map := fun x => congrArg Prod.fst (G.ε_map x)
      β_map := fun n x => congrArg Prod.fst (G.β_map n x) },
    key S {
      map := fun n => LinearMap.snd _ _ _ ∘ₗ G.map n
      d_map := fun n x => congrArg Prod.snd (G.d_map n x)
      ε_map := fun x => congrArg Prod.snd (G.ε_map x)
      β_map := fun n x => congrArg Prod.snd (G.β_map n x) }]

def resolutionClass {M : Type u} [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M]
    [Module.Finite (MonoidAlgebra ℤ π) M] (α : M ≃ₗ[MonoidAlgebra ℤ π] M) : WhiteheadGroup π :=
  (Classical.choice (exists_resolution hpd α)).euler

theorem resolutionClass_eq {M : Type u} [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M]
    [Module.Finite (MonoidAlgebra ℤ π) M] {α : M ≃ₗ[MonoidAlgebra ℤ π] M} (R : Resolution α) :
    resolutionClass hpd α = R.euler :=
  euler_eq_of_resolution hpd _ R

theorem resolutionClass_refl (M : Type u) [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M]
    [Module.Finite (MonoidAlgebra ℤ π) M] :
    resolutionClass hpd (LinearEquiv.refl (MonoidAlgebra ℤ π) M) = 0 := by
  obtain ⟨R⟩ := exists_resolution hpd (LinearEquiv.refl (MonoidAlgebra ℤ π) M)
  rw [resolutionClass_eq hpd R.reset, R.euler_reset]

theorem resolutionClass_exact {M' M M'' : Type u} [AddCommGroup M']
    [Module (MonoidAlgebra ℤ π) M'] [Module.Finite (MonoidAlgebra ℤ π) M'] [AddCommGroup M]
    [Module (MonoidAlgebra ℤ π) M] [Module.Finite (MonoidAlgebra ℤ π) M] [AddCommGroup M'']
    [Module (MonoidAlgebra ℤ π) M''] [Module.Finite (MonoidAlgebra ℤ π) M'']
    (i : M' →ₗ[MonoidAlgebra ℤ π] M) (j : M →ₗ[MonoidAlgebra ℤ π] M'')
    (hi : Function.Injective i) (hj : Function.Surjective j) (hij : Function.Exact i j)
    (α' : M' ≃ₗ[MonoidAlgebra ℤ π] M') (α : M ≃ₗ[MonoidAlgebra ℤ π] M)
    (α'' : M'' ≃ₗ[MonoidAlgebra ℤ π] M'') (hi' : ∀ x, i (α' x) = α (i x))
    (hj' : ∀ x, α'' (j x) = j (α x)) :
    resolutionClass hpd α = resolutionClass hpd α' + resolutionClass hpd α'' := by
  obtain ⟨R⟩ := exists_resolution hpd α
  obtain ⟨R', ⟨F⟩⟩ := exists_lift hpd R i hi'
  rw [resolutionClass_eq hpd R, resolutionClass_eq hpd R',
    resolutionClass_eq hpd (Resolution.cone F hi hj hij hj'), Resolution.euler_cone]
  abel

theorem projClass_eq_zero_of_isNilpotent {F : Type u} [AddCommGroup F]
    [Module (MonoidAlgebra ℤ π) F] [Module.Finite (MonoidAlgebra ℤ π) F]
    [Module.Projective (MonoidAlgebra ℤ π) F] (α : F ≃ₗ[MonoidAlgebra ℤ π] F)
    (h : IsNilpotent (α.toLinearMap - 1)) : projClass α = 0 := by
  obtain ⟨m, hm⟩ := h
  set β : Module.End (MonoidAlgebra ℤ π) F := α.toLinearMap - 1 with hβ
  have hαβ (x : F) : α x = β x + x := by
    rw [hβ]
    change α x = α x - x + x
    rw [sub_add_cancel]
  have comm (k : ℕ) (x : F) : α ((β ^ k) x) = (β ^ k) (α x) := by
    have hc : Commute α.toLinearMap (β ^ k) := by
      refine Commute.pow_right ?_ k
      rw [show α.toLinearMap = β + 1 by rw [hβ, sub_add_cancel]]
      exact (Commute.refl β).add_left (Commute.one_left β)
    exact LinearMap.congr_fun hc x
  let V (i : ℕ) : Submodule (MonoidAlgebra ℤ π) F := LinearMap.range (β ^ (m - i))
  have hV (i : ℕ) : (V i).map α.toLinearMap = V i := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨α x, (comm _ x).symm⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨(β ^ (m - i)) (α.symm x), ⟨_, rfl⟩, ?_⟩
      change α ((β ^ (m - i)) (α.symm x)) = (β ^ (m - i)) x
      rw [comm, α.apply_symm_apply]
  let αV (i : ℕ) : V i ≃ₗ[MonoidAlgebra ℤ π] V i :=
    (α.submoduleMap (V i)).trans (LinearEquiv.ofEq _ _ (hV i))
  have main (i : ℕ) (hi : i ≤ m) : resolutionClass hpd (αV i) = 0 := by
    induction i with
    | zero =>
      have : Subsingleton (V 0) := by
        refine ⟨fun x y => Subtype.ext ?_⟩
        have hz (z : V 0) : z.1 = 0 := by
          obtain ⟨w, hw⟩ := z.2
          rw [← hw, Nat.sub_zero, hm, LinearMap.zero_apply]
        rw [hz x, hz y]
      rw [show αV 0 = LinearEquiv.refl _ _ from LinearEquiv.ext fun x => Subsingleton.elim _ _,
        resolutionClass_refl]
    | succ i ih =>
      have hle : V i ≤ V (i + 1) := by
        rintro _ ⟨x, rfl⟩
        refine ⟨β x, ?_⟩
        rw [← Module.End.mul_apply, ← pow_succ, show m - (i + 1) + 1 = m - i by omega]
      let ι := Submodule.inclusion hle
      let q := (LinearMap.range ι).mkQ
      have hq : ∀ x, q (αV (i + 1) x) = LinearEquiv.refl (MonoidAlgebra ℤ π) _ (q x) := by
        intro x
        refine (Submodule.Quotient.eq _).2 ?_
        obtain ⟨y, hy⟩ := x.2
        have : β x.1 ∈ V i := by
          refine ⟨y, ?_⟩
          rw [← hy, ← Module.End.mul_apply, ← pow_succ',
            show m - (i + 1) + 1 = m - i by omega]
        refine ⟨⟨β x.1, this⟩, Subtype.ext ?_⟩
        change β x.1 = α x.1 - x.1
        rw [hαβ, add_sub_cancel_right]
      rw [resolutionClass_exact hpd ι q (Submodule.inclusion_injective hle)
        (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range ι) (αV i) (αV (i + 1))
        (LinearEquiv.refl _ _) (fun _ => rfl) (fun x => (hq x).symm), ih (by omega),
        resolutionClass_refl, add_zero]
  have htop : V m = ⊤ := by
    change LinearMap.range (β ^ (m - m)) = ⊤
    rw [Nat.sub_self, pow_zero, Module.End.one_eq_id, LinearMap.range_id]
  let e : V m ≃ₗ[MonoidAlgebra ℤ π] F :=
    (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  obtain ⟨R⟩ := exists_resolution hpd (αV m)
  have h1 : resolutionClass hpd α = resolutionClass hpd (αV m) := by
    rw [resolutionClass_eq hpd (R.congr e (α' := α) fun _ => rfl), resolutionClass_eq hpd R]
    rfl
  rw [← Resolution.euler_trivial α, ← resolutionClass_eq hpd (Resolution.trivial α), h1,
    main m le_rfl]

theorem mk_eq_zero_of_isNilpotent {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π))
    (h : IsNilpotent (A.val - 1)) : mk A = 0 := by
  let α : (Fin n → MonoidAlgebra ℤ π) ≃ₗ[MonoidAlgebra ℤ π] (Fin n → MonoidAlgebra ℤ π) :=
    LinearMap.GeneralLinearGroup.generalLinearEquiv _ _ (Matrix.GeneralLinearGroup.toLin A)
  have hα (x : Fin n → MonoidAlgebra ℤ π) : α x = A.val.mulVec x := rfl
  rw [← freeClass_toLin A α hα, ← projClass_free]
  refine projClass_eq_zero_of_isNilpotent hpd α ?_
  have : α.toLinearMap - 1 = Matrix.toLinAlgEquiv' (R := MonoidAlgebra ℤ π) (A.val - 1) := by
    rw [map_sub, map_one]
    rfl
  rw [this]
  exact h.map _

end WhiteheadGroup

end Novikov
