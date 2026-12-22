module

public import Novikov.WallSurgery.Odd.Sections
public import Novikov.SerreClass.PathFibration

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Topology.HomotopyGroup
open scoped unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.Serre Novikov.Fibering.Whitehead
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass)

universe u v

section Obstruction

variable {A B B' : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace B']

variable (ι : C(A, B')) (g : C(B', B)) (f : C(A, B)) (hg : ∀ a, g (ι a) = f a) (e₀ : B)

abbrev HFibre {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    (e₀ : B) : Type u :=
  {a : MappingPathSpace f // pathEnd f a = e₀}

abbrev HTotal {A B' : Type u} [TopologicalSpace A] [TopologicalSpace B'] (ι : C(A, B')) {X : Type*}
    [TopologicalSpace X] (τ : C(X, B')) :=
  {q : X × MappingPathSpace ι // pathEnd ι q.2 = τ q.1}

variable {X : Type*} [TopologicalSpace X]

def pathMap (τ : C(X, B')) : C(HTotal ι τ × I, B) :=
  ⟨fun y => g (y.1.1.2.1.2 y.2), by
    have h : Continuous fun y : HTotal ι τ × I => y.1.1.2.1.2 y.2 :=
      continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).prodMk
          continuous_snd)
    exact g.continuous.comp h⟩

def sectionMap (τ : C(X, B')) (p : C(X × I, B)) : C(HTotal ι τ × I, B) :=
  p.comp ⟨fun y => (y.1.1.1, y.2), ((continuous_fst.comp
    (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩

theorem joinPaths (τ : C(X, B')) (p : C(X × I, B)) (h0 : ∀ x, p (x, 0) = g (τ x)) :
    ∀ z : HTotal ι τ, pathMap ι g τ (z, 1) = sectionMap ι τ p (z, 0) := fun z =>
  (congrArg g z.2).trans (h0 z.1.1).symm

def fibrePaths (τ : C(X, B')) (p : C(X × I, B)) (h0 : ∀ x, p (x, 0) = g (τ x)) :
    C(HTotal ι τ, C(I, B)) :=
  (glue (pathMap ι g τ) (sectionMap ι τ p) (joinPaths ι g τ p h0)).curry

include hg in
theorem fibrePaths_zero (τ : C(X, B')) (p : C(X × I, B)) (h0 : ∀ x, p (x, 0) = g (τ x))
    (z : HTotal ι τ) : fibrePaths ι g τ p h0 z 0 = f z.1.2.1.1 :=
  (glue_zero (h := joinPaths ι g τ p h0) z).trans ((congrArg g z.1.2.2).trans (hg _))

theorem fibrePaths_one (τ : C(X, B')) (p : C(X × I, B)) (h0 : ∀ x, p (x, 0) = g (τ x))
    (h1 : ∀ x, p (x, 1) = e₀) (z : HTotal ι τ) : fibrePaths ι g τ p h0 z 1 = e₀ :=
  (glue_one (h := joinPaths ι g τ p h0) z).trans (h1 _)

def toFibre (τ : C(X, B')) (p : C(X × I, B)) (h0 : ∀ x, p (x, 0) = g (τ x))
    (h1 : ∀ x, p (x, 1) = e₀) : C(HTotal ι τ, HFibre f e₀) :=
  ⟨fun z => ⟨⟨(z.1.2.1.1, fibrePaths ι g τ p h0 z), fibrePaths_zero ι g f hg τ p h0 z⟩,
      fibrePaths_one ι g e₀ τ p h0 h1 z⟩,
    (((continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp
      continuous_subtype_val))).prodMk (fibrePaths ι g τ p h0).continuous).subtype_mk _).subtype_mk
        _⟩

variable {ι} {m : ℕ} (S : Compression ι m)

def totalSimplex (τ : C(X, B')) {n : ℕ} (hn : n ≤ m) (s : C(Simplex n, X)) :
    C(Simplex n, HTotal ι τ) :=
  ⟨fun x => ⟨(s x, S.lift n (τ.comp s) x), S.ends n hn (τ.comp s) x⟩,
    (s.continuous.prodMk (S.lift n (τ.comp s)).continuous).subtype_mk _⟩

def totalChain (τ : C(X, B')) {n : ℕ} (hn : n ≤ m) :
    Chains ℤ X n →ₗ[ℤ] Chains ℤ (HTotal ι τ) n :=
  linearExtend fun s => generator (totalSimplex S τ hn s)

theorem totalChain_boundary (τ : C(X, B')) {n : ℕ} (hn : n + 1 ≤ m) (c : Chains ℤ X (n + 1)) :
    boundary ℤ n (totalChain S τ hn c) =
      totalChain S τ (Nat.le_of_succ_le hn) (boundary ℤ n c) := by
  refine LinearMap.congr_fun (show (boundary ℤ n).comp (totalChain S τ hn) =
    (totalChain S τ (Nat.le_of_succ_le hn)).comp (boundary ℤ n) from hom_ext fun s => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, totalChain, totalChain,
    linearExtend_generator, boundary_generator, boundary_generator, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, linearExtend_generator]
  refine congrArg (fun t => (-1 : ℤ) ^ i.val • generator t) (ContinuousMap.ext fun x => ?_)
  have h := DFunLike.congr_fun (S.face n hn (τ.comp s) i) x
  exact Subtype.ext (Prod.ext rfl h)

variable {g f e₀}

def fibreChain (τ : C(X, B')) (p : C(X × I, B)) (h0 : ∀ x, p (x, 0) = g (τ x))
    (h1 : ∀ x, p (x, 1) = e₀) {n : ℕ} (hn : n ≤ m) :
    Chains ℤ X n →ₗ[ℤ] Chains ℤ (HFibre f e₀) n :=
  (push ℤ (toFibre ι g f hg e₀ τ p h0 h1) n).comp (totalChain S τ hn)

theorem fibreChain_cycle (τ : C(X, B')) (p : C(X × I, B)) (h0 : ∀ x, p (x, 0) = g (τ x))
    (h1 : ∀ x, p (x, 1) = e₀) {n : ℕ} (hn : n + 1 ≤ m) (c : Chains ℤ X (n + 1 + 1))
    (c' : Chains ℤ X (n + 1)) (hc : boundary ℤ (n + 1) c = c') :
    fibreChain hg S τ p h0 h1 hn c' ∈ (singularComplex ℤ (HFibre f e₀)).cycles (n + 1) := by
  refine ((singularComplex ℤ (HFibre f e₀)).mem_cycles_succ n _).2 ?_
  change boundary ℤ n (push ℤ (toFibre ι g f hg e₀ τ p h0 h1) (n + 1) (totalChain S τ hn c')) = 0
  rw [← push_boundary, totalChain_boundary]
  have h : boundary ℤ n c' = 0 := hc ▸ (singularComplex ℤ X).d_sq n c
  rw [h, map_zero, map_zero]

def fibreClass {k : ℕ} (τ : C(X, B')) (p : C(X × I, B)) (h0 : ∀ x, p (x, 0) = g (τ x))
    (h1 : ∀ x, p (x, 1) = e₀) (hn : k + 1 ≤ m) :
    Chains ℤ X (k + 1 + 1) →ₗ[ℤ] Homology ℤ (HFibre f e₀) (k + 1) :=
  ((singularComplex ℤ (HFibre f e₀)).quotientMap (k + 1)).comp
    (LinearMap.codRestrict _ ((fibreChain hg S τ p h0 h1 hn).comp (boundary ℤ (k + 1)))
      fun c => fibreChain_cycle hg S τ p h0 h1 hn c _ rfl)

theorem fibreClass_eq {k : ℕ} (τ : C(X, B')) (p : C(X × I, B)) (h0 : ∀ x, p (x, 0) = g (τ x))
    (h1 : ∀ x, p (x, 1) = e₀) (hn : k + 1 ≤ m) (c : Chains ℤ X (k + 1 + 1)) :
    fibreClass hg S τ p h0 h1 hn c = (singularComplex ℤ (HFibre f e₀)).cycleClass
      (fibreChain hg S τ p h0 h1 hn (boundary ℤ (k + 1) c))
      (fibreChain_cycle hg S τ p h0 h1 hn c _ rfl) := rfl

theorem fibreChain_comp {Z : Type*} [TopologicalSpace Z] (τ : C(X, B')) (p : C(X × I, B))
    (h0 : ∀ x, p (x, 0) = g (τ x)) (h1 : ∀ x, p (x, 1) = e₀) (t : C(Z, X)) {n : ℕ} (hn : n ≤ m)
    (c : Chains ℤ Z n) :
    fibreChain hg S (τ.comp t) (p.comp (t.prodMap (ContinuousMap.id I))) (fun x => h0 (t x))
        (fun x => h1 (t x)) hn c = fibreChain hg S τ p h0 h1 hn (push ℤ t n c) := by
  refine LinearMap.congr_fun (show fibreChain hg S (τ.comp t)
      (p.comp (t.prodMap (ContinuousMap.id I))) (fun x => h0 (t x)) (fun x => h1 (t x)) hn =
    (fibreChain hg S τ p h0 h1 hn).comp (push ℤ t n) from hom_ext fun s => ?_) c
  simp only [fibreChain, totalChain, LinearMap.comp_apply, linearExtend_generator, push_generator]
  exact congrArg generator (ContinuousMap.ext fun x => rfl)

theorem fibreChain_of_base {s₀ : C(X, A)} (p : C(X × I, B))
    (h0 : ∀ x, p (x, 0) = g (ι.comp s₀ x)) (h1 : ∀ x, p (x, 1) = e₀) (Q : C(X, HFibre f e₀))
    (hQ : ∀ z : HTotal ι (ι.comp s₀), z.1.2 = pathSection ι (s₀ z.1.1) →
      toFibre ι g f hg e₀ (ι.comp s₀) p h0 h1 z = Q z.1.1) {n : ℕ} (hn : n ≤ m)
    (c : Chains ℤ X n) : fibreChain hg S (ι.comp s₀) p h0 h1 hn c = push ℤ Q n c := by
  refine LinearMap.congr_fun (show fibreChain hg S (ι.comp s₀) p h0 h1 hn = push ℤ Q n from
    hom_ext fun s => ?_) c
  simp only [fibreChain, totalChain, LinearMap.comp_apply, linearExtend_generator, push_generator]
  refine congrArg generator (ContinuousMap.ext fun x => ?_)
  refine hQ _ ?_
  change S.lift n ((ι.comp s₀).comp s) x = pathSection ι (s₀ (s x))
  rw [ContinuousMap.comp_assoc, S.base n hn]
  rfl

theorem fibreClass_independent [SimplyConnectedSpace B] {k n : ℕ} (τ : C(Simplex n, B'))
    (p p' : C(Simplex n × I, B)) (h0 : ∀ x, p (x, 0) = g (τ x)) (h1 : ∀ x, p (x, 1) = e₀)
    (h0' : ∀ x, p' (x, 0) = g (τ x)) (h1' : ∀ x, p' (x, 1) = e₀) (hn : k + 1 ≤ m)
    (c : Chains ℤ (Simplex n) (k + 1 + 1)) :
    fibreClass hg S τ p h0 h1 hn c = fibreClass hg S τ p' h0' h1' hn c := by
  obtain ⟨H⟩ := homotopicRel_sections (g.comp τ) e₀ p p' h0 h1 h0' h1'
  have hH0 : ∀ (s : I) (x : Simplex n), H (s, (x, 0)) = g (τ x) := fun s x =>
    (H.eq_fst s (show ((x, (0 : I)) : Simplex n × I) ∈ univ ×ˢ ({0, 1} : Set I) from
      ⟨mem_univ _, Or.inl rfl⟩)).trans (h0 x)
  have hH1 : ∀ (s : I) (x : Simplex n), H (s, (x, 1)) = e₀ := fun s x =>
    (H.eq_fst s (show ((x, (1 : I)) : Simplex n × I) ∈ univ ×ˢ ({0, 1} : Set I) from
      ⟨mem_univ _, Or.inr rfl⟩)).trans (h1 x)
  have homotopic : (toFibre ι g f hg e₀ τ p h0 h1).Homotopic
      (toFibre ι g f hg e₀ τ p' h0' h1') := by
    let a : C((I × HTotal ι τ) × I, B) := (pathMap ι g τ).comp
      ((⟨Prod.snd, continuous_snd⟩ : C(I × HTotal ι τ, HTotal ι τ)).prodMap (ContinuousMap.id I))
    let b : C((I × HTotal ι τ) × I, B) := H.toHomotopy.toContinuousMap.comp
      ⟨fun y => (y.1.1, (y.1.2.1.1, y.2)), (continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst))).prodMk continuous_snd)⟩
    have hab : ∀ y, a (y, 1) = b (y, 0) := fun y =>
      (congrArg g y.2.2).trans (hH0 y.1 _).symm
    let G := (glue a b hab).curry
    have base : ∀ y, G y 0 = f y.2.1.2.1.1 := fun y => by
      change glue a b hab (y, 0) = _
      rw [glue_zero]
      change g (y.2.1.2.1.2 0) = f y.2.1.2.1.1
      rw [y.2.1.2.2, hg]
    have last : ∀ y, G y 1 = e₀ := fun y => by
      change glue a b hab (y, 1) = _
      rw [glue_one]
      exact hH1 _ _
    refine ⟨⟨⟨fun y => ⟨⟨(y.2.1.2.1.1, G y), base y⟩, last y⟩,
      (((continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_snd)))).prodMk G.continuous).subtype_mk _).subtype_mk
          _⟩, fun z => ?_, fun z => ?_⟩⟩
    · refine Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_)))
      change glue a b hab ((0, z), t) =
        glue (pathMap ι g τ) (sectionMap ι τ p) (joinPaths ι g τ p h0) (z, t)
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [glue_of_le _ t ht, glue_of_le _ t ht]
        rfl
      · rw [glue_of_lt _ t ht, glue_of_lt _ t ht]
        exact H.apply_zero _
    · refine Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_)))
      change glue a b hab ((1, z), t) =
        glue (pathMap ι g τ) (sectionMap ι τ p') (joinPaths ι g τ p' h0') (z, t)
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [glue_of_le _ t ht, glue_of_le _ t ht]
        rfl
      · rw [glue_of_lt _ t ht, glue_of_lt _ t ht]
        exact H.apply_one _
  have cyc : totalChain S τ hn (boundary ℤ (k + 1) c) ∈
      (singularComplex ℤ (HTotal ι τ)).cycles (k + 1) := by
    refine ((singularComplex ℤ (HTotal ι τ)).mem_cycles_succ k _).2 ?_
    change boundary ℤ k (totalChain S τ hn (boundary ℤ (k + 1) c)) = 0
    rw [totalChain_boundary]
    have h : boundary ℤ k (boundary ℤ (k + 1) c) = 0 := (singularComplex ℤ (Simplex n)).d_sq k c
    rw [h, map_zero]
  have key : ∀ (q : C(Simplex n × I, B)) (q0 : ∀ x, q (x, 0) = g (τ x))
      (q1 : ∀ x, q (x, 1) = e₀), fibreClass hg S τ q q0 q1 hn c =
        Homology.map ℤ (toFibre ι g f hg e₀ τ q q0 q1) (k + 1)
          ((singularComplex ℤ (HTotal ι τ)).cycleClass _ cyc) := fun q q0 q1 =>
    ((inducedMap ℤ (toFibre ι g f hg e₀ τ q q0 q1)).homologyMap_cycleClass cyc).symm
  rw [key p h0 h1, key p' h0' h1', Homology.map_eq_of_homotopic ℤ homotopic]

end Obstruction

end Novikov.WallSurgery.Odd
