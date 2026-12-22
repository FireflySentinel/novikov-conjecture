module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

noncomputable section

open CategoryTheory

namespace Novikov.Serre

variable {R : Type} [CommRing R]

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev Cube (X : Type u) [TopologicalSpace X] (n : ℕ) := C(Fin n → unitInterval, X)

def endPoint : Bool → unitInterval
  | false => 0
  | true => 1

def faceInclusion {n : ℕ} (i : Fin (n + 1)) (ε : Bool) :
    C(Fin n → unitInterval, Fin (n + 1) → unitInterval) :=
  ⟨fun x => Fin.insertNth (α := fun _ => unitInterval) i (endPoint ε) x,
    continuous_const.finInsertNth i continuous_id⟩

def initMap (n : ℕ) : C(Fin (n + 1) → unitInterval, Fin n → unitInterval) :=
  ⟨fun x => Fin.init x, continuous_pi fun i => continuous_apply i.castSucc⟩

def face {n : ℕ} (i : Fin (n + 1)) (ε : Bool) (u : Cube X (n + 1)) : Cube X n :=
  u.comp (faceInclusion i ε)

def degen {n : ℕ} (v : Cube X n) : Cube X (n + 1) :=
  v.comp (initMap n)

theorem faceInclusion_apply {n : ℕ} (i : Fin (n + 1)) (ε : Bool) (x : Fin n → unitInterval) :
    faceInclusion i ε x = Fin.insertNth (α := fun _ => unitInterval) i (endPoint ε) x :=
  rfl

theorem faceInclusion_comm {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) (ε η : Bool)
    (x : Fin n → unitInterval) :
    faceInclusion j.succ η (faceInclusion i ε x) =
      faceInclusion i.castSucc ε (faceInclusion j η x) := by
  funext k
  simp only [faceInclusion_apply]
  induction k using Fin.succAboveCases i.castSucc with
  | x =>
    rw [Fin.insertNth_apply_same, ← Fin.succAbove_of_castSucc_lt j.succ i
      (Fin.castSucc_lt_succ_iff.mpr h), Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_same]
  | p k =>
    rw [Fin.insertNth_apply_succAbove]
    induction k using Fin.succAboveCases j with
    | x =>
      rw [Fin.insertNth_apply_same, Fin.succAbove_of_le_castSucc i.castSucc j
        (Fin.castSucc_le_castSucc_iff.mpr h), Fin.insertNth_apply_same]
    | p k =>
      rw [Fin.insertNth_apply_succAbove, ← Fin.succAbove_succAbove_succAbove_predAbove,
        Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr h),
        Fin.predAbove_of_le_castSucc j i.castSucc (Fin.castSucc_le_castSucc_iff.mpr h),
        Fin.castPred_castSucc, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

theorem face_face {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) (ε η : Bool) (u : Cube X (n + 2)) :
    face i ε (face j.succ η u) = face j η (face i.castSucc ε u) :=
  ContinuousMap.ext fun x => congrArg u (faceInclusion_comm h ε η x)

theorem face_last_degen {n : ℕ} (ε : Bool) (v : Cube X n) :
    face (Fin.last n) ε (degen v) = v := by
  refine ContinuousMap.ext fun x => congrArg v ?_
  change Fin.init (faceInclusion (Fin.last n) ε x) = x
  rw [faceInclusion_apply, Fin.insertNth_last', Fin.init_snoc]

theorem face_castSucc_degen {n : ℕ} (i : Fin (n + 1)) (ε : Bool) (v : Cube X (n + 1)) :
    face i.castSucc ε (degen v) = degen (face i ε v) := by
  refine ContinuousMap.ext fun x => congrArg v ?_
  change Fin.init (faceInclusion i.castSucc ε x) = faceInclusion i ε (Fin.init x)
  funext k
  simp only [Fin.init, faceInclusion_apply]
  induction k using Fin.succAboveCases i with
  | x => rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  | p k =>
    rw [Fin.insertNth_apply_succAbove, ← Fin.castSucc_succAbove_castSucc,
      Fin.insertNth_apply_succAbove]
    rfl

theorem faceInclusion_zero_cons {n : ℕ} (ε : Bool) (y : Fin n → unitInterval) :
    faceInclusion 0 ε y = Fin.cons (endPoint ε) y := by
  rw [faceInclusion_apply, Fin.insertNth_zero']

theorem faceInclusion_succ_cons {n : ℕ} (i : Fin (n + 1)) (ε : Bool) (s : unitInterval)
    (y : Fin n → unitInterval) :
    faceInclusion i.succ ε (Fin.cons s y) = Fin.cons s (faceInclusion i ε y) := by
  rw [faceInclusion_apply, faceInclusion_apply, Fin.insertNth_succ_cons]

def Degenerate : {n : ℕ} → Cube X n → Prop
  | 0, _ => False
  | _ + 1, u => ∃ v, u = degen v

abbrev CubeChains (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) := Cube X n →₀ R

def degenerateChains (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) : Submodule R (CubeChains R X n) :=
  Finsupp.supported R R {u | Degenerate u}

abbrev NChains (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  CubeChains R X n ⧸ degenerateChains R X n

def cube {n : ℕ} (u : Cube X n) : NChains R X n :=
  Submodule.Quotient.mk (Finsupp.single u 1)

theorem cube_degenerate {n : ℕ} {u : Cube X n} (h : Degenerate u) : (cube u : NChains R X n) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Finsupp.single_mem_supported R 1 h)

theorem cube_degen {n : ℕ} (v : Cube X n) : (cube (degen v) : NChains R X (n + 1)) = 0 :=
  cube_degenerate ⟨v, rfl⟩

theorem NChains.hom_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {f g : NChains R X n →ₗ[R] M} (h : ∀ u : Cube X n, f (cube u) = g (cube u)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun u => LinearMap.ext_ring (h u))

def NChains.lift {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M] (f : Cube X n → M)
    (h : ∀ u, Degenerate u → f u = 0) : NChains R X n →ₗ[R] M :=
  (degenerateChains R X n).liftQ (Finsupp.linearCombination R f) (by
    rw [degenerateChains, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    simp [h u hu])

@[simp]
theorem NChains.lift_cube {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M] (f : Cube X n → M)
    (h : ∀ u, Degenerate u → f u = 0) (u : Cube X n) : NChains.lift f h (cube u : NChains R X n) = f u := by
  simp [NChains.lift, cube]

def halfBoundary {n : ℕ} (ε : Bool) (u : Cube X (n + 1)) : NChains R X n :=
  ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) • cube (face i ε u)

def cubeBoundary {n : ℕ} (u : Cube X (n + 1)) : NChains R X n :=
  halfBoundary false u - halfBoundary true u

theorem cubeBoundary_eq_sum {n : ℕ} (u : Cube X (n + 1)) :
    (cubeBoundary u : NChains R X n) =
      ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) • (cube (face i false u) - cube (face i true u)) := by
  simp only [cubeBoundary, halfBoundary, smul_sub, Finset.sum_sub_distrib]

theorem cubeBoundary_degenerate {n : ℕ} (u : Cube X (n + 1)) (h : Degenerate u) :
    (cubeBoundary u : NChains R X n) = 0 := by
  obtain ⟨v, rfl⟩ := h
  rw [cubeBoundary_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  induction i using Fin.lastCases with
  | last => rw [face_last_degen, face_last_degen, sub_self, smul_zero]
  | cast i =>
    cases n with
    | zero => exact i.elim0
    | succ n =>
      rw [face_castSucc_degen, face_castSucc_degen, cube_degen, cube_degen, sub_self, smul_zero]

def boundary (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) : NChains R X (n + 1) →ₗ[R] NChains R X n :=
  NChains.lift cubeBoundary cubeBoundary_degenerate

@[simp]
theorem boundary_cube {n : ℕ} (u : Cube X (n + 1)) : boundary R X n (cube u) = cubeBoundary u :=
  NChains.lift_cube _ _ u

def secondFaces {n : ℕ} (u : Cube X (n + 2)) (i : Fin (n + 1)) (j : Fin (n + 2)) : NChains R X n :=
  cube (face i false (face j false u)) - cube (face i true (face j false u)) -
    cube (face i false (face j true u)) + cube (face i true (face j true u))

theorem secondFaces_comm {n : ℕ} (u : Cube X (n + 2)) {i j : Fin (n + 1)} (h : i ≤ j) :
    (secondFaces u i j.succ : NChains R X n) = secondFaces u j i.castSucc := by
  simp only [secondFaces, face_face h]
  abel

theorem sum_secondFaces {n : ℕ} (u : Cube X (n + 2)) :
    ∑ p : Fin (n + 2) × Fin (n + 1),
      (-1 : R) ^ ((p.1 : ℕ) + (p.2 : ℕ)) • (secondFaces u p.2 p.1 : NChains R X n) = 0 := by
  have cancel : ∀ i j : Fin (n + 1), i ≤ j →
      (-1 : R) ^ ((j.succ : ℕ) + (i : ℕ)) • (secondFaces u i j.succ : NChains R X n) +
        (-1 : R) ^ ((i.castSucc : ℕ) + (j : ℕ)) • secondFaces u j i.castSucc = 0 := by
    intro i j h
    have e : (-1 : R) ^ ((j.succ : ℕ) + (i : ℕ)) = -(-1) ^ ((i.castSucc : ℕ) + (j : ℕ)) := by
      rw [Fin.val_succ, Fin.val_castSucc, add_right_comm, pow_succ,
        add_comm (j : ℕ) (i : ℕ), mul_neg_one]
    rw [secondFaces_comm u h, e, neg_smul, neg_add_cancel]
  refine Finset.sum_involution
    (fun p _ => if h : (p.2 : ℕ) < (p.1 : ℕ) then
      (p.2.castSucc, ⟨(p.1 : ℕ) - 1, by have := p.1.isLt; omega⟩)
    else
      (p.2.succ, ⟨(p.1 : ℕ), by have := p.2.isLt; omega⟩)) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨a, b⟩ _
    dsimp only
    split_ifs with h
    · have ha : a = Fin.succ ⟨(a : ℕ) - 1, by have := a.isLt; omega⟩ := by
        refine Fin.ext ?_
        rw [Fin.val_succ]
        change (a : ℕ) = (a : ℕ) - 1 + 1
        omega
      have hle : b ≤ ⟨(a : ℕ) - 1, by have := a.isLt; omega⟩ := by
        change (b : ℕ) ≤ (a : ℕ) - 1
        omega
      have := cancel b _ hle
      rwa [← ha] at this
    · have hle : (⟨(a : ℕ), by have := b.isLt; omega⟩ : Fin (n + 1)) ≤ b := by
        change (a : ℕ) ≤ (b : ℕ)
        omega
      have := cancel _ b hle
      rw [add_comm] at this
      exact this
  · rintro ⟨a, b⟩ _ _ hfix
    dsimp only at hfix
    split_ifs at hfix with h
    · have h1 := congrArg (fun q : Fin (n + 2) × Fin (n + 1) => (q.1 : ℕ)) hfix
      simp at h1
      omega
    · have h1 := congrArg (fun q : Fin (n + 2) × Fin (n + 1) => (q.1 : ℕ)) hfix
      simp at h1
      omega
  · rintro ⟨a, b⟩ _
    dsimp only
    split_ifs with h h' h'
    · change (b : ℕ) - 0 < _ at h
      simp at h'
      omega
    · refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
      simp
      omega
    · refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
      simp
    · simp at h'
      omega

theorem boundary_cubeBoundary {n : ℕ} (u : Cube X (n + 2)) :
    boundary R X n (cubeBoundary u) = 0 := by
  rw [← sum_secondFaces u, Fintype.sum_prod_type, cubeBoundary_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_sub, boundary_cube, boundary_cube, cubeBoundary_eq_sum, cubeBoundary_eq_sum,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_sub, smul_smul, pow_add, secondFaces]
  congr 1
  abel

theorem boundary_boundary (n : ℕ) : (boundary R X n).comp (boundary R X (n + 1)) = 0 :=
  NChains.hom_ext fun u => by
    rw [LinearMap.comp_apply, boundary_cube, boundary_cubeBoundary, LinearMap.zero_apply]

def cubeComplexD (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (i j : ℕ) :
    ModuleCat.of R (NChains R X i) ⟶ ModuleCat.of R (NChains R X j) :=
  if h : j + 1 = i then eqToHom (by rw [h]) ≫ ModuleCat.ofHom (boundary R X j) else 0

theorem cubeComplexD_succ (n : ℕ) : cubeComplexD R X (n + 1) n = ModuleCat.ofHom (boundary R X n) := by
  rw [cubeComplexD, dite_eq_left rfl, eqToHom_refl, Category.id_comp]

def cubeComplex (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] : ChainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (NChains R X n)
  d := cubeComplexD R X
  shape i j h := dite_eq_right h
  d_comp_d' i j k hij hjk := by
    change j + 1 = i at hij
    change k + 1 = j at hjk
    subst hij
    subst hjk
    rw [cubeComplexD_succ, cubeComplexD_succ]
    exact ModuleCat.hom_ext (boundary_boundary k)

def pushChains (f : C(X, Y)) (n : ℕ) : NChains R X n →ₗ[R] NChains R Y n :=
  NChains.lift (fun u => cube (f.comp u)) fun u hu => by
    cases n with
    | zero => exact hu.elim
    | succ n =>
      obtain ⟨v, rfl⟩ := hu
      exact cube_degen (f.comp v)

@[simp]
theorem pushChains_cube (f : C(X, Y)) {n : ℕ} (u : Cube X n) :
    pushChains f n (cube u : NChains R X n) = cube (f.comp u) :=
  NChains.lift_cube _ _ u

theorem boundary_pushChains (f : C(X, Y)) (n : ℕ) :
    (boundary R Y n).comp (pushChains f (n + 1)) = (pushChains f n).comp (boundary R X n) :=
  NChains.hom_ext fun u => by
    simp only [LinearMap.comp_apply, pushChains_cube, boundary_cube, cubeBoundary_eq_sum,
      map_sum, map_smul, map_sub]
    rfl

theorem pushChains_id (n : ℕ) :
    (pushChains (ContinuousMap.id X) n : NChains R X n →ₗ[R] NChains R X n) = LinearMap.id :=
  NChains.hom_ext fun u => by
    rw [pushChains_cube, ContinuousMap.id_comp, LinearMap.id_apply]

theorem pushChains_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    (pushChains (g.comp f) n : NChains R X n →ₗ[R] NChains R Z n) =
      (pushChains g n).comp (pushChains f n) :=
  NChains.hom_ext fun u => by
    simp only [LinearMap.comp_apply, pushChains_cube]
    rfl

end Novikov.Serre
