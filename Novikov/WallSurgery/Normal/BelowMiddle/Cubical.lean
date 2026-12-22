module

public import Novikov.WallSurgery.Normal.BelowMiddle.Defs
public import Novikov.SerreClass.Sphere.Finite

@[expose] public section

noncomputable section

open Set Function Metric Topology CategoryTheory HomologicalComplex Opposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.Serre
open scoped unitInterval Simplicial

namespace Novikov.WallSurgery.Normal

open Novikov.SmoothCobordism (HandleSphere)

universe u

section Prism

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (H : C(I × X, Y))

def homotopyStart : C(X, Y) := H.comp ⟨fun x => (0, x), continuous_const.prodMk continuous_id⟩

def homotopyEnd : C(X, Y) := H.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩

def prismCubeOf {n : ℕ} (w : Cube X n) : Cube Y (n + 1) :=
  ⟨fun t => H (t 0, w (Fin.tail t)),
    H.continuous.comp ((continuous_apply 0).prodMk
      (w.continuous.comp (continuous_pi fun i => continuous_apply i.succ)))⟩

theorem face_succ_prismCubeOf {n : ℕ} (i : Fin (n + 1)) (ε : Bool) (w : Cube X (n + 1)) :
    face i.succ ε (prismCubeOf H w) = prismCubeOf H (face i ε w) := by
  refine ContinuousMap.ext fun t => ?_
  change H (faceInclusion i.succ ε t 0, w (Fin.tail (faceInclusion i.succ ε t))) =
    H (t 0, w (faceInclusion i ε (Fin.tail t)))
  have h : faceInclusion i.succ ε t = Fin.cons (t 0) (faceInclusion i ε (Fin.tail t)) := by
    conv_lhs => rw [← Fin.cons_self_tail t]
    rw [faceInclusion_apply, faceInclusion_apply, Fin.insertNth_succ_cons]
  rw [h, Fin.cons_zero, Fin.tail_cons]

theorem face_zero_prismCubeOf {n : ℕ} (ε : Bool) (w : Cube X n) (t : Fin n → I) :
    face 0 ε (prismCubeOf H w) t = H (endPoint ε, w t) := by
  change H (faceInclusion 0 ε t 0, w (Fin.tail (faceInclusion 0 ε t))) = _
  rw [faceInclusion_apply, Fin.insertNth_zero', Fin.cons_zero, Fin.tail_cons]

def prism (n : ℕ) : NChains ℤ X n →ₗ[ℤ] NChains ℤ Y (n + 1) :=
  NChains.lift (fun w => cube (prismCubeOf H w)) fun w hw => by
    cases n with
    | zero => exact hw.elim
    | succ n =>
      obtain ⟨v, rfl⟩ := hw
      rw [show prismCubeOf H (degen v) = degen (prismCubeOf H v) from rfl, cube_degen]

theorem boundary_prism (n : ℕ) (c : NChains ℤ X (n + 1)) :
    boundary ℤ Y (n + 1) (prism H (n + 1) c) =
      pushChains (homotopyStart H) (n + 1) c - pushChains (homotopyEnd H) (n + 1) c -
        prism H n (boundary ℤ X n c) := by
  have h : (boundary ℤ Y (n + 1)).comp (prism H (n + 1)) =
      pushChains (homotopyStart H) (n + 1) - pushChains (homotopyEnd H) (n + 1) -
        (prism H n).comp (boundary ℤ X n) := by
    refine NChains.hom_ext fun w => ?_
    have z : face 0 false (prismCubeOf H w) = (homotopyStart H).comp w :=
      ContinuousMap.ext fun t => face_zero_prismCubeOf H false w t
    have o : face 0 true (prismCubeOf H w) = (homotopyEnd H).comp w :=
      ContinuousMap.ext fun t => face_zero_prismCubeOf H true w t
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, prism, NChains.lift_cube, boundary_cube,
      pushChains_cube]
    rw [cubeBoundary_eq_sum, cubeBoundary_eq_sum, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
      one_smul, z, o, map_sum, sub_eq_add_neg (cube _ - cube _), ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [face_succ_prismCubeOf, face_succ_prismCubeOf, map_smul, map_sub, NChains.lift_cube,
      NChains.lift_cube, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  exact LinearMap.congr_fun h c

theorem exists_boundary_of_homotopy (n : ℕ) (w : NChains ℤ X (n + 1))
    (hw : boundary ℤ X n w = 0) :
    ∃ b, pushChains (homotopyStart H) (n + 1) w - pushChains (homotopyEnd H) (n + 1) w =
      boundary ℤ Y (n + 1) b :=
  ⟨prism H (n + 1) w, by rw [boundary_prism, hw, map_zero, sub_zero]⟩

end Prism

section Theta

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

def theta (A : Type) [TopologicalSpace A] (n : ℕ) : NChains ℤ A n →ₗ[ℤ] Chains ℤ A n :=
  (ofSingular (R := ℤ) n).comp (((cubeToSimplex (R := ℤ)).app (TopCat.of A)).f n).hom

theorem toSingular_theta (n : ℕ) (w : NChains ℤ A n) :
    toSingular n (theta A n w) = ((cubeToSimplex (R := ℤ)).app (TopCat.of A)).f n w :=
  toSingular_ofSingular n _

theorem boundary_theta (n : ℕ) (w : NChains ℤ A (n + 1)) :
    Chains.boundary ℤ n (theta A (n + 1) w) = theta A n (boundary ℤ A n w) := by
  refine (ofSingular_boundary n _).symm.trans (congrArg (ofSingular n) ?_)
  have h := ConcreteCategory.congr_hom
    (((cubeToSimplex (R := ℤ)).app (TopCat.of A)).comm (n + 1) n) w
  exact h.trans (congrArg _ (cubeFunctor_d (TopCat.of A) n w))

theorem toSingular_push (f : C(A, B)) (n : ℕ) (x : Chains ℤ A n) :
    ((singularFunctor ℤ).map (TopCat.ofHom f)).f n (toSingular n x) =
      toSingular (X := B) n (push ℤ f n x) := by
  have e : (((singularFunctor ℤ).map (TopCat.ofHom f)).f n).hom ∘ₗ toSingular (X := A) n =
      toSingular (X := B) n ∘ₗ push ℤ f n := by
    refine Chains.hom_ext fun sg => ?_
    have one : ∀ {Z : Type} [TopologicalSpace Z] (t : SingularSimplex Z n),
        toSingular (X := Z) n (generator t : Chains ℤ Z n) = chain (singularSimplexOf t) := by
      intro Z _ t
      exact (Finsupp.linearCombination_single ℤ _ _).trans
        ((int_smul_eq_zsmul _ 1 _).trans (one_zsmul _))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator, one, one]
    refine (singularFunctor_map_ι (R := ℤ) (TopCat.ofHom f) (singularSimplexOf sg)
      (ULift.up 1)).trans ?_
    refine congrArg chain ?_
    apply ((TopCat.of B).toSSetObjEquiv (op ⦋n⦌)).injective
    rfl
  exact LinearMap.congr_fun e x

theorem push_theta (f : C(A, B)) (n : ℕ) (w : NChains ℤ A n) :
    push ℤ f n (theta A n w) = theta B n (pushChains f n w) := by
  have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    ((cubeToSimplex (R := ℤ)).naturality (TopCat.ofHom f)) n) w
  change ((cubeToSimplex (R := ℤ)).app (TopCat.of B)).f n (pushChains f n w) =
    ((singularFunctor ℤ).map (TopCat.ofHom f)).f n
      (((cubeToSimplex (R := ℤ)).app (TopCat.of A)).f n w) at h
  have e : theta B n (pushChains f n w) = ofSingular n (toSingular n (push ℤ f n (theta A n w))) := by
    refine congrArg (ofSingular n) (h.trans ?_)
    rw [← toSingular_theta]
    exact toSingular_push f n _
  rw [e, ofSingular_toSingular]

theorem exists_theta_eq (n : ℕ) (z : Chains ℤ A (n + 1)) (hz : Chains.boundary ℤ n z = 0) :
    ∃ w : NChains ℤ A (n + 1), boundary ℤ A n w = 0 ∧
      ∃ b, theta A (n + 1) w = z + Chains.boundary ℤ (n + 1) b := by
  let K := (cubeFunctor ℤ).obj (TopCat.of A)
  let L := (singularFunctor ℤ).obj (TopCat.of A)
  let φ : K ⟶ L := (cubeToSimplex (R := ℤ)).app (TopCat.of A)
  have iso : IsIso (homologyMap φ (n + 1)) :=
    inferInstanceAs (IsIso (cubeHomologyIso ℤ (TopCat.of A) (n + 1)).hom)
  have hs : L.d (n + 1) n (toSingular (n + 1) z) = 0 := by
    rw [toSingular_boundary, hz, map_zero]
  let Z := L.cyclesMk (i := n + 1) (toSingular (n + 1) z) n (ChainComplex.next_nat_succ n) hs
  have iZ : L.iCycles (n + 1) Z = toSingular (n + 1) z :=
    L.i_cyclesMk _ n (ChainComplex.next_nat_succ n) hs
  obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp iso).2 (L.homologyπ (n + 1) Z)
  obtain ⟨W, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (n + 1))).mp inferInstance a
  have nat : homologyMap φ (n + 1) (K.homologyπ (n + 1) W) =
      L.homologyπ (n + 1) (cyclesMap φ (n + 1) W) :=
    ConcreteCategory.congr_hom (homologyπ_naturality φ (n + 1)) W
  have h : L.homologyπ (n + 1) (cyclesMap φ (n + 1) W - Z) = 0 := by
    rw [map_sub, ← nat, ha, sub_self]
  obtain ⟨b, hb⟩ := (Novikov.Serre.homologyπ_eq_zero_iff L (n + 1) _).mp h
  refine ⟨K.iCycles (n + 1) W, (cubeFunctor_d (TopCat.of A) n _).symm.trans
    (ConcreteCategory.congr_hom (K.iCycles_d (n + 1) n) W), ofSingular (n + 2) b, ?_⟩
  have inc : L.iCycles (n + 1) (cyclesMap φ (n + 1) W) =
      φ.f (n + 1) (K.iCycles (n + 1) W) :=
    ConcreteCategory.congr_hom (cyclesMap_i φ (n + 1)) W
  have e : L.d (n + 2) (n + 1) b = φ.f (n + 1) (K.iCycles (n + 1) W) - toSingular (n + 1) z := by
    refine hb.trans ?_
    rw [map_sub, inc, iZ]
  rw [← ofSingular_boundary]
  change ofSingular (n + 1) (φ.f (n + 1) (K.iCycles (n + 1) W)) = _
  rw [e, map_sub, ofSingular_toSingular]
  abel

theorem exists_boundary_of_theta (n : ℕ) (w : NChains ℤ A (n + 1)) (hw : boundary ℤ A n w = 0)
    (b : Chains ℤ A (n + 2)) (h : theta A (n + 1) w = Chains.boundary ℤ (n + 1) b) :
    ∃ c, w = boundary ℤ A (n + 1) c := by
  let K := (cubeFunctor ℤ).obj (TopCat.of A)
  let L := (singularFunctor ℤ).obj (TopCat.of A)
  let φ : K ⟶ L := (cubeToSimplex (R := ℤ)).app (TopCat.of A)
  have iso : IsIso (homologyMap φ (n + 1)) :=
    inferInstanceAs (IsIso (cubeHomologyIso ℤ (TopCat.of A) (n + 1)).hom)
  have dw : K.d (n + 1) n w = 0 := (cubeFunctor_d (TopCat.of A) n w).trans hw
  let W := K.cyclesMk (i := n + 1) w n (ChainComplex.next_nat_succ n) dw
  have iW : K.iCycles (n + 1) W = w := K.i_cyclesMk w n (ChainComplex.next_nat_succ n) dw
  have nat : homologyMap φ (n + 1) (K.homologyπ (n + 1) W) =
      L.homologyπ (n + 1) (cyclesMap φ (n + 1) W) :=
    ConcreteCategory.congr_hom (homologyπ_naturality φ (n + 1)) W
  have inc : L.iCycles (n + 1) (cyclesMap φ (n + 1) W) = φ.f (n + 1) (K.iCycles (n + 1) W) :=
    ConcreteCategory.congr_hom (cyclesMap_i φ (n + 1)) W
  have zero : L.homologyπ (n + 1) (cyclesMap φ (n + 1) W) = 0 := by
    refine (Novikov.Serre.homologyπ_eq_zero_iff L (n + 1) _).mpr ⟨toSingular (n + 2) b, ?_⟩
    rw [inc, iW]
    refine (toSingular_boundary (n + 1) b).trans ?_
    rw [← h]
    exact toSingular_theta (n + 1) w
  have h0 : K.homologyπ (n + 1) W = 0 := by
    refine ((ConcreteCategory.isIso_iff_bijective _).mp iso).1 ?_
    rw [nat, zero, map_zero]
  obtain ⟨c, hc⟩ := (Novikov.Serre.homologyπ_eq_zero_iff K (n + 1) W).mp h0
  exact ⟨c, ((cubeFunctor_d (TopCat.of A) (n + 1) c).symm.trans (hc.trans iW)).symm⟩

end Theta

section Cone

variable {A B A' B' : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A']
  [TopologicalSpace B']

def coneDifferential (f : C(A, B)) (n : ℕ) :
    NChains ℤ A (n + 2) × NChains ℤ B (n + 3) →ₗ[ℤ] NChains ℤ A (n + 1) × NChains ℤ B (n + 2) :=
  ((-boundary ℤ A (n + 1)).comp (LinearMap.fst ℤ _ _)).prod
    ((pushChains f (n + 2)).coprod (boundary ℤ B (n + 2)))

def coneBoundaries (f : C(A, B)) (n : ℕ) :
    Submodule ℤ (NChains ℤ A (n + 1) × NChains ℤ B (n + 2)) :=
  LinearMap.range (coneDifferential f n)

theorem mem_coneBoundaries {f : C(A, B)} {n : ℕ} {m : NChains ℤ A (n + 1)}
    {z : NChains ℤ B (n + 2)} :
    (m, z) ∈ coneBoundaries f n ↔ ∃ (a : NChains ℤ A (n + 2)) (b : NChains ℤ B (n + 3)),
      -boundary ℤ A (n + 1) a = m ∧ pushChains f (n + 2) a + boundary ℤ B (n + 2) b = z := by
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨a, b, congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨a, b, h₁, h₂⟩
    exact ⟨(a, b), Prod.ext h₁ h₂⟩

theorem coneBoundaries_map {f : C(A, B)} {f' : C(A', B')} (a : C(A, A')) (b : C(B, B'))
    (h : f'.comp a = b.comp f) {n : ℕ} {m : NChains ℤ A (n + 1)} {z : NChains ℤ B (n + 2)}
    (hm : (m, z) ∈ coneBoundaries f n) :
    (pushChains a (n + 1) m, pushChains b (n + 2) z) ∈ coneBoundaries f' n := by
  obtain ⟨x, y, h₁, h₂⟩ := mem_coneBoundaries.1 hm
  refine mem_coneBoundaries.2 ⟨pushChains a (n + 2) x, pushChains b (n + 3) y, ?_, ?_⟩
  · rw [← h₁, map_neg]
    exact congrArg Neg.neg (LinearMap.congr_fun (boundary_pushChains a (n + 1)) x)
  · have e : pushChains f' (n + 2) (pushChains a (n + 2) x) =
        pushChains b (n + 2) (pushChains f (n + 2) x) := by
      rw [← LinearMap.comp_apply, ← pushChains_comp, h, pushChains_comp, LinearMap.comp_apply]
    have d : boundary ℤ B' (n + 2) (pushChains b (n + 3) y) =
        pushChains b (n + 2) (boundary ℤ B (n + 2) y) :=
      LinearMap.congr_fun (boundary_pushChains b (n + 2)) y
    rw [e, d, ← map_add, h₂]

variable {S D : Type u} [TopologicalSpace S] [TopologicalSpace D] (i : C(S, D)) (f : C(A, B))
  {n : ℕ} (κ : NChains ℤ S (n + 1)) (c : NChains ℤ D (n + 2))

theorem coneBoundaries_of_extends (hc : boundary ℤ D (n + 1) c = pushChains i (n + 1) κ)
    (h : C(D, A)) :
    (pushChains (h.comp i) (n + 1) κ, -pushChains (f.comp h) (n + 2) c) ∈ coneBoundaries f n := by
  refine mem_coneBoundaries.2 ⟨-pushChains h (n + 2) c, 0, ?_, ?_⟩
  · have d : boundary ℤ A (n + 1) (pushChains h (n + 2) c) =
        pushChains h (n + 1) (boundary ℤ D (n + 1) c) :=
      LinearMap.congr_fun (boundary_pushChains h (n + 1)) c
    rw [map_neg, neg_neg, d, hc, pushChains_comp, LinearMap.comp_apply]
  · rw [map_zero, add_zero, map_neg, pushChains_comp, LinearMap.comp_apply]

theorem coneBoundaries_of_homotopy (hκ : boundary ℤ S n κ = 0)
    (hc : boundary ℤ D (n + 1) c = pushChains i (n + 1) κ) (K : C(I × S, A)) (L : C(I × D, B))
    (h : ∀ t s, f (K (t, s)) = L (t, i s)) :
    (pushChains (homotopyStart K) (n + 1) κ - pushChains (homotopyEnd K) (n + 1) κ,
      -pushChains (homotopyStart L) (n + 2) c + pushChains (homotopyEnd L) (n + 2) c) ∈
        coneBoundaries f n := by
  refine mem_coneBoundaries.2 ⟨-prism K (n + 1) κ, -prism L (n + 2) c, ?_, ?_⟩
  · rw [map_neg, neg_neg, boundary_prism, hκ, map_zero, sub_zero]
  · have e : pushChains f (n + 2) (prism K (n + 1) κ) =
        prism L (n + 1) (pushChains i (n + 1) κ) := by
      have e' : (pushChains f (n + 2)).comp (prism K (n + 1)) =
          (prism L (n + 1)).comp (pushChains i (n + 1)) := by
        refine NChains.hom_ext fun w => ?_
        simp only [LinearMap.comp_apply, prism, NChains.lift_cube, pushChains_cube]
        exact congrArg cube (ContinuousMap.ext fun t => h _ _)
      exact LinearMap.congr_fun e' κ
    rw [map_neg, map_neg, boundary_prism, hc, e]
    abel

end Cone

section Lift

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) (n : ℕ)

theorem mem_coneBoundaries_of_theta (m : NChains ℤ A (n + 1)) (z : NChains ℤ B (n + 2))
    (hm : boundary ℤ A n m = 0) (hz : pushChains f (n + 1) m + boundary ℤ B (n + 1) z = 0)
    (a : Chains ℤ A (n + 2)) (b : Chains ℤ B (n + 3))
    (ha : theta A (n + 1) m = -Chains.boundary ℤ (n + 1) a)
    (hb : theta B (n + 2) z = push ℤ f (n + 2) a + Chains.boundary ℤ (n + 2) b) :
    (m, z) ∈ coneBoundaries f n := by
  obtain ⟨a', ha'⟩ := exists_boundary_of_theta n m hm (-a) (by rw [ha, map_neg])
  have cyc : Chains.boundary ℤ (n + 1) (a + theta A (n + 2) a') = 0 := by
    rw [map_add, boundary_theta, ← ha', ha, add_neg_cancel]
  obtain ⟨c, hc, e, he⟩ := exists_theta_eq (n + 1) _ cyc
  let y := z + pushChains f (n + 2) a' - pushChains f (n + 2) c
  have push_boundary' : ∀ (k : ℕ) (x : NChains ℤ A (k + 1)),
      boundary ℤ B k (pushChains f (k + 1) x) = pushChains f k (boundary ℤ A k x) :=
    fun k x => LinearMap.congr_fun (boundary_pushChains f k) x
  have ycyc : boundary ℤ B (n + 1) y = 0 := by
    have dz : boundary ℤ B (n + 1) z = -pushChains f (n + 1) m := eq_neg_of_add_eq_zero_right hz
    rw [map_sub, map_add, push_boundary', push_boundary', ← ha', hc, map_zero, sub_zero, dz,
      neg_add_cancel]
  have hy : theta B (n + 2) y =
      Chains.boundary ℤ (n + 2) (b - push ℤ f (n + 3) e) := by
    have c' : push ℤ f (n + 2) (theta A (n + 2) c) =
        push ℤ f (n + 2) a + push ℤ f (n + 2) (theta A (n + 2) a') +
          Chains.boundary ℤ (n + 2) (push ℤ f (n + 3) e) := by
      rw [he, map_add, map_add, push_boundary]
    have pa : theta B (n + 2) (pushChains f (n + 2) a') =
        push ℤ f (n + 2) (theta A (n + 2) a') := (push_theta f (n + 2) a').symm
    have pc : theta B (n + 2) (pushChains f (n + 2) c) =
        push ℤ f (n + 2) (theta A (n + 2) c) := (push_theta f (n + 2) c).symm
    change theta B (n + 2) (z + pushChains f (n + 2) a' - pushChains f (n + 2) c) = _
    rw [map_sub, map_add, map_sub, hb, pa, pc, c']
    abel
  obtain ⟨b', hb'⟩ := exists_boundary_of_theta (n + 1) y ycyc _ hy
  refine mem_coneBoundaries.2 ⟨c - a', b', ?_, ?_⟩
  · rw [map_sub, hc, zero_sub, neg_neg, ← ha']
  · rw [← hb', map_sub]
    simp only [y]
    abel

end Lift

end Novikov.WallSurgery.Normal
