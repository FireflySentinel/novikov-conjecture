module

public import Novikov.GrassmannSpanning
public import Novikov.LinearClassifying
public import Novikov.GaussMapStabilization
public import Novikov.CupNaturality
public import Novikov.SerreClass.Sphere.Finite

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology Set Function Metric HomologicalComplex Module
open OAI.Topology.SingularHomology Novikov.PontryaginDef
open scoped Topology

namespace Novikov.Serre

theorem subsingleton_rationalHomology_sphere_of_ne (n m : ℕ) (hm : 0 < m) (h0 : 0 < n)
    (hn : m ≠ n) :
    Subsingleton (rationalHomology (TopCat.of (OnePoint (Fin n → ℝ))) m) := by
  obtain ⟨l,rfl⟩ : ∃ l, m = l+1 := ⟨m-1,by omega⟩
  obtain ⟨s,rfl⟩ : ∃ s, n = s+1 := ⟨n-1,by omega⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin (s+2))) 1
  let e : OnePoint (Fin (s+1) → ℝ) ≃ₜ S :=
    onePointEquivSphereOfFinrankEq (by rw [finrank_fin_fun,Fintype.card_fin])
  have : Subsingleton (Homology ℚ S (l+1)) := subsingleton_homology_sphere ℚ s l (by omega)
  have cube : ((cubeFunctor ℚ).obj (TopCat.of S)).ExactAt (l+1) := by
    rw [exactAt_iff' _ (l+2) (l+1) l (by simp) (by simp),ShortComplex.moduleCat_exact_iff]
    intro u hu
    obtain ⟨w,hw⟩ := cubical_acyclic_of_homology (X := S) l u ((cubeFunctor_d _ _ _).symm.trans hu)
    exact ⟨w,(cubeFunctor_d _ _ _).trans hw⟩
  have sing : Limits.IsZero (rationalHomology (TopCat.of S) (l+1)) := by
    rw [exactAt_iff_isZero_homology] at cube
    exact cube.of_iso (cubeHomologyIso ℚ (TopCat.of S) (l+1)).symm
  refine ModuleCat.subsingleton_of_isZero (sing.of_iso ?_)
  exact ((singularHomologyFunctor (ModuleCat.{0} ℚ) (l+1)).obj
    (ModuleCat.of ℚ (ULift.{0} ℚ))).mapIso (TopCat.isoOfHomeo e)

theorem subsingleton_rationalHomology_sphere (n m : ℕ) (hm : 0 < m) (hn : m < n) :
    Subsingleton (rationalHomology (TopCat.of (OnePoint (Fin n → ℝ))) m) :=
  subsingleton_rationalHomology_sphere_of_ne n m hm (by omega) (by omega)

theorem rationalCupProduct_zero_right (X : TopCat.{0}) (p q r : ℕ) (h : p+q = r)
    (a : rationalCohomology X p) : rationalCupProduct X p q r h a 0 = 0 :=
  map_zero (rationalCupBilinear X p q r h a)

theorem rationalCupProduct_zero_left (X : TopCat.{0}) (p q r : ℕ) (h : p+q = r)
    (b : rationalCohomology X q) : rationalCupProduct X p q r h 0 b = 0 :=
  LinearMap.congr_fun (map_zero (rationalCupBilinear X p q r h)) b

theorem characteristicCupMonomial_eq_zero (X : TopCat.{0}) {n : ℕ}
    (p : ∀ i : Fin n, rationalCohomology X (4*(i.val+1))) (hp : ∀ i, p i = 0)
    (d : Fin n →₀ ℕ) (l : List (Fin n)) (h : ∃ j ∈ l, d j ≠ 0) :
    characteristicCupMonomial X p d l = 0 := by
  induction l with
  | nil =>
    obtain ⟨j,hj,_⟩ := h
    exact absurd hj List.not_mem_nil
  | cons i l ih =>
    by_cases hi : d i = 0
    · have tail : ∃ j ∈ l, d j ≠ 0 := by
        obtain ⟨j,hj,hd⟩ := h
        rcases List.mem_cons.mp hj with rfl | hj
        · exact absurd hi hd
        · exact ⟨j,hj,hd⟩
      rw [characteristicCupMonomial,ih tail]
      exact rationalCupProduct_zero_right ..
    · have power : ∀ k, k ≠ 0 → rationalCohomologyPower X _ (p i) k = 0 := by
        intro k hk
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [rationalCohomologyPower,hp i]
        exact rationalCupProduct_zero_right ..
      rw [characteristicCupMonomial,power _ hi]
      exact rationalCupProduct_zero_left ..

theorem characteristicClassOfPolynomial_eq_zero (X : TopCat.{0}) (n i : ℕ) (hi : i ≠ 0)
    (P : MvPolynomial (Fin n) ℚ) (hP : P.IsWeightedHomogeneous (fun j => j.val+1) i)
    (p : ∀ j : Fin n, rationalCohomology X (4*(j.val+1))) (hp : ∀ j, p j = 0) :
    characteristicClassOfPolynomial X n i P hP p = 0 := by
  unfold characteristicClassOfPolynomial
  refine Finset.sum_eq_zero fun d _ => ?_
  have nz : ∃ j ∈ List.finRange n, d.1 j ≠ 0 := by
    by_contra h
    push Not at h
    have d0 : d.1 = 0 := Finsupp.ext fun j => h j (List.mem_finRange j)
    have w := hP (MvPolynomial.mem_support_iff.mp d.2)
    rw [d0,map_zero] at w
    exact hi w.symm
  have z := characteristicCupMonomial_eq_zero X p hp d.1 (List.finRange n) nz
  have cast0 : ∀ (a b : ℕ) (h : a = b), (h ▸ (0 : rationalCohomology X a)) =
      (0 : rationalCohomology X b) := by
    rintro a _ rfl
    rfl
  rw [z,cast0,smul_zero]

theorem rationalHomologyMap_grassmann_eq_zero {k d n : ℕ} (hn : 2 ≤ n) (hk : n+1 < k)
    (hd : n+1 < d) (f : C(OnePoint (Fin n → ℝ), OrientedPlane (k+d) k))
    (h : ∀ j : ℕ, 4*(j+1) = n → ∀ c : LinearStableCochain (4*(j+1)),
      IsLinearStableCocycle c → LinearNormalizedPontryagin j c →
        rationalCohomologyMap (TopCat.ofHom f) (4*(j+1))
          (planeTangentClass (q := k+d) (k := k) (d := d) rfl c) = 0) :
    rationalHomologyMap (TopCat.ofHom f) n = 0 := by
  by_cases h4 : 4 ∣ n
  swap
  · refine LinearMap.ext fun x => ?_
    exact orientedPlane_homology_vanishing (k+d) k n (by omega) (by omega) h4 _
  obtain ⟨i,rfl⟩ := h4
  refine LinearMap.ext fun x => (forall_dual_apply_eq_zero_iff ℚ _).mp fun a => ?_
  have exist := fun j : Fin i => exists_linearNormalizedPontryagin j.val
  choose c hc hcn using exist
  obtain ⟨P,hP,rfl⟩ := planeTangentClass_generates (q := k+d) (k := k) (d := d) rfl i
    (by omega) (by omega) c hc hcn a
  have zero : ∀ j : Fin i, rationalCohomologyMap (TopCat.ofHom f) (4*(j.val+1))
      (planeTangentClass (q := k+d) (k := k) (d := d) rfl (c j)) = 0 := by
    intro j
    by_cases top : 4*(j.val+1) = 4*i
    · exact h j.val top (c j) (hc j) (hcn j)
    have low : 4*(j.val+1) < 4*i := by
      have := j.isLt
      omega
    have := subsingleton_rationalHomology_sphere (4*i) (4*(j.val+1)) (by omega) low
    exact LinearMap.ext fun y => by
      rw [Subsingleton.elim y 0,map_zero,map_zero]
  have e := characteristicClassOfPolynomial_pullback (TopCat.ofHom f) i i P hP
    (fun j => planeTangentClass (q := k+d) (k := k) (d := d) rfl (c j))
  rw [characteristicClassOfPolynomial_eq_zero _ i i (by omega) P hP _ zero] at e
  exact LinearMap.congr_fun e x

end Novikov.Serre
