module

public import Novikov.HigherSignature
public import Novikov.CupNaturality
public import Novikov.ManifoldPoincareDuality
public import Novikov.SingularHomotopy

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical DirectSum

namespace Novikov

universe u

def lHomologyDegree (d i : ℕ) (hi : 4*i ≤ d) : periodicDegrees 4 (d : ℤ) :=
  ⟨d - 4*i, ⟨(i : ℤ), by omega⟩⟩

theorem fourPeriodicDegree_difference (d : ℕ) (n : periodicDegrees 4 (d : ℤ)) (hn : n.val ≤ d) :
    n.val + 4*((d - n.val)/4) = d := by
  obtain ⟨k,hk⟩ := n.property
  omega

def lFundamentalSupport (d : ℕ) : Finset (periodicDegrees 4 (d : ℤ)) :=
  @Finset.subtype ℕ (periodicDegrees 4 (d : ℤ)) (fun n => Classical.propDecidable (n ∈ periodicDegrees 4 (d : ℤ))) (Finset.range (d+1))

theorem mem_lFundamentalSupport (d : ℕ) (n : periodicDegrees 4 (d : ℤ)) :
    n ∈ lFundamentalSupport d ↔ n.val ≤ d := by
  unfold lFundamentalSupport
  rw [@Finset.mem_subtype ℕ (periodicDegrees 4 (d : ℤ))
    (fun n => Classical.propDecidable (n ∈ periodicDegrees 4 (d : ℤ))) (Finset.range (d+1)) n,Finset.mem_range]
  omega

def geometricLHomologyComponent {d : ℕ} (M : ClosedOrientedManifold.{u} d)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i)) (p i : ℕ) (h : p+4*i=d) :
    rationalHomology M.space p :=
  rationalCapProduct M.space p (4*i) d h (L i) M.rationalFundamentalClass

theorem geometricLHomologyComponent_congr {d : ℕ} (M : ClosedOrientedManifold.{u} d)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i)) {p i j : ℕ}
    (h : p+4*i=d) (h' : p+4*j=d) (e : i=j) :
    geometricLHomologyComponent M L p i h = geometricLHomologyComponent M L p j h' := by
  subst j
  rfl

def geometricLHomologyClass {d : ℕ} (M : ClosedOrientedManifold.{u} d)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i)) : rationalPeriodicHomology M.space 4 (d : ℤ) :=
  DFinsupp.mk (lFundamentalSupport d) (fun n =>
    geometricLHomologyComponent M L n.val.val ((d-n.val.val)/4)
      (fourPeriodicDegree_difference d n.val ((mem_lFundamentalSupport d n.val).mp n.property)))

theorem geometricLHomologyClass_component {d : ℕ} (M : ClosedOrientedManifold.{u} d)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i)) (i : ℕ) (hi : 4*i ≤ d) :
    geometricLHomologyClass M L (lHomologyDegree d i hi) =
      rationalCapProduct M.space (d-4*i) (4*i) d (by omega) (L i) M.rationalFundamentalClass := by
  have hn : lHomologyDegree d i hi ∈ lFundamentalSupport d :=
    (mem_lFundamentalSupport d _).mpr (by change d - 4*i ≤ d; omega)
  unfold geometricLHomologyClass
  rw [DFinsupp.mk_of_mem hn]
  change geometricLHomologyComponent M L (d-4*i) ((d-(d-4*i))/4) _ =
    geometricLHomologyComponent M L (d-4*i) i _
  apply geometricLHomologyComponent_congr
  omega

theorem geometricLHomologyClass_component_above {d : ℕ} (M : ClosedOrientedManifold.{u} d)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i))
    (n : periodicDegrees 4 (d : ℤ)) (hn : d < n.val) :
    geometricLHomologyClass M L n = 0 := by
  unfold geometricLHomologyClass
  rw [DFinsupp.mk_of_notMem (fun h => (Nat.not_le.mpr hn) ((mem_lFundamentalSupport d n).mp h))]

theorem eq_geometricLHomologyClass_of_components {d : ℕ} (M : ClosedOrientedManifold.{u} d)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i)) (a : rationalPeriodicHomology M.space 4 (d : ℤ))
    (habove : ∀ (n : periodicDegrees 4 (d : ℤ)), d<n.val → a n=0)
    (hcap : ∀ (i : ℕ) (hi : 4*i ≤ d), a (lHomologyDegree d i hi) =
      rationalCapProduct M.space (d-4*i) (4*i) d (by omega) (L i) M.rationalFundamentalClass) :
    a=geometricLHomologyClass M L := by
  ext n
  by_cases hn : n.val ≤ d
  · let i := (d-n.val)/4
    have e := fourPeriodicDegree_difference d n hn
    have hi : 4*i ≤ d := by omega
    have he : lHomologyDegree d i hi=n := Subtype.ext (by change d-4*i=n.val; omega)
    rw [←he,hcap,geometricLHomologyClass_component]
  · rw [habove n (lt_of_not_ge hn),geometricLHomologyClass_component_above M L n (lt_of_not_ge hn)]

@[simp] theorem rationalPeriodicHomologyMap_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (p : ℕ) (d : ℤ) (a : rationalPeriodicHomology X p d) (n : periodicDegrees p d) :
    rationalPeriodicHomologyMap f p d a n = rationalHomologyMap f n.val (a n) := rfl

theorem rationalPeriodicHomologyMap_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (p : ℕ) (d : ℤ) :
    rationalPeriodicHomologyMap (f ≫ g) p d =
      (rationalPeriodicHomologyMap g p d).comp (rationalPeriodicHomologyMap f p d) := by
  ext a n
  simp [rationalHomologyMap_comp]

theorem rationalPeriodicHomologyMap_homotopy {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) (p : ℕ) (d : ℤ) :
    rationalPeriodicHomologyMap f p d = rationalPeriodicHomologyMap g p d := by
  apply LinearMap.ext
  intro a
  apply DFinsupp.ext
  intro n
  change rationalHomologyMap f n.val (a n) = rationalHomologyMap g n.val (a n)
  exact LinearMap.congr_fun (rationalHomologyMap_homotopy H n.val) (a n)

theorem geometricLHomologyClass_push_component {d : ℕ} (M : ClosedOrientedManifold.{u} d)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i)) {X : TopCat.{u}} (f : M.space ⟶ X)
    (i : ℕ) (hi : 4*i ≤ d) :
    rationalPeriodicHomologyMap f 4 (d : ℤ) (geometricLHomologyClass M L) (lHomologyDegree d i hi) =
      rationalHomologyMap f (d-4*i)
        (rationalCapProduct M.space (d-4*i) (4*i) d (by omega) (L i) M.rationalFundamentalClass) := by
  rw [rationalPeriodicHomologyMap_apply,geometricLHomologyClass_component]
  rfl

theorem geometricLHomologyClass_push_pairing {d : ℕ} {G : Type u} [Group G]
    (M : ClosedOrientedManifold.{u} d) (L : ∀ i : ℕ, rationalCohomology M.space (4*i))
    (f : M.space ⟶ classifyingSpace G) (i : ℕ) (hi : 4*i ≤ d)
    (x : rationalCohomology (classifyingSpace G) (d-4*i)) :
    cupCharacteristicNumber M f (d-4*i) (4*i) (by omega) x (L i) =
      x (rationalPeriodicHomologyMap f 4 (d : ℤ) (geometricLHomologyClass M L) (lHomologyDegree d i hi)) := by
  rw [geometricLHomologyClass_push_component, cupCharacteristicNumber_cap]

theorem geometricLHomologyClass_push_pairing_eq {d : ℕ} {G : Type u} [Group G]
    (M M' : ClosedOrientedManifold.{u} d)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i)) (L' : ∀ i : ℕ, rationalCohomology M'.space (4*i))
    (f : M.space ⟶ classifyingSpace G) (f' : M'.space ⟶ classifyingSpace G)
    (h : rationalPeriodicHomologyMap f 4 (d : ℤ) (geometricLHomologyClass M L) =
      rationalPeriodicHomologyMap f' 4 (d : ℤ) (geometricLHomologyClass M' L'))
    (i : ℕ) (hi : 4*i ≤ d) (x : rationalCohomology (classifyingSpace G) (d-4*i)) :
    cupCharacteristicNumber M f (d-4*i) (4*i) (by omega) x (L i) =
      cupCharacteristicNumber M' f' (d-4*i) (4*i) (by omega) x (L' i) := by
  rw [geometricLHomologyClass_push_pairing M L f i hi,
    geometricLHomologyClass_push_pairing M' L' f' i hi,h]

def cohomologyOfLHomologyComponent {d : ℕ} (M : ClosedOrientedManifold.{0} d)
    (a : rationalPeriodicHomology M.space 4 (d : ℤ)) (i : ℕ) (hi : 4*i ≤ d) :
    rationalCohomology M.space (4*i) :=
  (M.rationalPoincareDualityEquiv (d-4*i) (4*i) (by omega)).symm (a (lHomologyDegree d i hi))

theorem cap_cohomologyOfLHomologyComponent {d : ℕ} (M : ClosedOrientedManifold.{0} d)
    (a : rationalPeriodicHomology M.space 4 (d : ℤ)) (i : ℕ) (hi : 4*i ≤ d) :
    rationalCapProduct M.space (d-4*i) (4*i) d (by omega)
      (cohomologyOfLHomologyComponent M a i hi) M.rationalFundamentalClass =
    a (lHomologyDegree d i hi) := by
  rw [←M.rationalPoincareDualityEquiv_apply (d-4*i) (4*i) (by omega)]
  exact (M.rationalPoincareDualityEquiv (d-4*i) (4*i) (by omega)).apply_symm_apply _

theorem cohomologyOf_geometricLHomologyComponent {d : ℕ} (M : ClosedOrientedManifold.{0} d)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i)) (i : ℕ) (hi : 4*i ≤ d) :
    cohomologyOfLHomologyComponent M (geometricLHomologyClass M L) i hi=L i := by
  unfold cohomologyOfLHomologyComponent
  rw [geometricLHomologyClass_component]
  rw [←M.rationalPoincareDualityEquiv_apply (d-4*i) (4*i) (by omega)]
  exact (M.rationalPoincareDualityEquiv (d-4*i) (4*i) (by omega)).symm_apply_apply _

end Novikov
