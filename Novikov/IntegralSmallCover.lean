module

public import OAI.Topology.SingularHomology.Excision

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Novikov

open OAI.Topology.SingularHomology
open Chains BarycentricSubdivision AffineSimplex

variable (R : Type) [CommRing R] {X I : Type} [TopologicalSpace X] (U : I → Set X)

def oaiCoverSimplices (n : ℕ) : Set (SingularSimplex X n) :=
  {t | ∃ i, ∀ x, t x ∈ U i}

def oaiCoverComplex : Subcomplex (singularComplex R X) where
  chains n := supported R (oaiCoverSimplices U n)
  d_mem n _ := by
    apply supported_le (M := (supported R (oaiCoverSimplices U n)).comap (boundary R n))
    rintro s ⟨i,hi⟩
    change boundary R n (generator s) ∈ supported R (oaiCoverSimplices U n)
    rw [boundary_generator]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (generator_mem_supported ⟨i,fun x => hi (facet j x)⟩))

lemma oaiCoverComplex_mem (i : I) (n : ℕ) :
    (supportedComplex R (U i)).chains n ≤ (oaiCoverComplex R U).chains n :=
  Finsupp.supported_mono fun _ hs => ⟨i,hs⟩

lemma oaiCoverComplex_preserves (n m : ℕ) (f : Chains R X n →ₗ[R] Chains R X m)
    (h : ∀ i, supportedIn R (U i) n ≤ (supportedIn R (U i) m).comap f) :
    (oaiCoverComplex R U).chains n ≤ ((oaiCoverComplex R U).chains m).comap f := by
  apply supported_le
  rintro s ⟨i,hi⟩
  exact oaiCoverComplex_mem R U i m (h i (generator_mem_supported hi))

def oaiCoverEventuallySmall (n : ℕ) : Submodule R (Chains R X n) where
  carrier := {x | ∀ᶠ k in atTop, iterate R k n x ∈ (oaiCoverComplex R U).chains n}
  zero_mem' := Eventually.of_forall fun _ => by
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' ha hb := by
    filter_upwards [ha,hb] with k h₁ h₂
    rw [map_add]
    exact Submodule.add_mem _ h₁ h₂
  smul_mem' a _ hx := by
    filter_upwards [hx] with k hk
    rw [map_smul]
    exact Submodule.smul_mem _ a hk

lemma oaiCoverComplex_eventually (hopen : ∀ i, IsOpen (U i)) (hcov : (univ : Set X) ⊆ ⋃ i, U i)
    (n : ℕ) (x : Chains R X n) :
    ∀ᶠ k in atTop, iterate R k n x ∈ (oaiCoverComplex R U).chains n := by
  apply supported_le (M := oaiCoverEventuallySmall R U n) (S := (univ : Set (SingularSimplex X n))) _ (by
    simp [supported])
  intro t _
  let V (i : I) := t ⁻¹' U i
  obtain ⟨δ,hδ,hball⟩ := lebesgue_number_lemma_of_metric (c:=V) isCompact_univ
    (fun i => (hopen i).preimage t.continuous)
    (fun y _ => by simpa [V] using hcov (Set.mem_univ (t y)))
  change ∀ᶠ k in atTop, iterate R k n (generator t) ∈ (oaiCoverComplex R U).chains n
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (shrinkFactor_bounds n).1
    (shrinkFactor_bounds n).2).eventually (gt_mem_nhds hδ))] with k hk
  rw [show iterate R k n (generator t) = push R t n (iterate R k n (generator (ContinuousMap.id (Simplex n)))) from
    by rw [←iterate_push,push_generator,ContinuousMap.comp_id]]
  refine supported_le (M := ((oaiCoverComplex R U).chains n).comap (push R t n)) ?_ (iterate_mesh_bound R k)
  intro s hs
  obtain ⟨i,hi⟩ := hball (s (vertex 0)) (mem_univ _)
  change push R t n (generator s) ∈ supported R (oaiCoverSimplices U n)
  rw [push_generator]
  exact generator_mem_supported ⟨i,fun y => hi ((hs.2 y (vertex 0)).trans_lt hk)⟩

lemma oaiCoverComplex_iterate_cycle (k n : ℕ) (x : Chains R X n)
    (hx : (oaiCoverComplex R U).projection.f n x ∈ (oaiCoverComplex R U).quotientComplex.cycles n) :
    (oaiCoverComplex R U).projection.f n (iterate R k n x) ∈ (oaiCoverComplex R U).quotientComplex.cycles n := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hsmall := (oaiCoverComplex R U).projection_mem_cycles.mp ih
      apply (oaiCoverComplex R U).projection_mem_cycles.mpr
      change boundary R n (iterate R (k+1) (n+1) x) ∈ (oaiCoverComplex R U).chains n
      rw [iterate_succ, show boundary R n (subdivide R (n+1) _) = subdivide R n (boundary R n (iterate R k (n+1) x)) from
        ((chainMap R).comm n _).symm]
      exact oaiCoverComplex_preserves R U n n _ (fun i => subdivide_supported R (U i) n) hsmall

lemma oaiCoverComplex_subdivision_homologous (n : ℕ) (x : Chains R X n)
    (hx : (oaiCoverComplex R U).projection.f n x ∈ (oaiCoverComplex R U).quotientComplex.cycles n) :
    x - subdivide R n x - boundary R n (homotopyOp R n x) ∈ (oaiCoverComplex R U).chains n := by
  cases n with
  | zero =>
    rw [homotopy_zero,sub_self]
    exact Submodule.zero_mem _
  | succ n =>
    rw [homotopy_succ,add_sub_cancel_left]
    exact oaiCoverComplex_preserves R U n (n+1) _ (fun i => homotopyOp_supported R (U i) n)
      ((oaiCoverComplex R U).projection_mem_cycles.mp hx)

lemma oaiCoverComplex_iterate_homologous (k n : ℕ) (x : Chains R X n)
    (hx : (oaiCoverComplex R U).projection.f n x ∈ (oaiCoverComplex R U).quotientComplex.cycles n) :
    ∃ y : Chains R X (n+1), x - iterate R k n x - boundary R n y ∈ (oaiCoverComplex R U).chains n := by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    rw [iterate_zero,sub_self,map_zero,sub_zero]
    exact Submodule.zero_mem _
  | succ k ih =>
    obtain ⟨y,hy⟩ := ih
    have hs := oaiCoverComplex_subdivision_homologous R U n _ (oaiCoverComplex_iterate_cycle R U k n x hx)
    refine ⟨y + homotopyOp R n (iterate R k n x),?_⟩
    rw [iterate_succ, map_add]
    have he : x - subdivide R n (iterate R k n x) -
        (boundary R n y + boundary R n (homotopyOp R n (iterate R k n x))) =
          (x - iterate R k n x - boundary R n y) +
            (iterate R k n x - subdivide R n (iterate R k n x) - boundary R n (homotopyOp R n (iterate R k n x))) := by abel
    exact he.symm ▸ Submodule.add_mem _ hy hs

lemma oaiCoverComplex_small_representative (hopen : ∀ i, IsOpen (U i)) (hcov : (univ : Set X) ⊆ ⋃ i, U i)
    (n : ℕ) (x : Chains R X n)
    (hx : (oaiCoverComplex R U).projection.f n x ∈ (oaiCoverComplex R U).quotientComplex.cycles n) :
    ∃ y : Chains R X (n+1), x - boundary R n y ∈ (oaiCoverComplex R U).chains n := by
  obtain ⟨k,hk⟩ := (oaiCoverComplex_eventually R U hopen hcov n x).exists
  obtain ⟨y,hy⟩ := oaiCoverComplex_iterate_homologous R U k n x hx
  have he : (x - iterate R k n x - boundary R n y) + iterate R k n x = x - boundary R n y := by abel
  exact ⟨y,he ▸ Submodule.add_mem _ hy hk⟩

theorem oaiCoverComplex_quasiIso (hopen : ∀ i, IsOpen (U i)) (hcov : (univ : Set X) ⊆ ⋃ i, U i) :
    (oaiCoverComplex R U).inclusion.QuasiIso := by
  let A := oaiCoverComplex R U
  intro n
  constructor
  · apply (A.inclusion.injective_iff n).mpr
    rintro ⟨x,hx⟩ _ ⟨y,hy⟩
    change Chains R X n at x
    change Chains R X (n+1) at y
    change boundary R n y = x at hy
    have hq : A.projection.f (n+1) y ∈ A.quotientComplex.cycles (n+1) :=
      A.projection_mem_cycles.mpr (by rw [show (singularComplex R X).d n y = boundary R n y from rfl,hy]; exact hx)
    obtain ⟨z,hz⟩ := oaiCoverComplex_small_representative R U hopen hcov (n+1) y hq
    refine ⟨⟨y-boundary R (n+1) z,hz⟩,Subtype.ext ?_⟩
    change boundary R n (y-boundary R (n+1) z) = x
    have hzero : boundary R n (boundary R (n+1) z) = 0 := (singularComplex R X).d_sq n z
    rw [map_sub,hzero,sub_zero,hy]
  · apply (A.inclusion.surjective_iff n).mpr
    intro x hx
    change Chains R X n at x
    obtain ⟨y,hy⟩ := oaiCoverComplex_small_representative R U hopen hcov n x (A.projection.maps_cycles hx)
    refine ⟨⟨x-boundary R n y,hy⟩, (A.mem_cycles_iff _).mpr ?_, ⟨-y,?_⟩⟩
    · exact Submodule.sub_mem _ hx ((singularComplex R X).d_mem_cycles n y)
    · change boundary R n (-y) = x-boundary R n y-x
      rw [map_neg]
      abel

theorem oaiCoverComplex_fills [ContractibleSpace X] (hopen : ∀ i, IsOpen (U i))
    (hcov : (univ : Set X) ⊆ ⋃ i, U i) (n : ℕ) (x : Chains R X (n+1))
    (hx : x ∈ (oaiCoverComplex R U).chains (n+1)) (hz : boundary R n x = 0) :
    ∃ y : Chains R X (n+2), y ∈ (oaiCoverComplex R U).chains (n+2) ∧ boundary R (n+1) y = x := by
  let A := oaiCoverComplex R U
  let e := A.inclusion.homologyEquiv (oaiCoverComplex_quasiIso R U hopen hcov) (n+1)
  let : Subsingleton (Homology R X (n+1)) := Chains.subsingleton_of_contractible R n
  let : Subsingleton (A.complex.Homology (n+1)) := e.injective.subsingleton
  have hc : (⟨x,hx⟩ : A.chains (n+1)) ∈ A.complex.cycles (n+1) := by
    apply (A.complex.mem_cycles_succ _ _).mpr
    exact Subtype.ext hz
  have hb : A.complex.cycleClass ⟨x,hx⟩ hc = 0 := Subsingleton.elim _ _
  obtain ⟨y,hy⟩ := (A.complex.cycleClass_eq_zero_iff hc).mp hb
  exact ⟨y.val,y.property,congrArg Subtype.val hy⟩

end Novikov
