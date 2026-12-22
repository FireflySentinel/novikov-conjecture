module

public import Novikov.WallSurgery.Odd.SurgeryResult
public import Novikov.WallSurgery.Odd.Relations

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair sphereClass)
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.HomotopySphere.OddSurgery (Ambient surjective_of_subsingleton_pair)

universe u

section TubeSystemHomology

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}
  {ι : Type} [Finite ι] {M : Type u} [TopologicalSpace M]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

def offInclusion (U : UniversalCover (Multiplicative (Fin d → ℤ)) Y) (φ : C(M, Y)) (C : Set M) :
    C(Cover U (offMap φ C), Cover U φ) :=
  ⟨fun x => ⟨(x.1.1.1, x.1.2), x.2⟩,
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem surjective_offInclusion_and_ker (hk : 2 ≤ k) {P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z}
    {f : ι → FramedTube U P.map k} (hf : P.IsTubeSystem f) :
    Surjective (Homology.map ℤ (offInclusion U P.map (coreUnion f)) k) ∧
      ∀ y, Homology.map ℤ (offInclusion U P.map (coreUnion f)) k y = 0 →
        y ∈ Submodule.span Λᵐᵒᵖ (range fun i => (sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inl i)) (hf.boundary_notMem _)) :
        Homology ℤ (Cover U (offMap P.map (coreUnion f))) k)) := by
  have hk1 : 1 ≤ k := by omega
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hbM := Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base U P.map
  let Tm : ι → HandleSphere (k + 1) × Ambient (k + 1) → P.manifold := fun i p => (f i p).1.1
  have hTm : ∀ i, IsOpenEmbedding (Tm i) := fun i =>
    (hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding
  have hdm : Pairwise fun i j => Disjoint (range (Tm i)) (range (Tm j)) := hf.disjoint
  let tM := familyTube (π := Multiplicative (Fin d → ℤ)) f
  have htM : IsOpenEmbedding tM :=
    isOpenEmbedding_familyTube Tm f hbM hTm hdm fun _ _ => rfl
  let Um : Set (Cover U P.map) := (Cover.base U P.map ⁻¹' coreUnion f)ᶜ
  have hUm : IsOpen Um := isOpen_compl_familyCores Tm fun i => (hTm i).continuous
  have hcm : range tM ∪ Um = univ := range_familyTube_union Tm f hbM fun _ _ => rfl
  have hpm : tM ⁻¹' Um = {q | q.2 ≠ 0} :=
    preimage_compl_familyCores Tm f hbM (fun i => (hTm i).injective) hdm fun _ _ => rfl
  have hkc : Continuous fun y : Um =>
      (⟨(⟨y.1.1.1, y.2⟩, y.1.1.2), y.1.2⟩ : Cover U (offMap P.map (coreUnion f))) := by
    have h₁ : Continuous fun y : Um => Cover.base U P.map y.1 :=
      (Cover.base U P.map).continuous.comp continuous_subtype_val
    have h₂ : Continuous fun y : Um => Cover.map U P.map y.1 :=
      (Cover.map U P.map).continuous.comp continuous_subtype_val
    exact ((h₁.subtype_mk _).prodMk h₂).subtype_mk _
  let jh : Cover U (offMap P.map (coreUnion f)) ≃ₜ Um :=
    { toFun := fun x => ⟨offInclusion U P.map (coreUnion f) x, x.1.1.2⟩
      invFun := fun y => ⟨(⟨y.1.1.1, y.2⟩, y.1.1.2), y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (offInclusion U P.map (coreUnion f)).continuous.subtype_mk _
      continuous_invFun := hkc }
  have hj : offInclusion U P.map (coreUnion f) =
      (Chains.inclusion Um).comp (jh : C(Cover U (offMap P.map (coreUnion f)), Um)) := rfl
  refine ⟨?_, fun y hy => ?_⟩
  · have : Subsingleton ((Novikov.HomotopySphere.OddSurgery.pairComplex Um).Homology k) :=
      subsingleton_prodTube_pair htM hUm hcm hpm k (by omega)
    rw [hj, Homology.map_comp]
    exact (surjective_of_subsingleton_pair Um k).comp (bijective_homology_homeomorph jh k).2
  set y' := Homology.map ℤ (jh : C(Cover U (offMap P.map (coreUnion f)), Um)) k y with hy'
  have h0 : Homology.map ℤ (Chains.inclusion Um) k y' = 0 := by
    rw [hy', ← LinearMap.comp_apply, ← Homology.map_comp]
    exact hy
  have hspan := mem_span_tubeMeridian hk1 (basePoint k) htM hUm hcm hpm y' h0
  have hback : Homology.map ℤ (jh.symm : C(Um, Cover U (offMap P.map (coreUnion f)))) k y' = y := by
    rw [hy', ← LinearMap.comp_apply, ← Homology.map_comp,
      show (jh.symm : C(Um, Cover U (offMap P.map (coreUnion f)))).comp
        (jh : C(Cover U (offMap P.map (coreUnion f)), Um)) = ContinuousMap.id _ from
        ContinuousMap.ext jh.symm_apply_apply, Homology.map_id, LinearMap.id_apply]
  rw [← hback]
  refine Submodule.span_induction (p := fun v _ =>
    Homology.map ℤ (jh.symm : C(Um, Cover U (offMap P.map (coreUnion f)))) k v ∈
      Submodule.span Λᵐᵒᵖ (range fun i => (sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inl i)) (hf.boundary_notMem _)) :
        Homology ℤ (Cover U (offMap P.map (coreUnion f))) k))) ?_
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun n a _ ha => by rw [map_zsmul]; exact zsmul_mem ha n) hspan
  rintro _ ⟨⟨g, i⟩, rfl⟩
  have hv : ∀ (t : unitInterval) (s : HandleSphere (k + 1)),
      ((1 / 2 : ℝ) + (t : ℝ) / 2) • (s : Ambient (k + 1)) ≠ 0 := fun t s =>
    smul_ne_zero (by have := t.2.1; positivity) (ne_zero_of_mem_unit_sphere s)
  have hm : ∀ (t : unitInterval) (s : HandleSphere (k + 1)),
      g • f i (basePoint k, ((1 / 2 : ℝ) + (t : ℝ) / 2) • (s : Ambient (k + 1))) ∈ Um :=
    fun t s => hf.notMem_coreUnion i (basePoint k) (hv t s)
  have hhom' : ((jh.symm : C(Um, Cover U (offMap P.map (coreUnion f)))).comp
      (tubeMeridian (basePoint k) hpm (g, i))).Homotopic
      ((translate (Multiplicative (Fin d → ℤ)) g).comp
        (liftOff (coreUnion f) (boundarySpheres f (.inl i)) (hf.boundary_notMem _))) := by
    have hc : Continuous fun q : unitInterval × HandleSphere (k + 1) =>
        g • f i (basePoint k, ((1 / 2 : ℝ) + (q.1 : ℝ) / 2) • (q.2 : Ambient (k + 1))) :=
      ((f i).continuous.comp (continuous_const.prodMk (by fun_prop))).const_smul g
    refine ⟨{
      toFun := fun q => jh.symm ⟨_, hm q.1 q.2⟩
      continuous_toFun := jh.symm.continuous.comp (hc.subtype_mk _)
      map_zero_left := fun s => congrArg jh.symm (Subtype.ext ?_)
      map_one_left := fun s => ?_ }⟩
    · change g • f i (basePoint k, ((1 / 2 : ℝ) + (0 : ℝ) / 2) • (s : Ambient (k + 1))) =
        g • f i (basePoint k, (1 / 2 : ℝ) • (s : Ambient (k + 1)))
      rw [zero_div, add_zero]
    · have h1 : ((1 / 2 : ℝ) + ((1 : unitInterval) : ℝ) / 2) • (s : Ambient (k + 1)) =
          (s : Ambient (k + 1)) := by
        rw [Set.Icc.coe_one, add_halves, one_smul]
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · change (g • f i (basePoint k, _)).1.1 = (f i (basePoint k, s.1)).1.1
        rw [h1]
        rfl
      · change (g • f i (basePoint k, _)).1.2 = g • (f i (basePoint k, s.1)).1.2
        rw [h1]
        rfl
  have hcls : Homology.map ℤ (jh.symm : C(Um, Cover U (offMap P.map (coreUnion f)))) k
      (Homology.map ℤ (tubeMeridian (basePoint k) hpm (g, i)) k (sphereClass k)) =
      (op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g⁻¹ 1) : Λ)) •
        (sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inl i)) (hf.boundary_notMem _)) :
        Homology ℤ (Cover U (offMap P.map (coreUnion f))) k) := by
    rw [op_single_smul, one_zsmul, inv_inv]
    exact (map_sphereImage _ _).trans ((sphereImage_eq_of_homotopic hhom').trans
      (map_sphereImage _ _).symm)
  rw [hcls]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Finite ι] in
theorem map_tubeParallelClass {P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z}
    {f : ι → FramedTube U P.map k} (hf : P.IsTubeSystem f) (i : ι) :
    Homology.map ℤ (offInclusion U P.map (coreUnion f)) k (sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inr i)) (hf.boundary_notMem _)) :
        Homology ℤ (Cover U (offMap P.map (coreUnion f))) k) =
      coreClass f i := by
  refine (map_sphereImage _ _).trans (sphereImage_eq_of_homotopic ?_)
  have hc : Continuous fun q : unitInterval × HandleSphere (k + 1) =>
      f i (q.2, (1 - (q.1 : ℝ)) • (basePoint k).1) :=
    (f i).continuous.comp (continuous_snd.prodMk (by fun_prop))
  refine ⟨{
    toFun := fun q => f i (q.2, (1 - (q.1 : ℝ)) • (basePoint k).1)
    continuous_toFun := hc
    map_zero_left := fun s => ?_
    map_one_left := fun s => ?_ }⟩
  · change f i (s, (1 - (0 : ℝ)) • (basePoint k).1) = _
    rw [sub_zero, one_smul]
    rfl
  · change f i (s, (1 - (1 : ℝ)) • (basePoint k).1) = f i (s, 0)
    rw [sub_self, zero_smul]

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Finite ι] in
theorem map_tubeMeridianClass (hk : 1 ≤ k) {P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z}
    {f : ι → FramedTube U P.map k} (hf : P.IsTubeSystem f) (i : ι) :
    Homology.map ℤ (offInclusion U P.map (coreUnion f)) k (sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inl i)) (hf.boundary_notMem _)) :
        Homology ℤ (Cover U (offMap P.map (coreUnion f))) k) = 0 := by
  let D : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Cover U P.map) :=
    ⟨fun x => f i (basePoint k, x.1),
      (f i).continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have h : (offInclusion U P.map (coreUnion f)).comp
      (liftOff (coreUnion f) (boundarySpheres f (.inl i)) (hf.boundary_notMem _)) =
      D.comp ⟨sphereToBall, continuous_subtype_val.subtype_mk _⟩ :=
    ContinuousMap.ext fun _ => rfl
  refine (map_sphereImage _ _).trans ?_
  rw [h]
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  rw [← map_sphereImage, show sphereImage
      (⟨sphereToBall, continuous_subtype_val.subtype_mk _⟩ :
        C(HandleSphere (k + 1), closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) = 0 from ?_,
    map_zero]
  have : Subsingleton (Homology ℤ (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) k) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact Chains.subsingleton_of_contractible ℤ j
  exact Subsingleton.elim _ _

end TubeSystemHomology

end Novikov.WallSurgery.Odd
