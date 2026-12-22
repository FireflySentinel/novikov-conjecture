module

public import Novikov.WallSurgery.Odd.DualGeometry
public import Novikov.WallSurgery.Odd.DualAlgebra
public import Novikov.WallSurgery.Odd.RepresentingTubes

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair
  homologyMap_smul_of_equivariant)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery
  HandleSphere)

universe u

section DualTubes

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_dual_tubeSystem (hk : 2 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    {P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z} {T : SurgeryTube P.manifold (k + 1) k}
    {s : Surgery T Q.manifold} {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B} (τ : SurgeryTrace T s c)
    (G : NormalBordism P.toNormalMap Q.toNormalMap c) {r : ℕ}
    (f : Fin (r + 1) → FramedTube U P.map k) (hf : P.IsTubeSystem f)
    (hfs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)))
    {a : ℝ} (ha : 0 < a)
    (R : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (h0 : ∀ p, (f 0 p).1.1 = T.toFun (p.1, R (Novikov.HomotopySphere.OddSurgery.Representation.fibreScale a p.2))) :
    ∃ (g : Fin (r + 1) → FramedTube U Q.map k) (hg : Q.IsTubeSystem g),
      surgeryKernel w U Q.map k =
          Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass g)) ∧
        ∃ δ : ℤˣ, ∀ x : Fin (r + 1) ⊕ Fin (r + 1) → OrientedGroupRing w,
          x ∈ hg.relations ↔
            (fun t => (((Sum.elim (Pi.mulSingle 0 δ : Fin (r + 1) → ℤˣ)
                (Pi.mulSingle 0 δ : Fin (r + 1) → ℤˣ) t : ℤˣ) : ℤ) : OrientedGroupRing w) *
              Sum.elim (fun i => if i = 0 then x (.inr i) else x (.inl i))
                (fun i => if i = 0 then (((sign k : ℤ)) : OrientedGroupRing w) * x (.inl i)
                  else x (.inr i)) t) ∈ hf.relations := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨g, hg, h, δ, heq, hhom, hm0, hp0, hrest⟩ :=
    exists_dual_tube_geometry hk hX τ G f hf ha R h0
  let hc : C(Cover U (offMap P.map (coreUnion f)), Cover U (offMap Q.map (coreUnion g))) :=
    ⟨h, h.continuous⟩
  let hd : C(Cover U (offMap Q.map (coreUnion g)), Cover U (offMap P.map (coreUnion f))) :=
    ⟨h.symm, h.symm.continuous⟩
  let hE : Homology ℤ (Cover U (offMap P.map (coreUnion f))) k ≃ₗ[(OrientedGroupRing w)ᵐᵒᵖ]
      Homology ℤ (Cover U (offMap Q.map (coreUnion g))) k :=
    { toFun := Homology.map ℤ hc k
      invFun := Homology.map ℤ hd k
      map_add' := map_add _
      map_smul' := fun a x => homologyMap_smul_of_equivariant hc heq k a x
      left_inv := fun y => by
        rw [← LinearMap.comp_apply, ← Homology.map_comp,
          show hd.comp hc = ContinuousMap.id _ from ContinuousMap.ext h.symm_apply_apply,
          Homology.map_id, LinearMap.id_apply]
      right_inv := fun y => by
        rw [← LinearMap.comp_apply, ← Homology.map_comp,
          show hc.comp hd = ContinuousMap.id _ from ContinuousMap.ext h.apply_symm_apply,
          Homology.map_id, LinearMap.id_apply] }
  let iP : Homology ℤ (Cover U (offMap P.map (coreUnion f))) k →ₗ[(OrientedGroupRing w)ᵐᵒᵖ]
      Homology ℤ (Cover U P.map) k :=
    { toFun := Homology.map ℤ (offInclusion U P.map (coreUnion f)) k
      map_add' := map_add _
      map_smul' := fun a x => homologyMap_smul_of_equivariant
        (offInclusion U P.map (coreUnion f)) (fun _ _ => rfl) k a x }
  let iQ : Homology ℤ (Cover U (offMap Q.map (coreUnion g))) k →ₗ[(OrientedGroupRing w)ᵐᵒᵖ]
      Homology ℤ (Cover U Q.map) k :=
    { toFun := Homology.map ℤ (offInclusion U Q.map (coreUnion g)) k
      map_add' := map_add _
      map_smul' := fun a x => homologyMap_smul_of_equivariant
        (offInclusion U Q.map (coreUnion g)) (fun _ _ => rfl) k a x }
  have comm : ∀ y, Homology.map ℤ (Cover.map U Q.map) k (iQ (hE y)) =
      Homology.map ℤ (Cover.map U P.map) k (iP y) := by
    intro y
    change Homology.map ℤ (Cover.map U Q.map) k (Homology.map ℤ
      (offInclusion U Q.map (coreUnion g)) k (Homology.map ℤ hc k y)) =
      Homology.map ℤ (Cover.map U P.map) k (Homology.map ℤ
        (offInclusion U P.map (coreUnion f)) k y)
    rw [← LinearMap.comp_apply (Homology.map ℤ (Cover.map U Q.map) k), ← Homology.map_comp,
      show (Cover.map U Q.map).comp (offInclusion U Q.map (coreUnion g)) =
        Cover.map U (offMap Q.map (coreUnion g)) from rfl,
      ← LinearMap.comp_apply (Homology.map ℤ _ k), ← Homology.map_comp,
      ← LinearMap.comp_apply (Homology.map ℤ (Cover.map U P.map) k), ← Homology.map_comp,
      show (Cover.map U P.map).comp (offInclusion U P.map (coreUnion f)) =
        Cover.map U (offMap P.map (coreUnion f)) from rfl,
      Homology.map_eq_of_homotopic ℤ hhom]
  obtain ⟨-, kerP⟩ := surjective_offInclusion_and_ker hk hf
  obtain ⟨surjQ, -⟩ := surjective_offInclusion_and_ker hk hg
  have main := span_and_relations_of_interchange (R := OrientedGroupRing w) hE iP iQ
    (Homology.map ℤ (Cover.map U P.map) k).toAddMonoidHom
    (Homology.map ℤ (Cover.map U Q.map) k).toAddMonoidHom comm
    (fun t => sphereImage (liftOff (coreUnion f) (boundarySpheres f t) (hf.boundary_notMem t)))
    (fun t => sphereImage (liftOff (coreUnion g) (boundarySpheres g t) (hg.boundary_notMem t)))
    (coreClass f) (coreClass g) 0 δ (sign k)
    (by
      unfold sign
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow])
    hm0 hp0 hrest (fun i => map_tubeParallelClass hf i) (fun i => map_tubeParallelClass hg i)
    (fun i => map_tubeMeridianClass hk1 hf i) (fun i => map_tubeMeridianClass hk1 hg i)
    kerP surjQ (surgeryKernel w U P.map k) (fun _ => Iff.rfl)
    (surgeryKernel w U Q.map k) (fun _ => Iff.rfl) hfs
  refine ⟨g, hg, main.1, δ, fun x => ?_⟩
  exact (mem_relationsOff x).trans ((main.2 x).trans (mem_relationsOff _).symm)

end DualTubes

end Novikov.WallSurgery.Odd
