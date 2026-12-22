module

public import Novikov.WallSurgery.Tori.Normal.FramingAux
public import Novikov.WallSurgery.Tori.Normal.Pontryagin
public import Novikov.WallSurgery.Tori.Normal.CollarHomotopy

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Tori

namespace TubeData

variable {k n K : ℕ} {y : StructureRep k n} (d : TubeData y K)

theorem exists_gauss_lift (hK : n + k + 2 ≤ K) :
    ∃ f : C(Torus n, Ω^ (Fin k) (NormalGrass (n + k + 2 + K) K) (fibreProjection k n K)),
      d.gaussP.HomotopicRel
          ⟨fun x => f (y.map x).2 (discCube k (y.map x).1),
            (continuous_eval.comp ((continuous_subtype_val.comp
              (f.continuous.comp (continuous_snd.comp y.map.continuous))).prodMk
              ((discCube k).continuous.comp (continuous_fst.comp y.map.continuous))) :)⟩
          {x | nrm x = 1} ∧
      (∀ [NeZero k], IsOfFinOrder (loopClass (f 0))) ∧
      ∃ l : ℕ, l ≠ 0 ∧ (f.comp (torusNsmul n l)).Nullhomotopic := by
  obtain ⟨g, hgb, H, H0, H1, Hb⟩ := exists_homotopyInverse_rel_boundary y
  set P := d.gaussP with hP
  set P₀ := fibreProjection k n K with hP₀
  have hfar : ∀ x : y.manifold, 5 / 8 ≤ nrm x → P x = P₀ := fun x hx => d.gaussP_of_le hx
  set G : C(Torus n × (Fin k → I), NormalGrass (n + k + 2 + K) K) :=
    ⟨fun q => P (g ((discCube k).symm q.2, q.1)), P.continuous.comp (g.continuous.comp
      (((discCube k).symm.continuous.comp continuous_snd).prodMk continuous_fst))⟩ with hG
  have hbd : ∀ (t : Torus n) (q : Fin k → I), q ∈ Cube.boundary (Fin k) → G (t, q) = P₀ := by
    intro t q hq
    have h₁ : ‖(((discCube k).symm q : Disc k) : EuclideanSpace ℝ (Fin k))‖ = 1 := by
      rw [discCube_mem_boundary_iff, Homeomorph.apply_symm_apply]
      exact hq
    have h₂ : nrm (g ((discCube k).symm q, t)) = 1 := hgb ((discCube k).symm q, t) h₁
    refine hfar _ ?_
    rw [h₂]
    norm_num
  set f : C(Torus n, Ω^ (Fin k) (NormalGrass (n + k + 2 + K) K) P₀) :=
    ⟨fun t => ⟨G.curry t, fun q hq => hbd t q hq⟩, G.curry.continuous.subtype_mk _⟩ with hf
  have hfval : ∀ x : y.manifold,
      f (y.map x).2 (discCube k (y.map x).1) = P (g (y.map x)) := by
    intro x
    change P (g ((discCube k).symm (discCube k (y.map x).1), (y.map x).2)) = _
    rw [Homeomorph.symm_apply_apply]
  have hrel : d.gaussP.HomotopicRel
      ⟨fun x => f (y.map x).2 (discCube k (y.map x).1),
        (continuous_eval.comp ((continuous_subtype_val.comp
          (f.continuous.comp (continuous_snd.comp y.map.continuous))).prodMk
          ((discCube k).continuous.comp (continuous_fst.comp y.map.continuous))) :)⟩
      {x | nrm x = 1} := by
    refine ⟨{ toFun := fun p => P (H (p.2, unitInterval.symm p.1))
              continuous_toFun := P.continuous.comp (H.continuous.comp
                (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst)))
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_
              prop' := fun s x hx => ?_ }⟩
    · change P (H (x, unitInterval.symm 0)) = P x
      rw [unitInterval.symm_zero, H1]
    · change P (H (x, unitInterval.symm 1)) = f (y.map x).2 (discCube k (y.map x).1)
      rw [unitInterval.symm_one, H0, hfval]
    · change P (H (x, unitInterval.symm s)) = P x
      rw [Hb x hx]
  have hdisc : ∀ u : Disc k, ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 ↔
      discCube k u ∈ Cube.boundary (Fin k) := discCube_mem_boundary_iff k
  have hDP : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) < 1 / 2 → P (y.collar.toFun a) = P₀ := by
    intro a ha
    refine hfar _ ?_
    change 5 / 8 ≤ ‖((y.map (y.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k))‖
    rw [y.collar.map_toFun, norm_collarPoint]
    linarith
  have hcells := isOfFinOrder_gaussCell (r := 2) y le_rfl rfl hK d.gaussD d.continuous_gaussD
    d.injective_gaussD (gaussJ k n K) d.gaussD_collar P d.gaussP_mulVec P₀ hDP (discCube k)
    hdisc f _ (fun _ => rfl) hrel
  refine ⟨f, hrel, ?_, exists_nsmul_nullhomotopic f hcells⟩
  intro _
  exact isOfFinOrder_gaussBase (r := 2) y le_rfl rfl hK d.gaussD d.continuous_gaussD
    d.injective_gaussD (gaussJ k n K) d.gaussD_collar P d.gaussP_mulVec P₀ hDP (discCube k)
    hdisc f _ (fun _ => rfl) hrel

end TubeData

end Novikov.WallSurgery.Tori
