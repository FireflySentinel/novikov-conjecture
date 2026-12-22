module

public import Novikov.WallSurgery.Tori.Normal.FramingAux

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Tori

theorem genLoopHomotopic_of_nullhomotopy {n k : ℕ} {X : Type} [TopologicalSpace X] {x₀ : X}
    (f : C(Torus n, Ω^ (Fin k) X x₀)) (l : ℕ) (c : Ω^ (Fin k) X x₀)
    (h : (f.comp (torusNsmul n l)).Homotopic (ContinuousMap.const _ c)) :
    GenLoop.Homotopic (f 0) c := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun p => H (p.1, 0) p.2
            continuous_toFun := ?_
            map_zero_left := fun q => ?_
            map_one_left := fun q => ?_
            prop' := fun s q hq => ?_ }⟩
  · exact continuous_eval.comp ((continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk continuous_const))).prodMk continuous_snd)
  · change H (0, 0) q = f 0 q
    rw [H.apply_zero]
    change f (l • (0 : Torus n)) q = f 0 q
    rw [smul_zero]
  · change H (1, 0) q = c q
    rw [H.apply_one]
    rfl
  · change H (s, 0) q = f 0 q
    exact ((H (s, 0)).2 q hq).trans ((f 0).2 q hq).symm

namespace TubeData

variable {k n K : ℕ} {y y' : StructureRep k n} (d : TubeData y K) (d' : TubeData y' K)

theorem homotopicRel_cover
    (f : C(Torus n, Ω^ (Fin k) (NormalGrass (n + k + 2 + K) K) (fibreProjection k n K)))
    (hrel : d.gaussP.HomotopicRel
      ⟨fun x => f (y.map x).2 (discCube k (y.map x).1),
        (continuous_eval.comp ((continuous_subtype_val.comp
          (f.continuous.comp (continuous_snd.comp y.map.continuous))).prodMk
          ((discCube k).continuous.comp (continuous_fst.comp y.map.continuous))) :)⟩
      {x | nrm x = 1})
    {l : ℕ} (c₁ c : Ω^ (Fin k) (NormalGrass (n + k + 2 + K) K) (fibreProjection k n K))
    (hnull : (f.comp (torusNsmul n l)).Homotopic (ContinuousMap.const _ c₁))
    (hc : GenLoop.Homotopic c₁ c) (p : C(y'.manifold, y.manifold))
    (hp : ∀ q, y.map (p q) = coverMap (fun _ => l) (y'.map q)) :
    ∃ G₁ : C(y'.manifold, NormalGrass (n + k + 2 + K) K),
      (∀ q, G₁ q = c (discCube k (discPoint ((4 : ℝ) • d'.disc q)))) ∧
      (∀ q, 5 / 8 ≤ nrm q → d.gaussP (p q) = fibreProjection k n K) ∧
      (∀ q, 5 / 8 ≤ nrm q → G₁ q = fibreProjection k n K) ∧
      G₁.HomotopicRel (d.gaussP.comp p) {q | nrm q = 1} := by
  set bd : Set y'.manifold := {q | nrm q = 1} with hbd
  have hnrm : ∀ q, nrm (p q) = nrm q := fun q => by
    change ‖((y.map (p q)).1 : EuclideanSpace ℝ (Fin k))‖ = _
    rw [hp]
    rfl
  have hu : ∀ q ∈ bd, ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ = 1 := fun q hq => hq
  have hcube : ∀ (u : Disc k), ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 →
      discCube k u ∈ Cube.boundary (Fin k) := fun u h => (discCube_mem_boundary_iff k u).1 h
  have hcev : ∀ (e : Ω^ (Fin k) (NormalGrass (n + k + 2 + K) K) (fibreProjection k n K)),
      Continuous fun q => e q := fun e => e.1.continuous
  have hdc : Continuous d'.disc := d'.contMDiff_disc.continuous
  have hyd : Continuous fun q : y'.manifold => (y'.map q).1 :=
    continuous_fst.comp y'.map.continuous
  set F₀ : C(y'.manifold, NormalGrass (n + k + 2 + K) K) :=
    ⟨fun q => f (y.map (p q)).2 (discCube k (y.map (p q)).1),
      (continuous_eval.comp ((continuous_subtype_val.comp (f.continuous.comp (continuous_snd.comp
        (y.map.continuous.comp p.continuous)))).prodMk ((discCube k).continuous.comp
          (continuous_fst.comp (y.map.continuous.comp p.continuous)))) :)⟩ with hF₀
  set F₁ : C(y'.manifold, NormalGrass (n + k + 2 + K) K) :=
    ⟨fun q => c₁ (discCube k (y'.map q).1),
      (hcev c₁).comp ((discCube k).continuous.comp hyd)⟩ with hF₁
  set F₂ : C(y'.manifold, NormalGrass (n + k + 2 + K) K) :=
    ⟨fun q => c (discCube k (y'.map q).1), (hcev c).comp ((discCube k).continuous.comp hyd)⟩
      with hF₂
  set F₃ : C(y'.manifold, NormalGrass (n + k + 2 + K) K) :=
    ⟨fun q => c (discCube k (discPoint ((4 : ℝ) • ((y'.map q).1 : EuclideanSpace ℝ (Fin k))))),
      (hcev c).comp ((discCube k).continuous.comp (continuous_discPoint.comp
        ((continuous_subtype_val.comp hyd).const_smul (4 : ℝ))))⟩ with hF₃
  set G₁ : C(y'.manifold, NormalGrass (n + k + 2 + K) K) :=
    ⟨fun q => c (discCube k (discPoint ((4 : ℝ) • d'.disc q))),
      (hcev c).comp ((discCube k).continuous.comp (continuous_discPoint.comp
        (hdc.const_smul (4 : ℝ))))⟩ with hG₁
  have h₁ : (d.gaussP.comp p).HomotopicRel F₀ bd := by
    obtain ⟨H⟩ := hrel
    refine ⟨{ toFun := fun a => H (a.1, p a.2)
              continuous_toFun := H.continuous.comp
                (continuous_fst.prodMk (p.continuous.comp continuous_snd))
              map_zero_left := fun q => H.apply_zero _
              map_one_left := fun q => H.apply_one _
              prop' := fun s q hq => H.prop' s (p q) ?_ }⟩
    exact (hnrm q).trans hq
  have hF₀q : ∀ q, F₀ q = f (l • (y'.map q).2) (discCube k (y'.map q).1) := fun q => by
    change f (y.map (p q)).2 (discCube k (y.map (p q)).1) = _
    rw [hp]
    rfl
  have h₂ : F₀.HomotopicRel F₁ bd := by
    obtain ⟨H⟩ := hnull
    refine ⟨{ toFun := fun a => H (a.1, (y'.map a.2).2) (discCube k (y'.map a.2).1)
              continuous_toFun := (continuous_eval.comp ((continuous_subtype_val.comp
                (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp
                  (y'.map.continuous.comp continuous_snd))))).prodMk
                ((discCube k).continuous.comp (hyd.comp continuous_snd))) :)
              map_zero_left := fun q => ?_
              map_one_left := fun q => ?_
              prop' := fun s q hq => ?_ }⟩
    · change H (0, (y'.map q).2) (discCube k (y'.map q).1) = F₀ q
      rw [H.apply_zero, hF₀q]
      rfl
    · change H (1, (y'.map q).2) (discCube k (y'.map q).1) = F₁ q
      rw [H.apply_one]
      rfl
    · change H (s, (y'.map q).2) (discCube k (y'.map q).1) = F₀ q
      have hb := hcube _ (hu q hq)
      rw [hF₀q]
      exact ((H (s, (y'.map q).2)).2 _ hb).trans ((f (l • (y'.map q).2)).2 _ hb).symm
  have h₃ : F₁.HomotopicRel F₂ bd := by
    obtain ⟨H⟩ := hc
    refine ⟨{ toFun := fun a => H (a.1, discCube k (y'.map a.2).1)
              continuous_toFun := H.continuous.comp (continuous_fst.prodMk
                ((discCube k).continuous.comp (hyd.comp continuous_snd)))
              map_zero_left := fun q => H.apply_zero _
              map_one_left := fun q => H.apply_one _
              prop' := fun s q hq => H.prop' s _ (hcube _ (hu q hq)) }⟩
  have h₄ : F₂.HomotopicRel F₃ bd := by
    refine ⟨{ toFun := fun a => c (discCube k (discPoint ((1 + 3 * (a.1 : ℝ)) •
                ((y'.map a.2).1 : EuclideanSpace ℝ (Fin k)))))
              continuous_toFun := (hcev c).comp ((discCube k).continuous.comp
                (continuous_discPoint.comp ((continuous_const.add (continuous_const.mul
                  (continuous_subtype_val.comp continuous_fst))).smul
                  (continuous_subtype_val.comp (hyd.comp continuous_snd)))))
              map_zero_left := fun q => ?_
              map_one_left := fun q => ?_
              prop' := fun s q hq => ?_ }⟩
    · change c (discCube k (discPoint ((1 + 3 * (0 : ℝ)) • _))) = c (discCube k (y'.map q).1)
      rw [mul_zero, add_zero, one_smul]
      refine congrArg (fun u => c (discCube k u)) (Subtype.ext ?_)
      exact discPoint_of_le (norm_coe_disc_le _)
    · change c (discCube k (discPoint ((1 + 3 * (1 : ℝ)) • _))) = F₃ q
      rw [show (1 : ℝ) + 3 * 1 = 4 by norm_num]
      rfl
    · change c (discCube k (discPoint ((1 + 3 * (s : ℝ)) • _))) = c (discCube k (y'.map q).1)
      have hs : 1 ≤ ‖(1 + 3 * (s : ℝ)) • ((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ := by
        have h0 : (0 : ℝ) ≤ s := s.2.1
        rw [norm_smul, hu q hq, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      exact (c.2 _ (hcube _ (norm_discPoint_of_one_le hs))).trans
        (c.2 _ (hcube _ (hu q hq))).symm
  have h₅ : F₃.HomotopicRel G₁ bd := by
    refine ⟨{ toFun := fun a => c (discCube k (discPoint ((4 : ℝ) •
                ((1 - (a.1 : ℝ)) • ((y'.map a.2).1 : EuclideanSpace ℝ (Fin k)) +
                  (a.1 : ℝ) • d'.disc a.2))))
              continuous_toFun := (hcev c).comp ((discCube k).continuous.comp
                (continuous_discPoint.comp ((((continuous_const.sub
                  (continuous_subtype_val.comp continuous_fst)).smul
                  (continuous_subtype_val.comp (hyd.comp continuous_snd))).add
                  ((continuous_subtype_val.comp continuous_fst).smul
                    (hdc.comp continuous_snd))).const_smul (4 : ℝ))))
              map_zero_left := fun q => ?_
              map_one_left := fun q => ?_
              prop' := fun s q hq => ?_ }⟩
    · change c (discCube k (discPoint ((4 : ℝ) • ((1 - (0 : ℝ)) • _ + (0 : ℝ) • _)))) = F₃ q
      rw [sub_zero, one_smul, zero_smul, add_zero]
      rfl
    · change c (discCube k (discPoint ((4 : ℝ) • ((1 - (1 : ℝ)) • _ + (1 : ℝ) • _)))) = G₁ q
      rw [sub_self, zero_smul, one_smul, zero_add]
      rfl
    · change c (discCube k (discPoint ((4 : ℝ) •
        ((1 - (s : ℝ)) • ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) + (s : ℝ) • d'.disc q)))) =
        F₃ q
      have e : d'.disc q = ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) := by
        have h1 : nrm q = 1 := hq
        exact (d'.near q (show 5 / 8 ≤ nrm q by rw [h1]; norm_num)).1
      rw [e, ← add_smul, sub_add_cancel, one_smul]
      rfl
  refine ⟨G₁, fun q => rfl, fun q hq => d.gaussP_of_le (hnrm q ▸ hq), fun q hq => ?_,
    ((h₁.trans h₂).trans (h₃.trans (h₄.trans h₅))).symm⟩
  have e : ‖d'.disc q‖ = nrm q := d'.norm_disc_of_le hq
  refine c.2 _ (hcube _ (norm_discPoint_of_one_le ?_))
  rw [norm_smul, e, Real.norm_of_nonneg (by norm_num)]
  linarith

end TubeData

end Novikov.WallSurgery.Tori
