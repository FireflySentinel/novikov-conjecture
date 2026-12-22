module

public import Novikov.WallSurgery.Tori.Signature.ClosureBand
public import Novikov.WallSurgery.Tori.Signature.ClosureCorner
public import Novikov.WallSurgery.Tori.TargetDegree

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open Novikov.HomotopySphere (halfLine)

variable {k n : ℕ}

theorem Collar.eq_of_map_eq {j n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (j + n)) M] {f : C(M, Target j n)} {O : Opens (HandleSphere j)}
    (C : Collar f O) {p p' : M} (hp : p ∈ range C.toFun) (hp' : p' ∈ range C.toFun)
    (h : f p = f p') : p = p' := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hp'
  rw [C.map_toFun, C.map_toFun] at h
  have h1 : (1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin j)) =
      (1 - (b.1.2.2 : ℝ) / 2) • (b.1.1 : EuclideanSpace ℝ (Fin j)) :=
    congrArg (fun z : Target j n => (z.1 : EuclideanSpace ℝ (Fin j))) h
  have h2 : torusMk a.1.2.1 = torusMk b.1.2.1 := congrArg Prod.snd h
  have pos (s : unitInterval) : 0 < 1 - (s : ℝ) / 2 := by
    have := s.2.2
    linarith
  have h3 := congrArg norm h1
  rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 a.1.1.2, mem_sphere_zero_iff_norm.1 b.1.1.2,
    mul_one, mul_one, Real.norm_of_nonneg (pos _).le, Real.norm_of_nonneg (pos _).le] at h3
  have hs : (a.1.2.2 : ℝ) = b.1.2.2 := by linarith
  rw [hs] at h1
  exact (C.eq_iff a b).2 ⟨Subtype.ext (smul_right_injective _ (pos _).ne' h1), h2, Subtype.ext hs⟩

theorem mem_boundary_collarDomain_iff {j n : ℕ} {O : Opens (HandleSphere j)}
    (a : collarDomain j n O) :
    a ∈ (collarModel j n).boundary (collarDomain j n O) ↔ (a.1.2.2 : ℝ) = 0 := by
  refine ⟨fun h => ?_, mem_boundary_collarDomain_of_eq_zero a⟩
  have hv : IsLocalDiffeomorph (collarModel j n) (collarModel j n) ∞
      (Subtype.val : collarDomain j n O → HandleSphere j × (Fin n → ℝ) × unitInterval) :=
    fun b => isLocalDiffeomorphAt_opensVal (I := collarModel j n) _ b
  rw [← hv.preimage_boundary (by simp), mem_preimage, ModelWithCorners.boundary_prod,
    ModelWithCorners.boundary_prod, boundary_Icc,
    ModelWithCorners.Boundaryless.boundary_eq_empty,
    ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  rcases h with ⟨-, ⟨-, h | h⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩
  · exact congrArg Subtype.val h
  · have h1 := a.2.2
    rw [show a.1.2.2 = ⊤ from h] at h1
    exact absurd h1 (lt_irrefl _)
  · exact h.elim
  · exact h.elim

theorem Collar.mem_boundary_iff {j n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (j + n)) M] {f : C(M, Target j n)} {O : Opens (HandleSphere j)}
    (C : Collar f O) (a : collarDomain j n O) :
    C.toFun a ∈ (manifoldModel (j + n)).boundary M ↔ (a.1.2.2 : ℝ) = 0 := by
  rw [← mem_boundary_collarDomain_iff, ← C.isLocalDiffeomorph.preimage_boundary (by simp)]
  rfl

theorem StructureRep.exists_collar_of_mem_boundary {y : StructureRep k n} {q : y.manifold}
    (hq : q ∈ (manifoldModel (k + n)).boundary y.manifold) :
    ∃ a : collarDomain k n ⊤, y.collar.toFun a = q ∧ (a.1.2.2 : ℝ) = 0 := by
  have hn := y.norm_map q hq
  have hm : q ∈ range y.collar.toFun := by
    rw [y.collar.range_toFun]
    refine ⟨⟨((y.map q).1 : EuclideanSpace ℝ (Fin k)), mem_sphere_zero_iff_norm.2 hn⟩, trivial, 1,
      by norm_num, ?_⟩
    rw [one_smul]
  obtain ⟨a, rfl⟩ := hm
  exact ⟨a, rfl, (y.collar.mem_boundary_iff a).1 hq⟩

theorem StructureRep.mem_boundary_of_norm_eq_one {y : StructureRep k n} {q : y.manifold}
    (hq : ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ = 1) :
    q ∈ (manifoldModel (k + n)).boundary y.manifold := by
  have hm : q ∈ range y.collar.toFun := by
    rw [y.collar.range_toFun]
    refine ⟨⟨((y.map q).1 : EuclideanSpace ℝ (Fin k)), mem_sphere_zero_iff_norm.2 hq⟩, trivial, 1,
      by norm_num, ?_⟩
    rw [one_smul]
  obtain ⟨a, rfl⟩ := hm
  refine (y.collar.mem_boundary_iff a).2 ?_
  rw [y.collar.map_toFun, norm_collarPoint] at hq
  linarith

theorem Cobordism.Marking.exists_fold {y : StructureRep k n} {c : Cobordism y y} (m : c.Marking)
    (v : HandleSphere k) (t : Fin n → ℝ) {θ : ℝ} (hθ : |θ| ≤ 1 / 4) (h0 : θ ≤ 0) :
    ∃ q : y.manifold, y.collar.toFun ⟨(v, t, projIcc 0 1 zero_le_one (-4 * θ / Real.pi)),
        trivial, by
          change max 0 (min 1 (-4 * θ / Real.pi)) < 1
          have hp := Real.pi_gt_three
          have := (abs_le.1 hθ).1
          refine max_lt zero_lt_one ((min_le_right _ _).trans_lt ?_)
          rw [div_lt_one Real.pi_pos]
          linarith⟩ = q ∧
      m.lower q = c.data.2.collar.toFun (seamBandPoint v t θ 0) ∧
      m.upper q = c.data.2.collar.toFun (seamBandPoint v t (-θ) 0) := by
  have hp := Real.pi_gt_three
  set s : ℝ := -4 * θ / Real.pi with hs
  have s0 : 0 ≤ s := div_nonneg (by linarith) Real.pi_pos.le
  have s1 : s < 1 := by
    rw [hs, div_lt_one Real.pi_pos]
    linarith [(abs_le.1 hθ).1]
  have sI : (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = s := by
    rw [projIcc_of_mem zero_le_one ⟨s0, s1.le⟩]
  refine ⟨_, rfl, ?_⟩
  set a : collarDomain k n ⊤ := ⟨(v, t, projIcc 0 1 zero_le_one s), trivial, by
    change max 0 (min 1 s) < 1
    exact max_lt zero_lt_one ((min_le_right _ _).trans_lt s1)⟩ with ha
  set q : y.manifold := y.collar.toFun a with hq
  have ρpos : 0 < 1 - s / 2 := by linarith
  have yv : ((y.map q).1 : EuclideanSpace ℝ (Fin k)) =
      (1 - s / 2) • (v : EuclideanSpace ℝ (Fin k)) := by
    rw [hq, y.collar.map_toFun]
    change (1 - (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) / 2) • (v : EuclideanSpace ℝ (Fin k)) = _
    rw [sI]
  have yt : (y.map q).2 = torusMk t := by
    rw [hq, y.collar.map_toFun]
    rfl
  have nv : ‖(1 - s / 2) • (v : EuclideanSpace ℝ (Fin k))‖ = 1 - s / 2 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one, Real.norm_of_nonneg ρpos.le]
  have angle : Real.pi / 2 * (1 - s / 2) = θ + Real.pi / 2 := by
    rw [hs]
    field_simp
    ring
  have coord (i : Fin k) : Real.sin (θ + Real.pi / 2) / (1 - s / 2) *
      ((1 - s / 2) • (v : EuclideanSpace ℝ (Fin k))) i =
        Real.cos θ * (v : EuclideanSpace ℝ (Fin k)) i := by
    rw [PiLp.smul_apply, smul_eq_mul, Real.sin_add_pi_div_two, ← mul_assoc,
      div_mul_cancel₀ _ ρpos.ne']
  have lowerv : reflectedHemisphere ((y.map q).1 : EuclideanSpace ℝ (Fin k)) =
      (cornerPoint v θ : EuclideanSpace ℝ (Fin (k + 1))) := by
    rw [yv, cornerPoint_coe, reflectedHemisphere, cornerCoords, nv, angle]
    refine congrArg (WithLp.toLp 2) (congrArg₂ (fun f x => Fin.snoc (α := fun _ => ℝ) f x)
      (funext coord) ?_)
    rw [Real.cos_add_pi_div_two, neg_neg]
  have upperv : hemisphere ((y.map q).1 : EuclideanSpace ℝ (Fin k)) =
      (cornerPoint v (-θ) : EuclideanSpace ℝ (Fin (k + 1))) := by
    rw [yv, cornerPoint_coe, hemisphere, cornerCoords, nv, angle]
    refine congrArg (WithLp.toLp 2) (congrArg₂ (fun f x => Fin.snoc (α := fun _ => ℝ) f x)
      (funext fun i => ?_) ?_)
    · rw [coord, Real.cos_neg]
    · rw [Real.cos_add_pi_div_two, Real.sin_neg]
  have point (φ : ℝ) (hφ : |φ| ≤ 1 / 4) (p : c.data.2.manifold)
      (p1 : ((c.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) =
        (cornerPoint v φ : EuclideanSpace ℝ (Fin (k + 1))))
      (p2 : (c.data.2.map p).2 = torusMk t) :
      p = c.data.2.collar.toFun (seamBandPoint v t φ 0) := by
    have band := seamBandPoint_val (v := v) (t := t) (r := 0) hφ (by norm_num)
    have m1 : c.data.2.map (c.data.2.collar.toFun (seamBandPoint v t φ 0)) =
        collarPoint (cornerPoint v φ, t, projIcc 0 1 zero_le_one 0) := by
      rw [c.data.2.collar.map_toFun, band]
    have e1 : ((collarPoint (cornerPoint v φ, t, projIcc 0 1 zero_le_one 0) :
        Target (k + 1) n).1 : EuclideanSpace ℝ (Fin (k + 1))) =
          (cornerPoint v φ : EuclideanSpace ℝ (Fin (k + 1))) := by
      change (1 - (projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) / 2) •
        (cornerPoint v φ : EuclideanSpace ℝ (Fin (k + 1))) = _
      rw [projIcc_left, zero_div, sub_zero, one_smul]
    refine c.data.2.collar.eq_of_map_eq ?_ (mem_range_self _) ?_
    · rw [c.data.2.collar.range_toFun]
      refine ⟨cornerPoint v φ, cornerPoint_mem_band v hφ, 1, by norm_num, ?_⟩
      rw [p1, one_smul]
    · rw [m1]
      exact Prod.ext (Subtype.ext (p1.trans e1.symm)) p2
  have nθ : |(-θ)| ≤ 1 / 4 := by rwa [abs_neg]
  exact ⟨point θ hθ _ ((m.map_lower q).1.trans lowerv) ((m.map_lower q).2.trans yt),
    point (-θ) nθ _ ((m.map_upper q).1.trans upperv) ((m.map_upper q).2.trans yt)⟩

end Novikov.WallSurgery.Tori
