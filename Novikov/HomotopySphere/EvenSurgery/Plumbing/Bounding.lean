module

public import Novikov.HomotopySphere.EvenSurgery.Plumbing.Twist
public import Novikov.HomotopySphere.Framed.Parallelizable.Bounds

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Matrix
open scoped unitInterval Topology.Homotopy Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization IsSmoothOpenEmbedding
  HandleSphere)

universe u

variable {s k : ℕ}

theorem exists_smooth_homotopic_sphereMap (φ : C(HandleSphere (s + 1), HandleSphere (s + 1))) :
    ∃ ψ : C(HandleSphere (s + 1), HandleSphere (s + 1)),
      ContMDiff (𝓡 s) (𝓡 s) ∞ ψ ∧ φ.Homotopic ψ := by
  let f : C(HandleSphere (s + 1), EuclideanSpace ℝ (Fin (s + 1))) :=
    ⟨fun u => (φ u).1, continuous_subtype_val.comp φ.continuous⟩
  obtain ⟨g, hg, -⟩ := f.continuous.exists_contMDiff_approx (𝓡 s) (⊤ : ℕ∞)
    (ε := fun _ => 1) continuous_const fun _ => one_pos
  have close : ∀ u, dist (g u) (φ u).1 < 1 := fun u => hg u
  have nonzero : ∀ (t : I) (u : HandleSphere (s + 1)),
      (1 - (t : ℝ)) • (φ u).1 + (t : ℝ) • g u ≠ 0 := by
    intro t u h
    have e : (φ u).1 = (t : ℝ) • ((φ u).1 - g u) := by
      rw [smul_sub]
      rw [sub_smul, one_smul] at h
      rw [← sub_eq_zero, ← h]
      abel
    have n := congrArg norm e
    rw [mem_sphere_zero_iff_norm.mp (φ u).2, norm_smul, Real.norm_of_nonneg t.2.1,
      ← dist_eq_norm, dist_comm] at n
    have := mul_le_of_le_one_left (dist_nonneg (x := g u) (y := (φ u).1)) t.2.2
    linarith [close u]
  have gne : ∀ u, g u ≠ 0 := by
    intro u h
    have := nonzero 1 u
    simp [h] at this
  have unit : ∀ v : EuclideanSpace ℝ (Fin (s + 1)), v ≠ 0 →
      ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin (s + 1))) 1 :=
    fun v hv => mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)
  have inverse : ContMDiff (𝓡 s) 𝓘(ℝ, ℝ) ∞ fun u => ‖g u‖⁻¹ := by
    have norm : ContMDiff (𝓡 s) 𝓘(ℝ, ℝ) ∞ fun u => ‖g u‖ := fun u =>
      (contDiffAt_norm ℝ (gne u)).contMDiffAt.comp u (g.contMDiff u)
    exact norm.inv₀ fun u => norm_ne_zero_iff.mpr (gne u)
  have smooth : ContMDiff (𝓡 s) 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 1))) ∞
      fun u => ‖g u‖⁻¹ • g u := inverse.smul g.contMDiff
  let ψ : C(HandleSphere (s + 1), HandleSphere (s + 1)) :=
    ⟨fun u => ⟨‖g u‖⁻¹ • g u, unit _ (gne u)⟩, smooth.continuous.subtype_mk _⟩
  refine ⟨ψ, smooth.codRestrict_sphere fun u => unit _ (gne u), ⟨?_⟩⟩
  let line : I × HandleSphere (s + 1) → EuclideanSpace ℝ (Fin (s + 1)) := fun q =>
    (1 - (q.1 : ℝ)) • (φ q.2).1 + (q.1 : ℝ) • g q.2
  have linec : Continuous line := by
    have t : Continuous fun q : I × HandleSphere (s + 1) => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub t).smul (f.continuous.comp continuous_snd)).add
      (t.smul (g.contMDiff.continuous.comp continuous_snd))
  refine
    { toFun := fun q => ⟨‖line q‖⁻¹ • line q, unit _ (nonzero q.1 q.2)⟩
      continuous_toFun := ((linec.norm.inv₀ fun q =>
        norm_ne_zero_iff.mpr (nonzero q.1 q.2)).smul linec).subtype_mk _
      map_zero_left := fun u => ?_
      map_one_left := fun u => ?_ }
  · refine Subtype.ext ?_
    change ‖line (0, u)‖⁻¹ • line (0, u) = (φ u).1
    have e : line (0, u) = (φ u).1 := by simp [line]
    rw [e, mem_sphere_zero_iff_norm.mp (φ u).2, inv_one, one_smul]
  · refine Subtype.ext ?_
    change ‖line (1, u)‖⁻¹ • line (1, u) = ‖g u‖⁻¹ • g u
    have e : line (1, u) = g u := by simp [line]
    rw [e]

def IsSmoothRotationMap (b : C(HandleSphere (s + 1), Rotations k)) : Prop :=
  ∀ i j, ContMDiff (𝓡 s) 𝓘(ℝ, ℝ) ∞ fun u => (b u : Matrix (Fin k) (Fin k) ℝ) i j

theorem IsSmoothRotationMap.comp {b : C(HandleSphere (s + 1), Rotations k)}
    (hb : IsSmoothRotationMap b) {ψ : C(HandleSphere (s + 1), HandleSphere (s + 1))}
    (hψ : ContMDiff (𝓡 s) (𝓡 s) ∞ ψ) : IsSmoothRotationMap (b.comp ψ) :=
  fun i j => (hb i j).comp hψ

theorem contMDiff_rotationAction {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {A : X → Matrix (Fin k) (Fin k) ℝ} {v : X → Fin k → ℝ}
    (hA : ∀ i j, ContMDiff J 𝓘(ℝ, ℝ) ∞ fun x => A x i j)
    (hv : ContMDiff J 𝓘(ℝ, Fin k → ℝ) ∞ v) :
    ContMDiff J 𝓘(ℝ, Fin k → ℝ) ∞ fun x => A x *ᵥ v x := by
  refine contMDiff_pi_module_iff.mpr fun i => ?_
  change ContMDiff J 𝓘(ℝ, ℝ) ∞ fun x => ∑ j, A x i j * v x j
  refine contMDiff_finsetSum fun j _ => ?_
  exact (hA i j).mul ((contMDiff_pi_module_iff.mp hv) j)

def twistDiffeomorph (M : OrientedHomotopySphere.{u} s)
    (e : M.space ≃ₘ⟮closedModel s, 𝓡 s⟯ HandleSphere (s + 1))
    (b : C(HandleSphere (s + 1), Rotations k)) (hb : IsSmoothRotationMap b) :
    Diffeomorph ((closedModel s).prod 𝓘(ℝ, Fin k → ℝ)) ((𝓡 s).prod 𝓘(ℝ, Fin k → ℝ))
      (M.space × (Fin k → ℝ)) (HandleSphere (s + 1) × (Fin k → ℝ)) ∞ where
  toFun p := (e p.1, (b (e p.1) : Matrix (Fin k) (Fin k) ℝ) *ᵥ p.2)
  invFun q := (e.symm q.1, (b q.1 : Matrix (Fin k) (Fin k) ℝ)ᵀ *ᵥ q.2)
  left_inv p := by
    refine Prod.ext (e.symm_apply_apply p.1) ?_
    change (b (e p.1) : Matrix (Fin k) (Fin k) ℝ)ᵀ *ᵥ
      ((b (e p.1) : Matrix (Fin k) (Fin k) ℝ) *ᵥ p.2) = p.2
    rw [mulVec_mulVec, rotations_transpose_mul, one_mulVec]
  right_inv q := by
    refine Prod.ext (e.apply_symm_apply q.1) ?_
    change (b (e (e.symm q.1)) : Matrix (Fin k) (Fin k) ℝ) *ᵥ
      ((b q.1 : Matrix (Fin k) (Fin k) ℝ)ᵀ *ᵥ q.2) = q.2
    rw [e.apply_symm_apply, mulVec_mulVec, rotations_mul_transpose, one_mulVec]
  contMDiff_toFun := by
    have first : ContMDiff ((closedModel s).prod 𝓘(ℝ, Fin k → ℝ)) (𝓡 s) ∞
        fun p : M.space × (Fin k → ℝ) => e p.1 := e.contMDiff.comp contMDiff_fst
    exact first.prodMk (contMDiff_rotationAction (fun i j => (hb i j).comp first) contMDiff_snd)
  contMDiff_invFun := by
    have first : ContMDiff ((𝓡 s).prod 𝓘(ℝ, Fin k → ℝ)) (closedModel s) ∞
        fun q : HandleSphere (s + 1) × (Fin k → ℝ) => e.symm q.1 :=
      e.symm.contMDiff.comp contMDiff_fst
    have base : ContMDiff ((𝓡 s).prod 𝓘(ℝ, Fin k → ℝ)) (𝓡 s) ∞
        fun q : HandleSphere (s + 1) × (Fin k → ℝ) => q.1 := contMDiff_fst
    exact first.prodMk (contMDiff_rotationAction (A := fun q =>
      (b q.1 : Matrix (Fin k) (Fin k) ℝ)ᵀ)
      (fun i j => ((hb j i).comp base).congr fun q => rfl) contMDiff_snd)

theorem isSmoothOpenEmbedding_twist (M : OrientedHomotopySphere.{u} s)
    (e : M.space ≃ₘ⟮closedModel s, 𝓡 s⟯ HandleSphere (s + 1))
    (b : C(HandleSphere (s + 1), Rotations (k + 1))) (hb : IsSmoothRotationMap b) :
    IsSmoothOpenEmbedding ((closedModel s).prod 𝓘(ℝ, Fin (k + 1) → ℝ))
      𝓘(ℝ, Fin (s + (k + 1)) → ℝ) (radialTube ∘ twistDiffeomorph M e b hb) := by
  have tube := isSmoothOpenEmbedding_radialTube (n := s) (k := k)
  refine ⟨tube.isOpenEmbedding.comp (twistDiffeomorph M e b hb).toHomeomorph.isOpenEmbedding,
    fun p => ?_⟩
  have inner := (twistDiffeomorph M e b hb).isLocalDiffeomorph p
  have outer := tube.isLocalDiffeomorph (twistDiffeomorph M e b hb p)
  exact IsLocalDiffeomorphAt.comp (hf := inner) (hg := outer)

theorem exists_twisted_framedEmbedding (hs : 0 < s) (hk : s < k)
    (M : OrientedHomotopySphere.{u} s)
    (e : M.space ≃ₘ⟮closedModel s, 𝓡 s⟯ HandleSphere (s + 1))
    (b : C(HandleSphere (s + 1), Rotations (k + 1))) (hb : IsSmoothRotationMap b)
    (null : (collapseMap b).HomotopicRel (ContinuousMap.const _ OnePoint.infty)
      {(OnePoint.infty : Ambient s k)}) :
    ∃ (F : FramedEmbedding M (k + 1)) (r : (Fin (k + 1) → ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ)),
      (∀ p, F.tube p = radialTube (e p.1,
        (b (e p.1) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ r p.2)) ∧
      F.datum.cls = Quotient.mk _ GenLoop.const := by
  obtain ⟨F, r, hF⟩ := exists_framedEmbedding_of_isSmoothOpenEmbedding M hs
    (by omega : 1 ≤ k + 1) _ (isSmoothOpenEmbedding_twist M e b hb)
  refine ⟨F, r, hF, ?_⟩
  have : NeZero (s + (k + 1)) := ⟨by omega⟩
  have : Nonempty (Fin (s + (k + 1))) := ⟨⟨0, by omega⟩⟩
  rw [F.cls_datum]
  let back : C(Frames k, Frames k) := r.symm.toHomeomorph.onePointCongr
  let cube : C(Fin (s + (k + 1)) → I, Ambient s k) :=
    ⟨extend (cubeEmbedding (s + (k + 1))) (fun x => (x : Ambient s k)) fun _ => OnePoint.infty,
      continuous_extend_onePoint (isOpenEmbedding_cubeEmbedding _) continuous_id fun _ hK => hK⟩
  have value : ∀ z, (pontryaginThomLoop F).1 z = back (collapseMap b (cube z)) := by
    intro z
    have tube : ∀ p : M.space × (Fin (k + 1) → ℝ),
        collapseMap b ((F.tube p : Fin (s + (k + 1)) → ℝ) : Ambient s k) =
          (r p.2 : Frames k) := by
      intro p
      rw [hF p]
      exact collapseMap_tube b (e p.1) (r p.2)
    have emb : Injective (cubeEmbedding (s + (k + 1)) ∘ F.tube) :=
      (isOpenEmbedding_cubeEmbedding _).injective.comp
        F.isSmoothOpenEmbedding.isOpenEmbedding.injective
    change extend (cubeEmbedding (s + (k + 1)) ∘ F.tube)
      (fun p => (p.2 : Frames k)) (fun _ => OnePoint.infty) z = back (collapseMap b (cube z))
    by_cases h : ∃ p, cubeEmbedding (s + (k + 1)) (F.tube p) = z
    · obtain ⟨p, rfl⟩ := h
      have c : cube (cubeEmbedding (s + (k + 1)) (F.tube p)) =
          (F.tube p : Ambient s k) :=
        (isOpenEmbedding_cubeEmbedding _).injective.extend_apply
          (fun x => (x : Ambient s k)) (fun _ => OnePoint.infty) (F.tube p)
      rw [c, tube p]
      change _ = ((r.symm (r p.2) : Fin (k + 1) → ℝ) : Frames k)
      rw [r.symm_apply_apply]
      exact emb.extend_apply (fun p => (p.2 : Frames k)) (fun _ => OnePoint.infty) p
    · have outside : collapseMap b (cube z) = OnePoint.infty := by
        by_cases hz : z ∈ range (cubeEmbedding (s + (k + 1)))
        · obtain ⟨y, rfl⟩ := hz
          have c : cube (cubeEmbedding (s + (k + 1)) y) = (y : Ambient s k) :=
            (isOpenEmbedding_cubeEmbedding _).injective.extend_apply
              (fun x => (x : Ambient s k)) (fun _ => OnePoint.infty) y
          rw [c]
          refine collapseMap_outside b _ fun u v hy => ?_
          refine h ⟨(e.symm u, r.symm ((b u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)ᵀ *ᵥ v)),
            congrArg _ ?_⟩
          rw [hF, ← OnePoint.coe_injective hy]
          refine congrArg radialTube (Prod.ext (e.apply_symm_apply u) ?_)
          change (b (e (e.symm u)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ
            r (r.symm ((b u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)ᵀ *ᵥ v)) = v
          rw [e.apply_symm_apply, r.apply_symm_apply, mulVec_mulVec, rotations_mul_transpose,
            one_mulVec]
        · have c : cube z = OnePoint.infty :=
            extend_apply' (f := cubeEmbedding (s + (k + 1))) (fun x => (x : Ambient s k))
              (fun _ => OnePoint.infty) z hz
          rw [c, collapseMap_infty]
      rw [outside]
      exact extend_apply' (f := cubeEmbedding (s + (k + 1)) ∘ F.tube)
        (fun p => (p.2 : Frames k)) (fun _ => OnePoint.infty) z h
  have bdry : ∀ z ∈ Cube.boundary (Fin (s + (k + 1))), cube z = OnePoint.infty := fun z hz =>
    extend_apply' (f := cubeEmbedding (s + (k + 1))) (fun x => (x : Ambient s k))
      (fun _ => OnePoint.infty) z (cubeEmbedding_boundary hz)
  obtain ⟨H⟩ := null
  refine Quotient.sound ⟨{
    toFun := fun q => back (H (q.1, cube q.2))
    continuous_toFun := back.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (cube.continuous.comp continuous_snd)))
    map_zero_left := fun z => by
      change back (H (0, cube z)) = (pontryaginThomLoop F).1 z
      rw [H.apply_zero, value]
    map_one_left := fun z => by
      change back (H (1, cube z)) = OnePoint.infty
      rw [H.apply_one]
      rfl
    prop' := fun t z hz => by
      change back (H (t, cube z)) = (pontryaginThomLoop F).1 z
      rw [bdry z hz, H.eq_fst t (mem_singleton _), value, bdry z hz] }⟩

end Novikov.HomotopySphere.EvenSurgery
