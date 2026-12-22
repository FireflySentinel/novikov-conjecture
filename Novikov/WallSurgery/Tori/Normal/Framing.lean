module

public import Novikov.WallSurgery.Tori.Normal.FramingLift
public import Novikov.WallSurgery.Tori.Normal.FramingChain
public import Novikov.WallSurgery.Tori.Normal.FramingSection
public import Novikov.WallSurgery.Tori.Normal.FrameRep
public import Novikov.WallSurgery.Tori.Normal.RelHomotopy
public import Novikov.WallSurgery.Tori.Normal.StructureCover
public import Novikov.WallSurgery.Tori.Normal.TubeExists
public import Novikov.WallSurgery.Tori.Normal.TubeEmbed

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval Topology.Homotopy
open Matrix

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

namespace TubeData

variable {k n K : ℕ} {y : StructureRep k n} (d : TubeData y K)

theorem twistedEmbedding_of_frame {γ : Twist k K}
    (γs : EuclideanSpace ℝ (Fin k) → (Fibre K →L[ℝ] Fibre K)) (hγs : ContDiff ℝ ∞ γs)
    (hγ : ∀ u : HandleSphere k, (γ u : Fibre K →L[ℝ] Fibre K) = γs u)
    (A : C(Disc k, Fibre K →L[ℝ] EuclideanSpace ℝ (Fin (n + k + 2 + K))))
    (hAi : ∀ u, Injective (A u))
    (hAs : ∀ (u : Disc k) (s : HandleSphere k), 1 / 2 ≤ ‖(u : EuclideanSpace ℝ (Fin k))‖ →
      (u : EuclideanSpace ℝ (Fin k)) =
        ‖(u : EuclideanSpace ℝ (Fin k))‖ • (s : EuclideanSpace ℝ (Fin k)) →
      A u = (fibreInclusion k n K).comp (γs s))
    (G₀ G₁ : C(y.manifold, NormalGrass (n + k + 2 + K) K))
    (hA₁ : ∀ x w, Matrix.toEuclideanCLM (𝕜 := ℝ) (G₁ x).1 (A (discPoint (d.disc x)) w) =
      A (discPoint (d.disc x)) w)
    (hrel : G₁.HomotopicRel G₀ {x | 5 / 8 ≤ nrm x})
    (S : TubeLift k n K →L[ℝ] TubeLift k n K) (hS : Injective S)
    (hSr : ∀ w : Fibre K, S (0, w) = (0, w))
    (hQD : ∀ x v, ∃ u, d.deriv x v = S u ∧ (G₀ x).1 *ᵥ gaussCoords k n K (u, 0) = 0)
    (hQw : ∀ x w, (G₀ x).1 *ᵥ gaussCoords k n K (0, w) = 0) :
    Nonempty (TwistedEmbedding K γ y) := by
  set Z : Set y.manifold := {x | 5 / 8 ≤ nrm x} with hZ
  have hZc : IsClosed Z := isClosed_le continuous_const continuous_nrm
  have hnorm : ∀ x, ‖d.disc x‖ ≤ 1 := fun x =>
    d.norm_disc_le_of_le (by norm_num) (norm_coe_disc_le _)
  obtain ⟨H⟩ := hrel
  set Pm : C(I × y.manifold, EuclideanSpace ℝ (Fin (n + k + 2 + K)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + k + 2 + K))) :=
    ⟨fun q => Matrix.toEuclideanCLM (𝕜 := ℝ) (H q).1, by
      have h : Continuous ((Matrix.toEuclideanCLM (n := Fin (n + k + 2 + K))
          (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap) :=
        LinearMap.continuous_of_finiteDimensional _
      exact h.comp (continuous_subtype_val.comp H.continuous)⟩ with hPm
  have hidem : ∀ q v, Pm q (Pm q v) = Pm q v := by
    intro q v
    have h : Matrix.toEuclideanCLM (𝕜 := ℝ) (H q).1 * Matrix.toEuclideanCLM (𝕜 := ℝ) (H q).1 =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (H q).1 := by
      rw [← map_mul, (H q).2.2.1]
    exact DFunLike.congr_fun h v
  have hst : ∀ x ∈ Z, ∀ t, Pm (t, x) = Pm (0, x) := by
    intro x hx t
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (H (t, x)).1 =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (H (0, x)).1
    rw [show H (t, x) = G₁ x from H.eq_fst t hx, H.apply_zero]
  obtain ⟨T, hT, hTZ'⟩ := exists_transport Pm hidem
  have hTZ : ∀ x ∈ Z, T x = ContinuousLinearMap.id ℝ _ := fun x hx => hTZ' x (hst x hx)
  have h0 : ∀ x, Pm (0, x) = Matrix.toEuclideanCLM (𝕜 := ℝ) (G₁ x).1 := fun x => by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (H (0, x)).1 = _
    rw [H.apply_zero]
  have h1 : ∀ x, Pm (1, x) = Matrix.toEuclideanCLM (𝕜 := ℝ) (G₀ x).1 := fun x => by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (H (1, x)).1 = _
    rw [H.apply_one]
  have hdc : Continuous d.disc := d.contMDiff_disc.continuous
  set sg₀ : C(y.manifold, Fibre K →L[ℝ] EuclideanSpace ℝ (Fin (n + k + 2 + K))) :=
    ⟨fun x => (T x).comp (A (discPoint (d.disc x))),
      T.continuous.clm_comp (A.continuous.comp (continuous_discPoint.comp hdc))⟩ with hsg₀
  have hmem : ∀ x w, Pm (0, x) (A (discPoint (d.disc x)) w) = A (discPoint (d.disc x)) w :=
    fun x w => by
      rw [h0]
      exact hA₁ x w
  have hfix : ∀ x w, Matrix.toEuclideanCLM (𝕜 := ℝ) (G₀ x).1 (sg₀ x w) = sg₀ x w := by
    intro x w
    rw [← h1]
    exact (hT x).mapsTo (hmem x w)
  have hinj : ∀ x, Injective (sg₀ x) := by
    intro x a b hab
    exact hAi _ ((hT x).injOn (hmem x a) (hmem x b) hab)
  set O : Set y.manifold := {x | 1 / 2 < ‖d.disc x‖} with hO
  have hOo : IsOpen O := isOpen_lt continuous_const hdc.norm
  have hZO : Z ⊆ O := fun x hx => by
    change 1 / 2 < ‖d.disc x‖
    rw [d.norm_disc_of_le hx]
    exact lt_of_lt_of_le (by norm_num) hx
  set g : y.manifold → Fibre K →L[ℝ] EuclideanSpace ℝ (Fin (n + k + 2 + K)) := fun x =>
    (fibreInclusion k n K).comp (γs (‖d.disc x‖⁻¹ • d.disc x)) with hg
  have hgs : ContMDiffOn (manifoldModel (k + n))
      𝓘(ℝ, Fibre K →L[ℝ] EuclideanSpace ℝ (Fin (n + k + 2 + K))) ∞ g O := by
    have h₁ : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin k) =>
        (fibreInclusion k n K).comp (γs (‖v‖⁻¹ • v))) {v | v ≠ 0} := by
      intro v hv
      refine ContDiffAt.contDiffWithinAt ?_
      have h₂ : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin k) => ‖v‖⁻¹ • v) v :=
        ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.2 hv)).smul contDiffAt_id
      exact contDiffAt_const.clm_comp (hγs.contDiffAt.comp v h₂)
    refine h₁.contMDiffOn.comp d.contMDiff_disc.contMDiffOn fun x hx => ?_
    change d.disc x ≠ 0
    exact norm_pos_iff.1 (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx)
  have hdir : ∀ x (u : HandleSphere k), 5 / 8 ≤ nrm x →
      ((y.map x).1 : EuclideanSpace ℝ (Fin k)) = nrm x • (u : EuclideanSpace ℝ (Fin k)) →
      ‖d.disc x‖⁻¹ • d.disc x = u := by
    intro x u hx hu
    rw [d.norm_disc_of_le hx, (d.near x hx).1, hu]
    exact inv_smul_smul₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5 / 8) hx).ne' _
  have hgZ : ∀ x ∈ Z, g x = sg₀ x := by
    intro x hx
    obtain ⟨u, hu⟩ := exists_direction_of_nrm (y := y) (x := x) hx
    have h₁ : (discPoint (d.disc x) : EuclideanSpace ℝ (Fin k)) = d.disc x :=
      discPoint_of_le (hnorm x)
    have h₂ : d.disc x = nrm x • (u : EuclideanSpace ℝ (Fin k)) := (d.near x hx).1.trans hu
    have h₃ : ‖d.disc x‖ = nrm x := d.norm_disc_of_le hx
    have h₄ := hAs (discPoint (d.disc x)) u
      (by rw [h₁, h₃]; exact le_trans (by norm_num) hx) (by rw [h₁, h₃]; exact h₂)
    change (fibreInclusion k n K).comp (γs (‖d.disc x‖⁻¹ • d.disc x)) =
      (T x).comp (A (discPoint (d.disc x)))
    rw [hdir x u hx hu, hTZ x hx, ContinuousLinearMap.id_comp, h₄]
  have hQ : ∀ x u, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (G₀ x).1 u‖ ≤ ‖u‖ := by
    intro x u
    have hs : IsStarProjection (Matrix.toEuclideanCLM (𝕜 := ℝ) (G₀ x).1) := by
      refine IsStarProjection.map ?_ (Matrix.toEuclideanCLM (n := Fin (n + k + 2 + K)) (𝕜 := ℝ))
      refine ⟨(G₀ x).2.2.1, ?_⟩
      change star (G₀ x).1 = (G₀ x).1
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (G₀ x).2.1
    refine (ContinuousLinearMap.le_opNorm _ u).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le _ hs)
  obtain ⟨sg, hsgs, hsgZ, hsg⟩ := exists_smooth_section
    (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (G₀ x).1) hQ sg₀ hfix hinj Z hZc g O hOo hZO hgs hgZ
  set τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K :=
    fun x => S.comp ((liftProjection k n K).comp (sg x)) with hτ
  have hτs : ContMDiff (manifoldModel (k + n)) 𝓘(ℝ, Fibre K →L[ℝ] TubeLift k n K) ∞ τ := by
    have h : ContDiff ℝ ∞ fun B : Fibre K →L[ℝ] EuclideanSpace ℝ (Fin (n + k + 2 + K)) =>
        S.comp ((liftProjection k n K).comp B) :=
      contDiff_const.clm_comp (contDiff_const.clm_comp contDiff_id)
    exact h.contMDiff.comp hsgs
  have hτγ : IsTwisted τ γ := by
    intro x u hx hu
    refine ContinuousLinearMap.ext fun w => ?_
    change S (liftProjection k n K (sg x w)) = (0, (γ u : Fibre K →L[ℝ] Fibre K) w)
    have h : sg x = (fibreInclusion k n K).comp (γs u) := by
      rw [hsgZ x hx]
      change (fibreInclusion k n K).comp (γs (‖d.disc x‖⁻¹ • d.disc x)) = _
      rw [hdir x u hx hu]
    rw [h, hγ]
    change S (liftProjection k n K (fibreInclusion k n K (γs u w))) = _
    rw [liftProjection_fibreInclusion, hSr]
  refine d.twistedEmbedding hτs hτγ fun x => ?_
  choose u hu using hQD x
  set D : (Fin (k + n) → ℝ) →L[ℝ] TubeLift k n K := d.deriv x with hD
  set R : TubeLift k n K ≃L[ℝ] TubeLift k n K :=
    (LinearEquiv.ofInjectiveOfFinrankEq (S : TubeLift k n K →ₗ[ℝ] TubeLift k n K) hS
      rfl).toContinuousLinearEquiv with hR
  have hRS : ∀ z, R z = S z := fun _ => rfl
  set D' : (Fin (k + n) → ℝ) →L[ℝ] TubeLift k n K :=
    (R.symm : TubeLift k n K →L[ℝ] TubeLift k n K).comp D with hD'
  have hSD : S.comp D' = D := by
    refine ContinuousLinearMap.ext fun v => ?_
    change S (R.symm (D v)) = D v
    rw [← hRS, R.apply_symm_apply]
  have hD'u : ∀ v, D' v = u v := fun v => by
    change R.symm (D v) = u v
    rw [R.symm_apply_eq, hRS]
    exact (hu v).1
  have hD'i : Injective D' := R.symm.injective.comp (d.injective_deriv x)
  rw [← hSD]
  exact injective_coprod_of_normal S hS D' hD'i (G₀ x).1
    (fun v => by rw [hD'u]; exact (hu v).2) (hQw x) (sg x) (hsg x)

end TubeData

theorem exists_twistedEmbedding_cover (k n : ℕ) (h : k + n = 6 ∧ 1 ≤ k ∧ k ≤ 4 ∨ k = 0 ∧ 6 ≤ n) :
    ∃ K : ℕ, k + n + 2 ≤ K ∧ ∃ (ι : Type) (_ : Finite ι) (γ : ι → Twist k K),
      ∀ y : StructureRep k n, ∃ l : ℕ, l ≠ 0 ∧ ∃ y' : StructureRep k n,
        IsStructureCover (fun _ => l) y' y ∧ ∃ i, Nonempty (TwistedEmbedding K (γ i) y') := by
  set K := 2 * (k + n) + 2 with hK
  have hKn : n + k + 2 ≤ K := by omega
  obtain ⟨S, hS, hmem⟩ := exists_finite_classes h hK
  have hframe := fun κ : S => exists_frame_representative (fibreProjection k n K) (fibreInclusion k n K)
    (injective_fibreInclusion k n K) (fibreProjection_fibreInclusion k n K) (discCube k)
    (discCube_mem_boundary_iff k) κ.1.out
  choose γ γs A hγs hγ hAi hAm hAs using hframe
  refine ⟨K, by omega, S, hS.to_subtype, γ, fun y => ?_⟩
  obtain ⟨d⟩ := exists_tubeData y
  change TubeData y K at d
  obtain ⟨f, hrel, hbase, l, hl, c₁, hnull⟩ := d.exists_gauss_lift hKn
  have h0 := genLoopHomotopic_of_nullhomotopy f l c₁ hnull
  have hc₁ : loopClass c₁ ∈ S := by
    refine hmem c₁ ?_
    intro _
    have e : loopClass (f 0) = loopClass c₁ := Quotient.sound h0
    exact e ▸ hbase
  set κ : S := ⟨loopClass c₁, hc₁⟩ with hκ
  have hc : GenLoop.Homotopic c₁ κ.1.out := Quotient.exact (Quotient.out_eq (loopClass c₁)).symm
  obtain ⟨y', p, hp⟩ := exists_isStructureCover_general y (fun _ => l) (fun _ => hl)
  obtain ⟨d', hd'⟩ := exists_tubeData_cover d hl p hp
  set pc : C(y'.manifold, y.manifold) := ⟨p, hp.1.contMDiff.continuous⟩ with hpc
  obtain ⟨G₁, hG₁, hfar₀, hfar₁, hhom⟩ := d.homotopicRel_cover d' f hrel c₁ κ.1.out hnull hc pc
    hp.2.1
  set G₀ : C(y'.manifold, NormalGrass (n + k + 2 + K) K) := d.gaussP.comp pc with hG₀
  have hz : G₁.HomotopicRel G₀ {x | 5 / 8 ≤ TubeData.nrm x} :=
    homotopicRel_collarZone y' G₁ G₀ (fibreProjection k n K) hfar₁ hfar₀ hhom
  refine ⟨l, hl, y', ⟨p, hp⟩, κ, ?_⟩
  set sc : TubeLift k n K →L[ℝ] TubeLift k n K :=
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).prodMap
      ((l : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ))).prodMap
        (ContinuousLinearMap.id ℝ (Fibre K)) with hsc
  have hsci : Injective sc := by
    have hl' : (l : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hl)
    have h₁ : Injective fun a : Fin n → ℝ => (l : ℝ)⁻¹ • a := smul_right_injective _ hl'
    exact (injective_id.prodMap h₁).prodMap injective_id
  have hscr : ∀ w : Fibre K, sc (0, w) = (0, w) := fun w => by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change (l : ℝ)⁻¹ • (0 : Fin n → ℝ) = 0
    exact smul_zero _
  refine d'.twistedEmbedding_of_frame (γs κ) (hγs κ) (hγ κ) (A κ) (hAi κ) (hAs κ) G₀ G₁ ?_ hz
    sc hsci hscr ?_ ?_
  · intro x w
    have e : G₁ x = κ.1.out (discCube k (discPoint ((4 : ℝ) •
        (discPoint (d'.disc x) : EuclideanSpace ℝ (Fin k))))) := by
      rw [hG₁, discPoint_of_le (d'.norm_disc_le_of_le (by norm_num) (norm_coe_disc_le _))]
    rw [e]
    exact hAm κ (discPoint (d'.disc x)) w
  · intro x v
    refine ⟨d.deriv (p x) (mfderiv (manifoldModel (k + n)) (manifoldModel (k + n)) p x v),
      (hd' x).2.2 v, ?_⟩
    exact d.gaussP_mulVec (p x) (mfderiv (manifoldModel (k + n)) (manifoldModel (k + n)) p x v, 0)
  · intro x w
    have h := d.gaussP_mulVec (p x) (0, w)
    change (d.gaussP (p x)).1 *ᵥ gaussCoords k n K (d.deriv (p x) 0, w) = 0 at h
    rw [map_zero] at h
    exact h

end Novikov.WallSurgery.Tori
