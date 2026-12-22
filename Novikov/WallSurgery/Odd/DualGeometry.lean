module

public import Novikov.WallSurgery.Odd.DualHomology
public import Novikov.WallSurgery.Odd.DualFraming
public import Novikov.WallSurgery.Odd.DualOrientation
public import Novikov.WallSurgery.Even.Ends
public import Novikov.WallSurgery.Odd.FramedHomotopy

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
  HandleSphere openUnitBall IsSmoothOpenEmbedding)

universe u

section DualGeometry

section Families

variable {π : Type} [Group π] {Y : Type u} [TopologicalSpace Y] {U : UniversalCover π Y}
  {M : Type u} [TopologicalSpace M] {φ : C(M, Y)} {k : ℕ}

def liftOff_family {D : Type*} [TopologicalSpace D] (C : Set M) (l : C(D, Cover U φ))
    (h : ∀ x, (l x).1.1 ∈ Cᶜ) : C(D, Cover U (offMap φ C)) :=
  ⟨fun x => ⟨(⟨(l x).1.1, h x⟩, (l x).1.2), (l x).2⟩,
    (((continuous_fst.comp (continuous_subtype_val.comp l.continuous)).subtype_mk _).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp l.continuous))).subtype_mk _⟩

theorem liftOff_family_eq {D : Type*} [TopologicalSpace D] (C : Set M) (l : C(D, Cover U φ))
    (h : ∀ x, (l x).1.1 ∈ Cᶜ) (l' : C(HandleSphere (k + 1), Cover U φ))
    (h' : ∀ x, (l' x).1.1 ∈ Cᶜ) {x : D} {y : HandleSphere (k + 1)} (e : l x = l' y) :
    liftOff_family C l h x = liftOff C l' h' y := by
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
  · exact congrArg (fun q => q.1.1) e
  · exact congrArg (fun q => q.1.2) e

end Families

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

theorem fibreScale_inverse {m : ℕ} {a : ℝ} (ha : 0 < a) (u : EuclideanSpace ℝ (Fin m))
    (hu : a * ‖u‖ < 1) :
    Novikov.HomotopySphere.OddSurgery.Representation.fibreScale a ((Real.sqrt (1 - a ^ 2 * ‖u‖ ^ 2))⁻¹ • u) = u := by
  have h1 : 0 < 1 - a ^ 2 * ‖u‖ ^ 2 := by
    have h0 : 0 ≤ a * ‖u‖ := mul_nonneg ha.le (norm_nonneg _)
    nlinarith
  have hs : 0 < Real.sqrt (1 - a ^ 2 * ‖u‖ ^ 2) := Real.sqrt_pos.2 h1
  have hn : ‖(Real.sqrt (1 - a ^ 2 * ‖u‖ ^ 2))⁻¹ • u‖ ^ 2 =
      ‖u‖ ^ 2 / (1 - a ^ 2 * ‖u‖ ^ 2) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, mul_pow, inv_pow, Real.sq_sqrt h1.le]
    ring
  have h2 : Real.sqrt (1 + a ^ 2 * ‖(Real.sqrt (1 - a ^ 2 * ‖u‖ ^ 2))⁻¹ • u‖ ^ 2) =
      (Real.sqrt (1 - a ^ 2 * ‖u‖ ^ 2))⁻¹ := by
    have e : 1 + a ^ 2 * (‖u‖ ^ 2 / (1 - a ^ 2 * ‖u‖ ^ 2)) = (1 - a ^ 2 * ‖u‖ ^ 2)⁻¹ := by
      field_simp
      ring
    rw [hn, e, Real.sqrt_inv]
  unfold Novikov.HomotopySphere.OddSurgery.Representation.fibreScale
  rw [h2, inv_inv, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_dual_tube_geometry (hk : 2 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    {P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z}
    {T : SurgeryTube P.manifold (k + 1) k} {s : Surgery T Q.manifold}
    {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B} (τ : SurgeryTrace T s c)
    (G : NormalBordism P.toNormalMap Q.toNormalMap c) {r : ℕ}
    (f : Fin (r + 1) → FramedTube U P.map k) (hf : P.IsTubeSystem f)
    {a : ℝ} (ha : 0 < a)
    (R : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (h0 : ∀ p, (f 0 p).1.1 = T.toFun (p.1, R (Novikov.HomotopySphere.OddSurgery.Representation.fibreScale a p.2))) :
    ∃ (g : Fin (r + 1) → FramedTube U Q.map k) (hg : Q.IsTubeSystem g)
      (h : Cover U (offMap P.map (coreUnion f)) ≃ₜ Cover U (offMap Q.map (coreUnion g)))
      (δ : ℤˣ),
      (∀ (γ : Multiplicative (Fin d → ℤ)) x, h (γ • x) = γ • h x) ∧
      ((Cover.map U (offMap Q.map (coreUnion g))).comp
        (h : C(Cover U (offMap P.map (coreUnion f)), _))).Homotopic
        (Cover.map U (offMap P.map (coreUnion f))) ∧
      (sphereImage (liftOff (coreUnion g) (boundarySpheres g (.inl 0)) (hg.boundary_notMem _)) :
          Homology ℤ (Cover U (offMap Q.map (coreUnion g))) k) =
        ((δ : ℤ) * sign k) • Homology.map ℤ (h : C(Cover U (offMap P.map (coreUnion f)), _)) k
          (sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inr 0))
            (hf.boundary_notMem _))) ∧
      (sphereImage (liftOff (coreUnion g) (boundarySpheres g (.inr 0)) (hg.boundary_notMem _)) :
          Homology ℤ (Cover U (offMap Q.map (coreUnion g))) k) =
        (δ : ℤ) • Homology.map ℤ (h : C(Cover U (offMap P.map (coreUnion f)), _)) k
          (sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inl 0))
            (hf.boundary_notMem _))) ∧
      ∀ i, i ≠ 0 →
        (sphereImage (liftOff (coreUnion g) (boundarySpheres g (.inl i)) (hg.boundary_notMem _)) :
            Homology ℤ (Cover U (offMap Q.map (coreUnion g))) k) =
          Homology.map ℤ (h : C(Cover U (offMap P.map (coreUnion f)), _)) k
            (sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inl i))
              (hf.boundary_notMem _))) ∧
        (sphereImage (liftOff (coreUnion g) (boundarySpheres g (.inr i)) (hg.boundary_notMem _)) :
            Homology ℤ (Cover U (offMap Q.map (coreUnion g))) k) =
          Homology.map ℤ (h : C(Cover U (offMap P.map (coreUnion f)), _)) k
            (sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inr i))
              (hf.boundary_notMem _))) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hR0 : ∀ v : EuclideanSpace ℝ (Fin (k + 1)), v ≠ 0 → R (Novikov.HomotopySphere.OddSurgery.Representation.fibreScale a v) ≠ 0 := by
    intro v hv
    rw [Ne, map_eq_zero_iff R R.injective]
    exact smul_ne_zero (inv_ne_zero (Novikov.HomotopySphere.OddSurgery.Representation.sqrt_fibreScale_pos
      a v).ne') hv
  have hTinj := T.isSmoothOpenEmbedding.isOpenEmbedding.injective
  have hinner : ∀ (x : HandleSphere (k + 1)) (v : EuclideanSpace ℝ (Fin (k + 1))),
      a * ‖v‖ < 1 → ∃ p, (f 0 p).1.1 = T.toFun (x, v) := by
    intro x v hv
    have hv' : a * ‖R.symm v‖ < 1 := by rwa [R.symm.norm_map]
    refine ⟨(x, (Real.sqrt (1 - a ^ 2 * ‖R.symm v‖ ^ 2))⁻¹ • R.symm v), ?_⟩
    rw [h0, fibreScale_inverse ha _ hv', R.apply_symm_apply]
  have hcore : T.core = range fun x => (f 0 (x, 0)).1.1 := by
    refine congrArg range (funext fun x => ?_)
    rw [h0]
    refine congrArg (fun v => T.toFun (x, v)) ?_
    change 0 = R (Novikov.HomotopySphere.OddSurgery.Representation.fibreScale a 0)
    rw [show Novikov.HomotopySphere.OddSurgery.Representation.fibreScale a (0 : EuclideanSpace ℝ (Fin (k + 1))) = 0 from smul_zero _, map_zero]
  have hdisj : ∀ i, i ≠ 0 → ∀ p q, (f i p).1.1 ≠ (f 0 q).1.1 := fun i hi p q e =>
    disjoint_left.1 (hf.disjoint hi) (mem_range_self p) ⟨q, e.symm⟩
  have hmem : ∀ i, i ≠ 0 → ∀ p, (f i p).1.1 ∈ T.complement := by
    intro i hi p hc
    obtain ⟨x, hx⟩ := hcore ▸ (show (f i p).1.1 ∈ T.core from not_not.1 (fun h => h hc))
    exact hdisj i hi p (x, 0) hx.symm
  have hmem0 : ∀ p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), p.2 ≠ 0 →
      (f 0 p).1.1 ∈ T.complement := by
    rintro p hp ⟨x, hx⟩
    rw [h0] at hx
    exact hR0 p.2 hp (congrArg Prod.snd (hTinj hx)).symm
  have hXT : ∀ m, m ∈ (coreUnion f)ᶜ → m ∈ T.complement := by
    intro m hm hc
    rw [hcore] at hc
    exact hm (mem_iUnion.2 ⟨0, hc⟩)
  set old : C(T.complement, Q.manifold) := surgeryOldMap s with hold
  have ho : IsOpenEmbedding old := s.old_isSmoothOpenEmbedding.isOpenEmbedding
  let φ' : C(T.complement, Y) := P.map.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨H, hH1, hH2, hH3⟩ := exists_coverHomeomorph U (φ := φ') (ψ := Q.map) (old := old) ho
    (homotopic_surgeryOldMap τ G)
  let Hc : C(Cover U φ', Cover U Q.map) :=
    ⟨fun x => (H x).1, continuous_subtype_val.comp H.continuous⟩
  have hHc : ∀ x, (Hc x).1.1 = old x.1.1 := hH1
  have liftc : ∀ {D : Type} [TopologicalSpace D] (e : C(D, Cover U P.map))
      (he : ∀ p, (e p).1.1 ∈ T.complement),
      Continuous fun p => (⟨(⟨(e p).1.1, he p⟩, (e p).1.2), (e p).2⟩ : Cover U φ') := by
    intro D _ e he
    refine (Continuous.prodMk ?_ ?_).subtype_mk _
    · exact ((continuous_fst.comp (continuous_subtype_val.comp e.continuous))).subtype_mk _
    · exact continuous_snd.comp (continuous_subtype_val.comp e.continuous)
  let F : ∀ i : Fin (r + 1), i ≠ 0 →
      C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), Cover U φ') := fun i hi =>
    ⟨_, liftc (f i) (hmem i hi)⟩
  have hbelt := isSmoothOpenEmbedding_beltMap k ha R
  have hnew := s.new_isSmoothOpenEmbedding
  let bm : C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), Q.manifold) :=
    ⟨fun p => s.new (beltMap k ha R p),
      hnew.isOpenEmbedding.continuous.comp hbelt.isOpenEmbedding.continuous⟩
  obtain ⟨lam, hlam⟩ := exists_lift_handleTube U Q.map hk bm
  set σ := dualFlip k with hσ
  let rad : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun v =>
    ‖beltBall k a v‖ / Real.sqrt (1 - a ^ 2 * ‖beltBall k a v‖ ^ 2)
  have hsmall : ∀ v, a * ‖beltBall k a v‖ < 1 := by
    intro v
    have h1 : ‖(Homeomorph.unitBall (σ v) : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1 :=
      mem_ball_zero_iff.1 (Homeomorph.unitBall (σ v)).2
    have h2 : ‖beltBall k a v‖ ≤ dualScale a := by
      rw [beltBall, norm_smul, Real.norm_of_nonneg (dualScale_pos ha).le]
      exact mul_le_of_le_one_right (dualScale_pos ha).le h1.le
    refine (mul_le_mul_of_nonneg_left h2 ha.le).trans_lt ?_
    refine (mul_lt_mul_of_pos_left (dualScale_lt_inv ha) ha).trans_eq ?_
    exact mul_inv_cancel₀ ha.ne'
  have hsqrt : ∀ v, 0 < Real.sqrt (1 - a ^ 2 * ‖beltBall k a v‖ ^ 2) := by
    intro v
    refine Real.sqrt_pos.2 ?_
    have h1 := hsmall v
    have h2 : 0 ≤ a * ‖beltBall k a v‖ := mul_nonneg ha.le (norm_nonneg _)
    nlinarith
  have hbpos : ∀ v, ∃ t : ℝ, 0 < t ∧ beltBall k a v = t • σ v := by
    intro v
    have hq : (0 : ℝ) < 1 + ‖σ v‖ ^ 2 := by positivity
    refine ⟨dualScale a * (Real.sqrt (1 + ‖σ v‖ ^ 2))⁻¹,
      mul_pos (dualScale_pos ha) (inv_pos.2 (Real.sqrt_pos.2 hq)), ?_⟩
    rw [mul_smul]
    rfl
  have hbne : ∀ v, v ≠ 0 → beltBall k a v ≠ 0 := by
    intro v hv
    obtain ⟨t, ht, e⟩ := hbpos v
    rw [e]
    exact smul_ne_zero ht.ne' ((map_ne_zero_iff σ σ.injective).2 hv)
  have radpos : ∀ v, v ≠ 0 → 0 < rad v := fun v hv =>
    div_pos (norm_pos_iff.2 (hbne v hv)) (hsqrt v)
  let Ψ : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) →
      HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) := fun p =>
    (sphereRetract k (σ p.2), rad p.2 • (p.1 : EuclideanSpace ℝ (Fin (k + 1))))
  have hΨ2 : ∀ p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), p.2 ≠ 0 →
      (Ψ p).2 ≠ 0 := fun p hp =>
    smul_ne_zero (radpos p.2 hp).ne' (ne_zero_of_mem_unit_sphere p.1)
  have key : ∀ p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), ∀ hp : p.2 ≠ 0,
      s.new (beltMap k ha R p) = s.old ⟨(f 0 (Ψ p)).1.1, hmem0 _ (hΨ2 p hp)⟩ := by
    intro p hp
    refine ((s.old_eq_new _ _ _).2 ⟨hbne p.2 hp, sphereRetract k (σ p.2), ?_, ?_⟩).symm
    · change beltBall k a p.2 = ‖beltBall k a p.2‖ • _
      obtain ⟨t, ht, e⟩ := hbpos p.2
      have hσv : σ p.2 ≠ 0 := (map_ne_zero_iff σ σ.injective).2 hp
      have hr : (sphereRetract k (σ p.2) : EuclideanSpace ℝ (Fin (k + 1))) =
          ‖σ p.2‖⁻¹ • σ p.2 := by
        unfold sphereRetract
        rw [dite_eq_right hσv]
      rw [hr, e, norm_smul, Real.norm_of_nonneg ht.le, smul_smul, mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hσv), mul_one]
    · change (f 0 (Ψ p)).1.1 = T.toFun (sphereRetract k (σ p.2),
        ‖beltBall k a p.2‖ • (sphereIsometry k R p.1 : EuclideanSpace ℝ (Fin (k + 1))))
      rw [h0, coe_sphereIsometry]
      have hu : a * ‖‖beltBall k a p.2‖ • (p.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1 := by
        rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
        exact hsmall p.2
      have e : (Ψ p).2 = (Real.sqrt (1 - a ^ 2 * ‖‖beltBall k a p.2‖ •
          (p.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2))⁻¹ •
          (‖beltBall k a p.2‖ • (p.1 : EuclideanSpace ℝ (Fin (k + 1)))) := by
        rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one, smul_smul]
        change (‖beltBall k a p.2‖ / _) • _ = _
        rw [div_eq_inv_mul]
      rw [e, fibreScale_inverse ha _ hu, map_smul]
  let e1 : EuclideanSpace ℝ (Fin (k + 1)) := (basePoint k).1
  have he1 : e1 ≠ 0 := ne_zero_of_mem_unit_sphere (basePoint k)
  have hD : PreconnectedSpace {p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) //
      p.2 ≠ 0} := by
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < k + 1)
    have : PathConnectedSpace (HandleSphere (k + 1)) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere hrank 0 zero_le_one)
    have h1 := (isPreconnected_univ (α := HandleSphere (k + 1))).prod
      (isPathConnected_compl_singleton_of_one_lt_rank hrank
        (0 : EuclideanSpace ℝ (Fin (k + 1)))).isConnected.isPreconnected
    have h2 : (univ : Set (HandleSphere (k + 1))) ×ˢ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 1)))) =
        {p | p.2 ≠ 0} := by
      ext p
      simp
    rw [h2] at h1
    exact Subtype.preconnectedSpace h1
  have hretc : Continuous fun p : {p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) //
      p.2 ≠ 0} => sphereRetract k (σ p.1.2) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h1 := (contMDiffAt_sphereRetract (k := k)
      (x := σ p.1.2) ((map_ne_zero_iff σ σ.injective).2 p.2)).continuousAt
    exact h1.comp (f := fun p : {p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) //
      p.2 ≠ 0} => σ p.1.2) (σ.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
  have hradc : Continuous rad := by
    have hb : Continuous (beltBall k a) :=
      (continuous_subtype_val.comp (Homeomorph.unitBall.continuous.comp σ.continuous)).const_smul
        (dualScale a)
    exact hb.norm.div (Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_const.mul (hb.norm.pow 2)))) fun v => (hsqrt v).ne'
  have hΨc : Continuous fun p : {p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) //
      p.2 ≠ 0} => Ψ p.1 :=
    hretc.prodMk ((hradc.comp (continuous_snd.comp continuous_subtype_val)).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
  let F0 : C({p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) // p.2 ≠ 0},
      Cover U φ') :=
    ⟨_, liftc ((f 0).comp ⟨_, hΨc⟩) fun p => hmem0 _ (hΨ2 p.1 p.2)⟩
  let q1 : {p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) // p.2 ≠ 0} :=
    ⟨(basePoint k, e1), he1⟩
  have hcov := Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base U Q.map
  have hbase0 : ∀ p : {p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) // p.2 ≠ 0},
      (Hc (F0 p)).1.1 = bm p.1 := fun p => (hHc _).trans (key p.1 p.2).symm
  obtain ⟨γ, hγ⟩ : ∃ γ : Multiplicative (Fin d → ℤ), γ • lam q1.1 = Hc (F0 q1) :=
    hcov.apply_eq_iff_mem_orbit.1
      (show Cover.base U Q.map (Hc (F0 q1)) = Cover.base U Q.map (lam q1.1) from
        (hbase0 q1).trans (hlam q1.1).symm)
  let g0 : FramedTube U Q.map k :=
    ⟨fun p => γ • lam p, lam.continuous.const_smul γ⟩
  have hg0base : ∀ p, (g0 p).1.1 = s.new (beltMap k ha R p) := fun p => hlam p
  have agree : ∀ p : {p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) // p.2 ≠ 0},
      g0 p.1 = Hc (F0 p) := by
    have h := hcov.isCoveringMap.eq_of_comp_eq (A := {p : HandleSphere (k + 1) ×
        EuclideanSpace ℝ (Fin (k + 1)) // p.2 ≠ 0})
      (g₁ := fun p => g0 p.1) (g₂ := fun p => Hc (F0 p))
      (g0.continuous.comp continuous_subtype_val) (Hc.continuous.comp F0.continuous)
      (funext fun p => (hg0base p.1).trans (hbase0 p).symm) q1 hγ
    exact fun p => congrFun h p
  let g : Fin (r + 1) → FramedTube U Q.map k := fun i =>
    if hi : i = 0 then g0 else Hc.comp (F i hi)
  have hg_zero : g 0 = g0 := dite_eq_left rfl
  have hg_ne : ∀ i (hi : i ≠ 0), g i = Hc.comp (F i hi) := fun i hi => dite_eq_right hi
  have hbase_ne : ∀ i (hi : i ≠ 0) p, (g i p).1.1 = s.old ⟨(f i p).1.1, hmem i hi p⟩ := by
    intro i hi p
    rw [hg_ne i hi]
    exact hHc _
  have hbase_zero : ∀ p, (g 0 p).1.1 = s.new (beltMap k ha R p) := by
    intro p
    rw [hg_zero]
    exact hg0base p
  have hsmooth : ∀ i, IsSmoothOpenEmbedding (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
      fun p => (g i p).1.1 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [show (fun p => (g 0 p).1.1) = s.new ∘ beltMap k ha R from funext hbase_zero]
      exact ⟨hnew.isOpenEmbedding.comp hbelt.isOpenEmbedding, fun p =>
        IsLocalDiffeomorphAt.comp (hf := hbelt.isLocalDiffeomorph p)
          (hg := hnew.isLocalDiffeomorph _)⟩
    · have hfi := (hf.framed i).isSmoothOpenEmbedding
      let e : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → T.complement := fun p =>
        ⟨(f i p).1.1, hmem i hi p⟩
      have he : IsOpenEmbedding e := by
        refine IsOpenEmbedding.of_continuous_injective_isOpenMap
          (hfi.isOpenEmbedding.continuous.subtype_mk _)
          (fun x y h => hfi.isOpenEmbedding.injective (congrArg Subtype.val h)) fun V hV => ?_
        have h : e '' V = Subtype.val ⁻¹' ((fun p => (f i p).1.1) '' V) := by
          ext m
          exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, congrArg Subtype.val h⟩,
            fun ⟨x, hx, h⟩ => ⟨x, hx, Subtype.ext h⟩⟩
        rw [h]
        exact (hfi.isOpenEmbedding.isOpenMap V hV).preimage continuous_subtype_val
      rw [show (fun p => (g i p).1.1) = s.old ∘ e from funext (hbase_ne i hi)]
      exact ⟨s.old_isSmoothOpenEmbedding.isOpenEmbedding.comp he, fun p =>
        IsLocalDiffeomorphAt.comp
          (hf := _root_.Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_codRestrict
            (hfi.isLocalDiffeomorph p) T.complement (hmem i hi))
          (hg := s.old_isSmoothOpenEmbedding.isLocalDiffeomorph _)⟩
  have hint : ∀ i p, (manifoldModel (2 * k + 1)).IsInteriorPoint (g i p).1.1 := fun i p =>
    (((hsmooth i).isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).1
      (BoundarylessManifold.isInteriorPoint)
  have hframed : ∀ i, IsFramedTube Q.framing Q.degreeOne.orientation (oddCoordinates k) (g i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      obtain ⟨β, hβ, hFβ⟩ := exists_framingExtends_belt hk τ G ha R
      refine ⟨hsmooth 0, hint 0, ⟨β, fun x => (hβ x).trans (hbase_zero _).symm, ?_⟩,
        tubeSign_belt hk hX τ G ha R (f 0) (hf.framed 0) h0 (g 0) hbase_zero⟩
      rw [show (fun p => (g 0 p).1.1) = fun p => s.new (beltMap k ha R p) from funext hbase_zero]
      exact hFβ
    · obtain ⟨β, hβ, hFβ⟩ := exists_framingExtends_old τ G (f i) (hf.framed i) (hmem i hi)
      refine ⟨hsmooth i, hint i, ⟨β, fun x => (hβ x).trans (hbase_ne i hi _).symm, ?_⟩,
        tubeSign_old hk hX τ G (f i) (hf.framed i) (hmem i hi) (g i) (hbase_ne i hi)⟩
      rw [show (fun p => (g i p).1.1) = fun p => s.old ⟨(f i p).1.1, hmem i hi p⟩ from
        funext (hbase_ne i hi)]
      exact hFβ
  have hnew_old : ∀ (x : openUnitBall (k + 1)) (y : HandleSphere (k + 1)) (m : T.complement),
      s.old m = s.new (x, y) → a * ‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1 →
      ∃ p, (f 0 p).1.1 = m.1 := by
    intro x y m e hx
    obtain ⟨-, x', -, hm⟩ := (s.old_eq_new _ _ _).1 e
    have hv : a * ‖‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖ •
        (y : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1 := by
      rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
      exact hx
    obtain ⟨p, hp⟩ := hinner x' _ hv
    exact ⟨p, hp.trans hm.symm⟩
  have hdg : Pairwise fun i j => Disjoint (range fun p => (g i p).1.1)
      (range fun p => (g j p).1.1) := by
    have z0 : ∀ j, j ≠ 0 → Disjoint (range fun p => (g 0 p).1.1) (range fun p => (g j p).1.1) := by
      intro j hj
      refine disjoint_left.2 ?_
      rintro q ⟨p, rfl⟩ ⟨p', e⟩
      change (g j p').1.1 = (g 0 p).1.1 at e
      rw [hbase_ne j hj, hbase_zero] at e
      obtain ⟨p0, hp0⟩ := hnew_old _ _ _ e (hsmall p.2)
      exact hdisj j hj p' p0 hp0.symm
    intro i j hij
    by_cases hi : i = 0
    · subst hi
      exact z0 j (Ne.symm hij)
    by_cases hj : j = 0
    · subst hj
      exact (z0 i hi).symm
    refine disjoint_left.2 ?_
    rintro q ⟨p, rfl⟩ ⟨p', e⟩
    change (g j p').1.1 = (g i p).1.1 at e
    rw [hbase_ne j hj, hbase_ne i hi] at e
    have h := congrArg Subtype.val (ho.injective e)
    exact disjoint_left.1 (hf.disjoint hij) (mem_range_self p) ⟨p', h⟩
  have hg : Q.IsTubeSystem g := ⟨hframed, hdg⟩
  have hfcore : ∀ i x, (f i (x, 0)).1.1 ∈ coreUnion f := fun i x => mem_iUnion.2 ⟨i, x, rfl⟩
  have hnotg : ∀ m (hm : m ∈ (coreUnion f)ᶜ), s.old ⟨m, hXT m hm⟩ ∉ coreUnion g := by
    intro m hm hc
    obtain ⟨i, x, e⟩ := mem_iUnion.1 hc
    change (g i (x, 0)).1.1 = s.old ⟨m, hXT m hm⟩ at e
    by_cases hi : i = 0
    · subst hi
      rw [hbase_zero] at e
      have h1 := ((s.old_eq_new _ _ _).1 e.symm).1
      refine h1 ?_
      change beltBall k a 0 = 0
      obtain ⟨t, -, ht⟩ := hbpos 0
      rw [ht, map_zero, smul_zero]
    · rw [hbase_ne i hi] at e
      have h := congrArg Subtype.val (ho.injective e)
      change (f i (x, 0)).1.1 = m at h
      exact hm (h ▸ hfcore i x)
  have hontog : ∀ q, q ∉ coreUnion g → ∃ m : T.complement, m.1 ∉ coreUnion f ∧ s.old m = q := by
    intro q hq
    have hold' : q ∈ range s.old := by
      rcases (show q ∈ range s.old ∪ range s.new from s.covers ▸ mem_univ q) with h | ⟨⟨x, y⟩, rfl⟩
      · exact h
      by_cases hx : (x : EuclideanSpace ℝ (Fin (k + 1))) = 0
      · refine absurd (show s.new (x, y) ∈ coreUnion g from
          mem_iUnion.2 ⟨0, (sphereIsometry k R).symm y, ?_⟩) hq
        change (g 0 ((sphereIsometry k R).symm y, 0)).1.1 = s.new (x, y)
        rw [hbase_zero]
        refine congrArg s.new (Prod.ext (Subtype.ext ?_) ((sphereIsometry k R).apply_symm_apply y))
        change beltBall k a 0 = x.1
        obtain ⟨t, -, ht⟩ := hbpos 0
        rw [ht, map_zero, smul_zero, hx]
      have hn : ‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖ ≠ 0 := norm_ne_zero_iff.2 hx
      let dir : HandleSphere (k + 1) := ⟨‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
          (x : EuclideanSpace ℝ (Fin (k + 1))), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
      have hv : ‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖ • (y : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 :=
        smul_ne_zero hn (ne_zero_of_mem_unit_sphere y)
      have hm : T.toFun (dir, ‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖ •
          (y : EuclideanSpace ℝ (Fin (k + 1)))) ∈ T.complement := by
        rintro ⟨b, hb⟩
        exact hv (congrArg Prod.snd (hTinj hb)).symm
      exact ⟨⟨_, hm⟩, (s.old_eq_new _ _ _).2 ⟨hx, dir, (smul_inv_smul₀ hn _).symm, rfl⟩⟩
    obtain ⟨m, rfl⟩ := hold'
    refine ⟨m, fun hc => ?_, rfl⟩
    obtain ⟨i, x, e⟩ := mem_iUnion.1 hc
    change (f i (x, 0)).1.1 = m.1 at e
    by_cases hi : i = 0
    · subst hi
      exact m.2 (hcore ▸ ⟨x, e⟩)
    · refine hq (mem_iUnion.2 ⟨i, x, ?_⟩)
      change (g i (x, 0)).1.1 = s.old m
      rw [hbase_ne i hi]
      exact congrArg s.old (Subtype.ext e)
  let up : Cover U (offMap P.map (coreUnion f)) → Cover U φ' := fun x =>
    ⟨(⟨x.1.1.1, hXT _ x.1.1.2⟩, x.1.2), x.2⟩
  have hup : Continuous up := by
    refine (Continuous.prodMk ?_ ?_).subtype_mk _
    · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
    · exact continuous_snd.comp continuous_subtype_val
  have hfwd : ∀ x, (Hc (up x)).1.1 ∈ (coreUnion g)ᶜ := fun x => by
    rw [hHc]
    exact hnotg _ x.1.1.2
  have hrng : ∀ y : Cover U (offMap Q.map (coreUnion g)),
      (offInclusion U Q.map (coreUnion g) y) ∈ Cover.base U Q.map ⁻¹' range old := fun y => by
    obtain ⟨m, -, hm⟩ := hontog y.1.1.1 y.1.1.2
    exact ⟨m, hm⟩
  let down : Cover U (offMap Q.map (coreUnion g)) → Cover U φ' := fun y =>
    H.symm ⟨offInclusion U Q.map (coreUnion g) y, hrng y⟩
  have hdown : Continuous down :=
    H.symm.continuous.comp ((offInclusion U Q.map (coreUnion g)).continuous.subtype_mk _)
  have hHdown : ∀ y, Hc (down y) = offInclusion U Q.map (coreUnion g) y := fun y =>
    congrArg Subtype.val (H.apply_symm_apply _)
  have hback : ∀ y, (down y).1.1.1 ∈ (coreUnion f)ᶜ := fun y => by
    obtain ⟨m, hm, e⟩ := hontog y.1.1.1 y.1.1.2
    have h1 : old (down y).1.1 = old m := by
      rw [← hHc, hHdown]
      exact e.symm
    rw [ho.injective h1]
    exact hm
  let fwd : Cover U (offMap P.map (coreUnion f)) → Cover U (offMap Q.map (coreUnion g)) :=
    fun x => ⟨(⟨(Hc (up x)).1.1, hfwd x⟩, (Hc (up x)).1.2), (Hc (up x)).2⟩
  let bwd : Cover U (offMap Q.map (coreUnion g)) → Cover U (offMap P.map (coreUnion f)) :=
    fun y => ⟨(⟨(down y).1.1.1, hback y⟩, (down y).1.2), (down y).2⟩
  have hfc : Continuous fwd := by
    have h1 : Continuous fun x => (Hc (up x)).1 :=
      continuous_subtype_val.comp (Hc.continuous.comp hup)
    exact ((h1.fst.subtype_mk _).prodMk h1.snd).subtype_mk _
  have hbc : Continuous bwd := by
    have h1 : Continuous fun y => (down y).1 := continuous_subtype_val.comp hdown
    exact (((continuous_subtype_val.comp h1.fst).subtype_mk _).prodMk h1.snd).subtype_mk _
  have hoff : ∀ x, offInclusion U Q.map (coreUnion g) (fwd x) = Hc (up x) := fun _ => rfl
  have left : ∀ x, bwd (fwd x) = x := by
    intro x
    have h1 : down (fwd x) = up x := by
      refine H.symm_apply_eq.2 (Subtype.ext ?_)
      exact hoff x
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · change (down (fwd x)).1.1.1 = x.1.1.1
      rw [h1]
    · change (down (fwd x)).1.2 = x.1.2
      rw [h1]
  have right : ∀ y, fwd (bwd y) = y := by
    intro y
    have h1 : up (bwd y) = down y := rfl
    have h2 : Hc (up (bwd y)) = offInclusion U Q.map (coreUnion g) y := by
      rw [h1, hHdown]
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · change (Hc (up (bwd y))).1.1 = y.1.1.1
      rw [h2]
      rfl
    · change (Hc (up (bwd y))).1.2 = y.1.2
      rw [h2]
      rfl
  let h : Cover U (offMap P.map (coreUnion f)) ≃ₜ Cover U (offMap Q.map (coreUnion g)) :=
    { toFun := fwd
      invFun := bwd
      left_inv := left
      right_inv := right
      continuous_toFun := hfc
      continuous_invFun := hbc }
  have heq : ∀ (γ' : Multiplicative (Fin d → ℤ)) x, h (γ' • x) = γ' • h x := by
    intro γ' x
    have h1 : Hc (up (γ' • x)) = γ' • Hc (up x) := hH2 γ' (up x)
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · change (Hc (up (γ' • x))).1.1 = (Hc (up x)).1.1
      rw [h1]
      rfl
    · change (Hc (up (γ' • x))).1.2 = γ' • (Hc (up x)).1.2
      rw [h1]
      rfl
  have hhom : ((Cover.map U (offMap Q.map (coreUnion g))).comp
      (h : C(Cover U (offMap P.map (coreUnion f)), _))).Homotopic
      (Cover.map U (offMap P.map (coreUnion f))) :=
    hH3.comp (ContinuousMap.Homotopic.refl ⟨up, hup⟩)
  have push : ∀ (l : C(HandleSphere (k + 1), Cover U (offMap P.map (coreUnion f))))
      (l' : C(HandleSphere (k + 1), Cover U (offMap Q.map (coreUnion g)))),
      (∀ x, l' x = h (l x)) → (sphereImage l' : Homology ℤ (Cover U (offMap Q.map (coreUnion g))) k) =
        Homology.map ℤ (h : C(Cover U (offMap P.map (coreUnion f)), _)) k (sphereImage l) := by
    intro l l' e
    have e' : l' = (h : C(Cover U (offMap P.map (coreUnion f)), _)).comp l := ContinuousMap.ext e
    rw [e']
    exact (map_sphereImage _ _).symm
  have hrest : ∀ i, i ≠ 0 → ∀ t : Fin (r + 1) ⊕ Fin (r + 1), t = .inl i ∨ t = .inr i →
      (sphereImage (liftOff (coreUnion g) (boundarySpheres g t) (hg.boundary_notMem _)) :
          Homology ℤ (Cover U (offMap Q.map (coreUnion g))) k) =
        Homology.map ℤ (h : C(Cover U (offMap P.map (coreUnion f)), _)) k
          (sphereImage (liftOff (coreUnion f) (boundarySpheres f t) (hf.boundary_notMem _))) := by
    intro i hi t ht
    refine push _ _ fun x => ?_
    have main : ∀ c : C(HandleSphere (k + 1),
        HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))),
        boundarySpheres g t = (g i).comp c → boundarySpheres f t = (f i).comp c →
        liftOff (coreUnion g) (boundarySpheres g t) (hg.boundary_notMem _) x =
          h (liftOff (coreUnion f) (boundarySpheres f t) (hf.boundary_notMem _) x) := by
      intro c e1' e2'
      have e3 : boundarySpheres g t x = Hc (up (liftOff (coreUnion f) (boundarySpheres f t)
          (hf.boundary_notMem _) x)) := by
        rw [e1']
        change g i (c x) = _
        rw [hg_ne i hi]
        refine congrArg Hc (Subtype.ext (Prod.ext (Subtype.ext ?_) ?_))
        · change (f i (c x)).1.1 = (boundarySpheres f t x).1.1
          rw [e2']
          rfl
        · change (f i (c x)).1.2 = (boundarySpheres f t x).1.2
          rw [e2']
          rfl
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · exact congrArg (fun q => q.1.1) e3
      · exact congrArg (fun q => q.1.2) e3
    rcases ht with rfl | rfl
    · exact main (meridian k) rfl rfl
    · exact main (parallel k) rfl rfl
  have hσbase : σ (basePoint k).1 = (basePoint k).1 := by
    rw [hσ]
    unfold dualFlip
    split
    · rfl
    · exact congrArg Subtype.val (sphereReflection_basePoint k hk1)
  have hbn : ∀ v : EuclideanSpace ℝ (Fin (k + 1)), ‖v‖ = 1 → rad v = rad e1 := by
    intro v hv
    have h1 : ∀ v : EuclideanSpace ℝ (Fin (k + 1)), ‖v‖ = 1 →
        ‖beltBall k a v‖ = dualScale a * (Real.sqrt 2)⁻¹ := by
      intro v hv
      have e : beltBall k a v = dualScale a • (Real.sqrt (1 + ‖σ v‖ ^ 2))⁻¹ • σ v := rfl
      rw [e, norm_smul, norm_smul, σ.norm_map, hv, mul_one, norm_inv,
        Real.norm_of_nonneg (dualScale_pos ha).le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        show (1 : ℝ) + 1 ^ 2 = 2 by norm_num]
    change ‖beltBall k a v‖ / _ = ‖beltBall k a e1‖ / _
    rw [h1 v hv, h1 e1 (norm_eq_of_mem_sphere (basePoint k))]
  set w0 := rad e1 with hw0
  have w0pos : 0 < w0 := radpos e1 he1
  have radial : ∀ (t : unitInterval), (1 - (t : ℝ)) * w0 + (t : ℝ) ≠ 0 := by
    intro t
    have h1 := t.2.1
    have h2 := t.2.2
    have : 0 < (1 - (t : ℝ)) * w0 + (t : ℝ) := by
      rcases eq_or_lt_of_le h1 with h | h
      · rw [← h]
        simpa using w0pos
      · have : 0 ≤ (1 - (t : ℝ)) * w0 := mul_nonneg (by linarith) w0pos.le
        linarith
    exact this.ne'
  have off0 : ∀ p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), p.2 ≠ 0 →
      (f 0 p).1.1 ∈ (coreUnion f)ᶜ := by
    intro p hp hc
    obtain ⟨i, x, e⟩ := mem_iUnion.1 hc
    change (f i (x, 0)).1.1 = (f 0 p).1.1 at e
    by_cases hi : i = 0
    · subst hi
      exact hp (congrArg Prod.snd ((hf.framed 0).isSmoothOpenEmbedding.isOpenEmbedding.injective e)).symm
    · exact hdisj i hi (x, 0) p e
  have lift0 : ∀ (m : C(HandleSphere (k + 1),
      HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))) (hm : ∀ x, (m x).2 ≠ 0)
      (c : C(HandleSphere (k + 1), HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))))
      (hc : ∀ x, (c x).2 ≠ 0) (hcm : ∀ x, Ψ (c x) = m x)
      (t : Fin (r + 1) ⊕ Fin (r + 1)) (ht : boundarySpheres g t = g0.comp c),
      (sphereImage (liftOff (coreUnion g) (boundarySpheres g t) (hg.boundary_notMem _)) :
          Homology ℤ (Cover U (offMap Q.map (coreUnion g))) k) =
        Homology.map ℤ (h : C(Cover U (offMap P.map (coreUnion f)), _)) k
          (sphereImage (liftOff (coreUnion f) ((f 0).comp m) fun x => off0 _ (hm x))) := by
    intro m hm c hc hcm t ht
    refine push _ _ fun x => ?_
    have e3 : boundarySpheres g t x = Hc (up (liftOff (coreUnion f) ((f 0).comp m)
        (fun x => off0 _ (hm x)) x)) := by
      rw [ht]
      refine (agree ⟨c x, hc x⟩).trans (congrArg Hc (Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)))
      · change (f 0 (Ψ (c x))).1.1 = (f 0 (m x)).1.1
        rw [hcm]
      · change (f 0 (Ψ (c x))).1.2 = (f 0 (m x)).1.2
        rw [hcm]
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · exact congrArg (fun q => q.1.1) e3
    · exact congrArg (fun q => q.1.2) e3
  have hmer : boundarySpheres g (.inl 0) = g0.comp (meridian k) := by
    change (g 0).comp (meridian k) = _
    rw [hg_zero]
  have hpar : boundarySpheres g (.inr 0) = g0.comp (parallel k) := by
    change (g 0).comp (parallel k) = _
    rw [hg_zero]
  let σS : C(HandleSphere (k + 1), HandleSphere (k + 1)) :=
    ⟨sphereIsometry k σ, (sphereIsometry k σ).continuous⟩
  let m1 : C(HandleSphere (k + 1), HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
    ⟨fun x => (σS x, w0 • e1), σS.continuous.prodMk continuous_const⟩
  let m2 : C(HandleSphere (k + 1), HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
    ⟨fun x => (basePoint k, w0 • (x : EuclideanSpace ℝ (Fin (k + 1)))),
      continuous_const.prodMk (continuous_subtype_val.const_smul w0)⟩
  have hm1 : ∀ x, (m1 x).2 ≠ 0 := fun _ => smul_ne_zero w0pos.ne' he1
  have hm2 : ∀ x, (m2 x).2 ≠ 0 := fun x =>
    smul_ne_zero w0pos.ne' (ne_zero_of_mem_unit_sphere x)
  have hΨ1 : ∀ x, Ψ (meridian k x) = m1 x := by
    intro x
    have hx : ‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := norm_eq_of_mem_sphere x
    refine Prod.ext ?_ ?_
    · change sphereRetract k (σ x.1) = sphereIsometry k σ x
      rw [← coe_sphereIsometry, sphereRetract_coe]
    · change rad x.1 • e1 = w0 • e1
      rw [hbn x.1 hx]
  have hΨ2' : ∀ x, Ψ (parallel k x) = m2 x := by
    intro x
    refine Prod.ext ?_ rfl
    change sphereRetract k (σ (basePoint k).1) = basePoint k
    rw [hσbase, sphereRetract_coe]
  have s1 := lift0 m1 hm1 (meridian k) (fun x => ne_zero_of_mem_unit_sphere x) hΨ1 (.inl 0) hmer
  have s2 := lift0 m2 hm2 (parallel k) (fun _ => he1) hΨ2' (.inr 0) hpar
  have htp : (sphereImage (liftOff (coreUnion f) ((f 0).comp m1) fun x => off0 _ (hm1 x)) :
        Homology ℤ (Cover U (offMap P.map (coreUnion f))) k) =
      sphereImage ((liftOff (coreUnion f) (boundarySpheres f (.inr 0))
        (hf.boundary_notMem _)).comp σS) := by
    refine sphereImage_eq_of_homotopic ?_
    let m : unitInterval × HandleSphere (k + 1) →
        HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) := fun q =>
      (σS q.2, ((1 - (q.1 : ℝ)) * w0 + (q.1 : ℝ)) • e1)
    have hm : ∀ q, (m q).2 ≠ 0 := fun q => smul_ne_zero (radial q.1) he1
    have hmc : Continuous m :=
      (σS.continuous.comp continuous_snd).prodMk (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul continuous_const |>.add
          (continuous_subtype_val.comp continuous_fst)).smul continuous_const)
    refine ⟨{ toContinuousMap := liftOff_family (coreUnion f) ((f 0).comp ⟨m, hmc⟩)
                (fun q => off0 _ (hm q))
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_ }⟩
    · refine liftOff_family_eq _ _ _ _ _ ?_
      change f 0 (σS x, ((1 - (0 : ℝ)) * w0 + 0) • e1) = f 0 (σS x, w0 • e1)
      rw [sub_zero, one_mul, add_zero]
    · refine liftOff_family_eq _ _ _ _ _ ?_
      change f 0 (σS x, ((1 - (1 : ℝ)) * w0 + 1) • e1) = f 0 (σS x, e1)
      rw [sub_self, zero_mul, zero_add, one_smul]
  have htm : (sphereImage (liftOff (coreUnion f) ((f 0).comp m2) fun x => off0 _ (hm2 x)) :
        Homology ℤ (Cover U (offMap P.map (coreUnion f))) k) =
      sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inl 0)) (hf.boundary_notMem _)) := by
    refine sphereImage_eq_of_homotopic ?_
    let m : unitInterval × HandleSphere (k + 1) →
        HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) := fun q =>
      (basePoint k, ((1 - (q.1 : ℝ)) * w0 + (q.1 : ℝ)) • (q.2 : EuclideanSpace ℝ (Fin (k + 1))))
    have hm : ∀ q, (m q).2 ≠ 0 := fun q =>
      smul_ne_zero (radial q.1) (ne_zero_of_mem_unit_sphere q.2)
    have hmc : Continuous m :=
      continuous_const.prodMk (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul continuous_const |>.add
          (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp continuous_snd))
    refine ⟨{ toContinuousMap := liftOff_family (coreUnion f) ((f 0).comp ⟨m, hmc⟩)
                (fun q => off0 _ (hm q))
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_ }⟩
    · refine liftOff_family_eq _ _ _ _ _ ?_
      change f 0 (basePoint k, ((1 - (0 : ℝ)) * w0 + 0) • x.1) = f 0 (basePoint k, w0 • x.1)
      rw [sub_zero, one_mul, add_zero]
    · refine liftOff_family_eq _ _ _ _ _ ?_
      change f 0 (basePoint k, ((1 - (1 : ℝ)) * w0 + 1) • x.1) = f 0 (basePoint k, x.1)
      rw [sub_self, zero_mul, zero_add, one_smul]
  have hflip : ∀ {Z : Type u} [TopologicalSpace Z] (l : C(HandleSphere (k + 1), Z)),
      (sphereImage (l.comp σS) : Homology ℤ Z k) = sign k • sphereImage l := by
    intro Z _ l
    rcases Nat.even_or_odd k with he | ho'
    · have e : σS = ContinuousMap.id _ := by
        refine ContinuousMap.ext fun x => Subtype.ext ?_
        change σ x.1 = x.1
        rw [hσ]
        unfold dualFlip
        rw [ite_eq_left he]
        rfl
      rw [e, ContinuousMap.comp_id, show sign k = 1 from he.neg_one_pow, one_smul]
    · have e : σS = ⟨sphereReflection k, (sphereReflection k).continuous⟩ := by
        refine ContinuousMap.ext fun x => Subtype.ext ?_
        change σ x.1 = lastReflection k x.1
        rw [hσ]
        unfold dualFlip
        rw [ite_eq_right (Nat.not_even_iff_odd.2 ho')]
      rw [e, sphereImage_comp_sphereReflection k hk1, show sign k = -1 from ho'.neg_one_pow,
        neg_one_zsmul]
  refine ⟨g, hg, h, 1, heq, hhom, ?_, ?_, fun i hi =>
    ⟨hrest i hi _ (Or.inl rfl), hrest i hi _ (Or.inr rfl)⟩⟩
  · rw [s1, htp, hflip, map_zsmul, Units.val_one, one_mul]
  · rw [s2, htm, Units.val_one, one_zsmul]

end DualGeometry

end Novikov.WallSurgery.Odd
