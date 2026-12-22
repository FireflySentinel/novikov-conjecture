module

public import Novikov.WallSurgery.Odd.Lagrangians
public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Normal.ImmersionClass
public import Novikov.WallSurgery.Even.Inputs
public import Novikov.WallSurgery.Odd.DegreeSurjective
public import Novikov.WallSurgery.Odd.SphereInjective
public import Novikov.WallSurgery.Odd.TrackPosition
public import Novikov.WallSurgery.Odd.TrackIsotopy
public import Novikov.WallSurgery.Odd.TrackCrossing

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair Orientation
  op_single_smul_coverHomology sphereSign)
open Novikov.SmoothCobordism (HandleSphere CompactManifold)

universe u v

section Unipotent

variable {d k : ℕ} {w : Multiplicative (Fin d → ℤ) →* ℤˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Λ" => OrientedGroupRing w

theorem IsClassOf.comap_upperGL {L : Submodule Λᵐᵒᵖ (ι ⊕ ι → Λ)} {θ : OddLGroup w k}
    (h : IsClassOf k L θ) (D : Matrix ι ι Λ) :
    IsClassOf k (L.comap (mulVecRight (upperGL (D - sign k • Dᴴ)).val)) θ := by
  obtain ⟨n, e, a, ha, rfl⟩ := h
  set D' : Matrix (Fin n) (Fin n) Λ := D.submatrix e e
  set g : SU w k n := upperSU D'
  refine ⟨n, e, g⁻¹ * a, fun x => ?_, ?_⟩
  · have hD : D' - sign k • D'ᴴ = (D - sign k • Dᴴ).submatrix e e := by
      simp only [D', conjTranspose_submatrix]
      rfl
    have hx : (upperGL (D - sign k • Dᴴ)).val *ᵥ (x ∘ (e.sumCongr e).symm) =
        (g.1.val *ᵥ x) ∘ (e.sumCongr e).symm := by
      have h₁ : g.1.val = (upperGL (D - sign k • Dᴴ)).val.submatrix (e.sumCongr e)
          (e.sumCongr e) := by
        change fromBlocks 1 (D' - sign k • D'ᴴ) 0 1 =
          (fromBlocks 1 (D - sign k • Dᴴ) 0 1).submatrix (e.sumCongr e) (e.sumCongr e)
        rw [hD]
        ext i j
        rcases i with i | i <;> rcases j with j | j <;> simp [one_apply]
      rw [h₁, submatrix_mulVec_equiv]
      funext i
      exact congrArg _ ((e.sumCongr e).apply_symm_apply i).symm
    rw [Submodule.mem_comap, mulVecRight_apply, hx, ha, exists_mulVec_mul, inv_inv]
  · have h0 : OddLGroup.mk g⁻¹ = (0 : OddLGroup w k) :=
      oddClass_of_mem_TU (inv_mem (upperSU_mem_TU D'))
    rw [oddClass_mul, h0, zero_add]

end Unipotent

section Deck

variable {d : ℕ} {ι : Type*}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

def groupUnit : Multiplicative (Fin d → ℤ) →* Λˣ :=
  MonoidHom.toHomUnits
    ((OrientedGroupRing.toGroupRing («w» := w)).symm.toRingHom.toMonoidHom.comp
      (MonoidAlgebra.of ℤ (Multiplicative (Fin d → ℤ))))

theorem star_groupUnit (g : Multiplicative (Fin d → ℤ)) :
    star (groupUnit (d := d) g : Λ) = (groupUnit g⁻¹ : Λ) := by
  change (OrientedGroupRing.bar w (MonoidAlgebra.single g 1)).unop =
    MonoidAlgebra.single g⁻¹ 1
  rw [OrientedGroupRing.bar_single, MulOpposite.unop_op]
  rfl

variable [Fintype ι] [DecidableEq ι]

def diagonalUnitGL (u : ι → Λˣ) : GL ι Λ :=
  Units.map (diagonalRingHom ι Λ).toMonoidHom (MulEquiv.piUnits.symm u)

theorem val_diagonalUnitGL (u : ι → Λˣ) :
    (diagonalUnitGL u).val = diagonal fun i => (u i : Λ) := rfl

theorem val_hyperbolicGL_star_diagonalUnitGL (c : ι → Multiplicative (Fin d → ℤ)) :
    (hyperbolicGL (star (diagonalUnitGL fun i => groupUnit (c i)⁻¹))⁻¹).val =
      diagonal (Sum.elim (fun i => ((groupUnit (c i)⁻¹ : Λˣ) : Λ))
        fun i => ((groupUnit (c i)⁻¹ : Λˣ) : Λ)) := by
  have hstar : (star (diagonalUnitGL fun i => groupUnit (d := d) (c i)⁻¹))⁻¹ =
      diagonalUnitGL fun i => groupUnit (c i)⁻¹ := by
    refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    rw [Units.val_mul, Units.coe_star, val_diagonalUnitGL, star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal, Units.val_one, ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    rw [Pi.star_apply, star_groupUnit, inv_inv, ← Units.val_mul, ← map_mul, mul_inv_cancel,
      map_one, Units.val_one]
  have hstar' : (star (diagonalUnitGL fun i => groupUnit (d := d) (c i)⁻¹)) =
      (diagonalUnitGL fun i => groupUnit (c i)⁻¹)⁻¹ := by
    rw [← inv_inv (star _), hstar]
  rw [hyperbolicGL, val_blockGL, hstar, hstar', inv_inv, val_diagonalUnitGL, fromBlocks_diagonal]

end Deck

section Translate

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y} {z : Chains ℤ U.space (2 * k + 1)}
  {ξ : ProjectionBundle Y} {ι : Type*}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

variable {P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U A ξ k z}
  {f : ι → FramedTube U P.map k}

theorem tubeSign_translate (c : Multiplicative (Fin d → ℤ)) (g : FramedTube U P.map k)
    (a : HandleSphere (k + 1)) :
    tubeSign P.degreeOne.orientation (oddCoordinates k) ((translate _ c).comp g) a =
      tubeSign P.degreeOne.orientation (oddCoordinates k) g a := by
  have h : P.degreeOne.orientation.sign ((translate _ c).comp g (a, 0)) =
      P.degreeOne.orientation.sign (g (a, 0)) := by
    change P.degreeOne.orientation.sign (c • g (a, 0)) = _
    rw [P.degreeOne.orientation.equivariant, MonoidHom.one_apply, one_mul]
  unfold tubeSign
  rw [h]
  rfl

theorem DegreeOneNormalMap.IsTubeSystem.translate (hf : P.IsTubeSystem f)
    (c : ι → Multiplicative (Fin d → ℤ)) :
    P.IsTubeSystem fun i => (translate _ (c i)).comp (f i) := by
  refine ⟨fun i => ?_, hf.disjoint⟩
  have h := hf.framed i
  exact ⟨h.isSmoothOpenEmbedding, h.isInteriorPoint, h.framed,
    fun a => (tubeSign_translate (c i) (f i) a).trans (h.tubeSign_eq a)⟩

theorem DegreeOneNormalMap.IsTubeSystem.relations_congr {f' : ι → FramedTube U P.map k}
    [Fintype ι] (hf : P.IsTubeSystem f) (hf' : P.IsTubeSystem f') (h : f = f') :
    hf.relations = hf'.relations := by
  subst h
  rfl

theorem DegreeOneNormalMap.IsTubeSystem.relations_translate [Fintype ι] [DecidableEq ι]
    (hf : P.IsTubeSystem f) (c : ι → Multiplicative (Fin d → ℤ)) :
    (hf.translate c).relations = hf.relations.comap (mulVecRight
      (hyperbolicGL (star (diagonalUnitGL fun i => groupUnit (c i)⁻¹))⁻¹).val) := by
  have smul : ∀ (g : Multiplicative (Fin d → ℤ)) {φ : C(↥(coreUnion f)ᶜ, Y)}
      (h : C(HandleSphere (k + 1), Cover U φ)),
      (sphereImage ((LefschetzDuality.translate _ g).comp h) : Homology ℤ (Cover U φ) k) =
        op ((groupUnit g⁻¹ : Λˣ) : Λ) • (sphereImage h : Homology ℤ (Cover U φ) k) := by
    intro g φ h
    have e : (op ((groupUnit g⁻¹ : Λˣ) : Λ)) • (sphereImage h : Homology ℤ (Cover U φ) k) =
        Even.deckAction U φ k g (sphereImage h) := by
      have := op_single_smul_coverHomology («w» := w) (U := U) (φ := φ) (k := k) g⁻¹ (sphereImage h)
      rwa [inv_inv] at this
    rw [e, sphereImage, inducedMap_comp, ChainMap.homologyMap_comp]
    rfl
  refine Submodule.ext fun x => ?_
  rw [Submodule.mem_comap, mulVecRight_apply, val_hyperbolicGL_star_diagonalUnitGL]
  have hsum : ∀ t, op (x t) • (sphereImage (liftOff
        (coreUnion fun i => (LefschetzDuality.translate _ (c i)).comp (f i))
        (boundarySpheres (fun i => (LefschetzDuality.translate _ (c i)).comp (f i)) t)
        ((hf.translate c).boundary_notMem t)) :
        Homology ℤ (Cover U (offMap P.map (coreUnion f))) k) =
      op ((diagonal (Sum.elim (fun i => ((groupUnit (c i)⁻¹ : Λˣ) : Λ))
          fun i => ((groupUnit (c i)⁻¹ : Λˣ) : Λ)) *ᵥ x) t) •
        (sphereImage (liftOff (coreUnion f) (boundarySpheres f t) (hf.boundary_notMem t)) :
          Homology ℤ (Cover U (offMap P.map (coreUnion f))) k) := by
    intro t
    rw [mulVec_diagonal, op_mul, ← smul_smul]
    refine congrArg _ ?_
    rcases t with i | i
    · exact smul (c i) (liftOff (coreUnion f) (boundarySpheres f (.inl i))
        (hf.boundary_notMem _))
    · exact smul (c i) (liftOff (coreUnion f) (boundarySpheres f (.inr i))
        (hf.boundary_notMem _))
  exact Iff.of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun t _ => hsum t))

theorem IsClassOf.of_translate [Fintype ι] [DecidableEq ι] (hf : P.IsTubeSystem f)
    (c : ι → Multiplicative (Fin d → ℤ)) {θ : OddLGroup w k}
    (h : IsClassOf k (hf.translate c).relations θ) : IsClassOf k hf.relations θ := by
  have e : (fun i => (LefschetzDuality.translate _ (c i)⁻¹).comp
      ((LefschetzDuality.translate _ (c i)).comp (f i))) = f :=
    funext fun i => ContinuousMap.ext fun p => inv_smul_smul (c i) (f i p)
  rw [hf.relations_congr (((hf.translate c).translate fun i => (c i)⁻¹)) e.symm,
    (hf.translate c).relations_translate]
  exact h.comap_TU (star (diagonalUnitGL fun i => groupUnit ((c i)⁻¹)⁻¹))⁻¹ _ fun _ => rfl

end Translate

section RegularHomotopy

variable {n q m : ℕ} {V : CompactManifold.{u} (manifoldModel n)}
  {f g h : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V}

theorem regularHomotopic_symm (H : RegularHomotopic f g) : RegularHomotopic g f := by
  obtain ⟨Φ, h0, h1, hd, hc⟩ := H
  refine ⟨fun t => Φ (σ t), ?_, ?_, fun t => hd (σ t),
    hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
  · change Φ (σ 0) = g
    rw [unitInterval.symm_zero, h1]
  · change Φ (σ 1) = f
    rw [unitInterval.symm_one, h0]

theorem regularHomotopic_trans (H : RegularHomotopic f g) (K : RegularHomotopic g h) :
    RegularHomotopic f h := by
  obtain ⟨Φ, h0, h1, hd, hc⟩ := H
  obtain ⟨Ψ, k0, k1, kd, kc⟩ := K
  set a : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ)) with ha
  set b : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) with hb
  have hac : Continuous a := continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have hbc : Continuous b := continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then Φ (a t) else Ψ (b t), ?_, ?_, fun t => ?_, ?_⟩
  · have e : a 0 = 0 := by
      change projIcc 0 1 zero_le_one (2 * (0 : ℝ)) = 0
      rw [mul_zero, projIcc_left]
      rfl
    change (if ((0 : I) : ℝ) ≤ 1 / 2 then Φ (a 0) else Ψ (b 0)) = f
    rw [ite_eq_left (by norm_num), e, h0]
  · have e : b 1 = 1 := by
      change projIcc 0 1 zero_le_one (2 * (1 : ℝ) - 1) = 1
      rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
      rfl
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then Φ (a 1) else Ψ (b 1)) = h
    rw [ite_eq_right (by norm_num), e, k1]
  · dsimp only
    split_ifs
    · exact hd _
    · exact kd _
  · have e : (fun p : I × TangentBundle (Normal.tubeModel q m)
          (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
        tangentMap (Normal.tubeModel q m) (manifoldModel n)
          (if (p.1 : ℝ) ≤ 1 / 2 then Φ (a p.1) else Ψ (b p.1)) p.2) =
        fun p => if (p.1 : ℝ) ≤ 1 / 2 then
          tangentMap (Normal.tubeModel q m) (manifoldModel n) (Φ (a p.1)) p.2
          else tangentMap (Normal.tubeModel q m) (manifoldModel n) (Ψ (b p.1)) p.2 :=
      funext fun p => by split_ifs <;> rfl
    rw [e]
    refine Continuous.if_le (hc.comp ((hac.comp continuous_fst).prodMk continuous_snd))
      (kc.comp ((hbc.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
    have e₁ : a p.1 = 1 := by
      change projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)) = 1
      rw [hp, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
      rfl
    have e₂ : b p.1 = 0 := by
      change projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1) = 0
      rw [hp, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
      rfl
    rw [e₁, e₂, h1, k0]

def fibreFlip (q m : ℕ) : (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))
    ≃ₘ⟮Normal.tubeModel q m, Normal.tubeModel q m⟯
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) :=
  (Diffeomorph.refl (𝓡 (q - 1)) (HandleSphere q) ∞).prodCongr
    (fibreReflection m).toContinuousLinearEquiv.toDiffeomorph

theorem fibreFlip_zero (a : HandleSphere q) : fibreFlip q m (a, 0) = (a, 0) :=
  Prod.ext rfl (map_zero (fibreReflection m))

theorem isLocalDiffeomorph_comp_fibreFlip
    (hf : IsLocalDiffeomorph (Normal.tubeModel q m) (manifoldModel n) ∞ f) :
    IsLocalDiffeomorph (Normal.tubeModel q m) (manifoldModel n) ∞ (f ∘ fibreFlip q m) :=
  fun p => IsLocalDiffeomorphAt.comp (hf := (fibreFlip q m).isLocalDiffeomorph p)
    (hg := hf (fibreFlip q m p))

theorem regularHomotopic_comp_fibreFlip (H : RegularHomotopic f g) :
    RegularHomotopic (f ∘ fibreFlip q m) (g ∘ fibreFlip q m) := by
  obtain ⟨Φ, h0, h1, hd, hc⟩ := H
  refine ⟨fun t => Φ t ∘ fibreFlip q m, congrArg (· ∘ fibreFlip q m) h0,
    congrArg (· ∘ fibreFlip q m) h1, fun t => isLocalDiffeomorph_comp_fibreFlip (hd t), ?_⟩
  have e : (fun p : I × TangentBundle (Normal.tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
      tangentMap (Normal.tubeModel q m) (manifoldModel n) (Φ p.1 ∘ fibreFlip q m) p.2) =
      fun p => tangentMap (Normal.tubeModel q m) (manifoldModel n) (Φ p.1)
        (tangentMap (Normal.tubeModel q m) (Normal.tubeModel q m) (fibreFlip q m) p.2) :=
    funext fun p => tangentMap_comp_at p.2 ((hd p.1).mdifferentiable (by simp) _)
      ((fibreFlip q m).mdifferentiable (by simp) _)
  rw [e]
  exact hc.comp (continuous_fst.prodMk
    (((fibreFlip q m).contMDiff.continuous_tangentMap (by simp)).comp continuous_snd))

theorem continuous_of_tangentMap {Φ : I → HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V}
    (hc : Continuous fun p : I × TangentBundle (Normal.tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
      tangentMap (Normal.tubeModel q m) (manifoldModel n) (Φ p.1) p.2) :
    Continuous fun p : I × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) => Φ p.1 p.2 :=
  (FiberBundle.continuous_proj (Fin n → ℝ) (TangentSpace (manifoldModel n) (M := V))).comp
    (hc.comp (continuous_fst.prodMk
      ((Bundle.contMDiff_zeroSection ℝ (n := 0) (IB := Normal.tubeModel q m)
        (F := EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)))
        (TangentSpace (Normal.tubeModel q m)
          (M := HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))))).continuous.comp
            continuous_snd)))

end RegularHomotopy

section Orientation

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {M : Type u}
  [TopologicalSpace M] {U : UniversalCover π Y} {φ : C(M, Y)} {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold J ∞ M] {k : ℕ}

theorem det_fibreReflection (m : ℕ) :
    LinearMap.det ((fibreReflection m).toLinearEquiv :
      EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) = -1 := by
  have h : (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) ≠ 0 := fun h => by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (m + 1)) => x 0) h
    simp at this
  refine (Submodule.det_reflection _).trans ?_
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton h, pow_one]

omit [IsManifold J ∞ M] in
theorem tubeSign_fibreFlip (o : Orientation J w U φ) (e : (Fin (k + (k + 1)) → ℝ) ≃L[ℝ] E)
    (f g : FramedTube U φ k) (hg : ∀ p, g p = f (fibreFlip (k + 1) k p))
    (hf : ContMDiff (Normal.tubeModel (k + 1) k) J ∞ fun p => (f p).1.1)
    (a : HandleSphere (k + 1)) : tubeSign o e g a = -tubeSign o e f a := by
  let R : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    (fibreReflection k).toContinuousLinearEquiv
  let D : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E :=
    mfderiv (Normal.tubeModel (k + 1) k) J (fun p => (f p).1.1) (a, 0)
  have hR : HasMFDerivAt (Normal.tubeModel (k + 1) k) (Normal.tubeModel (k + 1) k)
      (fibreFlip (k + 1) k) (a, 0)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).prodMap R) := by
    have hid : HasMFDerivAt (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) (id : HandleSphere (k + 1) → _) a
        (mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) (id : HandleSphere (k + 1) → _) a) :=
      mdifferentiableAt_id.hasMFDerivAt
    have h := HasMFDerivAt.prodMap (p := (a, (0 : EuclideanSpace ℝ (Fin (k + 1))))) hid
      R.hasMFDerivAt
    rw [mfderiv_id, R.mfderiv_eq] at h
    exact h
  have hF : HasMFDerivAt (Normal.tubeModel (k + 1) k) J (fun p => (f p).1.1)
      (fibreFlip (k + 1) k (a, 0)) D := by
    rw [fibreFlip_zero]
    exact (hf.mdifferentiable (by simp) _).hasMFDerivAt
  have hD : mfderiv (Normal.tubeModel (k + 1) k) J (fun p => (g p).1.1) (a, 0) =
      D.comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).prodMap R) := by
    have e' : (fun p => (g p).1.1) = (fun p => (f p).1.1) ∘ fibreFlip (k + 1) k :=
      funext fun p => by
        change (g p).1.1 = (f (fibreFlip (k + 1) k p)).1.1
        rw [hg]
    rw [e']
    exact (hF.comp (a, 0) hR).mfderiv
  have h0 : g (a, 0) = f (a, 0) := by rw [hg, fibreFlip_zero]
  have hdet : LinearMap.det (tubeSplit k ∘ₗ e.symm.toContinuousLinearMap.toLinearMap ∘ₗ
        (D.comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).prodMap R)).toLinearMap) =
      -LinearMap.det (tubeSplit k ∘ₗ e.symm.toContinuousLinearMap.toLinearMap ∘ₗ
        D.toLinearMap) := by
    change LinearMap.det ((tubeSplit k ∘ₗ e.symm.toContinuousLinearMap.toLinearMap ∘ₗ
      D.toLinearMap) ∘ₗ (LinearMap.id.prodMap ((fibreReflection k).toLinearEquiv :
        EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))))) = _
    rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, det_fibreReflection, one_mul,
      mul_neg_one]
  change (o.sign (g (a, 0)) : ℤ) * sphereSign k a * (SignType.sign (LinearMap.det
      (tubeSplit k ∘ₗ e.symm.toContinuousLinearMap.toLinearMap ∘ₗ
        (mfderiv (Normal.tubeModel (k + 1) k) J (fun p => (g p).1.1) (a, 0) :
          EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E).toLinearMap)) : ℤ) =
    -((o.sign (f (a, 0)) : ℤ) * sphereSign k a * (SignType.sign (LinearMap.det
      (tubeSplit k ∘ₗ e.symm.toContinuousLinearMap.toLinearMap ∘ₗ D.toLinearMap)) : ℤ))
  rw [h0, hD, hdet, Left.sign_neg, SignType.coe_neg, mul_neg]

theorem tubeSign_of_regularHomotopy [FiniteDimensional ℝ E] (o : Orientation J w U φ)
    (e : (Fin (k + (k + 1)) → ℝ) ≃L[ℝ] E)
    (G : C(I × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))), Cover U φ))
    (f g : FramedTube U φ k) (h0 : ∀ p, G (0, p) = f p) (h1 : ∀ p, G (1, p) = g p)
    (hb : ∀ t p, Bijective (mfderiv (Normal.tubeModel (k + 1) k) J (fun p => (G (t, p)).1.1) p))
    (hc : Continuous fun q : I × TangentBundle (Normal.tubeModel (k + 1) k)
      (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
        tangentMap (Normal.tubeModel (k + 1) k) J (fun p => (G (q.1, p)).1.1) q.2)
    (a : HandleSphere (k + 1)) : tubeSign o e g a = tubeSign o e f a := by
  have hsign := sign_mfderiv_of_regularHomotopy o e.symm (fun t p => (G (t, p)).1.1) hb hc
    (G.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I (a, 0)))) (a, 0)
    (fun _ => rfl) (tubeSplitEquiv k)
    (fun t => mfderiv (Normal.tubeModel (k + 1) k) J (fun p => (G (t, p)).1.1) (a, 0))
    (fun _ => rfl)
  change (o.sign (G (0, (a, 0))) : ℤ) * _ = (o.sign (G (1, (a, 0))) : ℤ) * _ at hsign
  have e₀ : (fun p => (G (0, p)).1.1) = fun p => (f p).1.1 := funext fun p => by rw [h0]
  have e₁ : (fun p => (G (1, p)).1.1) = fun p => (g p).1.1 := funext fun p => by rw [h1]
  rw [h0, h1, e₀, e₁] at hsign
  unfold tubeSign
  rw [mul_right_comm]
  conv_rhs => rw [mul_right_comm]
  exact (congrArg (· * sphereSign k a) hsign).symm

end Orientation

section Geometry

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

theorem sphereDatum_homotopic_of_sphereImage_eq (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (f g : C(HandleSphere (k + 1), Cover U P.map))
    (h : (sphereImage f : Homology ℤ (Cover U P.map) k) = sphereImage g)
    (β γ : SphereDatum P.map (k + 1)) (hβ : ∀ z, β.sphere z = (f z).1.1)
    (hγ : ∀ z, γ.sphere z = (g z).1.1) : β.Homotopic γ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have : Small.{0} P.manifold := by
    cases isEmpty_or_nonempty P.manifold
    · infer_instance
    · exact Novikov.HomotopySphere.EvenSurgery.small_of_secondCountable _
  have : ∀ n, Small.{0} (RelCWComplex.cell (univ : Set Y) n) := fun n => by
    have := RelCWComplex.FiniteType.finite_cell (C := (univ : Set Y)) (D := ∅) n
    infer_instance
  have : Small.{0} Y := by
    refine small_of_surjective (f := fun p : Σ n, Σ _ : RelCWComplex.cell (univ : Set Y) n,
      closedBall (0 : Fin n → ℝ) 1 => RelCWComplex.map p.1 p.2.1 p.2.2.1) fun y => ?_
    have hy : y ∈ ⋃ (n) (i : RelCWComplex.cell (univ : Set Y) n), CWComplex.closedCell n i := by
      rw [CWComplex.union]
      trivial
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hn
    exact ⟨⟨n, i, x, hx⟩, rfl⟩
  exact sphereDatum_homotopic_of_surjective U P.map (by omega) hP
    (surjective_homology_coverMap_odd (by omega) hX P (j + 1 + 1) (j + 1) (by omega)) f g h β γ
    hβ hγ

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_relations_of_regularHomotopy (hk : 2 ≤ k)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → FramedTube U P.map k)
    (hf : P.IsTubeSystem f) (hg : P.IsTubeSystem g)
    (G : ι → C(I × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))), Cover U P.map))
    (h0 : ∀ i p, G i (0, p) = f i p) (h1 : ∀ i p, G i (1, p) = g i p)
    (hd : ∀ i t, IsLocalDiffeomorph (Normal.tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (G i (t, p)).1.1)
    (hc : ∀ i, Continuous fun q : I × TangentBundle (Normal.tubeModel (k + 1) k)
      (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
        tangentMap (Normal.tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
          (fun p => (G i (q.1, p)).1.1) q.2) :
    ∃ D : Matrix ι ι Λ,
      hg.relations = hf.relations.comap (mulVecRight (upperGL (D - sign k • Dᴴ)).val) := by
  obtain ⟨K, hK, hgen, hK0, hK1⟩ := exists_genericTrack P f g hf hg G h0 h1 hd hc
  have shrink : ∀ (F : ι → FramedTube U P.map k) (t : ℝ), (∀ i p, K i (t, p) = F i p) →
      IsShrinking K F t := fun F t h i =>
    ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun a b => by rw [one_smul, h]⟩
  have free : ∀ (F : ι → FramedTube U P.map k) (hF : P.IsTubeSystem F) (t : ℝ),
      (∀ i p, K i (t, p) = F i p) → t ∉ crossingTimes K := by
    rintro F hF t h ⟨-, ⟨i, a⟩, ⟨j, b⟩, hne, he⟩
    change (K i (t, (a, 0))).1.1 = (K j (t, (b, 0))).1.1 at he
    rw [h, h] at he
    by_cases hij : i = j
    · subst hij
      exact hne (Prod.ext rfl (congrArg Prod.fst
        ((hF.framed i).isSmoothOpenEmbedding.isOpenEmbedding.injective he)))
    · exact Set.disjoint_left.1 (hF.disjoint hij) (mem_range_self (a, 0)) ⟨(b, 0), he.symm⟩
  let N (s t : ℝ) : Finset ℝ := hgen.finite_crossingTimes.toFinset.filter fun τ => s < τ ∧ τ < t
  have mem : ∀ (s t τ : ℝ), τ ∈ N s t ↔ τ ∈ crossingTimes K ∧ s < τ ∧ τ < t := fun s t τ => by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  have key : ∀ (n : ℕ) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ 1 → s ∉ crossingTimes K →
      t ∉ crossingTimes K → (N s t).card = n →
      ∀ (F F' : ι → FramedTube U P.map k) (hF : P.IsTubeSystem F) (hF' : P.IsTubeSystem F'),
      IsShrinking K F s → IsShrinking K F' t → ∃ D : Matrix ι ι Λ,
        hF'.relations = hF.relations.comap (mulVecRight (upperGL (D - sign k • Dᴴ)).val) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro s t hs hst ht hsf htf hn F F' hF hF' hFs hFt
    rcases (N s t).eq_empty_or_nonempty with he | hne
    · have hfree : ∀ τ ∈ Icc s t, τ ∉ crossingTimes K := fun τ hτ hc => by
        have h₁ : s < τ := lt_of_le_of_ne hτ.1 fun h => hsf (h ▸ hc)
        have h₂ : τ < t := lt_of_le_of_ne hτ.2 fun h => htf (h ▸ hc)
        have h₃ := (mem s t τ).2 ⟨hc, h₁, h₂⟩
        rw [he] at h₃
        exact Finset.notMem_empty _ h₃
      refine ⟨0, ?_⟩
      have h₀ : (upperGL ((0 : Matrix ι ι Λ) - sign k • (0 : Matrix ι ι Λ)ᴴ)).val = 1 := by
        rw [conjTranspose_zero, smul_zero, sub_zero]
        exact fromBlocks_one
      rw [← relations_eq_of_isShrinking P K hK s t hs hst ht hfree F F' hF hF' hFs hFt]
      ext x
      rw [Submodule.mem_comap, mulVecRight_apply, h₀, one_mulVec]
    · set t₀ := (N s t).min' hne with ht₀def
      obtain ⟨ht₀, hst₀, ht₀t⟩ := (mem s t t₀).1 ((N s t).min'_mem hne)
      let M := insert t (N t₀ t)
      have hM : M.Nonempty := Finset.insert_nonempty _ _
      have ht₀M : t₀ < M.min' hM := by
        rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact ht₀t
        · exact ((mem _ _ _).1 hy).2.1
      have hMt : M.min' hM ≤ t := M.min'_le _ (Finset.mem_insert_self _ _)
      set b := (t₀ + M.min' hM) / 2 with hbdef
      have ht₀b : t₀ < b := by rw [hbdef]; linarith
      have hbM : b < M.min' hM := by rw [hbdef]; linarith
      have hbt : b < t := hbM.trans_le hMt
      have above : ∀ τ ∈ crossingTimes K, t₀ < τ → τ < t → b < τ := fun τ hτ h₁ h₂ =>
        hbM.trans_le (M.min'_le _ (Finset.mem_insert_of_mem ((mem _ _ _).2 ⟨hτ, h₁, h₂⟩)))
      have only : ∀ τ ∈ Icc s b, τ ∈ crossingTimes K → τ = t₀ := by
        intro τ hτ hc
        have h₁ : s < τ := lt_of_le_of_ne hτ.1 fun h => hsf (h ▸ hc)
        have h₂ : τ < t := hτ.2.trans_lt hbt
        refine le_antisymm (le_of_not_gt fun h => ?_)
          ((N s t).min'_le _ ((mem _ _ _).2 ⟨hc, h₁, h₂⟩))
        exact (above τ hc h h₂).not_ge hτ.2
      obtain ⟨s', hs', t', ht', g₁, g₂, hg₁, hg₂, h₁s, h₂t, D₁, hD₁⟩ :=
        exists_relations_of_crossing hk P K hK hgen f hf hK0 t₀ ht₀ s b hs hst₀ ht₀b
          (hbt.le.trans ht) only
      have hs'f : ∀ τ ∈ Icc s s', τ ∉ crossingTimes K := fun τ hτ hc => by
        have h := only τ ⟨hτ.1, hτ.2.trans (hs'.2.le.trans ht₀b.le)⟩ hc
        exact (hτ.2.trans_lt hs'.2).ne h
      have e₁ := relations_eq_of_isShrinking P K hK s s' hs hs'.1
        (hs'.2.le.trans (ht₀t.le.trans ht)) hs'f F g₁ hF hg₁ hFs h₁s
      have ht't : t' < t := ht'.2.trans_lt hbt
      have ht'f : t' ∉ crossingTimes K := fun hc =>
        (above t' hc ht'.1 ht't).not_ge ht'.2
      have hlt : (N t' t).card < n := by
        rw [← hn]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun τ hτ => ?_).2
          ⟨t₀, (N s t).min'_mem hne, fun h => ((mem _ _ _).1 h).2.1.not_gt ht'.1⟩)
        obtain ⟨h₁, h₂, h₃⟩ := (mem _ _ _).1 hτ
        exact (mem _ _ _).2 ⟨h₁, hst₀.trans (ht'.1.trans h₂), h₃⟩
      obtain ⟨D₂, hD₂⟩ := ih _ hlt t' t (hs.trans (hst₀.le.trans ht'.1.le)) ht't.le ht ht'f htf
        rfl g₂ F' hg₂ hF' h₂t hFt
      refine ⟨D₁ + D₂, ?_⟩
      have hm : (upperGL (D₁ - sign k • D₁ᴴ)).val * (upperGL (D₂ - sign k • D₂ᴴ)).val =
          (upperGL ((D₁ + D₂) - sign k • (D₁ + D₂)ᴴ)).val := by
        change fromBlocks 1 (D₁ - sign k • D₁ᴴ) 0 1 * fromBlocks 1 (D₂ - sign k • D₂ᴴ) 0 1 =
          fromBlocks 1 ((D₁ + D₂) - sign k • (D₁ + D₂)ᴴ) 0 1
        rw [fromBlocks_multiply, conjTranspose_add, smul_add]
        simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
          zero_add]
        congr 1
        abel
      rw [hD₂, hD₁, e₁]
      ext x
      simp only [Submodule.mem_comap, mulVecRight_apply, mulVec_mulVec, hm]
  have s0 := shrink f 0 hK0
  have s1 := shrink g 1 hK1
  exact key _ 0 1 le_rfl zero_le_one le_rfl (free f hf 0 hK0) (free g hg 1 hK1) rfl f g hf hg
    s0 s1

theorem exists_regularHomotopy_of_sphereImage_eq (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (f g : FramedTube U P.map k)
    (hf : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) f)
    (hg : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) g)
    (h : (sphereImage (f.comp (coreSphere k)) : Homology ℤ (Cover U P.map) k) =
      sphereImage (g.comp (coreSphere k))) :
    ∃ (c : Multiplicative (Fin d → ℤ))
      (G : C(I × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))), Cover U P.map)),
      (∀ p, G (0, p) = f p) ∧ (∀ p, G (1, p) = c • g p) ∧
      (∀ t, IsLocalDiffeomorph (Normal.tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
        fun p => (G (t, p)).1.1) ∧
      Continuous fun q : I × TangentBundle (Normal.tubeModel (k + 1) k)
        (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
          tangentMap (Normal.tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
            (fun p => (G (q.1, p)).1.1) q.2 := by
  have hfl : IsLocalDiffeomorph (Normal.tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (f p).1.1 := hf.isSmoothOpenEmbedding.isLocalDiffeomorph
  have hgl : IsLocalDiffeomorph (Normal.tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (g p).1.1 := hg.isSmoothOpenEmbedding.isLocalDiffeomorph
  obtain ⟨β, hβ, hF⟩ := hf.framed
  obtain ⟨γ, hγ, hG⟩ := hg.framed
  have hβγ : β.Homotopic γ :=
    sphereDatum_homotopic_of_sphereImage_eq hk hX P hP _ _ h β γ hβ hγ
  have hββ : β.Homotopic β :=
    ⟨β.sphere.comp ⟨Prod.snd, continuous_snd⟩, β.disc.comp ⟨Prod.snd, continuous_snd⟩,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => β.disc_sphere⟩
  obtain ⟨f₀, -, hclass⟩ := exists_immersionClass (q := k + 1) (m := k) P.toNormalMap
    (by omega) (by omega) β
  have hfc := ((hclass fun p => (f p).1.1).1 ⟨hfl, β, hββ, hβ, hF⟩).2
  have hgc := ((hclass fun p => (g p).1.1).1 ⟨hgl, γ, hβγ, hγ, hG⟩).2
  have hfg : RegularHomotopic (V := P.manifold) (fun p => (f p).1.1) (fun p => (g p).1.1) ∨
      RegularHomotopic (V := P.manifold) ((fun p => (f p).1.1) ∘ fibreFlip (k + 1) k)
        (fun p => (g p).1.1) := by
    have flip : ∀ a : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → P.manifold,
        a ∘ Prod.map id (fibreReflection k) = a ∘ fibreFlip (k + 1) k := fun _ => rfl
    have invol : ∀ a : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → P.manifold,
        (a ∘ fibreFlip (k + 1) k) ∘ fibreFlip (k + 1) k = a := fun a => funext fun p =>
      congrArg a (Prod.ext rfl (Submodule.reflection_reflection _ p.2))
    rw [flip] at hfc hgc
    rcases hfc with hfc | hfc <;> rcases hgc with hgc | hgc
    · exact Or.inl (regularHomotopic_trans (regularHomotopic_symm hfc) hgc)
    · have h₁ := regularHomotopic_comp_fibreFlip (regularHomotopic_symm hfc)
      exact Or.inr (regularHomotopic_trans h₁ hgc)
    · have h₁ := regularHomotopic_comp_fibreFlip (regularHomotopic_symm hfc)
      rw [invol] at h₁
      exact Or.inr (regularHomotopic_trans h₁ hgc)
    · exact Or.inl (regularHomotopic_trans (regularHomotopic_symm hfc) hgc)
  have hcov : IsCoveringMap (Cover.base U P.map) :=
    (Even.Cover.isQuotientCoveringMap_base U P.map).isCoveringMap
  have : PreconnectedSpace (HandleSphere (k + 1)) := by
    refine Subtype.preconnectedSpace (isPreconnected_sphere ?_ _ _)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < k + 1 by omega)
  have lift : ∀ (f' : FramedTube U P.map k),
      RegularHomotopic (V := P.manifold) (fun p => (f' p).1.1) (fun p => (g p).1.1) →
      ∃ (c : Multiplicative (Fin d → ℤ))
        (G : C(I × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))), Cover U P.map)),
        (∀ p, G (0, p) = f' p) ∧ (∀ p, G (1, p) = c • g p) ∧
        (∀ t, IsLocalDiffeomorph (Normal.tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
          fun p => (G (t, p)).1.1) ∧
        Continuous fun q : I × TangentBundle (Normal.tubeModel (k + 1) k)
          (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
            tangentMap (Normal.tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
              (fun p => (G (q.1, p)).1.1) q.2 := by
    rintro f' ⟨Φ, hΦ0, hΦ1, hΦd, hΦc⟩
    let Φ' : C(I × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))), P.manifold) :=
      ⟨fun q => Φ q.1 q.2, continuous_of_tangentMap hΦc⟩
    have hstart : ∀ p, Φ' (0, p) = Cover.base U P.map (f' p) := fun p => congrFun hΦ0 p
    set G := hcov.liftHomotopy Φ' f' hstart with hGdef
    have hG : ∀ t p, (G (t, p)).1.1 = Φ t p := fun t p =>
      congrFun (hcov.liftHomotopy_lifts Φ' f' hstart) (t, p)
    have hG0 : ∀ p, G (0, p) = f' p := fun p => hcov.liftHomotopy_zero Φ' f' hstart p
    have hfun : ∀ t, (fun p => (G (t, p)).1.1) = Φ t := fun t => funext (hG t)
    let p₀ : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) := (basePoint k, 0)
    have hb : Cover.base U P.map (G (1, p₀)) = Cover.base U P.map (g p₀) :=
      (hG 1 p₀).trans (congrFun hΦ1 p₀)
    obtain ⟨c, hc⟩ := (Even.Cover.isQuotientCoveringMap_base U P.map).apply_eq_iff_mem_orbit.1 hb
    have hG1 : (fun p => G (1, p)) = fun p => c • g p := by
      refine hcov.eq_of_comp_eq (G.continuous.comp (continuous_const.prodMk continuous_id))
        (g.continuous.const_smul c) (funext fun p => ?_) p₀ hc.symm
      exact (hG 1 p).trans (congrFun hΦ1 p)
    refine ⟨c, G, hG0, congrFun hG1, fun t => ?_, ?_⟩
    · rw [hfun]
      exact hΦd t
    · simp only [hfun]
      exact hΦc
  rcases hfg with hfg | hfg
  · exact lift f hfg
  · let f' : FramedTube U P.map k := f.comp ⟨fibreFlip (k + 1) k, (fibreFlip (k + 1) k).continuous⟩
    obtain ⟨c, G, hG0, hG1, hGd, hGc⟩ := lift f' hfg
    refine absurd ?_ (show (-1 : ℤ) ≠ 1 by norm_num)
    have h₁ : tubeSign P.degreeOne.orientation (oddCoordinates k) f' (basePoint k) = -1 := by
      rw [tubeSign_fibreFlip P.degreeOne.orientation (oddCoordinates k) f f' (fun _ => rfl)
        hfl.contMDiff, hf.tubeSign_eq]
    have h₂ := tubeSign_of_regularHomotopy P.degreeOne.orientation (oddCoordinates k) G f'
      ((translate _ c).comp g) hG0 hG1
      (fun t p => by
        rw [← (hGd t).mfderivToContinuousLinearEquiv_coe (by simp) p]
        exact ((hGd t).mfderivToContinuousLinearEquiv (by simp) p).bijective) hGc (basePoint k)
    rw [tubeSign_translate, hg.tubeSign_eq, h₁] at h₂
    exact h₂.symm

end Geometry

end Novikov.WallSurgery.Odd
