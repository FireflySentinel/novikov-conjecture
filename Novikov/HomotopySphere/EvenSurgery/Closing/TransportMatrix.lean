module

public import Novikov.HomotopySphere.EvenSurgery.Closing.BoundaryMatrix
public import Novikov.WallSurgery.Normal.Complete
public import Novikov.HomotopySphere.EvenSurgery.Closing.GaussPlanes

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module Bundle
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel cobordismModel CompactManifold BoundaryParametrization
  HandleSphere)
open WallSurgery.Normal (ProjectionBundle StableFraming appendStab splitStab continuous_smul_tangent
  continuous_add_tangent IsBoundaryRestriction)

section Stabilize

variable {n s : ℕ} {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ (Fin (n + 1) → ℝ) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  {η : ProjectionBundle M}

theorem framingLinear_stabilize (F : StableFraming J η s) (a : ℕ) (x : M)
    (v : Fin (n + 1) → ℝ) (c : Fin (s + a) → ℝ) :
    framingLinear (F.stabilize a) x (v, c) = appendStab (n + 1) (s + a)
      ((F.toFun x (v, 0, ((appendStab s a).symm c).1)).1,
        appendStab s a ((F.toFun x (v, 0, ((appendStab s a).symm c).1)).2.2,
          ((appendStab s a).symm c).2)) := rfl

theorem boundaryMatrix_stabilize (F : StableFraming J η s) (a : ℕ) (i : HandleSphere (n + 1) → M)
    (ν : (u : HandleSphere (n + 1)) → TangentSpace J (i u)) (u : HandleSphere (n + 1)) :
    boundaryMatrix (F.stabilize a) i ν u =
      castMatrix (Nat.add_assoc (n + 1) s a) (stabMatrix (boundaryMatrix F i ν u) a) := by
  refine Matrix.ext_of_mulVec_single fun l => ?_
  generalize (Pi.single l 1 : Fin (n + 1 + (s + a)) → ℝ) = z
  set h := Nat.add_assoc (n + 1) s a with hh
  have e : castMatrix h (stabMatrix (boundaryMatrix F i ν u) a) *ᵥ z =
      (stabMatrix (boundaryMatrix F i ν u) a *ᵥ fun b => z (Fin.cast h b)) ∘
        Fin.cast h.symm := by
    change (stabMatrix (boundaryMatrix F i ν u) a).submatrix (finCongr h).symm
      (finCongr h).symm *ᵥ z = _
    rw [submatrix_mulVec_equiv]
    rfl
  set y : Fin (n + 1 + s) → ℝ := fun b => z (Fin.cast h (Fin.castAdd a b)) with hy
  set w : Fin a → ℝ := fun b => z (Fin.cast h (Fin.natAdd (n + 1 + s) b)) with hw
  have h1 : sphereDirections (n := n) (s := s + a) z = sphereDirections y := by
    refine PiLp.ext fun j => ?_
    exact congrArg z (Fin.ext rfl)
  have h2 : stableDirections (n := n) (s := s + a) z = appendStab s a (stableDirections y, w) := by
    rw [appendStab_eq_append]
    funext j
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact congrArg z (Fin.ext rfl)
    | right j =>
      rw [Fin.append_right]
      exact congrArg z (Fin.ext (Nat.add_assoc (n + 1) s j).symm)
  rw [e, stabMatrix_mulVec, boundaryMatrix_mulVec, boundaryMatrix_mulVec, h1, h2,
    framingLinear_stabilize, (appendStab s a).symm_apply_apply]
  change _ = Fin.append (framingLinear F (i u) (boundaryVector i ν u (sphereDirections y),
    stableDirections y)) w ∘ Fin.cast h.symm
  set p := F.toFun (i u) (boundaryVector i ν u (sphereDirections y), 0, stableDirections y) with hp
  change appendStab (n + 1) (s + a) (p.1, appendStab s a (p.2.2, w)) =
    Fin.append (appendStab (n + 1) s (p.1, p.2.2)) w ∘ Fin.cast h.symm
  rw [appendStab_eq_append, appendStab_eq_append, appendStab_eq_append, Fin.append_assoc]
  rfl

theorem boundaryMatrix_stabilize_eq (F : StableFraming J η s) (a : ℕ)
    (i : HandleSphere (n + 1) → M) (ν : (u : HandleSphere (n + 1)) → TangentSpace J (i u)) :
    boundaryMatrix (F.stabilize a) i ν =
      fun u => castMatrix (Nat.add_assoc (n + 1) s a) (stabMatrix (boundaryMatrix F i ν u) a) :=
  funext fun u => boundaryMatrix_stabilize F a i ν u

theorem continuous_boundaryVector {i : HandleSphere (n + 1) → M}
    {ν : (u : HandleSphere (n + 1)) → TangentSpace J (i u)} (h : IsTransverse i ν)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    Continuous fun u : HandleSphere (n + 1) =>
      (⟨i u, boundaryVector i ν u w⟩ : TangentBundle J M) := by
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := {0}ᶜ
  have Uo : IsOpen U := isOpen_compl_singleton
  have tc := (contMDiffOn_direction (n := n)).continuousOn_tangentMapWithin (mod_cast le_top)
    Uo.uniqueMDiffOn
  have lift : Continuous fun u : HandleSphere (n + 1) =>
      (tangentBundleModelSpaceHomeomorph (𝓡 (n + 1))).symm
        ((u : EuclideanSpace ℝ (Fin (n + 1))), w) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 (n + 1))).symm.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)
  have ne (u : HandleSphere (n + 1)) : (u : EuclideanSpace ℝ (Fin (n + 1))) ∈ U :=
    ne_zero_of_mem_unit_sphere u
  have A := tc.comp_continuous lift fun u => ne u
  have T := (h.smooth.continuous_tangentMap (mod_cast le_top)).comp A
  have value (u : HandleSphere (n + 1)) : (tangentMap (𝓡 n) J i ∘ fun u : HandleSphere (n + 1) =>
      tangentMapWithin (𝓡 (n + 1)) (𝓡 n) (direction (n := n)) U
        ((tangentBundleModelSpaceHomeomorph (𝓡 (n + 1))).symm
          ((u : EuclideanSpace ℝ (Fin (n + 1))), w))) u =
      ⟨i u, mfderiv (𝓡 n) J i u (mfderiv (𝓡 (n + 1)) (𝓡 n) (direction (n := n))
        (u : EuclideanSpace ℝ (Fin (n + 1))) w)⟩ := by
    have move : ∀ (y : HandleSphere (n + 1)), y = u → ∀ b : EuclideanSpace ℝ (Fin n),
        (⟨i y, mfderiv (𝓡 n) J i y b⟩ : TangentBundle J M) = ⟨i u, mfderiv (𝓡 n) J i u b⟩ := by
      rintro y rfl b
      rfl
    have e : tangentMapWithin (𝓡 (n + 1)) (𝓡 n) (direction (n := n)) U
        ((tangentBundleModelSpaceHomeomorph (𝓡 (n + 1))).symm
          ((u : EuclideanSpace ℝ (Fin (n + 1))), w)) =
        ⟨direction (u : EuclideanSpace ℝ (Fin (n + 1))),
          mfderiv (𝓡 (n + 1)) (𝓡 n) (direction (n := n))
            (u : EuclideanSpace ℝ (Fin (n + 1))) w⟩ := by
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      change mfderivWithin (𝓡 (n + 1)) (𝓡 n) (direction (n := n)) U
        (u : EuclideanSpace ℝ (Fin (n + 1))) w = _
      rw [mfderivWithin_of_isOpen Uo (ne u)]
    rw [Function.comp_apply, e]
    exact move _ (direction_coe u) _
  have D := T.congr value
  have N : Continuous fun u : HandleSphere (n + 1) => (⟨i u, ν u⟩ : TangentBundle J M) :=
    h.continuous
  have c : Continuous fun u : HandleSphere (n + 1) =>
      Inner.inner ℝ (u : EuclideanSpace ℝ (Fin (n + 1))) w :=
    continuous_subtype_val.inner continuous_const
  refine (continuous_add_tangent (J := J) (p := i) D
    (continuous_smul_tangent (J := J) (p := i) N c)).congr fun u => ?_
  exact congrArg (TotalSpace.mk (i u)) (boundaryVector_eq h.smooth ν u w).symm

theorem continuous_matrix_of_framing {Z : Type*} [TopologicalSpace Z] {d : ℕ}
    (M : Z → Matrix (Fin d) (Fin d) ℝ) (h : ∀ z, Continuous fun x => M x *ᵥ z) : Continuous M := by
  refine continuous_matrix fun a b => ?_
  have c := (continuous_apply a).comp (h (Pi.single b 1))
  refine c.congr fun x => ?_
  change (M x *ᵥ Pi.single b 1) a = _
  rw [mulVec_single_one]
  rfl

theorem matrixHomotopic_boundaryMatrix_of_homotopic {F G : StableFraming J η s}
    (hFG : F.Homotopic G) (hr : η.rank = 0) {i : HandleSphere (n + 1) → M}
    {ν : (u : HandleSphere (n + 1)) → TangentSpace J (i u)} (h : IsTransverse i ν) :
    MatrixHomotopic (boundaryMatrix F i ν) (boundaryMatrix G i ν) := by
  obtain ⟨Φ, h0, h1, hc⟩ := hFG
  refine ⟨fun p => boundaryMatrix (Φ p.1) i ν p.2, ?_, fun u => ?_, fun u => ?_,
    fun p => det_boundaryMatrix_ne_zero (Φ p.1) hr h p.2⟩
  · refine continuous_matrix_of_framing _ fun z => ?_
    have q : Continuous fun p : unitInterval × HandleSphere (n + 1) =>
        (Φ p.1).toFun (i p.2) (boundaryVector i ν p.2 (sphereDirections z),
          0, stableDirections z) :=
      hc.comp (continuous_fst.prodMk
        (((continuous_boundaryVector h (sphereDirections z)).comp continuous_snd).prodMk
          (continuous_const.prodMk continuous_const)))
    have e : (fun p : unitInterval × HandleSphere (n + 1) =>
        boundaryMatrix (Φ p.1) i ν p.2 *ᵥ z) = fun p =>
        appendStab (n + 1) s
          (((Φ p.1).toFun (i p.2) (boundaryVector i ν p.2 (sphereDirections z),
            0, stableDirections z)).1,
          ((Φ p.1).toFun (i p.2) (boundaryVector i ν p.2 (sphereDirections z),
            0, stableDirections z)).2.2) :=
      funext fun p => boundaryMatrix_mulVec (Φ p.1) i ν p.2 z
    rw [e]
    exact (appendStab (n + 1) s).continuous.comp
      ((continuous_fst.comp q).prodMk (continuous_snd.comp (continuous_snd.comp q)))
  · change boundaryMatrix (Φ 0) i ν u = _
    rw [h0]
  · change boundaryMatrix (Φ 1) i ν u = _
    rw [h1]

end Stabilize

section Cobordism

variable {n t : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) W]
  [IsManifold (cobordismModel (n + 1)) ∞ W] {η : ProjectionBundle W}
  (G : StableFraming (cobordismModel (n + 1)) η t)

local notation "EW" => (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)

def cobInput (A : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EW) (X : EW) :
    (Fin (n + 1 + (t + 1)) → ℝ) →ₗ[ℝ] EW × (Fin η.amb → ℝ) × (Fin t → ℝ) :=
  (A ∘ₗ sphereDirections +
    ((LinearMap.proj (Fin.last t)) ∘ₗ stableDirections).smulRight X).prod
    (LinearMap.prod 0 (LinearMap.funLeft ℝ ℝ Fin.castSucc ∘ₗ stableDirections))

def cobOutput : (EW × (Fin η.rank → ℝ) × (Fin t → ℝ)) →ₗ[ℝ] (Fin (n + 1 + (t + 1)) → ℝ) :=
  (appendStab (n + 1) (t + 1)).toLinearEquiv.toLinearMap ∘ₗ
    (LinearMap.fst ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _).prod
      ((appendStab t 1).toLinearEquiv.toLinearMap ∘ₗ
        (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _).prod
          (LinearMap.pi fun _ => (PiLp.projₗ 2 (fun _ : Fin 1 => ℝ) 0) ∘ₗ
            (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _)))

def cobMatrix (p : W) (A : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EW) (X : EW) :
    Matrix (Fin (n + 1 + (t + 1))) (Fin (n + 1 + (t + 1))) ℝ :=
  let T : (EW × (Fin η.amb → ℝ) × (Fin t → ℝ)) →L[ℝ] EW × (Fin η.rank → ℝ) × (Fin t → ℝ) :=
    G.toFun p
  LinearMap.toMatrix' (cobOutput ∘ₗ T.toLinearMap ∘ₗ cobInput A X)

theorem cobMatrix_mulVec (p : W) (A : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EW) (X : EW)
    (z : Fin (n + 1 + (t + 1)) → ℝ) :
    cobMatrix G p A X *ᵥ z = cobOutput (η := η) (G.toFun p
      (A (sphereDirections z) + stableDirections (n := n) z (Fin.last t) • X, 0,
        fun j => stableDirections (n := n) z j.castSucc)) :=
  LinearMap.toMatrix'_mulVec _ _

theorem det_cobMatrix_ne_zero (ha : η.amb = 0) (hr : η.rank = 0) (p : W)
    (A : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EW) (X : EW)
    (h : ∀ (z : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ), A z + a • X = 0 → z = 0 ∧ a = 0) :
    (cobMatrix G p A X).det ≠ 0 := by
  intro hd
  obtain ⟨z, z0, hz⟩ := exists_mulVec_eq_zero_iff.mpr hd
  rw [cobMatrix_mulVec] at hz
  have : Subsingleton (Fin η.amb → ℝ) := by
    rw [ha]
    infer_instance
  have : Subsingleton (Fin η.rank → ℝ) := by
    rw [hr]
    infer_instance
  set v : EW := A (sphereDirections z) + stableDirections (n := n) z (Fin.last t) • X with hv
  set c : Fin t → ℝ := fun j => stableDirections (n := n) z j.castSucc with hc
  set T : (EW × (Fin η.amb → ℝ) × (Fin t → ℝ)) →L[ℝ] EW × (Fin η.rank → ℝ) × (Fin t → ℝ) :=
    G.toFun p with hT
  change cobOutput (η := η) (T (v, 0, c)) = 0 at hz
  have h1 : appendStab (n + 1) (t + 1) ((T (v, 0, c)).1.1, appendStab t 1
      ((T (v, 0, c)).2.2, fun _ => (T (v, 0, c)).1.2 0)) = 0 := hz
  have h2 := (appendStab (n + 1) (t + 1)).injective
    (h1.trans (map_zero (appendStab (n + 1) (t + 1))).symm)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h2
  have h3 := (appendStab t 1).injective (e2.trans (map_zero (appendStab t 1)).symm)
  obtain ⟨e3, e4⟩ := Prod.ext_iff.1 h3
  have all : T (v, 0, c) = 0 := by
    refine Prod.ext (Prod.ext e1 (PiLp.ext fun j => ?_)) (Prod.ext (Subsingleton.elim _ _) e3)
    have := congrFun e4 0
    rwa [Subsingleton.elim j 0]
  have inj := (G.bijOn p).injOn (x₁ := (v, (0 : Fin η.amb → ℝ), c))
    (by exact map_zero (η.proj p)) (x₂ := 0) (by exact map_zero (η.proj p))
    (all.trans (map_zero T).symm)
  have i1 : v = 0 := (Prod.ext_iff.mp inj).1
  have i2 : c = 0 := (Prod.ext_iff.mp (Prod.ext_iff.mp inj).2).2
  obtain ⟨s1, s2⟩ := h _ _ (hv ▸ i1)
  refine z0 (funext fun j => ?_)
  induction j using Fin.addCases with
  | left j => exact congrFun (congrArg WithLp.ofLp s1) j
  | right j =>
    change stableDirections (n := n) z j = 0
    induction j using Fin.lastCases with
    | last => exact s2
    | cast j => exact congrFun i2 j

theorem continuous_cobMatrix {Z : Type*} [TopologicalSpace Z] (p : Z → W)
    (A : Z → EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EW) (X : Z → EW)
    (hA : ∀ w, Continuous fun z => (⟨p z, A z w⟩ : TangentBundle (cobordismModel (n + 1)) W))
    (hX : Continuous fun z => (⟨p z, X z⟩ : TangentBundle (cobordismModel (n + 1)) W)) :
    Continuous fun z => cobMatrix G (p z) (A z) (X z) := by
  refine continuous_matrix_of_framing _ fun w => ?_
  have v : Continuous fun z => (⟨p z, A z (sphereDirections w) +
      stableDirections (n := n) w (Fin.last t) • X z⟩ :
        TangentBundle (cobordismModel (n + 1)) W) :=
    continuous_add_tangent (J := cobordismModel (n + 1)) (p := p) (hA _)
      (continuous_smul_tangent (J := cobordismModel (n + 1)) (p := p) hX continuous_const)
  have q := G.continuous.comp (v.prodMk (continuous_const (y := ((0 : Fin η.amb → ℝ),
    fun j : Fin t => stableDirections (n := n) w j.castSucc))))
  have e : (fun z => cobMatrix G (p z) (A z) (X z) *ᵥ w) = fun z =>
      cobOutput (η := η) (G.toFun (p z)
        (A z (sphereDirections w) + stableDirections (n := n) w (Fin.last t) • X z, 0,
          fun j => stableDirections (n := n) w j.castSucc)) :=
    funext fun z => cobMatrix_mulVec G _ _ _ _
  rw [e]
  exact (cobOutput (η := η) (t := t) (n := n)).continuous_of_finiteDimensional.comp q

theorem matrixHomotopic_cobMatrix (ha : η.amb = 0) (hr : η.rank = 0) {X₀ : Type*}
    [TopologicalSpace X₀] (p : unitInterval × X₀ → W)
    (A : unitInterval × X₀ → EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EW) (X : unitInterval × X₀ → EW)
    (hA : ∀ w, Continuous fun z => (⟨p z, A z w⟩ : TangentBundle (cobordismModel (n + 1)) W))
    (hX : Continuous fun z => (⟨p z, X z⟩ : TangentBundle (cobordismModel (n + 1)) W))
    (h : ∀ z (w : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ), A z w + a • X z = 0 → w = 0 ∧ a = 0)
    {M N : X₀ → Matrix (Fin (n + 1 + (t + 1))) (Fin (n + 1 + (t + 1))) ℝ}
    (h0 : ∀ x, cobMatrix G (p (0, x)) (A (0, x)) (X (0, x)) = M x)
    (h1 : ∀ x, cobMatrix G (p (1, x)) (A (1, x)) (X (1, x)) = N x) : MatrixHomotopic M N :=
  ⟨fun z => cobMatrix G (p z) (A z) (X z), continuous_cobMatrix G p A X hA hX, h0, h1,
    fun z => det_cobMatrix_ne_zero G ha hr _ _ _ (h z)⟩

end Cobordism

theorem boundaryMatrix_eq_cobMatrix {Y : Type*} [TopologicalSpace Y] {ξ : ProjectionBundle Y}
    {n t : ℕ} {M : CompactManifold.{0} (manifoldModel (n + 1))}
    {N : CompactManifold.{0} (cobordismModel (n + 1))} {φ : C(M, Y)} {ψ : C(N, Y)}
    (G : StableFraming (cobordismModel (n + 1)) (ξ.pullback ψ) t) (f : M → N)
    (ν : (x : M) → TangentSpace (cobordismModel (n + 1)) (f x))
    (F : StableFraming (manifoldModel (n + 1)) (ξ.pullback φ) (t + 1))
    (h : IsBoundaryRestriction G f ν F) (i : HandleSphere (n + 1) → M)
    (μ : (u : HandleSphere (n + 1)) → TangentSpace (manifoldModel (n + 1)) (i u))
    (u : HandleSphere (n + 1)) :
    boundaryMatrix F i μ u = cobMatrix G (f (i u))
      ((show (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) f (i u)).toLinearMap ∘ₗ
          boundaryVector i μ u) (ν (i u)) := by
  refine Matrix.ext_of_mulVec_single fun l => ?_
  generalize (Pi.single l 1 : Fin (n + 1 + (t + 1)) → ℝ) = z
  refine (boundaryMatrix_mulVec F i μ u z).trans (Eq.trans ?_ (cobMatrix_mulVec G _ _ _ z).symm)
  have r := h (i u) (boundaryVector i μ u (sphereDirections z)) 0 (stableDirections z)
  change appendStab (n + 1) (t + 1)
      ((F.toFun (i u) (boundaryVector i μ u (sphereDirections z), 0, stableDirections z)).1,
        (F.toFun (i u) (boundaryVector i μ u (sphereDirections z), 0,
          stableDirections z)).2.2) = _
  refine (congrArg (fun q : (Fin (n + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (t + 1) → ℝ) =>
    appendStab (n + 1) (t + 1) (q.1, q.2.2)) r).trans ?_
  change appendStab (n + 1) (t + 1) (_, Fin.snoc (α := fun _ => ℝ) _ _) =
    appendStab (n + 1) (t + 1) (_, appendStab t 1 (_, fun _ => _))
  rw [appendStab_eq_append (a := t) (b := 1), Fin.append_right_eq_snoc]
  rfl

end Novikov.HomotopySphere.EvenSurgery.Closing
