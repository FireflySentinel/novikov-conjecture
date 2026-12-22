module

public import Novikov.GaussMapClasses
public import Novikov.SerreClass.Projection.Descent
public import Novikov.SerreClass.Sphere.Exact
public import Novikov.SerreClass.Sphere.Grassmann
public import Novikov.SerreClass.Sphere.SphereHomology
public import Novikov.HomotopySphere.EvenSurgery.Hurewicz
public import Novikov.SerreClass.Projection.PlaneSeparation

@[expose] public section

noncomputable section

open Set Function Matrix Metric Module Novikov.PontryaginDef
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

theorem homotopyGroupMap_injective_of_leftInverse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X,Y)) (g : C(Y,X)) (h : ∀ x, g (f x) = x) (x : X) (m : ℕ) :
    Function.Injective (homotopyGroupMap f x m) := by
  intro a b e
  induction a, b using Quotient.inductionOn₂ with
  | h a b =>
    have c : GenLoop.Homotopic (genLoopMap f x a) (genLoopMap f x b) := Quotient.exact e
    obtain ⟨H⟩ := c
    refine Quotient.sound (⟨{ toContinuousMap := g.comp H.toContinuousMap
                              map_zero_left := fun t => ?_
                              map_one_left := fun t => ?_
                              prop' := fun s t ht => ?_ }⟩ : GenLoop.Homotopic a b)
    · change g (H (0,t)) = a t
      rw [H.apply_zero]
      exact h _
    · change g (H (1,t)) = b t
      rw [H.apply_one]
      exact h _
    · change g (H (s,t)) = a t
      rw [H.eq_fst s ht]
      exact h _

theorem subsingleton_pi_sphere {r j : ℕ} (hj : j+1 < r)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (r+1))) 1) :
    Subsingleton (π_ (j+1) (sphere (0 : EuclideanSpace ℝ (Fin (r+1))) 1) x) := by
  have := pathConnectedSpace_sphere (show 1 ≤ r by omega)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (r+1))) 1) :=
    SmoothCobordism.Slide.simplyConnectedSpace_sphere
      (by rw [finrank_euclideanSpace_fin]; omega)
  refine HomotopySphere.EvenSurgery.subsingleton_homotopyGroup_of_homology r
    (fun i i0 ir => ?_) j hj x
  obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l, i = l+1 := ⟨i-1,by omega⟩
  exact subsingleton_homology_sphere ℤ s l (by omega)

variable {q k k' : ℕ}

def planeOperator (b : Bool) (P : OrientedPlane q k) : Matrix (Fin q) (Fin q) ℝ :=
  bif b then 1 - complementMatrix P else complementMatrix P

theorem continuous_planeOperator (b : Bool) :
    Continuous (planeOperator b : OrientedPlane q k → _) := by
  cases b
  · exact continuous_complementMatrix
  · exact continuous_const.sub continuous_complementMatrix

theorem planeOperator_true (A : Frame q k) :
    planeOperator true (Quotient.mk (frameSetoid q k) A) = A.1 * A.1ᵀ :=
  sub_sub_cancel 1 (A.1 * A.1ᵀ)

theorem planeOperator_false (A : Frame q k) :
    planeOperator false (Quotient.mk (frameSetoid q k) A) = 1 - A.1 * A.1ᵀ :=
  rfl

theorem frame_projection_idem (A : Frame q k) : A.1 * A.1ᵀ * (A.1 * A.1ᵀ) = A.1 * A.1ᵀ := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc A.1ᵀ,A.2,Matrix.one_mul]

theorem planeOperator_idem (b : Bool) (P : OrientedPlane q k) :
    planeOperator b P * planeOperator b P = planeOperator b P := by
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective P
  cases b
  · rw [planeOperator_false]
    exact (IsIdempotentElem.one_sub (frame_projection_idem A) : IsIdempotentElem _)
  · rw [planeOperator_true,frame_projection_idem]

theorem trace_planeOperator (b : Bool) (P : OrientedPlane q k) :
    (planeOperator b P).trace = bif b then (k:ℝ) else (q:ℝ) - k := by
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective P
  have t : (A.1 * A.1ᵀ).trace = k := by
    rw [trace_mul_comm,A.2,trace_one,Fintype.card_fin]
  cases b
  · rw [planeOperator_false,trace_sub,trace_one,Fintype.card_fin,t]
    rfl
  · rw [planeOperator_true,t]
    rfl

abbrev PlaneVectors (q k : ℕ) (b : Bool) :=
  {p : OrientedPlane (q+1) k × UnitSphere q //
    planeOperator b p.1 *ᵥ sphereCoord p.2 = sphereCoord p.2}

def planeOfVector (q k : ℕ) (b : Bool) : C(PlaneVectors q k b, OrientedPlane (q+1) k) :=
  ⟨fun t => t.1.1,continuous_fst.comp continuous_subtype_val⟩

def vectorOfPlane (q k : ℕ) (b : Bool) : C(PlaneVectors q k b, UnitSphere q) :=
  ⟨fun t => t.1.2,continuous_snd.comp continuous_subtype_val⟩

theorem rotateFrame_equiv (g : SO (q+1)) {A B : Frame (q+1) k} (h : A ≈ B) :
    rotateFrame g A ≈ rotateFrame g B := by
  obtain ⟨c,hc,e⟩ := h
  refine ⟨c,hc,?_⟩
  change g.1 * B.1 = g.1 * A.1 * c
  rw [e,Matrix.mul_assoc]

def rotatePlane (q k : ℕ) : C(SO (q+1) × OrientedPlane (q+1) k, OrientedPlane (q+1) k) where
  toFun p := Quotient.map (rotateFrame p.1) (fun _ _ h => rotateFrame_equiv p.1 h) p.2
  continuous_toFun := by
    have open2 := (IsOpenQuotientMap.id (X := SO (q+1))).prodMap
      (isOpenQuotientMap_orientedPlane (q := q+1) (k := k))
    refine open2.isQuotientMap.continuous_iff.mpr ?_
    change Continuous fun p : SO (q+1) × Frame (q+1) k =>
      Quotient.mk (frameSetoid (q+1) k) (rotateFrame p.1 p.2)
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)

theorem rotatePlane_one (P : OrientedPlane (q+1) k) : rotatePlane q k (1,P) = P := by
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective P
  exact congrArg (Quotient.mk (frameSetoid (q+1) k)) (Subtype.ext (Matrix.one_mul A.1))

theorem planeOperator_rotate (b : Bool) (g : SO (q+1)) (P : OrientedPlane (q+1) k) :
    planeOperator b (rotatePlane q k (g,P)) * g.1 = g.1 * planeOperator b P := by
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective P
  have o : (g.1)ᵀ * g.1 = 1 :=
    (mem_orthogonalGroup_iff' (Fin (q+1)) ℝ).mp (mem_specialOrthogonalGroup_iff.mp g.2).1
  have key : (g.1 * A.1) * (g.1 * A.1)ᵀ * g.1 = g.1 * (A.1 * A.1ᵀ) := by
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [o,Matrix.mul_one]
  change planeOperator b (Quotient.mk (frameSetoid (q+1) k) (rotateFrame g A)) * g.1 = _
  cases b
  · rw [planeOperator_false,planeOperator_false]
    change (1 - (g.1 * A.1) * (g.1 * A.1)ᵀ) * g.1 = g.1 * (1 - A.1 * A.1ᵀ)
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,key]
  · rw [planeOperator_true,planeOperator_true]
    exact key

theorem isSerreFibration_vectorOfPlane (q k : ℕ) (b : Bool) :
    IsSerreFibration (vectorOfPlane q k b) := by
  intro m g H hH
  obtain ⟨R,R0,hR⟩ := exists_rotationLift H
  have base : ∀ x, H (x,0) = (g x).1.2 := hH
  have mem : ∀ z : (Fin m → I) × I,
      planeOperator b (rotatePlane q k (R z,(g z.1).1.1)) *ᵥ sphereCoord (H z) =
        sphereCoord (H z) := by
    intro z
    have e : (R z).1 *ᵥ sphereCoord (g z.1).1.2 = sphereCoord (H z) := by
      rw [← base]
      exact hR z
    rw [← e,mulVec_mulVec,planeOperator_rotate,← mulVec_mulVec,(g z.1).2]
  refine ⟨⟨fun z => ⟨(rotatePlane q k (R z,(g z.1).1.1),H z),mem z⟩,?_⟩,fun _ => rfl,
    fun x => Subtype.ext (Prod.ext ?_ (base x))⟩
  · exact (((rotatePlane q k).continuous.comp (R.continuous.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp
        (g.continuous.comp continuous_fst))))).prodMk H.continuous).subtype_mk _
  · change rotatePlane q k (R (x,0),(g x).1.1) = (g x).1.1
    rw [R0,rotatePlane_one]

theorem isSerreFibration_planeOfVector (q k : ℕ) (b : Bool) :
    IsSerreFibration (planeOfVector q k b) := by
  intro m g H hH
  let Φ : C((Fin m → I) × I,
      EuclideanSpace ℝ (Fin (q+1)) →L[ℝ] EuclideanSpace ℝ (Fin (q+1))) :=
    ⟨fun z => toEuclideanCLM (𝕜 := ℝ) (planeOperator b (H z)),
      continuous_clm_apply.mpr fun y => (PiLp.continuous_toLp 2 _).comp
        (((continuous_planeOperator b).comp H.continuous).matrix_mulVec continuous_const)⟩
  obtain ⟨δ,δ0,hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous Φ.continuous) 1 one_pos
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt δ0
  let τ : ℕ → I := fun i => projIcc 0 1 zero_le_one ((i:ℝ) / (N+1))
  have τ0 : τ 0 = 0 := by
    simp only [τ,Nat.cast_zero,zero_div]
    exact projIcc_left zero_le_one
  have τN : τ (N+1) = 1 := by
    have e : ((N+1 : ℕ) : ℝ) / (N+1) = 1 := by
      push_cast
      exact div_self (by positivity)
    simp only [τ,e]
    exact projIcc_right zero_le_one
  have τm : ∀ i, τ i ≤ τ (i+1) := fun i => monotone_projIcc zero_le_one (by
    push_cast
    gcongr
    exact le_add_of_nonneg_right zero_le_one)
  have step : ∀ i (t : I), dist (min t (τ (i+1))) (min t (τ i)) < δ := by
    intro i t
    have h1 : dist (τ (i+1)) (τ i) ≤ 1/(N+1) := by
      refine (LipschitzWith.projIcc zero_le_one).dist_le_mul _ _ |>.trans ?_
      rw [NNReal.coe_one,one_mul,Real.dist_eq]
      have e : ((i+1 : ℕ) : ℝ)/(N+1) - (i:ℝ)/(N+1) = 1/(N+1) := by
        push_cast
        ring
      rw [e,abs_of_nonneg (by positivity)]
    have h2 : dist (min t (τ (i+1))) (min t (τ i)) ≤ dist (τ (i+1)) (τ i) := by
      change |(min (t:ℝ) (τ (i+1))) - min (t:ℝ) (τ i)| ≤ |(τ (i+1) : ℝ) - τ i|
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
    exact (h2.trans h1).trans_lt hN
  have lift : ∀ i, ∃ w : C((Fin m → I) × I, EuclideanSpace ℝ (Fin (q+1))),
      (∀ x, w (x,0) = (g x).1.2.1) ∧ ∀ x t, t ≤ τ i → Φ (x,t) (w (x,t)) = w (x,t) ∧
        ‖w (x,t)‖ = 1 := by
    intro i
    induction i with
    | zero =>
      refine ⟨⟨fun z => (g z.1).1.2.1,continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp (g.continuous.comp continuous_fst)))⟩,fun _ => rfl,
        fun x t ht => ?_⟩
      rw [τ0] at ht
      have t0 : t = 0 := le_antisymm ht t.2.1
      subst t0
      refine ⟨?_,mem_sphere_zero_iff_norm.mp (g x).1.2.2⟩
      change toEuclideanCLM (𝕜 := ℝ) (planeOperator b (H (x,0))) (g x).1.2.1 = (g x).1.2.1
      rw [hH x]
      exact congrArg (WithLp.toLp 2) (g x).2
    | succ i ih =>
      obtain ⟨w,w0,hw⟩ := ih
      let u : (Fin m → I) × I → EuclideanSpace ℝ (Fin (q+1)) := fun z =>
        Φ (z.1,min z.2 (τ (i+1))) (w (z.1,min z.2 (τ i)))
      have uc : Continuous u := by
        have c : ∀ j, Continuous fun z : (Fin m → I) × I => (z.1,min z.2 (τ j)) := fun j =>
          continuous_fst.prodMk (continuous_snd.min continuous_const)
        exact (Φ.continuous.comp (c (i+1))).clm_apply (w.continuous.comp (c i))
      have u0 : ∀ z, u z ≠ 0 := by
        intro z h
        obtain ⟨f,n1⟩ := hw z.1 (min z.2 (τ i)) (min_le_right _ _)
        have d : dist (z.1,min z.2 (τ (i+1))) (z.1,min z.2 (τ i)) < δ := by
          rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
          exact step i z.2
        have close := hδ d
        rw [dist_eq_norm] at close
        have le := (Φ (z.1,min z.2 (τ (i+1))) - Φ (z.1,min z.2 (τ i))).le_opNorm
          (w (z.1,min z.2 (τ i)))
        rw [_root_.sub_apply,f,
          show Φ (z.1,min z.2 (τ (i+1))) (w (z.1,min z.2 (τ i))) = 0 from h,zero_sub,norm_neg,
          n1,mul_one] at le
        exact (not_lt.mpr le) close
      let v : (Fin m → I) × I → EuclideanSpace ℝ (Fin (q+1)) := fun z => ‖u z‖⁻¹ • u z
      have vc : Continuous v := (uc.norm.inv₀ fun z => norm_ne_zero_iff.mpr (u0 z)).smul uc
      have old : ∀ x t, t ≤ τ i → v (x,t) = w (x,t) := by
        intro x t ht
        obtain ⟨f,n1⟩ := hw x t ht
        have e : u (x,t) = w (x,t) := by
          change Φ (x,min t (τ (i+1))) (w (x,min t (τ i))) = _
          rw [min_eq_left ht,min_eq_left (ht.trans (τm i)),f]
        change ‖u (x,t)‖⁻¹ • u (x,t) = _
        rw [e,n1,inv_one,one_smul]
      refine ⟨⟨v,vc⟩,fun x => (old x 0 (τ i).2.1).trans (w0 x),fun x t ht => ⟨?_,
        norm_smul_inv_norm (𝕜 := ℝ) (u0 (x,t))⟩⟩
      change Φ (x,t) (‖u (x,t)‖⁻¹ • u (x,t)) = ‖u (x,t)‖⁻¹ • u (x,t)
      rw [map_smul]
      refine congrArg _ ?_
      change Φ (x,t) (Φ (x,min t (τ (i+1))) (w (x,min t (τ i)))) =
        Φ (x,min t (τ (i+1))) (w (x,min t (τ i)))
      rw [min_eq_left ht]
      have idem : Φ (x,t) * Φ (x,t) = Φ (x,t) := by
        change toEuclideanCLM (𝕜 := ℝ) (planeOperator b (H (x,t))) *
          toEuclideanCLM (𝕜 := ℝ) (planeOperator b (H (x,t))) = _
        rw [← map_mul,planeOperator_idem]
        rfl
      exact DFunLike.congr_fun idem _
  obtain ⟨w,w0,hw⟩ := lift (N+1)
  have good : ∀ z, Φ z (w z) = w z ∧ ‖w z‖ = 1 := fun z =>
    hw z.1 z.2 (by rw [τN]; exact z.2.2.2)
  refine ⟨⟨fun z => ⟨(H z,⟨w z,mem_sphere_zero_iff_norm.mpr (good z).2⟩),
    congrArg WithLp.ofLp (good z).1⟩,(H.continuous.prodMk (w.continuous.subtype_mk _)).subtype_mk _⟩,
    fun _ => rfl,fun x => Subtype.ext (Prod.ext (hH x) (Subtype.ext (w0 x)))⟩

theorem subsingleton_pi_planeFibre (b : Bool) {r n : ℕ} (hr : n+1 < r)
    (rank : (bif b then (k:ℝ) else (q+1:ℝ) - k) = r+1) (t : PlaneVectors q k b) :
    Subsingleton (π_ (n+1) (Fibre (planeOfVector q k b) t) (fibreBase (planeOfVector q k b) t)) := by
  set P := planeOfVector q k b t with hP
  let L : EuclideanSpace ℝ (Fin (q+1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (q+1)) :=
    toEuclideanLin (planeOperator b P)
  have idem : ∀ v, L (L v) = L v := fun v => by
    change WithLp.toLp 2 (planeOperator b P *ᵥ (planeOperator b P *ᵥ v.ofLp)) =
      WithLp.toLp 2 (planeOperator b P *ᵥ v.ofLp)
    rw [mulVec_mulVec,planeOperator_idem]
  let W := LinearMap.range L
  have dim : finrank ℝ W = r+1 := by
    have proj : LinearMap.IsProj W L :=
      ⟨fun v => LinearMap.mem_range_self L v,fun v hv => by
        obtain ⟨u,rfl⟩ := hv
        exact idem u⟩
    have tr := proj.trace
    have m : LinearMap.trace ℝ _ L = (planeOperator b P).trace := by
      change LinearMap.trace ℝ _ (toEuclideanLin (planeOperator b P)) = _
      rw [toEuclideanLin_eq_toLin_orthonormal,
        LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin (q+1)) ℝ).toBasis,
        LinearMap.toMatrix_toLin]
    rw [m,trace_planeOperator] at tr
    have e : ((finrank ℝ W : ℕ) : ℝ) = ((r+1 : ℕ) : ℝ) := by
      rw [← tr]
      push_cast
      exact rank
    exact_mod_cast e
  let J : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r+1)) :=
    (stdOrthonormalBasis ℝ W).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr dim))
  have fixed : ∀ s : Fibre (planeOfVector q k b) t, L s.1.1.2.1 = s.1.1.2.1 := by
    intro s
    have e : s.1.1.1 = P := s.2
    change WithLp.toLp 2 (planeOperator b P *ᵥ sphereCoord s.1.1.2) = _
    rw [← e,s.1.2]
    rfl
  have mem : ∀ s : Fibre (planeOfVector q k b) t, s.1.1.2.1 ∈ W := fun s =>
    ⟨s.1.1.2.1,fixed s⟩
  have normJ : ∀ s : Fibre (planeOfVector q k b) t, ‖J ⟨s.1.1.2.1,mem s⟩‖ = 1 := fun s => by
    rw [J.norm_map]
    exact mem_sphere_zero_iff_norm.mp s.1.1.2.2
  let f : C(Fibre (planeOfVector q k b) t, sphere (0 : EuclideanSpace ℝ (Fin (r+1))) 1) :=
    ⟨fun s => ⟨J ⟨s.1.1.2.1,mem s⟩,mem_sphere_zero_iff_norm.mpr (normJ s)⟩,
      (J.continuous.comp ((continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _)).subtype_mk _⟩
  have back : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (r+1))) 1,
      ‖((J.symm y.1 : W) : EuclideanSpace ℝ (Fin (q+1)))‖ = 1 := fun y => by
    rw [Submodule.norm_coe,J.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp y.2
  have inside : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (r+1))) 1,
      planeOperator b P *ᵥ ((J.symm y.1 : W) : EuclideanSpace ℝ (Fin (q+1))).ofLp =
        ((J.symm y.1 : W) : EuclideanSpace ℝ (Fin (q+1))).ofLp := fun y => by
    obtain ⟨u,hu⟩ := (J.symm y.1).2
    have e : L (J.symm y.1 : EuclideanSpace ℝ (Fin (q+1))) = J.symm y.1 := by
      rw [← hu,idem]
    exact congrArg WithLp.ofLp e
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin (r+1))) 1, Fibre (planeOfVector q k b) t) :=
    ⟨fun y => ⟨⟨(P,⟨J.symm y.1,mem_sphere_zero_iff_norm.mpr (back y)⟩),inside y⟩,rfl⟩,
      ((continuous_const.prodMk ((continuous_subtype_val.comp
        (J.symm.continuous.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _).subtype_mk _⟩
  have gf : ∀ s, g (f s) = s := by
    intro s
    refine Subtype.ext (Subtype.ext (Prod.ext s.2.symm (Subtype.ext ?_)))
    change ((J.symm (J ⟨s.1.1.2.1,mem s⟩) : W) : EuclideanSpace ℝ (Fin (q+1))) = s.1.1.2.1
    rw [J.symm_apply_apply]
  have := subsingleton_pi_sphere hr (f (fibreBase (planeOfVector q k b) t))
  exact (homotopyGroupMap_injective_of_leftInverse f g gf _ n).subsingleton

def lastVector (q : ℕ) : UnitSphere q :=
  ⟨EuclideanSpace.single (Fin.last q) 1,by
    rw [mem_sphere_zero_iff_norm,PiLp.norm_single,norm_one]⟩

theorem sphereCoord_lastVector (q : ℕ) :
    sphereCoord (lastVector q) = Pi.single (Fin.last q) 1 :=
  rfl

theorem _root_.Novikov.Serre.IsSerreFibration.surjective_of_fibre {E B : Type}
    [TopologicalSpace E] [TopologicalSpace B] {p : C(E,B)} (hp : IsSerreFibration p) (e : E)
    (m : ℕ) [Subsingleton (π_ (m+1) (Fibre p e) (fibreBase p e))] :
    Function.Surjective (homotopyGroupMap p e (m+1)) := by
  intro a
  induction a using Quotient.inductionOn with
  | h h =>
    have cb : ∀ (u : I) (y : Fin (m+1) → I), (u = 0 ∨ u = 1 ∨ y ∈ Cube.boundary (Fin (m+1))) →
        h (Fin.cons u y) = p e := by
      intro u y hy
      refine h.2 _ ?_
      rcases hy with hu | hu | ⟨j,hj⟩
      · exact ⟨0,Or.inl (by rw [Fin.cons_zero,hu])⟩
      · exact ⟨0,Or.inr (by rw [Fin.cons_zero,hu])⟩
      · exact ⟨j.succ,by rwa [Fin.cons_succ]⟩
    let f : C((Fin 1 → I) × (Fin (m+1) → I), B) :=
      ⟨fun z => h (Fin.cons (z.1 0) z.2),h.1.continuous.comp
        (Continuous.finCons (A := fun _ : Fin (m+2) => I)
          ((continuous_apply 0).comp continuous_fst) continuous_snd)⟩
    obtain ⟨l,l1,l2⟩ := hp.lift_box 1 (m+1) f (fun _ => e) continuousOn_const (by
      rintro z (hz | hz)
      · exact (cb _ _ (Or.inl (by rw [hz]; rfl))).symm
      · exact (cb _ _ (Or.inr (Or.inr hz))).symm)
    have top : ∀ y : Fin (m+1) → I, p (l (fun _ => 1,y)) = p e := fun y => by
      rw [l1]
      exact cb 1 y (Or.inr (Or.inl rfl))
    let δ : Ω^ (Fin (m+1)) (Fibre p e) (fibreBase p e) :=
      ⟨⟨fun y => ⟨l (fun _ => 1,y),top y⟩,
        (l.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
        fun y hy => Subtype.ext (l2 _ (Or.inr hy))⟩
    obtain ⟨K⟩ : GenLoop.Homotopic δ GenLoop.const :=
      Quotient.exact (Subsingleton.elim (α := π_ (m+1) (Fibre p e) (fibreBase p e)) ⟦δ⟧
        ⟦GenLoop.const⟧)
    let pr : C(ℝ, I) := ⟨projIcc 0 1 zero_le_one,continuous_projIcc⟩
    have r0 : Continuous fun t : Fin (m+2) → I => (t 0 : ℝ) :=
      continuous_subtype_val.comp (continuous_apply 0)
    have tl : Continuous fun t : Fin (m+2) → I => Fin.tail t :=
      continuous_pi fun i => continuous_apply i.succ
    let a' : (Fin (m+2) → I) → E := fun t =>
      if (t 0 : ℝ) ≤ 1/2 then l (fun _ => pr (2 * (t 0 : ℝ)),Fin.tail t)
      else (K (pr (2 * (t 0 : ℝ) - 1),Fin.tail t)).1
    have ac : Continuous a' := by
      refine Continuous.if_le
        (l.continuous.comp ((continuous_pi fun _ => pr.continuous.comp
          (continuous_const.mul r0)).prodMk tl))
        (continuous_subtype_val.comp (K.continuous.comp ((pr.continuous.comp
          ((continuous_const.mul r0).sub continuous_const)).prodMk tl))) r0 continuous_const
        fun t ht => ?_
      have e1 : pr (2 * (t 0 : ℝ)) = 1 := by
        rw [ht]
        exact projIcc_of_right_le zero_le_one (by norm_num)
      have e0 : pr (2 * (t 0 : ℝ) - 1) = 0 := by
        rw [ht]
        exact projIcc_of_le_left zero_le_one (by norm_num)
      rw [e1,e0,K.apply_zero]
      rfl
    have ab : ∀ t ∈ Cube.boundary (Fin (m+2)), a' t = e := by
      intro t ht
      have side : Fin.tail t ∈ Cube.boundary (Fin (m+1)) ∨ t 0 = 0 ∨ t 0 = 1 := by
        obtain ⟨j,hj⟩ := ht
        induction j using Fin.cases with
        | zero => exact Or.inr hj
        | succ j => exact Or.inl ⟨j,hj⟩
      simp only [a']
      split_ifs with c
      · refine l2 _ ?_
        rcases side with s | s | s
        · exact Or.inr s
        · refine Or.inl (funext fun _ => ?_)
          change pr (2 * (t 0 : ℝ)) = 0
          rw [s]
          exact projIcc_of_le_left zero_le_one (by simp)
        · rw [s] at c
          norm_num at c
      · rcases side with s | s | s
        · exact congrArg Subtype.val (K.eq_fst _ s |>.trans (δ.2 _ s))
        · rw [s] at c
          norm_num at c
        · have e1 : pr (2 * (t 0 : ℝ) - 1) = 1 := by
            rw [s]
            exact projIcc_of_right_le zero_le_one (by norm_num)
          rw [e1,K.apply_one]
          rfl
    let A : Ω^ (Fin (m+2)) E e := ⟨⟨a',ac⟩,ab⟩
    have pa : ∀ t, p (a' t) = h (Fin.cons (pr (2 * (t 0 : ℝ))) (Fin.tail t)) := by
      intro t
      simp only [a']
      split_ifs with c
      · exact l1 _
      · have e1 : pr (2 * (t 0 : ℝ)) = 1 := projIcc_of_right_le zero_le_one (by linarith)
        rw [e1,cb 1 _ (Or.inr (Or.inl rfl))]
        exact (K _).2
    refine ⟨⟦A⟧,Quotient.sound (?_ : GenLoop.Homotopic (genLoopMap p e A) h)⟩
    have mb : ∀ (s : I), ∀ t ∈ Cube.boundary (Fin (m+2)),
        h (Fin.cons (pr ((2 - (s:ℝ)) * (t 0 : ℝ))) (Fin.tail t)) = p e := by
      intro s t ht
      refine cb _ _ ?_
      obtain ⟨j,hj⟩ := ht
      induction j using Fin.cases with
      | zero =>
        rcases hj with hj | hj
        · refine Or.inl ?_
          rw [hj]
          exact projIcc_of_le_left zero_le_one (by simp)
        · refine Or.inr (Or.inl ?_)
          rw [hj]
          exact projIcc_of_right_le zero_le_one (by
            change (1:ℝ) ≤ (2 - (s:ℝ)) * 1
            linarith [s.2.2])
      | succ j => exact Or.inr (Or.inr ⟨j,hj⟩)
    refine ⟨{ toFun := fun z => h (Fin.cons (pr ((2 - (z.1:ℝ)) * (z.2 0 : ℝ))) (Fin.tail z.2))
              continuous_toFun := h.1.continuous.comp
                (Continuous.finCons (A := fun _ : Fin (m+2) => I) (pr.continuous.comp
                  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                    (r0.comp continuous_snd))) (tl.comp continuous_snd))
              map_zero_left := fun t => ?_
              map_one_left := fun t => ?_
              prop' := fun s t ht => (mb s t ht).trans
                ((congrArg p (ab t ht)).symm) }⟩
    · change h (Fin.cons (pr ((2 - 0) * (t 0 : ℝ))) (Fin.tail t)) = p (a' t)
      rw [sub_zero,pa]
    · change h (Fin.cons (pr ((2 - 1) * (t 0 : ℝ))) (Fin.tail t)) = h t
      have e : pr (t 0 : ℝ) = t 0 := projIcc_val zero_le_one (t 0)
      rw [show (2:ℝ) - 1 = 1 by norm_num,one_mul,e,Fin.cons_self_tail]

variable {S : Type} [TopologicalSpace S] [T2Space S]

theorem detects_of_injective {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}
    (c : SphereModel n S) (φ : C(Y,Z)) (h : ∀ y, Function.Injective (homotopyGroupMap φ y n)) :
    Detects S φ := by
  intro F hF
  refine c.nullhomotopic_of_loop ?_
  have a : homotopyGroupMap φ (F c.base) n ⟦c.loop F⟧ = 1 :=
    Quotient.sound (c.loop_homotopic_const hF)
  exact Quotient.exact (h _ (a.trans (map_one _).symm))

def planeFibreHomeo (b : Bool) (ι : C(OrientedPlane q k, OrientedPlane (q+1) k'))
    (mem : ∀ P, planeOperator b (ι P) *ᵥ sphereCoord (lastVector q) = sphereCoord (lastVector q))
    (inj : Function.Injective ι)
    (surj : ∀ P : OrientedPlane (q+1) k',
      planeOperator b P *ᵥ sphereCoord (lastVector q) = sphereCoord (lastVector q) → ∃ Q, ι Q = P) :
    OrientedPlane q k ≃ₜ {s : PlaneVectors q k' b // s.1.2 = lastVector q} :=
  have : CompactSpace (Frame q k) := compactSpace_frame q k
  let j : C(OrientedPlane q k, {s : PlaneVectors q k' b // s.1.2 = lastVector q}) :=
    ⟨fun P => ⟨⟨(ι P,lastVector q),mem P⟩,rfl⟩,
      ((ι.continuous.prodMk continuous_const).subtype_mk _).subtype_mk _⟩
  have jb : Function.Bijective j := by
    constructor
    · intro P Q h
      exact inj (congrArg (fun s => s.1.1.1) h)
    · intro s
      have v : s.1.1.2 = lastVector q := s.2
      obtain ⟨Q,hQ⟩ := surj s.1.1.1
        ((congrArg (fun w => planeOperator b s.1.1.1 *ᵥ sphereCoord w = sphereCoord w) v).mp s.1.2)
      exact ⟨Q,Subtype.ext (Subtype.ext (Prod.ext hQ v.symm))⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j jb) j.continuous

theorem injective_of_planeFibre (b : Bool) {r n : ℕ} (hr : n+1 < r) (hq : n+2 < q)
    (rank : (bif b then (k':ℝ) else (q+1:ℝ) - k') = r+1)
    (ι : C(OrientedPlane q k, OrientedPlane (q+1) k'))
    (mem : ∀ P, planeOperator b (ι P) *ᵥ sphereCoord (lastVector q) = sphereCoord (lastVector q))
    (inj : Function.Injective ι)
    (surj : ∀ P : OrientedPlane (q+1) k',
      planeOperator b P *ᵥ sphereCoord (lastVector q) = sphereCoord (lastVector q) → ∃ Q, ι Q = P)
    (x : OrientedPlane q k) : Function.Injective (homotopyGroupMap ι x n) := by
  let t0 : PlaneVectors q k' b := ⟨(ι x,lastVector q),mem x⟩
  let p1 := vectorOfPlane q k' b
  let p2 := planeOfVector q k' b
  let h : OrientedPlane q k ≃ₜ Fibre p1 t0 := planeFibreHomeo b ι mem inj surj
  let j : C(OrientedPlane q k, Fibre p1 t0) := h
  have jinj : Function.Injective (homotopyGroupMap j x n) :=
    homotopyGroupMap_injective_of_leftInverse j (h.symm : C(Fibre p1 t0, OrientedPlane q k))
      (fun P => h.symm_apply_apply P) x n
  refine (injective_iff_map_eq_one _).mpr fun a ha => ?_
  refine jinj (Eq.trans ?_ (map_one _).symm)
  set c := homotopyGroupMap j x n a with hc
  set d := homotopyGroupMap (fibreInclusion p1 t0) (fibreBase p1 t0) n c with hd
  have down : homotopyGroupMap p2 t0 n d = 1 := by
    refine Eq.trans ?_ ha
    rw [hd,hc]
    induction a using Quotient.inductionOn with
    | h a => rfl
  obtain ⟨e,he⟩ := (isSerreFibration_planeOfVector q k' b).exact_total n d down
  have := subsingleton_pi_planeFibre (q := q) (k := k') b hr rank t0
  have d1 : d = 1 := by
    exact he.symm.trans ((congrArg _ (this.elim e 1)).trans (map_one _))
  have base : Subsingleton (π_ (n+2) (UnitSphere q) (p1 t0)) :=
    subsingleton_pi_sphere (j := n+1) hq _
  have m : c ∈ (fibreMap (p := p1) (e := t0) n).ker := MonoidHom.mem_ker.mpr d1
  obtain ⟨Φ,hΦ⟩ := exists_injective_fibreKer (e := t0) (isSerreFibration_vectorOfPlane q k' b) n
  have e1 : (⟨c,m⟩ : (fibreMap (p := p1) (e := t0) n).ker) = 1 := hΦ (Subsingleton.elim _ _)
  exact congrArg Subtype.val e1

theorem lifts_of_planeFibre (b : Bool) {r m : ℕ} (hr : m+1 < r) (hq : m+2 < q)
    (rank : (bif b then (k':ℝ) else (q+1:ℝ) - k') = r+1)
    (ι : C(OrientedPlane q k, OrientedPlane (q+1) k'))
    (mem : ∀ P, planeOperator b (ι P) *ᵥ sphereCoord (lastVector q) = sphereCoord (lastVector q))
    (inj : Function.Injective ι)
    (surj : ∀ P : OrientedPlane (q+1) k',
      planeOperator b P *ᵥ sphereCoord (lastVector q) = sphereCoord (lastVector q) → ∃ Q, ι Q = P)
    (c : SphereModel (m+1) S) : Lifts S ι := by
  intro F
  set W := F c.base with hW
  have fixed : ∃ v : UnitSphere q, planeOperator b W *ᵥ sphereCoord v = sphereCoord v := by
    have ne : planeOperator b W ≠ 0 := by
      intro h
      have t := trace_planeOperator b W
      rw [h,trace_zero] at t
      have z : (0:ℝ) = r+1 := by
        rw [← rank]
        simpa using t
      exact (by positivity : (0:ℝ) < r+1).ne z
    obtain ⟨u,hu⟩ : ∃ u, planeOperator b W *ᵥ u ≠ 0 := by
      by_contra h
      push Not at h
      exact ne (Matrix.toLin'.injective (LinearMap.ext fun u => by
        rw [toLin'_apply,h,map_zero,LinearMap.zero_apply]))
    set w : EuclideanSpace ℝ (Fin (q+1)) := WithLp.toLp 2 (planeOperator b W *ᵥ u) with hw
    have w0 : w ≠ 0 := fun h => hu (congrArg WithLp.ofLp h)
    refine ⟨⟨‖w‖⁻¹ • w,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) w0)⟩,?_⟩
    change planeOperator b W *ᵥ (‖w‖⁻¹ • (planeOperator b W *ᵥ u)) =
      ‖w‖⁻¹ • (planeOperator b W *ᵥ u)
    rw [mulVec_smul,mulVec_mulVec,planeOperator_idem]
  obtain ⟨v,hv⟩ := fixed
  let t0 : PlaneVectors q k' b := ⟨(W,v),hv⟩
  let p1 := vectorOfPlane q k' b
  let p2 := planeOfVector q k' b
  have := subsingleton_pi_planeFibre (q := q) (k := k') b hr rank t0
  obtain ⟨a,ha⟩ := (isSerreFibration_planeOfVector q k' b).surjective_of_fibre t0 m ⟦c.loop F⟧
  have base : Subsingleton (π_ (m+2) (UnitSphere q) (p1 t0)) :=
    subsingleton_pi_sphere (j := m+1) hq _
  obtain ⟨d,hd⟩ := (isSerreFibration_vectorOfPlane q k' b).exact_total (m+1) a
    (Subsingleton.elim _ _)
  rw [← hd] at ha
  induction d using Quotient.inductionOn with
  | h δ =>
    let δ' := genLoopMap (fibreInclusion p1 t0) (fibreBase p1 t0) δ
    have htp : GenLoop.Homotopic (genLoopMap p2 t0 δ') (c.loop F) := Quotient.exact ha
    let G1 : C(S, PlaneVectors q k' b) := c.descLoop δ'
    have first : F.Homotopic (p2.comp G1) :=
      c.homotopic_of_genLoop htp.symm F (p2.comp G1) (fun _ => rfl)
        fun t => congrArg p2 (c.descLoop_map δ' t)
    have vG : ∀ s, (G1 s).1.2 = v := by
      intro s
      obtain ⟨y,rfl⟩ := c.surj s
      rw [show G1 (c.map y) = δ' y from c.descLoop_map δ' y]
      exact (δ y).2
    obtain ⟨R1,hR1⟩ := exists_lastColumn (show 1 ≤ q by omega) v
    have o : (R1.1)ᵀ * R1.1 = 1 :=
      (mem_orthogonalGroup_iff' (Fin (q+1)) ℝ).mp (mem_specialOrthogonalGroup_iff.mp R1.2).1
    let R : SO (q+1) := ⟨(R1.1)ᵀ,mem_specialOrthogonalGroup_iff.mpr
      ⟨(mem_orthogonalGroup_iff (Fin (q+1)) ℝ).mpr (by
        change (R1.1)ᵀ * (R1.1)ᵀᵀ = 1
        rw [transpose_transpose,o]),
        (det_transpose _).trans (mem_specialOrthogonalGroup_iff.mp R1.2).2⟩⟩
    have Rv : R.1 *ᵥ sphereCoord v = sphereCoord (lastVector q) := by
      rw [← hR1,sphereCoord_lastColumn,sphereCoord_lastVector]
      change (R1.1)ᵀ *ᵥ (R1.1 *ᵥ Pi.single (Fin.last q) 1) = Pi.single (Fin.last q) 1
      rw [mulVec_mulVec,o,one_mulVec]
    have := pathConnectedSpace_specialOrthogonal (q+1)
    let γ := PathConnectedSpace.somePath (1 : SO (q+1)) R
    let rot : C(S, OrientedPlane (q+1) k') :=
      (rotatePlane q k').comp ((ContinuousMap.const S R).prodMk (p2.comp G1))
    have second : (p2.comp G1).Homotopic rot :=
      ⟨{ toContinuousMap := (rotatePlane q k').comp
           ((γ.toContinuousMap.comp ContinuousMap.fst).prodMk
             ((p2.comp G1).comp ContinuousMap.snd))
         map_zero_left := fun s => by
           change rotatePlane q k' (γ 0,p2 (G1 s)) = p2 (G1 s)
           rw [γ.source,rotatePlane_one]
         map_one_left := fun s => by
           change rotatePlane q k' (γ 1,p2 (G1 s)) = rotatePlane q k' (R,p2 (G1 s))
           rw [γ.target] }⟩
    have mem2 : ∀ s, planeOperator b (rot s) *ᵥ sphereCoord (lastVector q) =
        sphereCoord (lastVector q) := by
      intro s
      have f : planeOperator b (p2 (G1 s)) *ᵥ sphereCoord v = sphereCoord v := by
        rw [← vG s]
        exact (G1 s).2
      change planeOperator b (rotatePlane q k' (R,p2 (G1 s))) *ᵥ _ = _
      rw [← Rv,mulVec_mulVec,planeOperator_rotate,← mulVec_mulVec,f]
    let h := planeFibreHomeo b ι mem inj surj
    let G2 : C(S, {s : PlaneVectors q k' b // s.1.2 = lastVector q}) :=
      ⟨fun s => ⟨⟨(rot s,lastVector q),mem2 s⟩,rfl⟩,
        ((rot.continuous.prodMk continuous_const).subtype_mk _).subtype_mk _⟩
    let G : C(S, OrientedPlane q k) := (h.symm : C(_, _)).comp G2
    have e : ι.comp G = rot := ContinuousMap.ext fun s =>
      congrArg (fun x => x.1.1.1) (h.apply_symm_apply (G2 s))
    exact ⟨G,e ▸ first.trans second⟩

def zeroRow (C : Matrix (Fin q) (Fin k) ℝ) : Matrix (Fin (q+1)) (Fin k) ℝ :=
  of fun i j => Fin.lastCases (motive := fun _ => ℝ) 0 (fun i' => C i' j) i

theorem zeroRow_mul {l : ℕ} (C : Matrix (Fin q) (Fin k) ℝ) (g : Matrix (Fin k) (Fin l) ℝ) :
    zeroRow (C * g) = zeroRow C * g := by
  ext i j
  induction i using Fin.lastCases with
  | last => simp [zeroRow,mul_apply]
  | cast i => simp [zeroRow,mul_apply]

theorem zeroRow_orthonormal {C : Matrix (Fin q) (Fin k) ℝ} (h : Cᵀ * C = 1) :
    (zeroRow C)ᵀ * zeroRow C = 1 := by
  rw [← h]
  ext i j
  rw [mul_apply,mul_apply,Fin.sum_univ_castSucc]
  simp [zeroRow]

theorem zeroRow_injective : Function.Injective (zeroRow (q := q) (k := k)) := by
  intro C D h
  ext i j
  have e := congrFun₂ h i.castSucc j
  simpa [zeroRow] using e

def zeroRowFrame (A : Frame q k) : Frame (q+1) k :=
  ⟨zeroRow A.1,zeroRow_orthonormal A.2⟩

def blockFrameOf (A : Frame q k) : Frame (q+1) (k+1) :=
  ⟨blockFrame A.1,blockFrame_orthonormal A.2⟩

theorem blockFrame_mul (C : Matrix (Fin q) (Fin k) ℝ) (g : Matrix (Fin k) (Fin k) ℝ) :
    blockFrame (C * g) = blockFrame C * blockMatrix g := by
  ext i j
  rw [mul_apply,Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [blockFrame,blockMatrix_last_last]
    | cast j => simp [blockFrame,blockMatrix_last_castSucc]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [blockFrame,blockMatrix_castSucc_last]
    | cast j => simp [blockFrame,blockMatrix_castSucc_castSucc,mul_apply]

def planeExtend (q k : ℕ) : C(OrientedPlane q k, OrientedPlane (q+1) k) where
  toFun := Quotient.map zeroRowFrame fun A B h => by
    obtain ⟨g,hg,e⟩ := h
    refine ⟨g,hg,?_⟩
    change zeroRow B.1 = zeroRow A.1 * g
    rw [e,zeroRow_mul]
  continuous_toFun := by
    refine isOpenQuotientMap_orientedPlane.isQuotientMap.continuous_iff.mpr ?_
    change Continuous fun A : Frame q k =>
      Quotient.mk (frameSetoid (q+1) k) (zeroRowFrame A)
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk
      (continuous_matrix fun i j => ?_) _)
    induction i using Fin.lastCases with
    | last => simpa [zeroRow] using continuous_const
    | cast i => simpa [zeroRow] using continuous_subtype_val.matrix_elem i j

def planeSuspend (q k : ℕ) : C(OrientedPlane q k, OrientedPlane (q+1) (k+1)) where
  toFun := Quotient.map blockFrameOf fun A B h => by
    obtain ⟨g,hg,e⟩ := h
    refine ⟨blockMatrix g,blockMatrix_mem hg,?_⟩
    change blockFrame B.1 = blockFrame A.1 * blockMatrix g
    rw [e,blockFrame_mul]
  continuous_toFun := by
    refine isOpenQuotientMap_orientedPlane.isQuotientMap.continuous_iff.mpr ?_
    change Continuous fun A : Frame q k =>
      Quotient.mk (frameSetoid (q+1) (k+1)) (blockFrameOf A)
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk
      (continuous_matrix fun i j => ?_) _)
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simpa [blockFrame] using continuous_const
      | cast j => simpa [blockFrame] using continuous_const
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa [blockFrame] using continuous_const
      | cast j => simpa [blockFrame] using continuous_subtype_val.matrix_elem i j

theorem frame_transpose_fixed (B : Frame (q+1) k)
    (h : planeOperator false (Quotient.mk (frameSetoid (q+1) k) B) *ᵥ sphereCoord (lastVector q) =
      sphereCoord (lastVector q)) : B.1ᵀ *ᵥ sphereCoord (lastVector q) = 0 := by
  rw [planeOperator_false,sub_mulVec,one_mulVec,sub_eq_self] at h
  have e := congrArg (fun w => B.1ᵀ *ᵥ w) h
  simpa only [mulVec_mulVec,← Matrix.mul_assoc,B.2,Matrix.one_mul,mulVec_zero] using e

theorem planeExtend_fixed (P : OrientedPlane q k) :
    planeOperator false (planeExtend q k P) *ᵥ sphereCoord (lastVector q) =
      sphereCoord (lastVector q) := by
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective P
  change planeOperator false (Quotient.mk (frameSetoid (q+1) k) (zeroRowFrame A)) *ᵥ _ = _
  rw [planeOperator_false,sub_mulVec,one_mulVec,sub_eq_self,← mulVec_mulVec]
  have z : (zeroRowFrame A).1ᵀ *ᵥ sphereCoord (lastVector q) = 0 := by
    rw [sphereCoord_lastVector,mulVec_single_one]
    funext j
    change zeroRow A.1 (Fin.last q) j = 0
    simp [zeroRow]
  rw [z,mulVec_zero]

theorem planeExtend_injective : Function.Injective (planeExtend q k) := by
  intro P Q h
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective P
  obtain ⟨B,rfl⟩ := Quotient.mk_surjective Q
  obtain ⟨g,hg,e⟩ := Quotient.exact h
  refine Quotient.sound ⟨g,hg,zeroRow_injective ?_⟩
  rw [zeroRow_mul]
  exact e

theorem planeExtend_surj (P : OrientedPlane (q+1) k)
    (h : planeOperator false P *ᵥ sphereCoord (lastVector q) = sphereCoord (lastVector q)) :
    ∃ Q, planeExtend q k Q = P := by
  obtain ⟨B,rfl⟩ := Quotient.mk_surjective P
  have z : B.1ᵀ *ᵥ sphereCoord (lastVector q) = 0 := frame_transpose_fixed B h
  have row : ∀ j, B.1 (Fin.last q) j = 0 := fun j => by
    have e := congrFun z j
    rw [sphereCoord_lastVector,mulVec_single_one] at e
    exact e
  let C : Matrix (Fin q) (Fin k) ℝ := B.1.submatrix Fin.castSucc id
  have back : zeroRow C = B.1 := by
    ext i j
    induction i using Fin.lastCases with
    | last => simp [zeroRow,row]
    | cast i => simp [zeroRow,C]
  have orth : Cᵀ * C = 1 := by
    rw [← B.2]
    ext i j
    rw [mul_apply,mul_apply,Fin.sum_univ_castSucc]
    simp [C,row]
  exact ⟨Quotient.mk _ ⟨C,orth⟩,congrArg (Quotient.mk _) (Subtype.ext back)⟩

theorem planeSuspend_fixed (P : OrientedPlane q k) :
    planeOperator true (planeSuspend q k P) *ᵥ sphereCoord (lastVector q) =
      sphereCoord (lastVector q) := by
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective P
  change planeOperator true (Quotient.mk (frameSetoid (q+1) (k+1)) (blockFrameOf A)) *ᵥ _ = _
  rw [planeOperator_true,← mulVec_mulVec]
  have z : (blockFrameOf A).1ᵀ *ᵥ sphereCoord (lastVector q) = Pi.single (Fin.last k) 1 := by
    rw [sphereCoord_lastVector,mulVec_single_one]
    funext j
    change blockFrame A.1 (Fin.last q) j = _
    induction j using Fin.lastCases with
    | last => simp [blockFrame]
    | cast j => simp [blockFrame,(Fin.castSucc_lt_last j).ne]
  rw [z,sphereCoord_lastVector,mulVec_single_one]
  funext i
  change blockFrame A.1 i (Fin.last k) = _
  induction i using Fin.lastCases with
  | last => simp [blockFrame]
  | cast i => simp [blockFrame,(Fin.castSucc_lt_last i).ne]

theorem planeSuspend_injective : Function.Injective (planeSuspend q k) := by
  intro P Q h
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective P
  obtain ⟨B,rfl⟩ := Quotient.mk_surjective Q
  obtain ⟨g,hg,e⟩ := Quotient.exact h
  replace e : blockFrame B.1 = blockFrame A.1 * g := e
  let g0 := g.submatrix Fin.castSucc Fin.castSucc
  have rows : B.1 = A.1 * g0 := by
    ext i j
    have h := congrFun₂ e i.castSucc j.castSucc
    rw [mul_apply,Fin.sum_univ_castSucc] at h
    simpa [blockFrame,g0,mul_apply] using h
  have lastRow : ∀ j, g (Fin.last k) j = if j = Fin.last k then 1 else 0 := by
    intro j
    have h := congrFun₂ e (Fin.last q) j
    rw [mul_apply,Fin.sum_univ_castSucc] at h
    induction j using Fin.lastCases with
    | last =>
      simpa [blockFrame] using h.symm
    | cast j =>
      simpa [blockFrame,(Fin.castSucc_lt_last j).ne] using h.symm
  have og := mem_specialOrthogonalGroup_iff.mp hg
  have det0 : g0.det = 1 := by
    rw [← og.2]
    exact (det_of_last_row g (fun j => by
      rw [lastRow,ite_eq_right (Fin.castSucc_lt_last j).ne]) (by rw [lastRow,ite_eq_left rfl])).symm
  have orth : g0ᵀ * g0 = 1 := by
    have h := B.2
    rw [rows,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc A.1ᵀ,A.2,Matrix.one_mul] at h
    exact h
  exact Quotient.sound ⟨g0,mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' (Fin k) ℝ).mpr orth,det0⟩,rows⟩

theorem planeSuspend_surj (hk : 0 < k) (P : OrientedPlane (q+1) (k+1))
    (h : planeOperator true P *ᵥ sphereCoord (lastVector q) = sphereCoord (lastVector q)) :
    ∃ Q, planeSuspend q k Q = P := by
  obtain ⟨B,rfl⟩ := Quotient.mk_surjective P
  set u := B.1ᵀ *ᵥ sphereCoord (lastVector q) with hu
  have Bu : B.1 *ᵥ u = sphereCoord (lastVector q) := by
    rw [hu,mulVec_mulVec]
    rwa [planeOperator_true] at h
  have uu : u ⬝ᵥ u = 1 := by
    have e : u ⬝ᵥ u = sphereCoord (lastVector q) ⬝ᵥ (B.1 *ᵥ u) := by
      conv_lhs => arg 1; rw [hu,mulVec_transpose]
      rw [← dotProduct_mulVec]
    rw [e,Bu,sphereCoord_dotProduct]
  let v : UnitSphere k := ⟨WithLp.toLp 2 u,by
    rw [mem_sphere_zero_iff_norm,norm_eq_sqrt_real_inner,EuclideanSpace.inner_toLp_toLp,
      star_trivial,uu,Real.sqrt_one]⟩
  obtain ⟨R,hR⟩ := exists_lastColumn (show 1 ≤ k by omega) v
  have Rlast : R.1 *ᵥ Pi.single (Fin.last k) 1 = u := by
    rw [← sphereCoord_lastColumn,hR]
    rfl
  have og := mem_specialOrthogonalGroup_iff.mp R.2
  let B' : Frame (q+1) (k+1) := ⟨B.1 * R.1,by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc B.1ᵀ,B.2,Matrix.one_mul]
    exact (mem_orthogonalGroup_iff' (Fin (k+1)) ℝ).mp og.1⟩
  have col : ∀ i, B'.1 i (Fin.last k) = if i = Fin.last q then 1 else 0 := by
    intro i
    have e : B'.1 *ᵥ Pi.single (Fin.last k) 1 = sphereCoord (lastVector q) := by
      change (B.1 * R.1) *ᵥ _ = _
      rw [← mulVec_mulVec,Rlast,Bu]
    have c := congrFun e i
    rw [mulVec_single_one,sphereCoord_lastVector,Pi.single_apply] at c
    exact c
  have row : ∀ j : Fin k, B'.1 (Fin.last q) j.castSucc = 0 := by
    intro j
    have c := congrFun₂ B'.2 (Fin.last k) j.castSucc
    rw [mul_apply,one_apply_ne (Fin.castSucc_lt_last j).ne'] at c
    simp only [transpose_apply,col,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true] at c
    exact c
  let C : Matrix (Fin q) (Fin k) ℝ := B'.1.submatrix Fin.castSucc Fin.castSucc
  have back : blockFrame C = B'.1 := by
    ext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [blockFrame,col]
      | cast j => simp [blockFrame,row]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [blockFrame,col,(Fin.castSucc_lt_last i).ne]
      | cast j => simp [blockFrame,C]
  have orth : Cᵀ * C = 1 := by
    ext i j
    have c := congrFun₂ B'.2 i.castSucc j.castSucc
    rw [mul_apply,Fin.sum_univ_castSucc] at c
    simp only [transpose_apply,row,zero_mul,add_zero,one_apply,Fin.castSucc_inj] at c
    simpa only [mul_apply,transpose_apply,submatrix_apply,one_apply,C] using c
  refine ⟨Quotient.mk _ ⟨C,orth⟩,?_⟩
  exact (congrArg (Quotient.mk (frameSetoid (q+1) (k+1)))
    (Subtype.ext back : blockFrameOf ⟨C,orth⟩ = B')).trans
    (Quotient.sound (s := frameSetoid (q+1) (k+1)) (show B ≈ B' from ⟨R.1,R.2,rfl⟩)).symm

theorem extend_rank (h : k ≤ q) : (q+1:ℝ) - k = ((q-k : ℕ) : ℝ)+1 := by
  rw [Nat.cast_sub h]
  ring

theorem suspend_rank : (((k+1 : ℕ)) : ℝ) = (k:ℝ)+1 := by
  push_cast
  rfl

theorem detects_planeExtend {n : ℕ} (hk : n+k+1 < q) (hq : n+2 < q) (c : SphereModel n S) :
    Detects S (planeExtend q k) :=
  detects_of_injective c _ fun x =>
    injective_of_planeFibre (k' := k) false (r := q-k) (by omega) hq (extend_rank (by omega)) _
      planeExtend_fixed planeExtend_injective planeExtend_surj x

theorem detects_planeSuspend {n : ℕ} (hk : n+1 < k) (hq : n+2 < q) (c : SphereModel n S) :
    Detects S (planeSuspend q k) :=
  detects_of_injective c _ fun x =>
    injective_of_planeFibre (k' := k+1) true (r := k) hk hq suspend_rank _
      planeSuspend_fixed planeSuspend_injective (planeSuspend_surj (by omega)) x

theorem lifts_planeExtend {m : ℕ} (hk : m+k+1 < q) (hq : m+2 < q) (c : SphereModel (m+1) S) :
    Lifts S (planeExtend q k) :=
  lifts_of_planeFibre (k' := k) false (r := q-k) (by omega) hq (extend_rank (by omega)) _
    planeExtend_fixed planeExtend_injective planeExtend_surj c

theorem lifts_planeSuspend {m : ℕ} (hk : m+1 < k) (hq : m+2 < q) (c : SphereModel (m+1) S) :
    Lifts S (planeSuspend q k) :=
  lifts_of_planeFibre (k' := k+1) true (r := k) hk hq suspend_rank _
    planeSuspend_fixed planeSuspend_injective (planeSuspend_surj (by omega)) c

end Novikov.Serre
