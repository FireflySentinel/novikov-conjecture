module

public import Novikov.HomotopySphere.Framed.Bundle
public import Novikov.FiberLinear
public import Novikov.SerreClass.Projection.SphereClass
public import Novikov.SerreClass.Projection.Finite

@[expose] public section

noncomputable section

open Set Function Matrix Module InnerProductSpace Novikov.PontryaginDef
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

open VectorK Novikov.HomotopySphere Novikov.HomotopySphere.Framed

theorem cubeCollapse_embedding {n : ℕ} (x : Fin n → ℝ) :
    cubeCollapse n (cubeEmbedding n x) = (x : OnePoint (Fin n → ℝ)) := by
  change extend (cubeEmbedding n) (fun z => (z : OnePoint (Fin n → ℝ)))
    (fun _ => OnePoint.infty) (cubeEmbedding n x) = _
  exact (isOpenEmbedding_cubeEmbedding n).injective.extend_apply _ _ x

def cubeSphereModel (m : ℕ) : SphereModel m (OnePoint (Fin (m+1) → ℝ)) where
  map := cubeCollapse (m+1)
  surj x := by
    induction x using OnePoint.rec with
    | infty => exact ⟨SphereModel.corner m,cubeCollapse_boundary (SphereModel.corner_mem m)⟩
    | coe x => exact ⟨cubeEmbedding (m+1) x,cubeCollapse_embedding x⟩
  fib y y' h := by
    have interior : ∀ z : Fin (m+1) → I, z ∉ Cube.boundary (Fin (m+1)) →
        ∃ x, cubeEmbedding (m+1) x = z := by
      intro z hz
      have r : ∀ i, z i ∈ range unitInterval.sigmoid := fun i => by
        rw [unitInterval.range_sigmoid]
        exact ⟨lt_of_le_of_ne (z i).2.1 fun e => hz ⟨i,Or.inl e.symm⟩,
          lt_of_le_of_ne (z i).2.2 fun e => hz ⟨i,Or.inr e⟩⟩
      choose x hx using r
      exact ⟨x,funext hx⟩
    by_cases b : y ∈ Cube.boundary (Fin (m+1))
    · by_cases b' : y' ∈ Cube.boundary (Fin (m+1))
      · exact Or.inr ⟨b,b'⟩
      obtain ⟨x,rfl⟩ := interior y' b'
      rw [cubeCollapse_boundary b,cubeCollapse_embedding] at h
      exact absurd h.symm (OnePoint.coe_ne_infty x)
    obtain ⟨x,rfl⟩ := interior y b
    by_cases b' : y' ∈ Cube.boundary (Fin (m+1))
    · rw [cubeCollapse_boundary b',cubeCollapse_embedding] at h
      exact absurd h (OnePoint.coe_ne_infty x)
    obtain ⟨x',rfl⟩ := interior y' b'
    rw [cubeCollapse_embedding,cubeCollapse_embedding] at h
    exact Or.inl (congrArg _ (OnePoint.coe_injective h))
  collapse _ hy _ hy' := (cubeCollapse_boundary hy).trans (cubeCollapse_boundary hy').symm

def planeKSucc {k d : ℕ} (m : ℕ) (V : OrientedPlane (k+d) k) :
    π_ (m+1) (OrientedPlane (k+d) k) V →* Multiplicative (K (OnePoint (Fin (m+1) → ℝ))) :=
  MonoidHom.mk' (Quotient.lift (fun a => Multiplicative.ofAdd
      (cls (planeBundle ((cubeSphereModel m).descLoop a)) -
        cls (planeBundle (ContinuousMap.const (OnePoint (Fin (m+1) → ℝ)) V))))
    fun a b h => by
      have e := (cubeSphereModel m).homotopic_of_genLoop h ((cubeSphereModel m).descLoop a)
        ((cubeSphereModel m).descLoop b) ((cubeSphereModel m).descLoop_map a) ((cubeSphereModel m).descLoop_map b)
      exact congrArg (fun x => Multiplicative.ofAdd (x - _))
        (cls_eq_of_equivalent (planeBundle_homotopic e)))
    fun x y => by
      induction x, y using Quotient.inductionOn₂ with
      | h a b =>
        let h := GenLoop.transAt 0 b a
        have prod : (show π_ (m+1) (OrientedPlane (k+d) k) V from ⟦h⟧) =
            (show π_ (m+1) (OrientedPlane (k+d) k) V from ⟦a⟧) *
              (show π_ (m+1) (OrientedPlane (k+d) k) V from ⟦b⟧) :=
          (HomotopyGroup.mul_spec (i := (0 : Fin (m+1))) (p := a) (q := b)).symm
        have e := cls_eq_of_equivalent (planeBundle_homotopic (homotopic_planeSum_mul
          (cubeSphereModel m) V a b h prod ((cubeSphereModel m).descLoop a) ((cubeSphereModel m).descLoop b)
          ((cubeSphereModel m).descLoop h) ((cubeSphereModel m).descLoop_map a)
          ((cubeSphereModel m).descLoop_map b) ((cubeSphereModel m).descLoop_map h)))
        have l := cls_planeBundle_sum ((cubeSphereModel m).descLoop a) ((cubeSphereModel m).descLoop b)
        have r := cls_planeBundle_sum ((cubeSphereModel m).descLoop h)
          (ContinuousMap.const (OnePoint (Fin (m+1) → ℝ)) V)
        have key := l.symm.trans (e.trans r)
        refine Eq.trans (congrArg _ prod.symm) ?_
        change Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
        rw [← ofAdd_add]
        refine congrArg _ ?_
        rw [sub_add_sub_comm,key,add_sub_add_right_eq_sub]

def planeK {k d n : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : n+1 < k) (hd : n+1 < d)
    (V : OrientedPlane (k+d) k) :
    π_ n (OrientedPlane (k+d) k) V →* Multiplicative (K (OnePoint (Fin n → ℝ))) := by
  obtain _ | m := n
  · exact absurd hn (by omega)
  · exact planeKSucc m V

theorem planeK_sphereClass {k d n : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : n+1 < k) (hd : n+1 < d)
    (f : C(OnePoint (Fin n → ℝ), OrientedPlane (k+d) k)) :
    planeK hn hk hd (f OnePoint.infty) (sphereClass f) =
      Multiplicative.ofAdd (cls (planeBundle f) -
        cls (planeBundle (ContinuousMap.const (OnePoint (Fin n → ℝ)) (f OnePoint.infty)))) := by
  obtain _ | m := n
  · exact absurd hn (by omega)
  let a : Ω^ (Fin (m+1)) (OrientedPlane (k+d) k) (f OnePoint.infty) :=
    ⟨f.comp (cubeCollapse (m+1)),fun _ hy => congrArg f (cubeCollapse_boundary hy)⟩
  have e : (cubeSphereModel m).descLoop a = f := by
    refine ContinuousMap.ext fun x => ?_
    obtain ⟨y,rfl⟩ := (cubeSphereModel m).surj x
    exact (cubeSphereModel m).descLoop_map a y
  change Multiplicative.ofAdd (cls (planeBundle ((cubeSphereModel m).descLoop a)) - _) = _
  rw [e]

theorem isOfFinOrder_of_planeK {k d n : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : n+1 < k)
    (hd : n+1 < d) (V : OrientedPlane (k+d) k) (a : π_ n (OrientedPlane (k+d) k) V)
    (h : IsOfFinOrder (planeK hn hk hd V a)) : IsOfFinOrder a := by
  obtain _ | m := n
  · exact absurd hn (by omega)
  change IsOfFinOrder (planeKSucc m V a) at h
  obtain ⟨r,r0,hr⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  rw [← map_pow] at hr
  refine IsOfFinOrder.of_pow (n := r) ?_ r0.ne'
  generalize a^r = b at hr ⊢
  induction b using Quotient.inductionOn with
  | h g =>
    exact isOfFinOrder_of_cls_planeBundle_eq (cubeSphereModel m) (by omega) (by omega) V g
      (sub_eq_zero.mp hr)

theorem exists_plane_reduction {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {m k d N r : ℕ} (c : SphereModel (m+1) S) (hk : m+1 < k) (hd : m+1 < d) (le : r ≤ N)
    (F : C(S, OrientedPlane N r)) :
    ∃ f : C(S, OrientedPlane (k+d) k),
      cls (planeBundle f) + cls (trivialBundle S r) =
        cls (planeBundle F) + cls (trivialBundle S k) := by
  obtain ⟨e,rfl⟩ : ∃ e, N = r+e := ⟨N-r,by omega⟩
  let F1 : C(S, OrientedPlane ((k+d)+(r+e)) (k+r)) :=
    (planeSum (k+d) k (r+e) r).comp
      ((ContinuousMap.const S (Quotient.mk (frameSetoid (k+d) k) (stdFrame k d))).prodMk F)
  obtain ⟨G,hG⟩ := lifts_sumRight_std (r := m) (q := k+d) (k := k) hk (by omega) (by omega)
    c r e F1
  have a : cls (planeBundle F1) = cls (trivialBundle S k) + cls (planeBundle F) :=
    (cls_planeBundle_sum _ F).trans (congrArg (· + _)
      (cls_eq_of_equivalent (planeBundle_const (stdFrame k d))).symm)
  have b : cls (planeBundle ((sumRight (k+d) k (stdFrame r e)).comp G)) =
      cls (planeBundle G) + cls (trivialBundle S r) :=
    (cls_planeBundle_sum G (ContinuousMap.const S
      (Quotient.mk (frameSetoid (r+e) r) (stdFrame r e)))).trans (congrArg (_ + ·)
        (cls_eq_of_equivalent (planeBundle_const (stdFrame r e))).symm)
  refine ⟨G,?_⟩
  rw [← b,← cls_eq_of_equivalent (planeBundle_homotopic hG),a,add_comm]

theorem finrank_range_eq_trace {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (h : P * P = P) :
    (finrank ℝ (LinearMap.range (toEuclideanLin P)) : ℝ) = P.trace := by
  have idem : ∀ v, toEuclideanLin P (toEuclideanLin P v) = toEuclideanLin P v := fun v => by
    change WithLp.toLp 2 (P *ᵥ (P *ᵥ v.ofLp)) = WithLp.toLp 2 (P *ᵥ v.ofLp)
    rw [mulVec_mulVec,h]
  have proj : LinearMap.IsProj (LinearMap.range (toEuclideanLin P)) (toEuclideanLin P) :=
    ⟨fun v => LinearMap.mem_range_self _ v,fun v hv => by
      obtain ⟨u,rfl⟩ := hv
      exact idem u⟩
  rw [← proj.trace,toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin N) ℝ).toBasis,
    LinearMap.toMatrix_toLin]

theorem isPreconnected_cube_boundary (m : ℕ) :
    IsPreconnected (Cube.boundary (Fin (m+2))) := by
  let face : Fin (m+2) → I → Set (Fin (m+2) → I) := fun i a => {y | y i = a}
  have con : ∀ i a, IsPreconnected (face i a) := by
    intro i a
    have e : face i a = range fun y : Fin (m+2) → I => Function.update y i a := by
      ext y
      refine ⟨fun h => ⟨y,?_⟩,?_⟩
      · change Function.update y i a = y
        rw [← show y i = a from h,Function.update_eq_self]
      · rintro ⟨z,rfl⟩
        exact Function.update_self i a z
    rw [e]
    exact isPreconnected_range (continuous_id.update i continuous_const)
  let z : Fin (m+2) → I := fun _ => 0
  have one : (1 : Fin (m+2)) ≠ 0 := one_ne_zero
  have core : IsPreconnected (face 0 0 ∪ face 1 0) :=
    (con 0 0).union z rfl rfl (con 1 0)
  have meets : ∀ i a, (a = 0 ∨ a = 1) → IsPreconnected ((face 0 0 ∪ face 1 0) ∪ face i a) := by
    intro i a _
    by_cases hi : i = 0
    · subst hi
      refine core.union (Function.update z 0 a) (Or.inr ?_) ?_ (con 0 a)
      · change Function.update z 0 a 1 = 0
        rw [Function.update_of_ne one]
      · exact Function.update_self 0 a z
    · refine core.union (Function.update z i a) (Or.inl ?_) ?_ (con i a)
      · change Function.update z i a 0 = 0
        rw [Function.update_of_ne (Ne.symm hi)]
      · exact Function.update_self i a z
  have e : Cube.boundary (Fin (m+2)) =
      ⋃ p : Fin (m+2) × Bool, (face 0 0 ∪ face 1 0) ∪ face p.1 (bif p.2 then 1 else 0) := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,h | h⟩
      · exact ⟨(i,false),Or.inr h⟩
      · exact ⟨(i,true),Or.inr h⟩
    · rintro ⟨⟨i,b⟩,(h | h) | h⟩
      · exact ⟨0,Or.inl h⟩
      · exact ⟨1,Or.inl h⟩
      · cases b
        · exact ⟨i,Or.inl h⟩
        · exact ⟨i,Or.inr h⟩
  rw [e]
  refine isPreconnected_iUnion ⟨z,mem_iInter.mpr fun _ => Or.inl (Or.inl rfl)⟩ fun p => ?_
  refine meets _ _ ?_
  cases p.2
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem exists_plane_of_real_projection {S : Type} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] {m N : ℕ} (c : SphereModel (m+1) S) (P : C(S, Matrix (Fin N) (Fin N) ℝ))
    (idem : ∀ x, P x * P x = P x) (sym : ∀ x, (P x)ᵀ = P x) :
    ∃ r, r ≤ N ∧ ∃ F : C(S, OrientedPlane N r), ∀ x, planeOperator true (F x) = P x := by
  have := c.connectedSpace
  let E := EuclideanSpace ℝ (Fin N)
  let r := finrank ℝ (LinearMap.range (toEuclideanLin (P c.base)))
  have rank : ∀ x, (P x).trace = (r:ℝ) := by
    intro x
    have val : ∀ z, (P z).trace =
        ((finrank ℝ (LinearMap.range (toEuclideanLin (P z))) : ℕ) : ℝ) := fun z =>
      (finrank_range_eq_trace _ (idem z)).symm
    have tc : Continuous fun z => (P z).trace := P.continuous.matrix_trace
    have clopen : IsClopen {z | (P z).trace = (r:ℝ)} := by
      refine ⟨isClosed_eq tc continuous_const,?_⟩
      have e : {z | (P z).trace = (r:ℝ)} = {z | |(P z).trace - r| < 1} := by
        ext z
        refine ⟨fun h => ?_,fun h => ?_⟩
        · change |(P z).trace - r| < 1
          rw [show (P z).trace = r from h,sub_self,abs_zero]
          exact one_pos
        · change |(P z).trace - r| < 1 at h
          change (P z).trace = r
          rw [val] at h ⊢
          obtain ⟨h1,h2⟩ := abs_lt.mp h
          have a : (finrank ℝ (LinearMap.range (toEuclideanLin (P z)))) < r+1 := by
            exact_mod_cast (by linarith :
              ((finrank ℝ (LinearMap.range (toEuclideanLin (P z))) : ℕ) : ℝ) < r+1)
          have b : r < (finrank ℝ (LinearMap.range (toEuclideanLin (P z))))+1 := by
            exact_mod_cast (by linarith :
              (r : ℝ) < ((finrank ℝ (LinearMap.range (toEuclideanLin (P z))) : ℕ) : ℝ)+1)
          exact_mod_cast (show finrank ℝ (LinearMap.range (toEuclideanLin (P z))) = r by omega)
      rw [e]
      exact isOpen_lt (tc.sub continuous_const).abs continuous_const
    have all : {z | (P z).trace = (r:ℝ)} = univ := clopen.eq_univ ⟨c.base,val c.base⟩
    have mx : x ∈ {z | (P z).trace = (r:ℝ)} := all ▸ mem_univ x
    exact mx
  have le : r ≤ N := (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
  refine ⟨r,le,?_⟩
  let F := EuclideanSpace ℝ (Fin r)
  let scale : C(I × (Fin (m+2) → I), Fin (m+2) → I) :=
    ⟨fun p i => p.1 * p.2 i,continuous_pi fun i =>
      (((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_snd))).subtype_mk _)⟩
  let Q : C(I × (Fin (m+2) → I), E →L[ℝ] E) :=
    ⟨fun p => toEuclideanCLM (𝕜 := ℝ) (P (c.map (scale p))),
      continuous_clm_apply.mpr fun v => (PiLp.continuous_toLp 2 _).comp
        ((P.continuous.comp (c.map.continuous.comp scale.continuous)).matrix_mulVec
          continuous_const)⟩
  have Qi : ∀ p, Q p * Q p = Q p := fun p => by
    change toEuclideanCLM (𝕜 := ℝ) _ * toEuclideanCLM (𝕜 := ℝ) _ = toEuclideanCLM (𝕜 := ℝ) _
    rw [← map_mul,idem]
  have start : HasFrame F fun y => Q (0,y) := by
    let W := LinearMap.range (toEuclideanLin (P c.base))
    let J : W ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ W).repr
    let A : F →L[ℝ] E := W.subtypeL.comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have q0 : ∀ y, Q (0,y) = toEuclideanCLM (𝕜 := ℝ) (P c.base) := fun y => by
      have z : scale (0,y) = SphereModel.corner (m+1) := funext fun i => zero_mul (y i)
      change toEuclideanCLM (𝕜 := ℝ) (P (c.map (scale (0,y)))) = _
      rw [z]
      rfl
    refine ⟨fun _ => A,continuous_const,fun _ => ?_,fun y => ?_⟩
    · exact Subtype.val_injective.comp J.symm.injective
    · rw [q0]
      ext v
      constructor
      · rintro ⟨u,rfl⟩
        exact (J.symm u).2
      · intro hv
        refine ⟨J ⟨v,hv⟩,?_⟩
        change ((J.symm (J ⟨v,hv⟩) : W) : E) = v
        rw [J.symm_apply_apply]
  obtain ⟨A,hA⟩ := HasFrame.of_homotopy Q Qi start
  have q1 : ∀ y, Q (1,y) = toEuclideanCLM (𝕜 := ℝ) (P (c.map y)) := fun y => by
    have z : scale (1,y) = y := funext fun i => one_mul (y i)
    change toEuclideanCLM (𝕜 := ℝ) (P (c.map (scale (1,y)))) = _
    rw [z]
  let M : (Fin (m+2) → I) → Matrix (Fin N) (Fin r) ℝ := fun y =>
    of fun a j => (A y (EuclideanSpace.basisFun (Fin r) ℝ j)).ofLp a
  have Mc : Continuous M := by
    refine continuous_matrix fun a j => ?_
    exact (PiLp.continuous_apply 2 _ a).comp (hA.continuous.clm_apply continuous_const)
  have cols : ∀ y, matrixColumns (M y) =
      fun j => A y (EuclideanSpace.basisFun (Fin r) ℝ j) := fun _ => rfl
  have li : ∀ y, LinearIndependent ℝ (matrixColumns (M y)) := by
    intro y
    have e : (fun j => A y (EuclideanSpace.basisFun (Fin r) ℝ j)) =
        (A y).toLinearMap ∘ (EuclideanSpace.basisFun (Fin r) ℝ).toBasis :=
      funext fun j => by simp
    rw [cols,e]
    exact (EuclideanSpace.basisFun (Fin r) ℝ).toBasis.linearIndependent.map' (A y).toLinearMap
      (LinearMap.ker_eq_bot.mpr (hA.injective y))
  let B : (Fin (m+2) → I) → Frame N r := fun y => orthonormalize (M y) (li y)
  have Bc : Continuous B := continuous_orthonormalize M Mc li
  have BB : ∀ y, (B y).1 * (B y).1ᵀ = P (c.map y) := by
    intro y
    set p := P (c.map y) with hp
    set b := (B y).1 with hb
    have inside : Submodule.span ℝ (range (gramSchmidtNormed ℝ (matrixColumns (M y)))) ≤
        LinearMap.range (toEuclideanLin p) := by
      rw [span_gramSchmidtNormed_range,span_gramSchmidt]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      have h : A y (EuclideanSpace.basisFun (Fin r) ℝ j) ∈ range (Q (1,y)) :=
        hA.range_eq y ▸ mem_range_self _
      rw [q1] at h
      exact h
    have pb : p * b = b := by
      refine Matrix.ext fun a j => ?_
      obtain ⟨u,hu⟩ := inside (Submodule.subset_span (mem_range_self j))
      have fix : p *ᵥ (gramSchmidtNormed ℝ (matrixColumns (M y)) j).ofLp =
          (gramSchmidtNormed ℝ (matrixColumns (M y)) j).ofLp := by
        rw [← hu]
        change p *ᵥ (p *ᵥ u.ofLp) = p *ᵥ u.ofLp
        rw [mulVec_mulVec,hp,idem]
      exact congrFun fix a
    have pt : pᵀ = p := sym _
    have bp : bᵀ * p = bᵀ := by
      have h := congrArg transpose pb
      rwa [transpose_mul,pt] at h
    have o : bᵀ * b = 1 := (B y).2
    have pp : p * p = p := idem _
    set q := p - b * bᵀ with hq
    have qt : qᵀ = q := by rw [hq,transpose_sub,transpose_mul,transpose_transpose,pt]
    have qq : q * q = q := by
      have e1 : p * (b * bᵀ) = b * bᵀ := by rw [← Matrix.mul_assoc,pb]
      have e2 : b * bᵀ * p = b * bᵀ := by rw [Matrix.mul_assoc,bp]
      have e3 : b * bᵀ * (b * bᵀ) = b * bᵀ := by
        rw [Matrix.mul_assoc,← Matrix.mul_assoc bᵀ,o,Matrix.one_mul]
      rw [hq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,pp,e1,e2,e3,sub_self,sub_zero]
    have tr : q.trace = 0 := by
      rw [hq,trace_sub,trace_mul_comm,o,trace_one,Fintype.card_fin,hp,rank,sub_self]
    have q0 : q = 0 := by
      refine trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
      rw [conjTranspose_eq_transpose_of_trivial,qt,qq,tr]
    exact (sub_eq_zero.mp q0).symm
  let G : C(Fin (m+2) → I, OrientedPlane N r) :=
    ⟨fun y => Quotient.mk _ (B y),continuous_quotient_mk'.comp Bc⟩
  have op : ∀ y, planeOperator true (G y) = P (c.map y) := fun y =>
    (planeOperator_true (B y)).trans (BB y)
  have flat : ∀ y ∈ Cube.boundary (Fin (m+2)), ∀ y' ∈ Cube.boundary (Fin (m+2)),
      G y = G y' := by
    intro y hy y' hy'
    have : PreconnectedSpace (Cube.boundary (Fin (m+2))) :=
      isPreconnected_iff_preconnectedSpace.mp (isPreconnected_cube_boundary m)
    exact constant_of_planeOperator (G.restrict (Cube.boundary (Fin (m+2)))) (P c.base)
      (fun z => (op z.1).trans (congrArg P (c.map_boundary z.2))) ⟨y,hy⟩ ⟨y',hy'⟩
  refine ⟨c.desc G flat,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := c.surj x
  rw [c.desc_map,op]

theorem exists_plane_of_real_bundle {k d n : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : n+1 < k)
    (hd : n+1 < d) (p : Bundle (OnePoint (Fin n → ℝ))) (real : ∀ x i j, (p.proj x i j).im = 0) :
    ∃ f : C(OnePoint (Fin n → ℝ), OrientedPlane (k+d) k), ∃ a b : ℕ,
      cls (planeBundle f) + cls (trivialBundle _ a) = cls p + cls (trivialBundle _ b) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  let P : C(OnePoint (Fin (m+2) → ℝ), Matrix (Fin p.n) (Fin p.n) ℝ) :=
    ⟨fun x => (p.proj x).map Complex.re,p.proj.continuous.matrix_map Complex.continuous_re⟩
  have back : ∀ x, (P x).map Complex.ofRealHom = p.proj x := fun x => by
    refine Matrix.ext fun i j => Complex.ext rfl ?_
    exact (real x i j).symm
  have inj : Function.Injective fun M : Matrix (Fin p.n) (Fin p.n) ℝ =>
      M.map Complex.ofRealHom := Matrix.map_injective Complex.ofReal_injective
  have idem : ∀ x, P x * P x = P x := fun x => by
    refine inj ?_
    change (P x * P x).map Complex.ofRealHom = (P x).map Complex.ofRealHom
    rw [Matrix.map_mul,back,p.idem]
  have sym : ∀ x, (P x)ᵀ = P x := fun x => by
    refine Matrix.ext fun i j => ?_
    change (p.proj x j i).re = (p.proj x i j).re
    have h := congrFun₂ (p.herm x) i j
    rw [← h,conjTranspose_apply]
    exact (Complex.conj_re _).symm
  obtain ⟨r,le,F,hF⟩ := exists_plane_of_real_projection (cubeSphereModel (m+1)) P idem sym
  obtain ⟨f,hf⟩ := exists_plane_reduction (k := k) (d := d) (cubeSphereModel (m+1)) (by omega)
    (by omega) le F
  have same : Equivalent (planeBundle F) p := by
    refine equivalent_of_reindex (Equiv.refl _) fun x => ?_
    change p.proj x = (planeOperator true (F x)).map Complex.ofRealHom
    rw [hF,back]
  exact ⟨f,r,k,by rw [hf,cls_eq_of_equivalent same]⟩

end Novikov.Serre
