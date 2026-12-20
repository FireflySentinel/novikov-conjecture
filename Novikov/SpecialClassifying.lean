module

public import Novikov.BorelEuler
public import Novikov.BorelQuotient
public import Novikov.StiefelHomology
public import Novikov.FiberTransfer
public import Novikov.IntegralSingularComparison
public import Novikov.LinearClassifying
public import Novikov.NormalOrientation

@[expose] public section

noncomputable section

namespace Novikov.PontryaginDef

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex Matrix Convexity
open scoped Simplicial

def specialMatrices (d : ℕ) : Subgroup (OrthogonalMatrices d) :=
  MonoidHom.ker (Matrix.detMonoidHom.comp (Matrix.orthogonalGroup (Fin d) ℝ).subtype)

theorem mem_specialMatrices {d : ℕ} (a : OrthogonalMatrices d) : a∈specialMatrices d ↔ a.val.det=1 :=
  MonoidHom.mem_ker

theorem specialMatrices_det {d : ℕ} (g : specialMatrices d) : g.val.val.det=1 :=
  (mem_specialMatrices g.val).mp g.property

theorem specialMatrices_mem_special {d : ℕ} (g : specialMatrices d) :
    g.val.val∈specialOrthogonalGroup (Fin d) ℝ :=
  mem_specialOrthogonalGroup_iff.mpr ⟨g.val.property,specialMatrices_det g⟩

theorem orthogonal_transpose_mul {d : ℕ} (g : OrthogonalMatrices d) : g.valᵀ*g.val=1 :=
  (mem_orthogonalGroup_iff' (Fin d) ℝ).mp g.property

theorem orthogonal_mul_transpose {d : ℕ} (g : OrthogonalMatrices d) : g.val*g.valᵀ=1 :=
  (mem_orthogonalGroup_iff (Fin d) ℝ).mp g.property

instance specialFrameAction (q d : ℕ) : MulAction (specialMatrices d) (Frame q d) where
  smul g A := ⟨A.val*g.val.valᵀ,by
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc A.valᵀ,A.property,Matrix.one_mul,
      orthogonal_mul_transpose]⟩
  one_smul A := Subtype.ext (by
    change A.val*(1 : Matrix (Fin d) (Fin d) ℝ)ᵀ=A.val
    rw [transpose_one,Matrix.mul_one])
  mul_smul g h A := Subtype.ext (by
    change A.val*(g.val.val*h.val.val)ᵀ=A.val*h.val.valᵀ*g.val.valᵀ
    rw [transpose_mul,Matrix.mul_assoc])

instance specialFrameAction_continuous (q d : ℕ) : ContinuousSMul (specialMatrices d) (Frame q d) := by
  refine ⟨Continuous.subtype_mk ?_ _⟩
  exact (continuous_subtype_val.comp continuous_snd).matrix_mul
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).matrix_transpose

def planeProjectionMap (q d : ℕ) : C(Frame q d,OrientedPlane q d) :=
  ⟨Quotient.mk (frameSetoid q d),continuous_quotient_mk'⟩

theorem planeProjectionMap_smul {q d : ℕ} (g : specialMatrices d) (A : Frame q d) :
    planeProjectionMap q d (g • A)=planeProjectionMap q d A := by
  have h : A ≈ (g • A : Frame q d) :=
    ⟨g.val.valᵀ,specialMatrices_mem_special g⁻¹,rfl⟩
  exact (Quotient.sound (s := frameSetoid q d) h).symm

theorem plane_transition {q d : ℕ} {A B : Frame q d} (h : planeProjectionMap q d A=planeProjectionMap q d B) :
    B.valᵀ*A.val∈specialOrthogonalGroup (Fin d) ℝ ∧ A.val*(B.valᵀ*A.val)ᵀ=B.val := by
  obtain ⟨g,hg,e⟩ := Quotient.exact (s := frameSetoid q d) h
  have hg' := mem_specialOrthogonalGroup_iff.mp hg
  have h₁ : B.valᵀ*A.val=gᵀ := by
    rw [e,transpose_mul,Matrix.mul_assoc,A.property,Matrix.mul_one]
  refine ⟨?_,?_⟩
  · rw [h₁]
    refine mem_specialOrthogonalGroup_iff.mpr ⟨?_,(det_transpose g).trans hg'.2⟩
    rw [mem_orthogonalGroup_iff,transpose_transpose]
    exact (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hg'.1
  · rw [h₁,transpose_transpose,←e]

def planeDifference (q d : ℕ) :
    C({x : Frame q d × Frame q d // planeProjectionMap q d x.1=planeProjectionMap q d x.2},specialMatrices d) :=
  ⟨fun x => ⟨⟨x.val.2.valᵀ*x.val.1.val,
      (mem_specialOrthogonalGroup_iff.mp (plane_transition x.property).1).1⟩,
    (mem_specialMatrices _).mpr (mem_specialOrthogonalGroup_iff.mp (plane_transition x.property).1).2⟩,by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).matrix_transpose).matrix_mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))⟩

theorem specialFrame_free {q d : ℕ} (g : specialMatrices d) (A : Frame q d) (h : g • A=A) : g=1 := by
  have h₁ : A.val*g.val.valᵀ=A.val := congrArg Subtype.val h
  have h₂ : g.val.valᵀ=1 := by
    have h₃ := congrArg (A.valᵀ*·) h₁
    simpa only [←Matrix.mul_assoc,A.property,Matrix.one_mul] using h₃
  refine Subtype.ext (Subtype.ext ?_)
  have h₄ := congrArg Matrix.transpose h₂
  rwa [transpose_transpose,transpose_one] at h₄

theorem det_frameMap {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) : (frameMap X).det=X.det := by
  change LinearMap.det (frameMap X).toLinearMap=X.det
  have e : (frameMap X).toLinearMap=Matrix.toEuclideanLin X := rfl
  rw [e,Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]

theorem exists_plane_lift {q d : ℕ} (hd : 0<d) (k : ℕ) (σ : C(SimplexWeight ⦋k⦌,OrientedPlane q d)) :
    ∃ s : C(SimplexWeight ⦋k⦌,Frame q d), (planeProjectionMap q d).comp s=σ := by
  classical
  let e : SimplexWeight ⦋k⦌ ≃ₜ OAI.Topology.SingularHomology.Simplex k := singularFunctionSimplexHomeomorph k
  let τ : C(OAI.Topology.SingularHomology.Simplex k,OrientedPlane q d) := σ.comp ⟨e.symm,e.symm.continuous⟩
  let T := PlaneDisk.trivialization τ hd
  let M (s : OAI.Topology.SingularHomology.Simplex k) : Matrix (Fin q) (Fin d) ℝ :=
    Matrix.of fun a i => T.frame s (EuclideanSpace.single i 1) a
  have hM : Continuous M := by
    refine continuous_pi fun a => continuous_pi fun i => ?_
    exact (PiLp.continuous_apply 2 _ a).comp (T.frame.continuous.clm_apply continuous_const)
  have hMT (s) : frameMap (M s)=T.frame s := by
    refine ContinuousLinearMap.coe_injective ?_
    refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun i => ?_
    ext a
    rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    change (M s *ᵥ Pi.single i 1) a=T.frame s (EuclideanSpace.single i 1) a
    rw [mulVec_single_one]
    rfl
  have hMi (s) : Function.Injective (M s).mulVec := by
    intro v w h
    have h₁ : T.frame s (WithLp.toLp 2 v)=T.frame s (WithLp.toLp 2 w) := by
      rw [←hMT]
      exact congrArg (WithLp.toLp 2) h
    exact congrArg WithLp.ofLp (T.injective s h₁)
  have hG (s) : ((M s)ᵀ*M s).PosDef := by
    have h := Matrix.PosDef.conjTranspose_mul_self (M s) (hMi s)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨S,hSc,hS⟩ := exists_continuous_matrix_root
    (⟨fun s => (M s)ᵀ*M s,hM.matrix_transpose.matrix_mul hM⟩ :
      C(OAI.Topology.SingularHomology.Simplex k,Matrix (Fin d) (Fin d) ℝ)) hG
  let s₀ : OAI.Topology.SingularHomology.Simplex k := e (StdSimplex.single 0)
  let ε : ℝ := if 0<(S s₀).det then 1 else -1
  have hε : ε*ε=1 := by
    unfold ε
    split_ifs <;> norm_num
  have hpos (s) : 0<ε*(S s).det := by
    have h₀ : 0<ε*(S s₀).det := by
      unfold ε
      split_ifs with h
      · rwa [one_mul]
      · rw [neg_one_mul,neg_pos]
        exact lt_of_le_of_ne (not_lt.mp h) (hS s₀).2
    by_contra hn
    have : PreconnectedSpace (OAI.Topology.SingularHomology.Simplex k) := by
      have : PreconnectedSpace (SimplexWeight ⦋k⦌) := inferInstance
      exact e.surjective.denseRange.preconnectedSpace e.continuous
    obtain ⟨t,ht⟩ := intermediate_value_univ s s₀ (continuous_const.mul hSc.matrix_det)
      (show (0:ℝ)∈Set.Icc (ε*(S s).det) (ε*(S s₀).det) from ⟨not_lt.mp hn,h₀.le⟩)
    have h₁ : ε≠0 := fun h => by
      rw [h,zero_mul] at hε
      exact zero_ne_one hε
    exact mul_ne_zero h₁ (hS t).2 ht
  let i₀ : Fin d := ⟨0,hd⟩
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Function.update (fun _ => 1) i₀ ε)
  have hDD : D*D=1 := by
    rw [diagonal_mul_diagonal,←diagonal_one]
    refine congrArg _ (funext fun i => ?_)
    by_cases h : i=i₀
    · rw [h,Function.update_self,hε]
    · rw [Function.update_of_ne h,mul_one]
  have hDdet : D.det=ε := by
    rw [det_diagonal,Finset.prod_update_of_mem (Finset.mem_univ _),Finset.prod_const_one,mul_one]
  let R (s) : Matrix (Fin q) (Fin d) ℝ := M s*((S s)⁻¹)ᵀ*D
  have hR (s) : (R s)ᵀ*R s=1 := by
    have h₁ : (S s)⁻¹*S s=1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hS s).2)
    have h₂ : (S s)⁻¹*((M s)ᵀ*M s)*((S s)⁻¹)ᵀ=1 := by
      have h₃ : (M s)ᵀ*M s=S s*(S s)ᵀ := (hS s).1.symm
      rw [h₃,←Matrix.mul_assoc,h₁,Matrix.one_mul,←transpose_mul,h₁,transpose_one]
    have h₄ : (R s)ᵀ*R s=Dᵀ*((S s)⁻¹*((M s)ᵀ*M s)*((S s)⁻¹)ᵀ)*D := by
      simp only [R,transpose_mul,transpose_transpose,Matrix.mul_assoc]
    rw [h₄,h₂,Matrix.mul_one,show Dᵀ=D from diagonal_transpose _,hDD]
  have hRc : Continuous R := by
    have hinv : Continuous fun s => (S s)⁻¹ := by
      refine continuous_iff_continuousAt.mpr fun s => ?_
      have h₁ : ContinuousAt (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) (S s) := by
        refine continuousAt_matrix_inv (S s) ?_
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (hS s).2
      exact ContinuousAt.comp (g:=Inv.inv) (f:=S) h₁ hSc.continuousAt
    exact (hM.matrix_mul hinv.matrix_transpose).matrix_mul continuous_const
  refine ⟨⟨fun w => ⟨R (e w),hR (e w)⟩,(hRc.comp e.continuous).subtype_mk _⟩,ContinuousMap.ext fun w => ?_⟩
  have hmain (s) : Quotient.mk (frameSetoid q d) (⟨R s,hR s⟩ : Frame q d)=τ s := by
    obtain ⟨A,hA⟩ := Quotient.exists_rep (τ s)
    have hmem : A.val*A.valᵀ*M s=M s := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      have h₁ := T.mem s (EuclideanSpace.single i 1)
      rw [←hA,←hMT] at h₁
      have h₂ := congrArg WithLp.ofLp h₁
      change A.val *ᵥ (A.valᵀ *ᵥ (M s *ᵥ Pi.single i 1))=M s *ᵥ Pi.single i 1 at h₂
      rwa [mulVec_mulVec,mulVec_mulVec] at h₂
    let g := A.valᵀ*R s
    have hAg : A.val*g=R s := by
      simp only [g,R,←Matrix.mul_assoc]
      rw [hmem]
    have hg : gᵀ*g=1 := by
      have h₁ : (A.val*g)ᵀ*(A.val*g)=gᵀ*g := by
        rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc A.valᵀ,A.property,Matrix.one_mul]
      rw [←h₁,hAg,hR]
    have hsign : 0<(A.valᵀ*M s).det := by
      have h₁ := T.positive s A hA
      rw [frameOrientationSign,←hMT,←frameMap_mul,det_frameMap] at h₁
      exact h₁
    have hgd : 0<g.det := by
      have h₁ : g=A.valᵀ*M s*((S s)⁻¹)ᵀ*D := by
        simp only [g,R,Matrix.mul_assoc]
      have h₂ : 0<((S s).det)⁻¹*ε := by
        have h₃ : ((S s).det)⁻¹*ε=ε*(S s).det*(((S s).det)⁻¹*((S s).det)⁻¹) := by
          have h₄ := (hS s).2
          field_simp
        rw [h₃]
        exact mul_pos (hpos s) (mul_self_pos.mpr (inv_ne_zero (hS s).2))
      rw [h₁,det_mul,det_mul,det_transpose,det_nonsing_inv,Ring.inverse_eq_inv',hDdet,mul_assoc]
      exact mul_pos hsign h₂
    have hg1 : g.det=1 := by
      have h₁ := congrArg Matrix.det hg
      rw [det_mul,det_transpose,det_one] at h₁
      rcases mul_self_eq_one_iff.mp h₁ with h | h
      · exact h
      · rw [h] at hgd
        linarith
    have h : A ≈ (⟨R s,hR s⟩ : Frame q d) :=
      ⟨g,mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' (Fin d) ℝ).mpr hg,hg1⟩,hAg.symm⟩
    exact (Quotient.sound (s := frameSetoid q d) h).symm.trans hA
  refine (hmain (e w)).trans ?_
  change σ (e.symm (e w))=σ w
  rw [e.symm_apply_apply]

theorem orientedPlane_special_homology (q d n : ℕ) (hd : 0<d) (hn : n+d<q) :
    Nonempty ((freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of (OrientedPlane q d)))).homology n ≃ₗ[ℚ]
      (freeSimplicialComplex (monoidClassifying (specialMatrices d))).homology n) := by
  have : PathConnectedSpace (Frame q d) := frame_pathConnected q d (by omega)
  have h₁ := borelQuotient_homology_bijective (G := specialMatrices d) (planeProjectionMap q d)
    planeProjectionMap_smul (planeDifference q d)
    (fun x => Subtype.ext (plane_transition x.property).2) specialFrame_free (exists_plane_lift hd) n
  have h₂ := borelProjection_homology_bijective (G := specialMatrices d) (F := Frame q d) (q-d) n (by omega)
    (fun j hj => frame_homology_vanishing q d j (by omega))
  exact ⟨(LinearEquiv.ofBijective _ h₁).symm.trans (LinearEquiv.ofBijective _ h₂)⟩

theorem matrixBlockSum_det {d e : ℕ} (a : OrthogonalMatrices d) (b : OrthogonalMatrices e) :
    (matrixBlockSum d e (a,b)).val.det=a.val.det*b.val.det := by
  have h : (matrixBlockSum d e (a,b)).val=
      (Matrix.fromBlocks a.val 0 0 b.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
  rw [h,det_submatrix_equiv_self,det_fromBlocks_zero₁₂]

def specialStabilize (d : ℕ) : specialMatrices d →ₜ* specialMatrices (d+1) where
  toFun g := ⟨orthogonalStabilize d g.val,(mem_specialMatrices _).mpr (by
    change (matrixBlockSum d 1 (g.val,1)).val.det=1
    rw [matrixBlockSum_det,specialMatrices_det,one_mul]
    exact det_one)⟩
  map_one' := Subtype.ext (map_one (orthogonalStabilize d))
  map_mul' a b := Subtype.ext (map_mul (orthogonalStabilize d) a.val b.val)
  continuous_toFun := ((orthogonalStabilize d).continuous.comp continuous_subtype_val).subtype_mk _

theorem blockOne_last_column {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin (d+1)) :
    blockOne A i (Fin.last d)=(1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) i (Fin.last d) := by
  cases i using Fin.lastCases with
  | last => simp only [blockOne,of_apply,Fin.lastCases_last,Pi.single_eq_same,one_apply_eq]
  | cast i =>
    simp only [blockOne,of_apply,Fin.lastCases_castSucc,Fin.snoc_last,
      one_apply_ne (Fin.castSucc_lt_last i).ne]

theorem blockOne_castSucc {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    blockOne A i.castSucc j.castSucc=A i j := by
  simp only [blockOne,of_apply,Fin.lastCases_castSucc,Fin.snoc_castSucc]

theorem blockOne_last_castSucc {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    blockOne A (Fin.last d) j.castSucc=0 := by
  simp only [blockOne,of_apply,Fin.lastCases_last,Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne]

theorem specialStabilize_val {d : ℕ} (g : specialMatrices d) :
    (specialStabilize d g).val.val=blockOne g.val.val :=
  congrArg (fun a : LinearGroup (d+1) => a.val) (DFunLike.congr_fun (orthogonalToLinear_stabilize d) g.val)

theorem specialStabilize_injective (d : ℕ) : Function.Injective (specialStabilize d) := by
  intro x y e
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
  have h := congrArg (fun g : specialMatrices (d+1) => g.val.val i.castSucc j.castSucc) e
  change (specialStabilize d x).val.val i.castSucc j.castSucc=
    (specialStabilize d y).val.val i.castSucc j.castSucc at h
  rwa [specialStabilize_val,specialStabilize_val,blockOne_castSucc,blockOne_castSucc] at h

instance (priority := high) sphereFrameSMul (d : ℕ) : SMul (specialMatrices (d+1)) (Frame (d+1) 1) :=
  ⟨fun g v => ⟨g.val.val*v.val,by
    rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc g.val.valᵀ,orthogonal_transpose_mul,Matrix.one_mul,
      v.property]⟩⟩

instance (priority := high) sphereFrameAction (d : ℕ) : MulAction (specialMatrices (d+1)) (Frame (d+1) 1) where
  toSMul := sphereFrameSMul d
  one_smul v := Subtype.ext (Matrix.one_mul v.val)
  mul_smul g h v := Subtype.ext (Matrix.mul_assoc g.val.val h.val.val v.val)

instance sphereFrameAction_continuous (d : ℕ) : ContinuousSMul (specialMatrices (d+1)) (Frame (d+1) 1) := by
  refine ⟨Continuous.subtype_mk ?_ _⟩
  exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).matrix_mul
    (continuous_subtype_val.comp continuous_snd)

def lastFrame (d : ℕ) : Frame (d+1) 1 :=
  ⟨Matrix.of fun i _ => (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) i (Fin.last d),by
    ext a b
    rw [Subsingleton.elim a 0,Subsingleton.elim b 0]
    simp only [Matrix.mul_apply,transpose_apply,of_apply,one_apply,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]⟩

theorem mul_lastFrame {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (i : Fin (d+1)) (j : Fin 1) :
    (A*(lastFrame d).val) i j=A i (Fin.last d) := by
  change (A*(1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) i (Fin.last d)=A i (Fin.last d)
  rw [Matrix.mul_one]

theorem specialStabilize_mem_stabilizer (d : ℕ) (g : specialMatrices d) :
    specialStabilize d g∈MulAction.stabilizer (specialMatrices (d+1)) (lastFrame d) := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  change ((specialStabilize d g).val.val*(lastFrame d).val) i j=(lastFrame d).val i j
  rw [mul_lastFrame,specialStabilize_val,blockOne_last_column]
  rfl

theorem stabilizer_block {d : ℕ} (g : MulAction.stabilizer (specialMatrices (d+1)) (lastFrame d)) :
    ∃ a : specialMatrices d, a.val.val=g.val.val.val.submatrix Fin.castSucc Fin.castSucc ∧
      specialStabilize d a=g.val := by
  let G := g.val.val.val
  have hc (i : Fin (d+1)) : G i (Fin.last d)=(1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) i (Fin.last d) := by
    have h := congrFun (congrFun (congrArg Subtype.val g.property) i) 0
    change (G*(lastFrame d).val) i 0=(lastFrame d).val i 0 at h
    rwa [mul_lastFrame] at h
  have hr (j : Fin (d+1)) : G (Fin.last d) j=(1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (Fin.last d) j := by
    have h₁ : (Gᵀ*G) j (Fin.last d)=(1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) j (Fin.last d) := by
      rw [orthogonal_transpose_mul]
    have h₂ : (Gᵀ*G) j (Fin.last d)=G (Fin.last d) j := by
      simp only [Matrix.mul_apply,transpose_apply,hc,one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
    rw [←h₂,h₁,one_apply,one_apply]
    exact if_congr eq_comm rfl rfl
  let A : Matrix (Fin d) (Fin d) ℝ := G.submatrix Fin.castSucc Fin.castSucc
  have hGA : G=blockOne A := by
    ext i j
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rw [hc,blockOne_last_column]
      | cast j => rw [hr,blockOne_last_castSucc,one_apply_ne (Fin.castSucc_lt_last j).ne']
    | cast i =>
      cases j using Fin.lastCases with
      | last => rw [hc,blockOne_last_column]
      | cast j => rw [blockOne_castSucc]; rfl
  have hA : Aᵀ*A=1 := by
    ext a b
    have h₁ : (Gᵀ*G) a.castSucc b.castSucc=(1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) a.castSucc b.castSucc := by
      rw [orthogonal_transpose_mul]
    rw [Matrix.mul_apply,Fin.sum_univ_castSucc] at h₁
    simp only [transpose_apply,hr,one_apply_ne (Fin.castSucc_lt_last _).ne',mul_zero,add_zero] at h₁
    rw [Matrix.mul_apply]
    refine h₁.trans ?_
    simp only [one_apply,Fin.castSucc_inj]
  have hAm : A∈Matrix.orthogonalGroup (Fin d) ℝ := (mem_orthogonalGroup_iff' (Fin d) ℝ).mpr hA
  have hst : (orthogonalStabilize d ⟨A,hAm⟩).val=G :=
    (congrArg (fun a : LinearGroup (d+1) => a.val)
      (DFunLike.congr_fun (orthogonalToLinear_stabilize d) (⟨A,hAm⟩ : OrthogonalMatrices d))).trans hGA.symm
  have hdet : A.det=1 := by
    have h₁ : (matrixBlockSum d 1 ((⟨A,hAm⟩ : OrthogonalMatrices d),1)).val.det=G.det :=
      congrArg Matrix.det hst
    rw [matrixBlockSum_det,show (1 : OrthogonalMatrices 1).val=1 from rfl,det_one,mul_one] at h₁
    exact h₁.trans (specialMatrices_det g.val)
  exact ⟨⟨⟨A,hAm⟩,(mem_specialMatrices _).mpr hdet⟩,rfl,Subtype.ext (Subtype.ext hst)⟩

def specialToStabilizer (d : ℕ) :
    specialMatrices d →ₜ* MulAction.stabilizer (specialMatrices (d+1)) (lastFrame d) where
  toFun g := ⟨specialStabilize d g,specialStabilize_mem_stabilizer d g⟩
  map_one' := Subtype.ext (map_one (specialStabilize d))
  map_mul' a b := Subtype.ext (map_mul (specialStabilize d) a b)
  continuous_toFun := (specialStabilize d).continuous.subtype_mk _

def stabilizerToSpecial (d : ℕ) :
    MulAction.stabilizer (specialMatrices (d+1)) (lastFrame d) →ₜ* specialMatrices d where
  toFun g := (stabilizer_block g).choose
  map_one' := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [(stabilizer_block (1 : MulAction.stabilizer (specialMatrices (d+1)) (lastFrame d))).choose_spec.1]
    exact submatrix_one _ (Fin.castSucc_injective d)
  map_mul' a b := by
    have h (g : MulAction.stabilizer (specialMatrices (d+1)) (lastFrame d)) :=
      (stabilizer_block g).choose_spec.2
    refine specialStabilize_injective d ?_
    rw [map_mul,h,h,h]
    rfl
  continuous_toFun := by
    have h : Continuous fun g : MulAction.stabilizer (specialMatrices (d+1)) (lastFrame d) =>
        g.val.val.val.submatrix Fin.castSucc Fin.castSucc :=
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).matrix_submatrix _ _
    have h' : (fun g : MulAction.stabilizer (specialMatrices (d+1)) (lastFrame d) =>
        (stabilizer_block g).choose.val.val)=fun g => g.val.val.val.submatrix Fin.castSucc Fin.castSucc :=
      funext fun g => (stabilizer_block g).choose_spec.1
    rw [←h'] at h
    exact (h.subtype_mk _).subtype_mk _

theorem stabilizerToSpecial_left (d : ℕ) :
    (stabilizerToSpecial d).comp (specialToStabilizer d)=ContinuousMonoidHom.id (specialMatrices d) := by
  apply ContinuousMonoidHom.ext
  intro a
  exact specialStabilize_injective d (stabilizer_block (specialToStabilizer d a)).choose_spec.2

theorem stabilizerToSpecial_right (d : ℕ) :
    (specialToStabilizer d).comp (stabilizerToSpecial d)=
      ContinuousMonoidHom.id (MulAction.stabilizer (specialMatrices (d+1)) (lastFrame d)) := by
  apply ContinuousMonoidHom.ext
  intro g
  exact Subtype.ext (stabilizer_block g).choose_spec.2

theorem exists_special_column {d : ℕ} (hd : 0<d) (v : Frame (d+1) 1) :
    ∃ g : specialMatrices (d+1), g • lastFrame d=v := by
  classical
  let w : EuclideanSpace ℝ (Fin (d+1)) := WithLp.toLp 2 fun i => v.val i 0
  have hw : ‖w‖=1 := by
    have h₁ := congrFun (congrFun v.property 0) 0
    simp only [Matrix.mul_apply,transpose_apply,one_apply_eq] at h₁
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_eq_one.mpr (Eq.trans ?_ h₁)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs,sq_abs,sq]
  let s : Set (Fin (d+1)) := {Fin.last d}
  have ho : Orthonormal ℝ (s.domRestrict fun _ : Fin (d+1) => w) := by
    refine ⟨fun _ => hw,fun a b h => ?_⟩
    exact absurd (Subsingleton.elim a b) h
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (ι := Fin (d+1))
    (by rw [finrank_euclideanSpace,Fintype.card_fin])
  let A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := Matrix.of fun i j => b j i
  have hA : Aᵀ*A=1 := by
    ext a c
    have h₁ := b.inner_eq_ite a c
    rw [PiLp.inner_apply] at h₁
    rw [Matrix.mul_apply,one_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h₁
    change b a i*b c i=inner ℝ (b a i) (b c i)
    rw [Real.inner_apply]
  have hAl (i : Fin (d+1)) : A i (Fin.last d)=v.val i 0 := by
    change b (Fin.last d) i=v.val i 0
    rw [hb (Fin.last d) rfl]
  let i₀ : Fin (d+1) := Fin.castSucc ⟨0,hd⟩
  have hdet : A.det*A.det=1 := by
    have h₁ := congrArg Matrix.det hA
    rwa [det_mul,det_transpose,det_one] at h₁
  let D : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := Matrix.diagonal (Function.update (fun _ => 1) i₀ A.det)
  have hDD : D*D=1 := by
    rw [diagonal_mul_diagonal,←diagonal_one]
    refine congrArg _ (funext fun i => ?_)
    by_cases h : i=i₀
    · rw [h,Function.update_self,hdet]
    · rw [Function.update_of_ne h,mul_one]
  have hDd : D.det=A.det := by
    rw [det_diagonal,Finset.prod_update_of_mem (Finset.mem_univ _),Finset.prod_const_one,mul_one]
  have hB : (A*D)ᵀ*(A*D)=1 := by
    rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Aᵀ,hA,Matrix.one_mul,
      show Dᵀ=D from diagonal_transpose _,hDD]
  have hBd : (A*D).det=1 := by rw [det_mul,hDd,hdet]
  refine ⟨⟨⟨A*D,(mem_orthogonalGroup_iff' (Fin (d+1)) ℝ).mpr hB⟩,(mem_specialMatrices _).mpr hBd⟩,
    Subtype.ext (Matrix.ext fun i j => ?_)⟩
  change (A*D*(lastFrame d).val) i j=v.val i j
  rw [mul_lastFrame,Subsingleton.elim j 0,←hAl]
  change (A*Matrix.diagonal (Function.update (fun _ => 1) i₀ A.det)) i (Fin.last d)=A i (Fin.last d)
  rw [mul_diagonal,Function.update_of_ne (Fin.castSucc_lt_last _).ne',mul_one]

def firstColumns {d : ℕ} (g : specialMatrices (d+1)) : Frame (d+1) d :=
  ⟨g.val.val.submatrix id Fin.castSucc,by
    ext a b
    have h₁ : (g.val.valᵀ*g.val.val) a.castSucc b.castSucc=
        (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) a.castSucc b.castSucc := by
      rw [orthogonal_transpose_mul]
    refine h₁.trans ?_
    simp only [one_apply,Fin.castSucc_inj]⟩

theorem mul_blockOne_firstColumns {d : ℕ} (G : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (G*blockOne A).submatrix id Fin.castSucc=G.submatrix id Fin.castSucc*A := by
  ext i j
  rw [submatrix_apply,Matrix.mul_apply,Fin.sum_univ_castSucc,blockOne_last_castSucc,mul_zero,add_zero,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [blockOne_castSucc]; rfl

theorem exists_complement_plane {d : ℕ} (hd : 0<d) :
    ∃ χ : C(Frame (d+1) 1,OrientedPlane (d+1) d), ∀ g : specialMatrices (d+1),
      χ (g • lastFrame d)=planeProjectionMap (d+1) d (firstColumns g) := by
  let Φ : C(specialMatrices (d+1),Frame (d+1) 1) :=
    ⟨fun g => g • lastFrame d,continuous_id.smul continuous_const⟩
  have hs : Function.Surjective Φ := exists_special_column hd
  have : CompactSpace (specialMatrices (d+1)) := by
    have : CompactSpace (OrthogonalMatrices (d+1)) := by
      let f : C(Frame (d+1) (d+1),OrthogonalMatrices (d+1)) :=
        ⟨fun A => ⟨A.val,(mem_orthogonalGroup_iff' (Fin (d+1)) ℝ).mpr A.property⟩,
          continuous_subtype_val.subtype_mk _⟩
      have hf : Function.Surjective f := fun a => ⟨⟨a.val,orthogonal_transpose_mul a⟩,rfl⟩
      exact hf.compactSpace f.continuous
    refine isCompact_iff_compactSpace.mp (IsClosed.isCompact ?_)
    exact isClosed_eq (show Continuous fun a : OrthogonalMatrices (d+1) => a.val.det from
      continuous_subtype_val.matrix_det) continuous_const
  have hq : Topology.IsQuotientMap Φ := Φ.continuous.isClosedMap.isQuotientMap Φ.continuous hs
  let χ₀ : C(specialMatrices (d+1),OrientedPlane (d+1) d) :=
    (planeProjectionMap (d+1) d).comp ⟨firstColumns,by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_subtype_val.comp continuous_subtype_val).matrix_submatrix _ _⟩
  have hfac : Function.FactorsThrough χ₀ Φ := by
    intro g g' h
    have hst : g⁻¹*g'∈MulAction.stabilizer (specialMatrices (d+1)) (lastFrame d) := by
      change (g⁻¹*g') • lastFrame d=lastFrame d
      rw [mul_smul]
      change g⁻¹ • Φ g'=lastFrame d
      rw [←h]
      exact inv_smul_smul g _
    obtain ⟨a,_,ha⟩ := stabilizer_block ⟨g⁻¹*g',hst⟩
    have hg' : g'=g*specialStabilize d a := by rw [ha,mul_inv_cancel_left]
    have h₁ : (firstColumns g').val=(firstColumns g).val*a.val.val := by
      change g'.val.val.submatrix id Fin.castSucc=g.val.val.submatrix id Fin.castSucc*a.val.val
      rw [hg']
      change (g.val.val*(specialStabilize d a).val.val).submatrix id Fin.castSucc=_
      rw [specialStabilize_val,mul_blockOne_firstColumns]
    have h₂ : firstColumns g ≈ firstColumns g' := ⟨a.val.val,specialMatrices_mem_special a,h₁⟩
    exact Quotient.sound (s := frameSetoid (d+1) d) h₂
  refine ⟨hq.lift χ₀ hfac,fun g => ?_⟩
  exact DFunLike.congr_fun (hq.lift_comp χ₀ hfac) g

theorem exists_column_lift {d : ℕ} (hd : 0<d) (k : ℕ) (T : C(SimplexWeight ⦋k⦌,Frame (d+1) 1)) :
    ∃ a : C(SimplexWeight ⦋k⦌,specialMatrices (d+1)), ∀ t, a t • lastFrame d=T t := by
  obtain ⟨χ,hχ⟩ := exists_complement_plane hd
  obtain ⟨A,hA⟩ := exists_plane_lift hd k (χ.comp T)
  let B (t : SimplexWeight ⦋k⦌) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
    Matrix.of fun i => Fin.snoc ((A t).val i) ((T t).val i 0)
  have hB (t) : ∃ g : specialMatrices (d+1), g.val.val=B t ∧ g • lastFrame d=T t := by
    obtain ⟨g,hg⟩ := exists_special_column hd (T t)
    have h₁ : planeProjectionMap (d+1) d (firstColumns g)=planeProjectionMap (d+1) d (A t) := by
      rw [←hχ,hg]
      exact (DFunLike.congr_fun hA t).symm
    obtain ⟨h,hh,e⟩ := Quotient.exact (s := frameSetoid (d+1) d) h₁
    have hh' := mem_specialOrthogonalGroup_iff.mp hh
    let a : specialMatrices d := ⟨⟨h,hh'.1⟩,(mem_specialMatrices _).mpr hh'.2⟩
    have hlast : (g*specialStabilize d a) • lastFrame d=T t := by
      rw [mul_smul]
      have h₂ : specialStabilize d a • lastFrame d=lastFrame d := specialStabilize_mem_stabilizer d a
      rw [h₂,hg]
    refine ⟨g*specialStabilize d a,?_,hlast⟩
    ext i j
    cases j using Fin.lastCases with
    | last =>
      have h₂ := congrFun (congrFun (congrArg Subtype.val hlast) i) 0
      change ((g*specialStabilize d a).val.val*(lastFrame d).val) i 0=(T t).val i 0 at h₂
      rw [mul_lastFrame] at h₂
      simpa only [B,of_apply,Fin.snoc_last] using h₂
    | cast j =>
      have h₂ : (g*specialStabilize d a).val.val.submatrix id Fin.castSucc=(A t).val := by
        change (g.val.val*(specialStabilize d a).val.val).submatrix id Fin.castSucc=_
        rw [specialStabilize_val,mul_blockOne_firstColumns,e]
        rfl
      have h₃ := congrFun (congrFun h₂ i) j
      simp only [B,of_apply,Fin.snoc_castSucc]
      exact h₃
  choose g hg hgT using hB
  have hBc : Continuous B := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    cases j using Fin.lastCases with
    | last =>
      simp only [B,of_apply,Fin.snoc_last]
      have h : Continuous fun t => (T t).val := continuous_subtype_val.comp (map_continuous T)
      exact (continuous_apply 0).comp ((continuous_apply i).comp h)
    | cast j =>
      simp only [B,of_apply,Fin.snoc_castSucc]
      have h : Continuous fun t => (A t).val := continuous_subtype_val.comp (map_continuous A)
      exact (continuous_apply j).comp ((continuous_apply i).comp h)
  have hgc : Continuous g := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr
      (Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_)
    exact hBc.congr fun t => (hg t).symm
  exact ⟨⟨g,hgc⟩,hgT⟩

theorem monoidClassifying_bijective_of_inverse {A B : Type} [TopologicalSpace A] [Monoid A] [ContinuousMul A]
    [TopologicalSpace B] [Monoid B] [ContinuousMul B] (f : A →ₜ* B) (g : B →ₜ* A)
    (h₁ : g.comp f=ContinuousMonoidHom.id A) (h₂ : f.comp g=ContinuousMonoidHom.id B) (n : ℕ) :
    Function.Bijective (freeHomologyMap (monoidClassifyingMap f) n) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨freeHomologyMap (monoidClassifyingMap g) n,fun x => ?_,fun x => ?_⟩
  · rw [←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp,h₁,monoidClassifyingMap_id,freeHomologyMap_id_apply]
  · rw [←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp,h₂,monoidClassifyingMap_id,freeHomologyMap_id_apply]

theorem monoidClassifying_bijective_of_stabilizer {G F A : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [TopologicalSpace A] [Monoid A]
    [ContinuousMul A] (p₀ : F) (φ : A →ₜ* MulAction.stabilizer G p₀) (φ' : MulAction.stabilizer G p₀ →ₜ* A)
    (h₁ : φ'.comp φ=ContinuousMonoidHom.id A) (h₂ : φ.comp φ'=ContinuousMonoidHom.id (MulAction.stabilizer G p₀))
    (ψ : A →ₜ* G) (hψ : (stabilizerInclusion (G := G) p₀).comp φ=ψ)
    (hlift : ∀ (k : ℕ) (T : C(SimplexWeight ⦋k⦌,F)), ∃ a : C(SimplexWeight ⦋k⦌,G), ∀ t, a t • p₀=T t)
    (n : ℕ) (hp : Function.Bijective (freeHomologyMap (borelProjection G F) n)) :
    Function.Bijective (freeHomologyMap (monoidClassifyingMap ψ) n) := by
  have he : (monoidClassifyingMap φ ≫ borelStabilizerMap (G := G) p₀) ≫ borelProjection G F=
      monoidClassifyingMap ψ := by
    rw [Category.assoc,borelStabilizerMap_projection,←monoidClassifyingMap_comp,hψ]
  have h : ⇑(freeHomologyMap (monoidClassifyingMap ψ) n)=
      freeHomologyMap (borelProjection G F) n ∘ freeHomologyMap (borelStabilizerMap (G := G) p₀) n ∘
        freeHomologyMap (monoidClassifyingMap φ) n := by
    funext x
    rw [←he,freeHomologyMap_comp_apply,freeHomologyMap_comp_apply]
    rfl
  rw [h]
  exact hp.comp ((borelStabilizerMap_homology_bijective (G := G) p₀ hlift n).comp
    (monoidClassifying_bijective_of_inverse φ φ' h₁ h₂ n))

theorem sphereProjection_homology_bijective (d n : ℕ) (hn : n<d) :
    Function.Bijective (freeHomologyMap (borelProjection (specialMatrices (d+1)) (Frame (d+1) 1)) n) := by
  have : PathConnectedSpace (Frame (d+1) 1) := frame_pathConnected (d+1) 1 (by omega)
  exact borelProjection_homology_bijective (G := specialMatrices (d+1)) (F := Frame (d+1) 1) d n hn
    (fun j hj => frame_homology_vanishing (d+1) 1 j (by omega))

theorem stabilizerInclusion_specialToStabilizer (d : ℕ) :
    (stabilizerInclusion (G := specialMatrices (d+1)) (lastFrame d)).comp (specialToStabilizer d)=
      specialStabilize d :=
  ContinuousMonoidHom.ext fun _ => rfl

theorem specialStabilize_homology_bijective (d n : ℕ) (hn : n<d) :
    Function.Bijective (freeHomologyMap (monoidClassifyingMap (specialStabilize d)) n) :=
  monoidClassifying_bijective_of_stabilizer (G := specialMatrices (d+1)) (F := Frame (d+1) 1) (lastFrame d)
    (specialToStabilizer d) (stabilizerToSpecial d) (stabilizerToSpecial_left d) (stabilizerToSpecial_right d)
    (specialStabilize d) (stabilizerInclusion_specialToStabilizer d) (exists_column_lift (by omega)) n
    (sphereProjection_homology_bijective d n hn)

end Novikov.PontryaginDef
