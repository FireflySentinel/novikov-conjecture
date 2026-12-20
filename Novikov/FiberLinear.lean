module

public import Novikov.FiberModel
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section

noncomputable section

open Set Function Matrix Module Metric InnerProductSpace
open OAI.Topology.SingularHomology
open scoped unitInterval RealInnerProductSpace

namespace Novikov

theorem continuous_gramSchmidt_family {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (v : X → Fin k → E) (hv : ∀ i, Continuous fun x => v x i)
    (hi : ∀ x, LinearIndependent ℝ (v x)) (i : Fin k) :
    Continuous fun x => gramSchmidt ℝ (v x) i := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have e : (fun x => gramSchmidt ℝ (v x) i) = fun x => v x i - ∑ j ∈ Finset.Iio i,
        (⟪gramSchmidt ℝ (v x) j,v x i⟫ / (‖gramSchmidt ℝ (v x) j‖ : ℝ)^2) •
          gramSchmidt ℝ (v x) j := by
      funext x
      rw [gramSchmidt_def]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [Submodule.starProjection_singleton]
      rfl
    rw [e]
    refine (hv i).sub (continuous_finsetSum _ fun j hj => ?_)
    have hj' := ih j (Finset.mem_Iio.mp hj)
    exact ((hj'.inner (hv i)).div (hj'.norm.pow 2) fun x =>
      pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j (hi x)))).smul hj'

theorem continuous_gramSchmidtNormed_family {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} (v : X → Fin k → E)
    (hv : ∀ i, Continuous fun x => v x i) (hi : ∀ x, LinearIndependent ℝ (v x)) (i : Fin k) :
    Continuous fun x => gramSchmidtNormed ℝ (v x) i := by
  have h := continuous_gramSchmidt_family v hv hi i
  have e : (fun x => gramSchmidtNormed ℝ (v x) i) = fun x =>
      (‖gramSchmidt ℝ (v x) i‖ : ℝ)⁻¹ • gramSchmidt ℝ (v x) i := by
    funext x
    rfl
  rw [e]
  exact (h.norm.inv₀ fun x => norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (hi x))).smul h

variable {q k : ℕ}

def matrixColumns (M : Matrix (Fin q) (Fin k) ℝ) (i : Fin k) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun a => M a i

def columnsMatrix (v : Fin k → EuclideanSpace ℝ (Fin q)) : Matrix (Fin q) (Fin k) ℝ :=
  Matrix.of fun a i => v i a

theorem columnsMatrix_frame {v : Fin k → EuclideanSpace ℝ (Fin q)} (hv : Orthonormal ℝ v) :
    (columnsMatrix v).transpose * columnsMatrix v = 1 := by
  ext i j
  have h := orthonormal_iff_ite.mp hv i j
  rw [PiLp.inner_apply] at h
  rw [Matrix.mul_apply,Matrix.one_apply,← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  change v i a * v j a = v j a * v i a
  exact mul_comm _ _

theorem matrixColumns_orthonormal {M : Matrix (Fin q) (Fin k) ℝ} (hM : M.transpose * M = 1) :
    Orthonormal ℝ (matrixColumns M) := by
  refine orthonormal_iff_ite.mpr fun i j => ?_
  have h := congrFun (congrFun hM i) j
  rw [Matrix.mul_apply,Matrix.one_apply] at h
  rw [PiLp.inner_apply,← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact mul_comm (M a j) (M a i)

def orthonormalize (M : Matrix (Fin q) (Fin k) ℝ) (hM : LinearIndependent ℝ (matrixColumns M)) :
    Frame q k :=
  ⟨columnsMatrix (gramSchmidtNormed ℝ (matrixColumns M)),
    columnsMatrix_frame (gramSchmidtNormed_orthonormal hM)⟩

theorem continuous_orthonormalize {X : Type*} [TopologicalSpace X]
    (M : X → Matrix (Fin q) (Fin k) ℝ) (hc : Continuous M)
    (hi : ∀ x, LinearIndependent ℝ (matrixColumns (M x))) :
    Continuous fun x => orthonormalize (M x) (hi x) := by
  refine Continuous.subtype_mk (continuous_pi fun a => continuous_pi fun i => ?_) _
  have h := continuous_gramSchmidtNormed_family (fun x => matrixColumns (M x))
    (fun i => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
      (continuous_apply i).comp ((continuous_apply a).comp hc))) hi i
  exact (PiLp.continuous_apply 2 _ a).comp h

theorem orthonormalize_frame (A : Frame q k)
    (h : LinearIndependent ℝ (matrixColumns A.1)) : orthonormalize A.1 h = A := by
  have ho := matrixColumns_orthonormal A.2
  have e : gramSchmidtNormed ℝ (matrixColumns A.1) = matrixColumns A.1 := by
    funext i
    rw [gramSchmidtNormed,gramSchmidt_of_orthogonal ℝ ho.2,ho.1 i,RCLike.ofReal_one,inv_one,
      one_smul]
  refine Subtype.ext ?_
  change columnsMatrix (gramSchmidtNormed ℝ (matrixColumns A.1)) = A.1
  rw [e]
  rfl

theorem linearIndependent_matrixColumns_mul {M : Matrix (Fin q) (Fin k) ℝ}
    (hM : M.transpose * M = 1) {g : Matrix (Fin q) (Fin q) ℝ} (hg : g.det ≠ 0) :
    LinearIndependent ℝ (matrixColumns (g * M)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h : (g * M) *ᵥ c = 0 := by
    funext a
    have e := congrArg (fun v : EuclideanSpace ℝ (Fin q) => v a) hc
    change (∑ i, c i • matrixColumns (g * M) i : EuclideanSpace ℝ (Fin q)) a = 0 at e
    rw [WithLp.ofLp_sum,Finset.sum_apply] at e
    refine Eq.trans ?_ e
    change ∑ i, (g * M) a i * c i = ∑ i, c i * (g * M) a i
    exact Finset.sum_congr rfl fun i _ => mul_comm ((g * M) a i) (c i)
  have h2 : M *ᵥ c = 0 := by
    rw [← Matrix.mulVec_mulVec] at h
    exact eq_zero_of_mulVec_eq_zero hg h
  have h3 := congrArg (fun v => M.transpose *ᵥ v) h2
  rw [Matrix.mulVec_mulVec,hM,one_mulVec,mulVec_zero] at h3
  exact congrFun h3

theorem exists_orthogonal_extension (hkq : k ≤ q) (A : Frame q k) :
    ∃ U : Matrix (Fin q) (Fin q) ℝ, U.transpose * U = 1 ∧
      ∀ a (i : Fin k), U a (Fin.castLE hkq i) = A.1 a i := by
  let s : Set (Fin q) := range (Fin.castLE hkq)
  let v : Fin q → EuclideanSpace ℝ (Fin q) := fun j =>
    if h : j.val < k then matrixColumns A.1 ⟨j.val,h⟩ else 0
  have hv (i : Fin k) : v (Fin.castLE hkq i) = matrixColumns A.1 i :=
    dite_eq_left (show (Fin.castLE hkq i).val < k from i.2)
  have ho : Orthonormal ℝ (s.domRestrict v) := by
    have hA := matrixColumns_orthonormal A.2
    refine orthonormal_iff_ite.mpr ?_
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    change ⟪v (Fin.castLE hkq i),v (Fin.castLE hkq j)⟫ = _
    rw [hv,hv,orthonormal_iff_ite.mp hA i j]
    refine if_congr ⟨fun h => by subst h; rfl,fun h => ?_⟩ rfl rfl
    exact Fin.castLE_injective hkq (Subtype.ext_iff.mp h)
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨columnsMatrix b,columnsMatrix_frame b.orthonormal,fun a i => ?_⟩
  change b (Fin.castLE hkq i) a = A.1 a i
  rw [hb _ ⟨i,rfl⟩,hv]
  rfl

theorem joined_frame (hkq : k < q) (A B : Frame q k) : Joined A B := by
  obtain ⟨U,hU,hUA⟩ := exists_orthogonal_extension hkq.le A
  obtain ⟨V,hV,hVB⟩ := exists_orthogonal_extension hkq.le B
  have hdet (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.transpose * W = 1) : W.det * W.det = 1 := by
    have h := congrArg Matrix.det hW
    rwa [det_mul,det_transpose,det_one] at h
  have hex : ∃ W : Matrix (Fin q) (Fin q) ℝ, W.transpose * W = 1 ∧
      (∀ a (i : Fin k), W a (Fin.castLE hkq.le i) = B.1 a i) ∧ W.det = U.det := by
    have hu := mul_self_eq_one_iff.mp (hdet U hU)
    have hv := mul_self_eq_one_iff.mp (hdet V hV)
    by_cases h : V.det = U.det
    · exact ⟨V,hV,hVB,h⟩
    let j : Fin q := ⟨k,hkq⟩
    let d : Fin q → ℝ := update 1 j (-1)
    have hd : diagonal d * diagonal d = 1 := by
      rw [diagonal_mul_diagonal,← diagonal_one]
      refine congrArg diagonal (funext fun i => ?_)
      by_cases hi : i = j
      · simp [d,hi]
      · simp [d,hi]
    refine ⟨V * diagonal d,?_,fun a i => ?_,?_⟩
    · rw [transpose_mul,diagonal_transpose,Matrix.mul_assoc,← Matrix.mul_assoc V.transpose,hV,
        Matrix.one_mul,hd]
    · have hij : Fin.castLE hkq.le i ≠ j := fun e =>
        i.2.ne (congrArg Fin.val e)
      rw [mul_diagonal,← hVB]
      simp [d,hij]
    · have e : (diagonal d).det = -1 := by
        rw [det_diagonal,Finset.prod_update_of_mem (Finset.mem_univ j)]
        simp
      rw [det_mul,e]
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all
  obtain ⟨W,hW,hWB,hWd⟩ := hex
  let g := W * U.transpose
  have hg : 0 < g.det := by
    change 0 < (W * U.transpose).det
    rw [det_mul,det_transpose,hWd,hdet U hU]
    exact one_pos
  have hgA : g * A.1 = B.1 := by
    have hA : A.1 = U.submatrix id (Fin.castLE hkq.le) := by
      ext a i
      exact (hUA a i).symm
    have hB : B.1 = W.submatrix id (Fin.castLE hkq.le) := by
      ext a i
      exact (hWB a i).symm
    have h : g * U = W := by
      change W * U.transpose * U = W
      rw [Matrix.mul_assoc,hU,Matrix.mul_one]
    rw [hA,hB,← h]
    rfl
  obtain ⟨p,hp⟩ := joinedIn_one_of_det_pos g hg
  have hi (t : I) : LinearIndependent ℝ (matrixColumns (p t * A.1)) :=
    linearIndependent_matrixColumns_mul A.2 (hp t)
  refine ⟨⟨⟨fun t => orthonormalize (p t * A.1) (hi t),
    continuous_orthonormalize _ (p.continuous.matrix_mul continuous_const) hi⟩,?_,?_⟩⟩
  · have e : p 0 * A.1 = A.1 := by rw [p.source,Matrix.one_mul]
    change orthonormalize (p 0 * A.1) (hi 0) = A
    simp only [e]
    exact orthonormalize_frame A _
  · have e : p 1 * A.1 = B.1 := by rw [p.target,hgA]
    change orthonormalize (p 1 * A.1) (hi 1) = B
    simp only [e]
    exact orthonormalize_frame B _

theorem exists_frame_lift {M : Type*} [TopologicalSpace M] (γ : C(M, OrientedPlane q k)) (x : M) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ A : C(V, Frame q k), ∀ y : V,
      Quotient.mk (frameSetoid q k) (A y) = γ y.1 := by
  obtain ⟨A₀,hA₀⟩ := Quotient.exists_rep (γ x)
  let N : M → Matrix (Fin q) (Fin k) ℝ := fun y =>
    (LinearMap.toMatrix' ((EuclideanSpace.equiv (Fin q) ℝ).toLinearMap ∘ₗ
      ((γ y).projection).toLinearMap ∘ₗ
      (EuclideanSpace.equiv (Fin q) ℝ).symm.toLinearMap)) * A₀.1
  have hproj : Continuous fun y => (γ y).projection := by
    have h : Continuous (OrientedPlane.projection : OrientedPlane q k → _) := by
      refine (isOpenQuotientMap_orientedPlane.isQuotientMap.continuous_iff).mpr ?_
      exact continuous_frameProjection.comp continuous_subtype_val
    exact h.comp γ.continuous
  have hNc : Continuous N := by
    refine Continuous.matrix_mul (continuous_pi fun a => continuous_pi fun b => ?_)
      continuous_const
    have e : (fun y => LinearMap.toMatrix' ((EuclideanSpace.equiv (Fin q) ℝ).toLinearMap ∘ₗ
        ((γ y).projection).toLinearMap ∘ₗ
        (EuclideanSpace.equiv (Fin q) ℝ).symm.toLinearMap) a b) = fun y =>
        (γ y).projection (WithLp.toLp 2 (Pi.single b 1)) a := by
      funext y
      have h := congrFun (LinearMap.toMatrix'_mulVec ((EuclideanSpace.equiv (Fin q) ℝ).toLinearMap ∘ₗ
        ((γ y).projection).toLinearMap ∘ₗ (EuclideanSpace.equiv (Fin q) ℝ).symm.toLinearMap)
        (Pi.single b 1)) a
      rw [mulVec_single_one] at h
      exact h
    rw [e]
    exact (PiLp.continuous_apply 2 _ a).comp (hproj.clm_apply continuous_const)
  have hNx : N x = A₀.1 := by
    have hp : (γ x).projection = frameProjection A₀.1 := by
      rw [← hA₀]
      rfl
    ext a i
    have e : frameProjection A₀.1 (matrixColumns A₀.1 i) = matrixColumns A₀.1 i := by
      have h : matrixColumns A₀.1 i = frameMap A₀.1 (EuclideanSpace.single i 1) := by
        ext b
        change A₀.1 b i = (A₀.1 *ᵥ Pi.single i 1) b
        rw [mulVec_single_one]
        rfl
      rw [h]
      change frameMap A₀.1 (frameMap A₀.1.transpose (frameMap A₀.1 _)) = _
      rw [frameProjection_transpose A₀.2]
    have h : N x a i = (γ x).projection (matrixColumns A₀.1 i) a :=
      congrFun (LinearMap.toMatrix'_mulVec ((EuclideanSpace.equiv (Fin q) ℝ).toLinearMap ∘ₗ
        ((γ x).projection).toLinearMap ∘ₗ (EuclideanSpace.equiv (Fin q) ℝ).symm.toLinearMap)
        fun b => A₀.1 b i) a
    rw [h,hp,e]
    rfl
  let U : Set M := {y | LinearIndependent ℝ (matrixColumns (N y))}
  have hcol : Continuous fun y => matrixColumns (N y) := continuous_pi fun i =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
      (continuous_apply i).comp ((continuous_apply a).comp hNc))
  have hU : IsOpen U := isOpen_setOfPred_linearIndependent.preimage hcol
  have hxU : x ∈ U := by
    change LinearIndependent ℝ (matrixColumns (N x))
    rw [hNx]
    exact (matrixColumns_orthonormal A₀.2).linearIndependent
  let G : C(U, Frame q k) := ⟨fun y => orthonormalize (N y.1) y.2,
    continuous_orthonormalize _ (hNc.comp continuous_subtype_val) fun y => y.2⟩
  let S : Set (Frame q k × Frame q k) := {p | 0 < (p.1.1.transpose * p.2.1).det}
  have hS : IsOpen S := isOpen_lt continuous_const (Continuous.matrix_det
    (((continuous_subtype_val.comp continuous_fst).matrix_transpose).matrix_mul
      (continuous_subtype_val.comp continuous_snd)))
  have h11 : (A₀,A₀) ∈ S := by
    change 0 < (A₀.1.transpose * A₀.1).det
    rw [A₀.2,det_one]
    exact one_pos
  obtain ⟨S1,S2,hS1,hS2,h1,h2,hsub⟩ := isOpen_prod_iff.mp hS A₀ A₀ h11
  have hW : IsOpen (γ ⁻¹' (Quotient.mk (frameSetoid q k) '' S1)) :=
    (isOpenQuotientMap_orientedPlane.isOpenMap _ hS1).preimage γ.continuous
  have hG2 : IsOpen (G ⁻¹' S2) := hS2.preimage G.continuous
  obtain ⟨O,hO,hOG⟩ := isOpen_induced_iff.mp hG2
  let V : Set M := (U ∩ O) ∩ γ ⁻¹' (Quotient.mk (frameSetoid q k) '' S1)
  have hVU : V ⊆ U := fun _ h => h.1.1
  have hxG : (⟨x,hxU⟩ : U) ∈ G ⁻¹' S2 := by
    have e : G ⟨x,hxU⟩ = A₀ := by
      change orthonormalize (N x) hxU = A₀
      have h : LinearIndependent ℝ (matrixColumns A₀.1) :=
        (matrixColumns_orthonormal A₀.2).linearIndependent
      simp only [hNx]
      exact orthonormalize_frame A₀ h
    change G ⟨x,hxU⟩ ∈ S2
    rw [e]
    exact h2
  refine ⟨V,(hU.inter hO).inter hW,⟨⟨hxU,?_⟩,A₀,h1,hA₀⟩,
    G.comp ⟨inclusion hVU,continuous_inclusion hVU⟩,fun y => ?_⟩
  · rw [← hOG] at hxG
    exact hxG
  obtain ⟨B,hB,hBγ⟩ := y.2.2
  have hy2 : G ⟨y.1,hVU y.2⟩ ∈ S2 := by
    have h : (⟨y.1,hVU y.2⟩ : U) ∈ G ⁻¹' S2 := by
      rw [← hOG]
      exact y.2.1.2
    exact h
  have hpos : 0 < (B.1.transpose * (G ⟨y.1,hVU y.2⟩).1).det :=
    hsub (show (B,G ⟨y.1,hVU y.2⟩) ∈ S1 ×ˢ S2 from ⟨hB,hy2⟩)
  change Quotient.mk _ (G ⟨y.1,hVU y.2⟩) = γ y.1
  rw [← hBγ]
  refine (Quotient.sound ?_).symm
  set C := G ⟨y.1,hVU y.2⟩ with hC
  have hPB : (γ y.1).projection = frameProjection B.1 := by
    rw [← hBγ]
    rfl
  have hfix (i : Fin k) : frameProjection B.1 (matrixColumns (N y.1) i) = matrixColumns (N y.1) i := by
    have h : matrixColumns (N y.1) i = (γ y.1).projection (matrixColumns A₀.1 i) := by
      ext a
      exact congrFun (LinearMap.toMatrix'_mulVec ((EuclideanSpace.equiv (Fin q) ℝ).toLinearMap ∘ₗ
        ((γ y.1).projection).toLinearMap ∘ₗ (EuclideanSpace.equiv (Fin q) ℝ).symm.toLinearMap)
        fun b => A₀.1 b i) a
    rw [h,hPB]
    change frameMap B.1 (frameMap B.1.transpose (frameMap B.1
      (frameMap B.1.transpose (matrixColumns A₀.1 i)))) = _
    rw [frameProjection_transpose B.2]
    rfl
  have hCfix (i : Fin k) : frameProjection B.1 (matrixColumns C.1 i) = matrixColumns C.1 i := by
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin q)) :=
      LinearMap.ker ((frameProjection B.1).toLinearMap - LinearMap.id)
    have hmem (v : EuclideanSpace ℝ (Fin q)) : v ∈ W ↔ frameProjection B.1 v = v := by
      change frameProjection B.1 v - v = 0 ↔ _
      exact sub_eq_zero
    have hsp : Submodule.span ℝ (range (matrixColumns (N y.1))) ≤ W :=
      Submodule.span_le.mpr (by
        rintro _ ⟨j,rfl⟩
        exact (hmem _).mpr (hfix j))
    refine (hmem _).mp (hsp ?_)
    have e : matrixColumns C.1 i = gramSchmidtNormed ℝ (matrixColumns (N y.1)) i := rfl
    rw [e,← span_gramSchmidt ℝ (matrixColumns (N y.1)),← span_gramSchmidtNormed_range]
    exact Submodule.subset_span ⟨i,rfl⟩
  have hBC : B.1 * (B.1.transpose * C.1) = C.1 := by
    ext a i
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin q) => v a) (hCfix i)
    change (B.1 *ᵥ (B.1.transpose *ᵥ fun b => C.1 b i)) a = C.1 a i at h
    rw [Matrix.mulVec_mulVec] at h
    rw [← Matrix.mul_assoc]
    exact h
  have horth : (B.1.transpose * C.1).transpose * (B.1.transpose * C.1) = 1 := by
    calc (B.1.transpose * C.1).transpose * (B.1.transpose * C.1)
        = C.1.transpose * (B.1 * (B.1.transpose * C.1)) := by
          rw [transpose_mul,transpose_transpose,Matrix.mul_assoc]
      _ = 1 := by rw [hBC,C.2]
  refine ⟨B.1.transpose * C.1,mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' (Fin k) ℝ).mpr horth,?_⟩,hBC.symm⟩
  have h := congrArg Matrix.det horth
  rw [det_mul,det_transpose,det_one] at h
  rcases mul_self_eq_one_iff.mp h with h | h
  · exact h
  · rw [h] at hpos
    linarith

theorem exists_clear {X : Type} [TopologicalSpace X] (O : Set X) {n : ℕ} (x : Chains ℤ X n)
    (w : Chains ℚ X (n+1))
    (h : rationalChains X n x - Chains.boundary ℚ n w ∈ Chains.supportedIn ℚ O n) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ z : Chains ℤ X (n+1),
      (N : ℤ) • x - Chains.boundary ℤ n z ∈ Chains.supportedIn ℤ O n := by
  obtain ⟨N,hN,z,hz⟩ := exists_rationalChains_eq_smul w
  refine ⟨N,hN,z,mem_supportedIn_of_rationalChains _ _ ?_⟩
  have e : rationalChains X n ((N : ℤ) • x - Chains.boundary ℤ n z) =
      (N : ℚ) • (rationalChains X n x - Chains.boundary ℚ n w) := by
    rw [map_sub,map_zsmul,rationalChains_boundary,hz,map_smul,smul_sub,
      ← Int.cast_smul_eq_zsmul ℚ]
    rfl
  rw [e]
  exact Submodule.smul_mem _ _ h

theorem exists_multiple_of_punctured {Z : Type} [TopologicalSpace Z] [ContractibleSpace Z] {m : ℕ}
    (O : Set Z) (e : O ≃ₜ puncturedSpace (Fin (m+2) → ℝ))
    (s u : Chains ℤ Z (m+2))
    (hs : Chains.boundary ℤ (m+1) s ∈ Chains.supportedIn ℤ O (m+1))
    (hu : Chains.boundary ℤ (m+1) u ∈ Chains.supportedIn ℤ O (m+1))
    (hne : ∀ k : ℤ, k ≠ 0 → ∀ w, k • u - Chains.boundary ℤ (m+2) w ∉ Chains.supportedIn ℤ O (m+2)) :
    ∃ α β : ℤ, β ≠ 0 ∧ ∃ w, β • s - α • u - Chains.boundary ℤ (m+2) w ∈
      Chains.supportedIn ℤ O (m+2) := by
  let E : OAIH ℚ O (m+1) ≃ₗ[ℚ] ℚ :=
    (oaiHomologyHomotopyEquiv ℚ e.toHomotopyEquiv (m+1)).trans (oaiPuncturedEuclideanTopEquiv ℚ m)
  let incl := Chains.inclusion O
  have lift (c : Chains ℤ Z (m+2))
      (hc : Chains.boundary ℤ (m+1) c ∈ Chains.supportedIn ℤ O (m+1)) :
      ∃ a : Chains ℚ O (m+1), Chains.push ℚ incl (m+1) a =
        Chains.boundary ℚ (m+1) (rationalChains Z (m+2) c) ∧ Chains.boundary ℚ m a = 0 := by
    obtain ⟨a,ha⟩ := exists_punctured_lift (R := ℚ) O
      (Chains.boundary ℚ (m+1) (rationalChains Z (m+2) c)) (by
        rw [← rationalChains_boundary]
        exact rationalChains_supported _ _ hc)
    refine ⟨a,ha,Chains.injective_push ℚ incl Subtype.val_injective m ?_⟩
    rw [map_zero,Chains.push_boundary,ha,boundary_square]
  have fill (c : Chains ℚ Z (m+2)) (v : Chains ℚ O (m+2))
      (hv : Chains.boundary ℚ (m+1) (Chains.push ℚ incl (m+2) v) = Chains.boundary ℚ (m+1) c) :
      ∃ w, c - Chains.boundary ℚ (m+2) w ∈ Chains.supportedIn ℚ O (m+2) := by
    obtain ⟨w,hw⟩ := exists_boundary_of_subsingleton (n := m+1)
      (Chains.subsingleton_of_contractible ℚ (X := Z) (m+1)) (c - Chains.push ℚ incl (m+2) v)
      (by rw [map_sub,hv,sub_self])
    refine ⟨w,?_⟩
    rw [hw,sub_sub_cancel]
    exact Chains.push_supportedIn ℚ incl (A := univ) (fun p _ => p.2) _
      (Chains.mem_supportedIn_univ v)
  obtain ⟨a,ha,ha0⟩ := lift s hs
  obtain ⟨b,hb,hb0⟩ := lift u hu
  have ha' : a ∈ (singularComplex ℚ O).cycles (m+1) := (Complex.mem_cycles_succ ..).mpr ha0
  have hb' : b ∈ (singularComplex ℚ O).cycles (m+1) := (Complex.mem_cycles_succ ..).mpr hb0
  set A := E ((singularComplex ℚ O).cycleClass a ha') with hA
  set B := E ((singularComplex ℚ O).cycleClass b hb') with hB
  have hB0 : B ≠ 0 := by
    intro h0
    have h1 : (singularComplex ℚ O).cycleClass b hb' = 0 := E.map_eq_zero_iff.mp h0
    obtain ⟨v,hv⟩ := (Complex.cycleClass_eq_zero_iff ..).mp h1
    have hv' : Chains.boundary ℚ (m+1) v = b := hv
    obtain ⟨w,hw⟩ := fill (rationalChains Z (m+2) u) v
      (((Chains.push_boundary ℚ incl (m+1) v).symm.trans
        (congrArg (Chains.push ℚ incl (m+1)) hv')).trans hb)
    obtain ⟨N,hN,z,hz⟩ := exists_clear O u w hw
    exact hne N (Int.natCast_ne_zero.mpr hN) z hz
  let l : ℚ := A / B
  have h2 : (singularComplex ℚ O).cycleClass (a - l • b)
      (Submodule.sub_mem _ ha' (Submodule.smul_mem _ _ hb')) = 0 := by
    refine E.map_eq_zero_iff.mp ?_
    have h : (singularComplex ℚ O).cycleClass (a - l • b)
        (Submodule.sub_mem _ ha' (Submodule.smul_mem _ _ hb')) =
        (singularComplex ℚ O).cycleClass a ha' - l • (singularComplex ℚ O).cycleClass b hb' := rfl
    rw [h,map_sub,map_smul,← hA,← hB,smul_eq_mul,div_mul_cancel₀ _ hB0,sub_self]
  obtain ⟨v,hv⟩ := (Complex.cycleClass_eq_zero_iff ..).mp h2
  have hv' : Chains.boundary ℚ (m+1) v = a - l • b := hv
  have h4 : Chains.push ℚ incl (m+1) (a - l • b) =
      Chains.boundary ℚ (m+1) (rationalChains Z (m+2) s - l • rationalChains Z (m+2) u) := by
    rw [map_sub,map_smul,ha,hb,map_sub (Chains.boundary ℚ (m+1)),
      map_smul (Chains.boundary ℚ (m+1))]
  obtain ⟨w,hw⟩ := fill (rationalChains Z (m+2) s - l • rationalChains Z (m+2) u) v
    (((Chains.push_boundary ℚ incl (m+1) v).symm.trans
      (congrArg (Chains.push ℚ incl (m+1)) hv')).trans h4)
  have h3 : rationalChains Z (m+2) ((l.den : ℤ) • s - l.num • u) -
      Chains.boundary ℚ (m+2) ((l.den : ℚ) • w) ∈ Chains.supportedIn ℚ O (m+2) := by
    have e : rationalChains Z (m+2) ((l.den : ℤ) • s - l.num • u) -
        Chains.boundary ℚ (m+2) ((l.den : ℚ) • w) =
        (l.den : ℚ) • (rationalChains Z (m+2) s - l • rationalChains Z (m+2) u -
          Chains.boundary ℚ (m+2) w) := by
      have hl : (l.num : ℚ) = (l.den : ℚ) * l := by
        rw [mul_comm,Rat.mul_den_eq_num]
      rw [map_sub,map_zsmul,map_zsmul,map_smul,smul_sub,smul_sub,smul_smul,← hl,
        ← Int.cast_smul_eq_zsmul ℚ,← Int.cast_smul_eq_zsmul ℚ l.num]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ hw
  obtain ⟨N,hN,z,hz⟩ := exists_clear O _ _ h3
  refine ⟨N * l.num,N * l.den,mul_ne_zero (Int.natCast_ne_zero.mpr hN)
    (Int.natCast_ne_zero.mpr l.den_nz),z,?_⟩
  rwa [mul_smul,mul_smul,← smul_sub]

end Novikov
