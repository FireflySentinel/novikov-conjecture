module

public import Novikov.StableSmoothing.SmoothingStraightenData
public import Novikov.StableSmoothing.SmoothingStraightenRelative

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff unitInterval Simplicial

namespace Novikov.StableSmoothing

open DiffStructure Novikov.Cap

section Stabilize

variable {B C : Type} [TopologicalSpace B] [TopologicalSpace C] {d : ℕ}

def stabGerm (d e : ℕ) : FiberGerm B (Fin d → ℝ) →* FiberGerm B (Fin (d+e) → ℝ) :=
  Nat.rec (motive := fun e => FiberGerm B (Fin d → ℝ) →* FiberGerm B (Fin (d+e) → ℝ))
    (MonoidHom.id _) (fun e f => (FiberGerm.realStabilize (d+e)).comp f) e

theorem represents_realStabilize {g : FiberGerm B (Fin d → ℝ)}
    {Ψ : B × (Fin d → ℝ) → (Fin d → ℝ)} (h : Represents g Ψ) :
    Represents (FiberGerm.realStabilize d g) fun z =>
      Fin.snoc (α := fun _ : Fin (d+1) => ℝ) (Ψ (z.1,Fin.init z.2)) (z.2 (Fin.last d)) := by
  obtain ⟨e,rfl,he⟩ := h
  refine ⟨FiberGermRepresentative.realStabilize e,rfl,fun b => ?_⟩
  have hc : Tendsto (fun z : B × (Fin (d+1) → ℝ) => (z.1,Fin.init z.2)) (𝓝 (b,0)) (𝓝 (b,0)) :=
    (continuous_fst.prodMk (continuous_pi fun i =>
      (continuous_apply i.castSucc).comp continuous_snd)).tendsto' (b,0) (b,0) rfl
  filter_upwards [hc.eventually (he b)] with z hz
  rw [FiberGermRepresentative.realStabilize_apply,hz]

theorem represents_stabGerm {g : FiberGerm B (Fin d → ℝ)}
    {Ψ : B × (Fin d → ℝ) → (Fin d → ℝ)} (h : Represents g Ψ) (e : ℕ) :
    Represents (stabGerm d e g) fun z =>
      Fin.append (Ψ (z.1,z.2 ∘ Fin.castAdd e)) (z.2 ∘ Fin.natAdd d) := by
  induction e with
  | zero =>
    exact h.of_eventuallyEq fun _ => Eventually.of_forall fun z =>
      (Fin.append_right_nil (m := d) (n := 0) (Ψ z) (fun i => z.2 (Fin.natAdd d i)) rfl).symm
  | succ e ih =>
    refine (represents_realStabilize ih).of_eventuallyEq
      fun _ => Eventually.of_forall fun z => ?_
    have h2 : z.2 ∘ Fin.natAdd d = Fin.snoc (α := fun _ : Fin (e+1) => ℝ)
        (Fin.init z.2 ∘ Fin.natAdd d) (z.2 (Fin.last (d+e))) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        rfl
      · rw [Fin.snoc_castSucc]
        rfl
    refine Eq.trans ?_ (congrArg (Fin.append (Ψ (z.1,z.2 ∘ Fin.castAdd (e+1)))) h2.symm)
    rw [Fin.append_snoc]
    rfl

theorem represents_matrixGerm (A : C(B,SquareMatrix d))
    (hA : ∀ p, Matrix.of (A p) ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Represents (matrixGerm A hA) fun z => Matrix.of (A z.1) *ᵥ z.2 := by
  rw [matrixGerm_eq_linGerm]
  exact represents_linGerm _ _

theorem realStabilize_mem_orthGerms {g : FiberGerm B (Fin d → ℝ)} (hg : g ∈ orthGerms B d) :
    FiberGerm.realStabilize d g ∈ orthGerms B (d+1) := by
  obtain ⟨e,rfl⟩ := hg
  exact ⟨OrthogonalFiberHomeomorphism.stabilize d e,
    (DFunLike.congr_fun (FiberGerm.realStabilize_fromFiberHomeomorphism (X := B) d) e.val).symm⟩

theorem stabGerm_mem_orthGerms {g : FiberGerm B (Fin d → ℝ)} (hg : g ∈ orthGerms B d) (e : ℕ) :
    stabGerm d e g ∈ orthGerms B (d+e) := by
  induction e with
  | zero => exact hg
  | succ e ih => exact realStabilize_mem_orthGerms ih

theorem changeBase_stabGerm (f : C(C,B)) (g : FiberGerm B (Fin d → ℝ)) (e : ℕ) :
    FiberGerm.changeBase f (stabGerm d e g) = stabGerm d e (FiberGerm.changeBase f g) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    exact (DFunLike.congr_fun (FiberGerm.realStabilize_changeBase (d+e) f) (stabGerm d e g)).trans
      (congrArg (FiberGerm.realStabilize (d+e)) ih)

theorem exists_stabSphere {k : ℕ} (x : TopModOSphere d k) (e : ℕ) :
    ∃ xs : TopModOSphere (d+e) k, xs.val = stabGerm d e x.val ∧
      (Quot.mk (TopModORel k) ⟨d,x⟩ : TopModOHomotopyGroup k) =
        Quot.mk (TopModORel k) ⟨d+e,xs⟩ := by
  induction e with
  | zero => exact ⟨x,rfl,rfl⟩
  | succ e ih =>
    obtain ⟨xs,hv,hq⟩ := ih
    refine ⟨⟨FiberGerm.realStabilize (d+e) xs.val,fun m f hm => ?_⟩,
      congrArg (FiberGerm.realStabilize (d+e)) hv,hq.trans (Quot.sound (Or.inr ⟨rfl,rfl⟩))⟩
    have h : germRestrict f (FiberGerm.realStabilize (d+e) xs.val) =
        FiberGerm.realStabilize (d+e) (germRestrict f xs.val) :=
      DFunLike.congr_fun (FiberGerm.realStabilize_changeBase (d+e) (simplexWeightsMap f)) xs.val
    rw [h]
    exact realStabilize_mem_orthGerms (xs.2 m f hm)

def blockMatrix (e : ℕ) (M : SquareMatrix d) : SquareMatrix (d+e) :=
  Matrix.of.symm (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.of M) 0 0 (1 : Matrix (Fin e) (Fin e) ℝ)))

theorem blockMatrix_mulVec (e : ℕ) (M : SquareMatrix d) (v : Fin (d+e) → ℝ) :
    Matrix.of (blockMatrix e M) *ᵥ v =
      Fin.append (Matrix.of M *ᵥ (v ∘ Fin.castAdd e)) (v ∘ Fin.natAdd d) := by
  change (Matrix.fromBlocks (Matrix.of M) 0 0 (1 : Matrix (Fin e) (Fin e) ℝ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm *ᵥ v = _
  rw [Matrix.submatrix_mulVec_equiv,Matrix.fromBlocks_mulVec]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Function.comp_apply,finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl,Fin.append_left,
      Matrix.zero_mulVec,add_zero]
    rfl
  · rw [Function.comp_apply,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr,Fin.append_right,
      Matrix.zero_mulVec,zero_add,Matrix.one_mulVec]
    rfl

theorem blockMatrix_mem (e : ℕ) {M : SquareMatrix d}
    (h : Matrix.of M ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Matrix.of (blockMatrix e M) ∈ Matrix.orthogonalGroup (Fin (d+e)) ℝ := by
  refine (Matrix.mem_orthogonalGroup_iff' (Fin (d+e)) ℝ).mpr ?_
  change ((Matrix.fromBlocks (Matrix.of M) 0 0 (1 : Matrix (Fin e) (Fin e) ℝ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm)ᵀ *
    (Matrix.fromBlocks (Matrix.of M) 0 0 (1 : Matrix (Fin e) (Fin e) ℝ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm = 1
  rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero,Matrix.transpose_one,Matrix.zero_mul,Matrix.mul_zero,add_zero,
    zero_add,Matrix.one_mul]
  rw [(Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp h,Matrix.fromBlocks_one,
    Matrix.submatrix_one_equiv]

theorem contDiff_blockMatrix (e : ℕ) : ContDiff ℝ ∞ (blockMatrix (d := d) e) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  change ContDiff ℝ ∞ fun M : SquareMatrix d =>
    Matrix.fromBlocks (Matrix.of M) 0 0 (1 : Matrix (Fin e) (Fin e) ℝ)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  · exact contDiff_pi.mp (contDiff_pi.mp contDiff_id a) b
  all_goals exact contDiff_const

def GermNormalForm.stabilize {k : ℕ} (N : GermNormalForm k d) (e : ℕ) :
    GermNormalForm k (d+e) where
  germ := stabGerm d e N.germ
  matrix p := blockMatrix e (N.matrix p)
  orthogonal p hp := blockMatrix_mem e (N.orthogonal p hp)
  smooth := (contDiff_blockMatrix e).comp_contDiffOn N.smooth
  germ_eq := by
    rw [changeBase_stabGerm,N.germ_eq]
    exact (represents_stabGerm (represents_matrixGerm _ _) e).congr (represents_matrixGerm _ _)
      fun _ => Eventually.of_forall fun z => (blockMatrix_mulVec e _ z.2).symm

theorem GermNormalForm.germ_iterate_rescale {k : ℕ} (N : GermNormalForm k d) (m : ℕ) :
    (GermNormalForm.rescale^[m] N).germ = FiberGerm.changeBase (scaleDisk k (2^m)) N.germ := by
  induction m with
  | zero =>
    have h : scaleDisk k (2^0) = ContinuousMap.id (DiskSpace k) :=
      ContinuousMap.ext fun p => by
        change ((2:ℝ)^0) • p = p
        rw [pow_zero,one_smul]
    rw [h,FiberGerm.changeBase_id]
    rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change FiberGerm.changeBase (scaleDisk k 2) (GermNormalForm.rescale^[m] N).germ = _
    rw [ih,changeBase_changeBase]
    have h : (scaleDisk k (2^m)).comp (scaleDisk k 2) = scaleDisk k (2^(m+1)) :=
      ContinuousMap.ext fun p => by
        change ((2:ℝ)^m) • (2:ℝ) • p = ((2:ℝ)^(m+1)) • p
        rw [smul_smul,pow_succ]
    rw [h]

theorem exists_represents_iterate_rescale {k : ℕ} (c : C(SimplexWeight ⦋k⦌,DiskSpace k))
    (hc : ∀ p i, p ∈ faceSet k i → ‖c p‖ = 1) (M : GermNormalForm k d) (u : TopModOSphere d k)
    (hu : M.Represents c u) (m : ℕ) :
    ∃ u' : TopModOSphere d k, (GermNormalForm.rescale^[m] M).Represents c u' ∧
      (Quot.mk (TopModORel k) ⟨d,u⟩ : TopModOHomotopyGroup k) = Quot.mk (TopModORel k) ⟨d,u'⟩ := by
  induction m with
  | zero => exact ⟨u,hu,rfl⟩
  | succ m ih =>
    obtain ⟨u1,h1,e1⟩ := ih
    obtain ⟨u2,h2,e2⟩ := GermNormalForm.exists_represents_rescale c hc _ u1 h1
    rw [Function.iterate_succ_apply']
    exact ⟨u2,h2,e1.trans e2⟩

theorem exists_stabilized_representation {k : ℕ} (c : C(SimplexWeight ⦋k⦌,DiskSpace k))
    (hc : ∀ p i, p ∈ faceSet k i → ‖c p‖ = 1) (N : GermNormalForm k d) (x : TopModOSphere d k)
    (hx : N.Represents c x) (m e : ℕ) :
    ∃ xs : TopModOSphere (d+e) k, ((GermNormalForm.rescale^[m] N).stabilize e).Represents c xs ∧
      (Quot.mk (TopModORel k) ⟨d,x⟩ : TopModOHomotopyGroup k) =
        Quot.mk (TopModORel k) ⟨d+e,xs⟩ := by
  obtain ⟨x1,⟨a,x2,ha,h12,he⟩,q1⟩ := exists_represents_iterate_rescale c hc N x hx m
  have q2 : (Quot.mk (TopModORel k) ⟨d,x1⟩ : TopModOHomotopyGroup k) =
      Quot.mk (TopModORel k) ⟨d,x2⟩ := Quot.sound (Or.inl ⟨rfl,h12⟩)
  obtain ⟨xs,hv,q3⟩ := exists_stabSphere x2 e
  refine ⟨xs,⟨stabGerm d e a,xs,stabGerm_mem_orthGerms ha e,topModOHomotopic_refl _,?_⟩,
    q1.trans (q2.trans q3)⟩
  change FiberGerm.changeBase c (stabGerm d e (GermNormalForm.rescale^[m] N).germ) = _
  rw [changeBase_stabGerm,he,map_mul,hv]

end Stabilize

section Fields

variable {B : Type} [TopologicalSpace B] {D : ℕ}

def matrixField (K : B → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)) (hK : Continuous K) :
    C(B,SquareMatrix D) :=
  ⟨fun p => Matrix.of.symm (LinearMap.toMatrix' (K p).toLinearMap),by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have h : (fun p => Matrix.of.symm (LinearMap.toMatrix' (K p).toLinearMap) i j) =
        fun p => K p (Pi.single j 1) i :=
      funext fun p => LinearMap.toMatrix'_apply _ _ _
    rw [h]
    exact (continuous_apply i).comp (hK.clm_apply continuous_const)⟩

theorem matrixField_mulVec (K : B → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)) (hK : Continuous K) (p : B)
    (v : Fin D → ℝ) : Matrix.of (matrixField K hK p) *ᵥ v = K p v :=
  LinearMap.toMatrix'_mulVec (K p).toLinearMap v

theorem isInvertibleField_matrixField (K : B → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)) (hK : Continuous K)
    (h : ∀ p, Injective (K p)) : IsInvertibleField (matrixField K hK) := fun p => by
  have hi : Injective (Matrix.of (matrixField K hK p)).mulVec := fun v w hvw => by
    rw [matrixField_mulVec,matrixField_mulVec] at hvw
    exact h p hvw
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero

theorem represents_matrixField (K : B → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)) (hK : Continuous K)
    (h : IsInvertibleField (matrixField K hK)) :
    Represents (linGerm (matrixField K hK) h) fun z => K z.1 z.2 :=
  (represents_linGerm _ _).of_eventuallyEq fun _ => Eventually.of_forall fun z =>
    matrixField_mulVec K hK z.1 z.2

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

def transportFiber (e : W ≃L[ℝ] (Fin D → ℝ)) (H : FiberGermRepresentative B W) :
    FiberGermRepresentative B (Fin D → ℝ) where
  coordinates := (((Homeomorph.refl B).prodCongr e.toHomeomorph).symm.toOpenPartialHomeomorph.trans
    H.coordinates).trans ((Homeomorph.refl B).prodCongr e.toHomeomorph).toOpenPartialHomeomorph
  zero_mem b := by
    refine ⟨⟨mem_univ _,?_⟩,mem_univ _⟩
    change (b,e.symm 0) ∈ H.coordinates.source
    rw [map_zero]
    exact H.zero_mem b
  zero_apply b := by
    change ((H.coordinates (b,e.symm 0)).1,e (H.coordinates (b,e.symm 0)).2) = (b,0)
    rw [map_zero,H.zero_apply,map_zero]
  projection_eq z hz := H.projection_eq _ hz.1.2

theorem represents_transportFiber (e : W ≃L[ℝ] (Fin D → ℝ)) (H : FiberGermRepresentative B W) :
    Represents (FiberGerm.mk (transportFiber e H))
      fun z => e (H.coordinates (z.1,e.symm z.2)).2 := by
  refine ⟨_,rfl,fun b => ?_⟩
  filter_upwards [(transportFiber e H).coordinates.open_source.mem_nhds
    ((transportFiber e H).zero_mem b)] with z hz
  exact Prod.ext ((transportFiber e H).projection_eq z hz) rfl

end Fields

namespace RelativeSmoothing

variable {k n d : ℕ} (P : RelativeSmoothing k n d) (s : ℕ)

abbrev FiberSpace (k n d s : ℕ) :=
  (Coords ((d+(k+n))+(1+(k+n))) × Coords ((d+(k+n))+(1+(k+n)))) × (Fin s → ℝ)

abbrev RestSpace (k n d s : ℕ) :=
  (TorusCover k n × Coords (1+(k+n))) × (Coords ((d+(k+n))+(1+(k+n))) × (Fin s → ℝ))

def splitShuffle (k n d s : ℕ) :
    ((((Coords d × TorusCover k n) × Coords (1+(k+n))) × Coords ((d+(k+n))+(1+(k+n)))) ×
      (Fin s → ℝ)) ≃L[ℝ] Coords d × RestSpace k n d s :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => (w.1.1.1.1,((w.1.1.1.2,w.1.1.2),(w.1.2,w.2)))
      invFun := fun y => ((((y.1,y.2.1.1),y.2.1.2),y.2.2.1),y.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def splitEquiv (k n d s : ℕ) : FiberSpace k n d s ≃L[ℝ] Coords d × RestSpace k n d s :=
  (((((appendCoords (d+(k+n)) (1+(k+n))).symm.trans
    ((fiberEquiv k n d).prodCongr (ContinuousLinearEquiv.refl ℝ _))).prodCongr
    (ContinuousLinearEquiv.refl ℝ (Coords ((d+(k+n))+(1+(k+n)))))).prodCongr
    (ContinuousLinearEquiv.refl ℝ (Fin s → ℝ))).trans (splitShuffle k n d s))

def restDim (k n d s : ℕ) : ℕ := Module.finrank ℝ (RestSpace k n d s)

def restEquiv (k n d s : ℕ) : RestSpace k n d s ≃L[ℝ] Coords (restDim k n d s) :=
  ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm

def packEquiv (k n d s : ℕ) :
    (Coords d × RestSpace k n d s) ≃L[ℝ] Coords (d + restDim k n d s) :=
  ((ContinuousLinearEquiv.refl ℝ (Coords d)).prodCongr (restEquiv k n d s)).trans
    (appendCoords d (restDim k n d s))

theorem appendCoords_eq_append {a b : ℕ} (u : Coords a) (v : Coords b) :
    appendCoords a b (u,v) = Fin.append u v := by
  have h : (appendCoords a b).symm (Fin.append u v) = (u,v) :=
    Prod.ext (funext fun i => Fin.append_left u v i) (funext fun i => Fin.append_right u v i)
  rw [← h,(appendCoords a b).apply_symm_apply]

def baseVector (k n d s : ℕ) :
    (Coords d × RestSpace k n d s) →L[ℝ] Coords ((d+(k+n))+(1+(k+n))) :=
  (appendCoords (d+(k+n)) (1+(k+n)) : (Coords (d+(k+n)) × Coords (1+(k+n))) →L[ℝ] _).comp
    ((((fiberEquiv k n d).symm : (Coords d × TorusCover k n) →L[ℝ] _).comp
      ((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

abbrev TargetMap (k n d : ℕ) :=
  Coords ((d+(k+n))+(1+(k+n))) →L[ℝ] Coords ((d+(k+n))+(1+(k+n)))

def shearLinear (T : TargetMap k n d) :
    (Coords d × RestSpace k n d s) →L[ℝ] (Coords d × RestSpace k n d s) :=
  let q : (Coords d × RestSpace k n d s) →L[ℝ]
      Coords ((d+(k+n))+(1+(k+n))) × (Fin s → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  (ContinuousLinearMap.fst ℝ _ _).prod
    (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((T.comp ((ContinuousLinearMap.fst ℝ _ _).comp q - baseVector k n d s)).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp q)))

def unshearLinear (T : TargetMap k n d) :
    (Coords d × RestSpace k n d s) →L[ℝ] (Coords d × RestSpace k n d s) :=
  let q : (Coords d × RestSpace k n d s) →L[ℝ]
      Coords ((d+(k+n))+(1+(k+n))) × (Fin s → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  (ContinuousLinearMap.fst ℝ _ _).prod
    (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((T.comp ((ContinuousLinearMap.fst ℝ _ _).comp q) + baseVector k n d s).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp q)))

theorem unshearLinear_shearLinear {T T' : TargetMap k n d} (h : ∀ x, T' (T x) = x)
    (y : Coords d × RestSpace k n d s) : unshearLinear s T' (shearLinear s T y) = y := by
  change (y.1,(y.2.1,(T' (T (y.2.2.1 - baseVector k n d s y)) + baseVector k n d s y,
    y.2.2.2))) = y
  rw [h,sub_add_cancel]

theorem shearLinear_unshearLinear {T T' : TargetMap k n d} (h : ∀ x, T (T' x) = x)
    (y : Coords d × RestSpace k n d s) : shearLinear s T (unshearLinear s T' y) = y := by
  change (y.1,(y.2.1,(T (T' y.2.2.1 + baseVector k n d s y - baseVector k n d s y),
    y.2.2.2))) = y
  rw [add_sub_cancel_right,h]

def blockMap (A : (Coords d × TorusCover k n) →L[ℝ] (Coords d × TorusCover k n)) :
    (Coords d × RestSpace k n d s) →L[ℝ] (Coords d × RestSpace k n d s) :=
  let a := A.comp ((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
  ((ContinuousLinearMap.fst ℝ _ _).comp a).prod
    ((((ContinuousLinearMap.snd ℝ _ _).comp a).prod ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem injective_blockMap {A : (Coords d × TorusCover k n) →L[ℝ] (Coords d × TorusCover k n)}
    (hA : Injective A) : Injective (blockMap s A) := fun y y' h => by
  have h1 : A (y.1,y.2.1.1) = A (y'.1,y'.2.1.1) :=
    Prod.ext (congrArg Prod.fst h :) (congrArg (fun w => w.2.1.1) h :)
  have h2 := hA h1
  exact Prod.ext (congrArg Prod.fst h2 :) (Prod.ext (Prod.ext (congrArg Prod.snd h2 :)
    (congrArg (fun w => w.2.1.2) h :)) (congrArg (fun w => w.2.2) h :))

theorem continuous_shearLinear : Continuous (shearLinear (k := k) (n := n) (d := d) s) :=
  continuous_clm_apply.mpr fun y => continuous_const.prodMk (continuous_const.prodMk
    ((ContinuousLinearMap.apply ℝ (Coords ((d+(k+n))+(1+(k+n))))
      (y.2.2.1 - baseVector k n d s y)).continuous.prodMk continuous_const))

theorem continuous_blockMap : Continuous (blockMap (k := k) (n := n) (d := d) s) :=
  continuous_clm_apply.mpr fun y => by
    have h : Continuous fun A : (Coords d × TorusCover k n) →L[ℝ] (Coords d × TorusCover k n) =>
        A (y.1,y.2.1.1) :=
      (ContinuousLinearMap.apply ℝ (Coords d × TorusCover k n) (y.1,y.2.1.1)).continuous
    exact (continuous_fst.comp h).prodMk (((continuous_snd.comp h).prodMk
      continuous_const).prodMk continuous_const)

def nonlinear (p : Coords (1+(k+n))) (y : Coords d × RestSpace k n d s) :
    Coords d × RestSpace k n d s :=
  let w := if (baseEquiv k n p).1 ≤ 2/3 then
      (P.twist ((baseEquiv k n p).2,y.1),y.2.1.1)
    else P.tangentOne (baseEquiv k n p).2 (y.1,y.2.1.1)
  (w.1,((w.2,y.2.1.2),y.2.2))

theorem splitEquiv_relabel (D : StraighteningData (1+(k+n)) (d+(k+n)))
    (hD : D.fiber = P.fiberMap) (p : Coords (1+(k+n))) (w : FiberSpace k n d s) :
    splitEquiv k n d s ((D.relabel (p,w.1)).2,w.2) =
      shearLinear s (D.tangent p) (P.nonlinear s p (splitEquiv k n d s w)) := by
  set a := (appendCoords (d+(k+n)) (1+(k+n))).symm w.1.1 with ha
  set F := (if (baseEquiv k n p).1 ≤ 2/3 then
      (P.twist ((baseEquiv k n p).2,(fiberEquiv k n d a.1).1),(fiberEquiv k n d a.1).2)
    else P.tangentOne (baseEquiv k n p).2 (fiberEquiv k n d a.1)) with hF
  set x := appendCoords (d+(k+n)) (1+(k+n)) ((fiberEquiv k n d).symm F,a.2) with hx
  have h1 : D.relabel (p,w.1) = (p,x,D.tangent p (w.1.2 - x)) := by
    rw [hx,hF,ha]
    change (p,appendCoords (d+(k+n)) (1+(k+n)) (D.fiber (p,_),_),_) = _
    rw [hD]
    rfl
  have h2 : (appendCoords (d+(k+n)) (1+(k+n))).symm x = ((fiberEquiv k n d).symm F,a.2) :=
    (appendCoords (d+(k+n)) (1+(k+n))).symm_apply_apply _
  have h3 : splitEquiv k n d s ((x,D.tangent p (w.1.2 - x)),w.2) =
      (F.1,((F.2,a.2),(D.tangent p (w.1.2 - x),w.2))) := by
    change ((fiberEquiv k n d ((appendCoords (d+(k+n)) (1+(k+n))).symm x).1).1,
      (((fiberEquiv k n d ((appendCoords (d+(k+n)) (1+(k+n))).symm x).1).2,
        ((appendCoords (d+(k+n)) (1+(k+n))).symm x).2),(D.tangent p (w.1.2 - x),w.2))) = _
    rw [h2]
    dsimp only
    rw [(fiberEquiv k n d).apply_symm_apply]
  rw [h1]
  dsimp only
  rw [h3]
  rfl

theorem exists_linear_family (α : C(DiskSpace k,Fin k → ℝ))
    (hα : ∀ p, 1 ≤ ‖p‖ → P.radius + 1 ≤ ‖α p‖) (X1 X2 : FiberGerm (DiskSpace k) (Fin d → ℝ))
    (h1 : Represents X1⁻¹ fun z => P.source (α z.1,z.2))
    (h2 : Represents X2⁻¹ fun z => P.target (α z.1,z.2)) :
    ∃ (e : ℕ) (Q : FiberGerm (I × DiskSpace k) (Fin (d+e) → ℝ)),
      FiberGerm.changeBase (atTime 0) Q = stabGerm d e (X2⁻¹ * X1) ∧
      (∃ (a1 : C(DiskSpace k,SquareMatrix (d+e))) (ha1 : IsInvertibleField a1),
        FiberGerm.changeBase (atTime 1) Q = linGerm a1 ha1) ∧
      ∃ (L : C(I × exteriorDisk k,SquareMatrix (d+e))) (hL : IsInvertibleField L),
        FiberGerm.changeBase (sideMap (exteriorDisk k)) Q = linGerm L hL := by
  obtain ⟨D,hfib,hsm,hcore⟩ := P.exists_straighteningData
  obtain ⟨s,H,hH⟩ := D.exists_straightening P.isClosed_core hcore
  let E := (splitEquiv k n d s).trans (packEquiv k n d s)
  let J := packEquiv k n d s
  let β : C(I × DiskSpace k,Coords (1+(k+n))) :=
    ⟨fun w => (baseEquiv k n).symm ((w.1:ℝ),(α w.2,0)),
      (baseEquiv k n).symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        ((α.continuous.comp continuous_snd).prodMk continuous_const))⟩
  have hβ (w : I × DiskSpace k) : baseEquiv k n (β w) = ((w.1:ℝ),(α w.2,0)) :=
    (baseEquiv k n).apply_symm_apply _
  have hcore0 (p : DiskSpace k) : β (0,p) ∈ P.core := by
    refine Or.inl ?_
    rw [hβ]
    change ((0:I):ℝ) ≤ 1/4
    norm_num
  have hcore1 (p : DiskSpace k) : β (1,p) ∈ P.core := by
    refine Or.inr (Or.inl ?_)
    rw [hβ]
    change 3/4 ≤ ((1:I):ℝ)
    norm_num
  have hcoreE (t : I) (p : DiskSpace k) (hp : 1 ≤ ‖p‖) : β (t,p) ∈ P.core := by
    refine Or.inr (Or.inr ?_)
    rw [hβ]
    exact hα p hp
  have hts (q) (hq : q ∈ P.core) : q ∈ tsupport D.cut := D.mem_tsupport_of_flat (hcore hq)
  have hT0 (p : DiskSpace k) : D.tangent (β (0,p)) = D.tangent (β (0,0)) := by
    have h (q : Coords (1+(k+n))) (hq : (baseEquiv k n q).1 < 1/3) :
        fderiv ℝ D.smoothChart (q,0) =
          (linearChart (k := k) (n := n) (d := d) :
            (Coords (1+(k+n)) × Coords (d+(k+n))) →L[ℝ] Coords ((d+(k+n))+(1+(k+n)))) := by
      rw [hsm,(P.smoothChart_eventually_linear (x := (q,0)) (Or.inl hq)).fderiv_eq,
        ContinuousLinearEquiv.fderiv]
    have h0 (p : DiskSpace k) : (baseEquiv k n (β (0,p))).1 < 1/3 := by
      rw [hβ]
      change ((0:I):ℝ) < 1/3
      norm_num
    unfold StraighteningData.tangent
    rw [h _ (h0 p),h _ (h0 0)]
  set T0 := D.tangent (β (0,0)) with hT0def
  set C0 := D.cotangent (β (0,0)) with hC0def
  have hCT : ∀ x, C0 (T0 x) = x := D.cotangent_tangent (hts _ (hcore0 0))
  have hTC : ∀ x, T0 (C0 x) = x := D.tangent_cotangent (hts _ (hcore0 0))
  let Mi : Coords (d+restDim k n d s) →L[ℝ] Coords (d+restDim k n d s) :=
    (J : _ →L[ℝ] Coords (d+restDim k n d s)).comp ((unshearLinear s C0).comp
      (J.symm : Coords (d+restDim k n d s) →L[ℝ] _))
  have hMi : Injective Mi := J.injective.comp ((Function.LeftInverse.injective
    (shearLinear_unshearLinear s hTC)).comp J.symm.injective)
  let m : C(I × DiskSpace k,SquareMatrix (d+restDim k n d s)) :=
    matrixField (fun _ => Mi) continuous_const
  have hm : IsInvertibleField m := isInvertibleField_matrixField _ _ fun _ => hMi
  let GH := FiberGerm.changeBase β (FiberGerm.mk (transportFiber E H))
  let Ψ (z : (I × DiskSpace k) × Coords (d+restDim k n d s)) : Coords (d+restDim k n d s) :=
    E (H.coordinates (β z.1,E.symm z.2)).2
  have hGH : Represents GH fun z => Ψ z := (represents_transportFiber E H).changeBase β
  let Q := linGerm m hm * GH
  have hQ : Represents Q fun z => Mi (Ψ z) := (represents_matrixField _ _ hm).mul hGH
  have hΨ (w : I × DiskSpace k) (hw : β w ∈ P.core) : ∀ᶠ z in 𝓝 (w,(0 : Coords (d+restDim k n d s))),
      Ψ z = J (shearLinear s (D.tangent (β z.1)) (P.nonlinear s (β z.1) (J.symm z.2))) := by
    have hc : Tendsto (fun z : (I × DiskSpace k) × Coords (d+restDim k n d s) =>
        (β z.1,E.symm z.2)) (𝓝 (w,0)) (𝓝 (β w,0)) :=
      ((β.continuous.comp continuous_fst).prodMk
        (E.symm.continuous.comp continuous_snd)).tendsto' (w,0) (β w,0)
        (Prod.ext rfl (map_zero E.symm))
    filter_upwards [hc.eventually (hH _ hw)] with z hz
    have h4 : splitEquiv k n d s (E.symm z.2) = J.symm z.2 :=
      (splitEquiv k n d s).apply_symm_apply _
    change J (splitEquiv k n d s (H.coordinates (β z.1,E.symm z.2)).2) = _
    rw [hz]
    dsimp only
    rw [P.splitEquiv_relabel s D hfib,h4]
  have hK (w : I × DiskSpace k) (hw : β w ∈ P.core) :
      ∀ᶠ z in 𝓝 (w,(0 : Coords (d+restDim k n d s))),
        Mi (Ψ z) = J (unshearLinear s C0 (shearLinear s (D.tangent (β z.1))
          (P.nonlinear s (β z.1) (J.symm z.2)))) := by
    filter_upwards [hΨ w hw] with z hz
    rw [hz]
    change J (unshearLinear s C0 (J.symm (J _))) = _
    rw [J.symm_apply_apply]
  let K (q : Coords (1+(k+n))) : Coords (d+restDim k n d s) →L[ℝ] Coords (d+restDim k n d s) :=
    (J : _ →L[ℝ] Coords (d+restDim k n d s)).comp ((unshearLinear s C0).comp
      ((shearLinear s (D.tangent q)).comp ((blockMap s (P.tangentOne (baseEquiv k n q).2)).comp
        (J.symm : Coords (d+restDim k n d s) →L[ℝ] _))))
  have hKi (q) (hq : q ∈ P.core) : Injective (K q) := by
    have hu : Injective (unshearLinear (k := k) (n := n) (d := d) s C0) :=
      Function.LeftInverse.injective (shearLinear_unshearLinear s hTC)
    have hs : Injective (shearLinear (k := k) (n := n) (d := d) s (D.tangent q)) :=
      Function.LeftInverse.injective
        (unshearLinear_shearLinear s (D.cotangent_tangent (hts q hq)))
    exact J.injective.comp (hu.comp (hs.comp ((injective_blockMap s
      (P.injective_tangentOne _)).comp J.symm.injective)))
  have hKc {Y : Type} [TopologicalSpace Y] (f : C(Y,Coords (1+(k+n))))
      (hf : ∀ y, f y ∈ P.core) : Continuous fun y => K (f y) := by
    have ht : Continuous fun y => D.tangent (f y) :=
      continuous_iff_continuousAt.mpr fun y =>
        (D.contDiffAt_tangent (hts _ (hf y))).continuousAt.comp (f := f) f.continuous.continuousAt
    have hA : Continuous fun y => P.tangentOne (baseEquiv k n (f y)).2 :=
      P.contDiff_tangentOne.continuous.comp (continuous_snd.comp
        ((baseEquiv k n).continuous.comp f.continuous))
    exact continuous_const.clm_comp (continuous_const.clm_comp
      (((continuous_shearLinear s).comp ht).clm_comp
        (((continuous_blockMap s).comp hA).clm_comp continuous_const)))
  have hQK (w : I × DiskSpace k) (hw : β w ∈ P.core)
      (hn : ∀ᶠ z in 𝓝 (w,(0 : Coords (d+restDim k n d s))),
        P.nonlinear s (β z.1) (J.symm z.2) =
          blockMap s (P.tangentOne (baseEquiv k n (β z.1)).2) (J.symm z.2)) :
      ∀ᶠ z in 𝓝 (w,(0 : Coords (d+restDim k n d s))), Mi (Ψ z) = K (β z.1) z.2 := by
    filter_upwards [hK w hw,hn] with z hz hz'
    rw [hz,hz']
    rfl
  refine ⟨restDim k n d s,Q,?_,?_,?_⟩
  · have hγ : Represents (X2⁻¹ * X1) fun z => P.twist ((α z.1,0),z.2) := by
      obtain ⟨Ψ1,-,r1⟩ := exists_isGermMap_represents X1
      have r2 := h1.mul r1
      rw [inv_mul_cancel] at r2
      refine (h2.mul r1).of_eventuallyEq fun b => ?_
      filter_upwards [r2.eventuallyEq represents_one b] with z hz
      have h5 : P.embSource ((α z.1,0),Ψ1 z) = ((α z.1,0),z.2) := Prod.ext rfl hz
      change _ = P.target (α z.1,(P.chartSource.symm ((α z.1,0),z.2)).2)
      rw [← h5,P.chartSource_symm_emb]
    refine (hQ.changeBase (atTime 0)).congr (represents_stabGerm hγ _) fun b => ?_
    have hc : Tendsto (fun z : DiskSpace k × Coords (d+restDim k n d s) => (atTime 0 z.1,z.2))
        (𝓝 (b,0)) (𝓝 (atTime 0 b,0)) :=
      (((atTime 0).continuous.comp continuous_fst).prodMk continuous_snd).tendsto (b,0)
    filter_upwards [hc.eventually (hK _ (hcore0 b))] with z hz
    refine hz.trans ?_
    change J (unshearLinear s C0 (shearLinear s (D.tangent (β (0,z.1)))
      (P.nonlinear s (β (0,z.1)) (J.symm z.2)))) = _
    rw [hT0,unshearLinear_shearLinear s hCT]
    have h6 : (baseEquiv k n (β (0,z.1))).1 ≤ 2/3 := by
      rw [hβ]
      change ((0:I):ℝ) ≤ 2/3
      norm_num
    have h7 : (baseEquiv k n (β (0,z.1))).2 = (α z.1,0) := by rw [hβ]
    have h8 : P.nonlinear s (β (0,z.1)) (J.symm z.2) =
        (P.twist ((α z.1,0),(J.symm z.2).1),(J.symm z.2).2) := by
      unfold nonlinear
      rw [ite_eq_left h6,h7]
    rw [h8]
    have h9 : J.symm z.2 = (z.2 ∘ Fin.castAdd _,(restEquiv k n d s).symm
        (z.2 ∘ Fin.natAdd d)) := by
      refine J.injective ?_
      rw [J.apply_symm_apply]
      change z.2 = appendCoords d (restDim k n d s) (z.2 ∘ Fin.castAdd _,
        restEquiv k n d s ((restEquiv k n d s).symm (z.2 ∘ Fin.natAdd d)))
      rw [(restEquiv k n d s).apply_symm_apply,appendCoords_eq_append]
      exact (Fin.append_castAdd_natAdd (f := z.2)).symm
    rw [h9]
    change appendCoords d (restDim k n d s) (_,restEquiv k n d s
      ((restEquiv k n d s).symm (z.2 ∘ Fin.natAdd d))) = _
    rw [(restEquiv k n d s).apply_symm_apply,appendCoords_eq_append]
    rfl
  · have hn (b : DiskSpace k) : ∀ᶠ z in 𝓝 (((1:I),b),(0 : Coords (d+restDim k n d s))),
        P.nonlinear s (β z.1) (J.symm z.2) =
          blockMap s (P.tangentOne (baseEquiv k n (β z.1)).2) (J.symm z.2) := by
      have hc : Continuous fun z : (I × DiskSpace k) × Coords (d+restDim k n d s) => (z.1.1:ℝ) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds
        (x := (((1:I),b),(0 : Coords (d+restDim k n d s))))
        (show (2:ℝ)/3 < ((1:I):ℝ) by norm_num)] with z hz
      have h6 : ¬(baseEquiv k n (β z.1)).1 ≤ 2/3 := by
        rw [hβ]
        exact not_le.mpr hz
      unfold nonlinear
      rw [ite_eq_right h6]
      rfl
    let a1 := matrixField (fun p : DiskSpace k => K (β (1,p)))
      (hKc (β.comp (atTime 1)) hcore1)
    have ha1 : IsInvertibleField a1 :=
      isInvertibleField_matrixField _ _ fun p => hKi _ (hcore1 p)
    refine ⟨a1,ha1,(hQ.changeBase (atTime 1)).congr (represents_matrixField _ _ ha1) fun b => ?_⟩
    have hc : Tendsto (fun z : DiskSpace k × Coords (d+restDim k n d s) => (atTime 1 z.1,z.2))
        (𝓝 (b,0)) (𝓝 (atTime 1 b,0)) :=
      (((atTime 1).continuous.comp continuous_fst).prodMk continuous_snd).tendsto (b,0)
    filter_upwards [hc.eventually (hQK _ (hcore1 b) (hn b))] with z hz
    exact hz
  · have hn (w : I × exteriorDisk k) : ∀ᶠ z in 𝓝 (sideMap (exteriorDisk k) w,
        (0 : Coords (d+restDim k n d s))),
        P.nonlinear s (β z.1) (J.symm z.2) =
          blockMap s (P.tangentOne (baseEquiv k n (β z.1)).2) (J.symm z.2) := by
      let pt (z : (I × DiskSpace k) × Coords (d+restDim k n d s)) : StabCover k n d :=
        ((α z.1.2,0),(J.symm z.2).1)
      have hpt : Continuous pt :=
        ((α.continuous.comp (continuous_snd.comp continuous_fst)).prodMk continuous_const).prodMk
          (continuous_fst.comp (J.symm.continuous.comp continuous_snd))
      have hr (z : (I × DiskSpace k) × Coords (d+restDim k n d s)) (hz : z.1.2 = w.2.1) :
          P.radius < ‖α z.1.2‖ := by
        rw [hz]
        exact lt_of_lt_of_le (lt_add_one _) (hα _ w.2.2)
      have h0 : pt (sideMap (exteriorDisk k) w,0) ∈ P.agreeSet := by
        have h : pt (sideMap (exteriorDisk k) w,0) = ((α w.2.1,0),0) := by
          refine Prod.ext rfl ?_
          change (J.symm 0).1 = 0
          rw [map_zero]
          rfl
        rw [h]
        exact P.zero_mem_agreeSet (hr (sideMap (exteriorDisk k) w,0) rfl)
      have ho : IsOpen ((fun z : (I × DiskSpace k) × Coords (d+restDim k n d s) => ‖α z.1.2‖) ⁻¹'
          Ioi P.radius) :=
        isOpen_Ioi.preimage (continuous_norm.comp
          (α.continuous.comp (continuous_snd.comp continuous_fst)))
      filter_upwards [(isOpen_interior.preimage hpt).mem_nhds h0,
        ho.mem_nhds (x := (sideMap (exteriorDisk k) w,(0 : Coords (d+restDim k n d s))))
          (hr (sideMap (exteriorDisk k) w,0) rfl)] with z hz hz'
      have h7 : (baseEquiv k n (β z.1)).2 = (α z.1.2,0) := by rw [hβ]
      have h8 : (if (baseEquiv k n (β z.1)).1 ≤ 2/3 then
            (P.twist ((baseEquiv k n (β z.1)).2,(J.symm z.2).1),(J.symm z.2).2.1.1)
          else P.tangentOne (baseEquiv k n (β z.1)).2 ((J.symm z.2).1,(J.symm z.2).2.1.1)) =
          P.tangentOne (baseEquiv k n (β z.1)).2 ((J.symm z.2).1,(J.symm z.2).2.1.1) := by
        split_ifs
        swap
        · rfl
        rw [h7,P.tangentOne_exterior (z := (α z.1.2,0)) hz']
        have h9 := P.agreeSet_twist hz
        exact Prod.ext h9 rfl
      unfold nonlinear
      rw [h8]
      rfl
    let f : C(I × exteriorDisk k,Coords (1+(k+n))) := β.comp (sideMap (exteriorDisk k))
    have hf (w : I × exteriorDisk k) : f w ∈ P.core := hcoreE _ _ w.2.2
    let L := matrixField (fun w : I × exteriorDisk k => K (f w)) (hKc f hf)
    have hL : IsInvertibleField L := isInvertibleField_matrixField _ _ fun w => hKi _ (hf w)
    refine ⟨L,hL,(hQ.changeBase (sideMap (exteriorDisk k))).congr
      (represents_matrixField _ _ hL) fun w => ?_⟩
    have hc : Tendsto (fun z : (I × exteriorDisk k) × Coords (d+restDim k n d s) =>
        (sideMap (exteriorDisk k) z.1,z.2)) (𝓝 (w,0)) (𝓝 (sideMap (exteriorDisk k) w,0)) :=
      (((sideMap (exteriorDisk k)).continuous.comp continuous_fst).prodMk
        continuous_snd).tendsto (w,0)
    filter_upwards [hc.eventually (hQK _ (hf w) (hn w))] with z hz
    exact hz

end RelativeSmoothing

theorem quot_eq_of_torusSmoothing {k n d : ℕ} (c : C(SimplexWeight ⦋k⦌,DiskSpace k))
    (hc : ∀ p i, p ∈ faceSet k i → ‖c p‖ = 1) (x y : TopModOSphere d k)
    (N N' : GermNormalForm k d) (hx : N.Represents c x) (hy : N'.Represents c y)
    (S : TorusSmoothing N n) (T : TorusSmoothing N' n) (R : ℝ)
    (ψ : TorusCover k n ≃ₜ TorusCover k n)
    (hψ : ∀ z : TorusCover k n, R ≤ ‖z.1‖ → ψ z = z) (B : ℝ) (hB : ∀ z, ‖ψ z - z‖ ≤ B)
    (h : T.structure'.comap ψ ψ.isOpenEmbedding = S.structure') :
    (Quot.mk (TopModORel k) ⟨d,x⟩ : TopModOHomotopyGroup k) =
      Quot.mk (TopModORel k) ⟨d,y⟩ := by
  obtain ⟨P,hPs,hPt,hPr⟩ := exists_relativeSmoothing S T R ψ hψ B hB h
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (((k:ℝ)+1)*(P.radius+1)) (one_lt_two (α := ℝ))
  let α : C(DiskSpace k,Fin k → ℝ) := ⟨fun p => WithLp.ofLp (((2:ℝ)^j) • p),
    (PiLp.continuous_ofLp 2 _).comp (continuous_const_smul _)⟩
  have hr : 0 ≤ P.radius := by
    rw [hPr]
    exact le_trans zero_le_one (le_max_right _ _)
  have hα (p : DiskSpace k) (hp : 1 ≤ ‖p‖) : P.radius + 1 ≤ ‖α p‖ := by
    have h1 : ‖p‖ ≤ k * ‖WithLp.ofLp p‖ := by
      calc ‖p‖ = ‖∑ i, (EuclideanSpace.basisFun (Fin k) ℝ).repr p i •
            EuclideanSpace.basisFun (Fin k) ℝ i‖ := by rw [OrthonormalBasis.sum_repr]
        _ ≤ ∑ i, ‖(EuclideanSpace.basisFun (Fin k) ℝ).repr p i •
            EuclideanSpace.basisFun (Fin k) ℝ i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin k, ‖WithLp.ofLp p‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_smul,(EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.1 i,mul_one,
            EuclideanSpace.basisFun_repr]
          exact norm_le_pi_norm (WithLp.ofLp p) i
        _ = k * ‖WithLp.ofLp p‖ := by
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h2 : ‖α p‖ = 2^j * ‖WithLp.ofLp p‖ := by
      change ‖((2:ℝ)^j) • WithLp.ofLp p‖ = _
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    have h3 : P.radius + 1 ≤ (P.radius+1) * ‖p‖ := le_mul_of_one_le_right (by linarith) hp
    have h4 : 0 ≤ (P.radius+1) * ‖WithLp.ofLp p‖ :=
      mul_nonneg (by linarith) (norm_nonneg _)
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ P.radius+1 by linarith),
      mul_le_mul_of_nonneg_right hj.le (norm_nonneg (WithLp.ofLp p))]
  have hfib (M : GermNormalForm k d) (f : (Fin k → ℝ) × (Fin d → ℝ) → (Fin d → ℝ))
      (hf : Represents (FiberGerm.changeBase (diskCoordinates k) M.rescale.germ)⁻¹ f) :
      Represents (GermNormalForm.rescale^[j+1] M).germ⁻¹ fun z => f (α z.1,z.2) := by
    have h := hf.changeBase α
    have e : FiberGerm.changeBase α (FiberGerm.changeBase (diskCoordinates k) M.rescale.germ) =
        (GermNormalForm.rescale^[j+1] M).germ := by
      rw [changeBase_changeBase,GermNormalForm.germ_iterate_rescale]
      change FiberGerm.changeBase ((diskCoordinates k).comp α)
        (FiberGerm.changeBase (scaleDisk k 2) M.germ) = _
      rw [changeBase_changeBase]
      have e2 : (scaleDisk k 2).comp ((diskCoordinates k).comp α) = scaleDisk k (2^(j+1)) :=
        ContinuousMap.ext fun p => by
          change (2:ℝ) • ((2:ℝ)^j) • p = ((2:ℝ)^(j+1)) • p
          rw [smul_smul,pow_succ']
      rw [e2]
    rwa [map_inv,e] at h
  have h1 := hfib N S.fiber S.represents
  have h2 := hfib N' T.fiber T.represents
  rw [← hPs] at h1
  rw [← hPt] at h2
  obtain ⟨e,Q,h0,⟨a1,ha1,h1Q⟩,L,hL,hrel⟩ := P.exists_linear_family α hα _ _ h1 h2
  obtain ⟨xs,hxs,q1⟩ := exists_stabilized_representation c hc N x hx (j+1) e
  obtain ⟨ys,hys,q2⟩ := exists_stabilized_representation c hc N' y hy (j+1) e
  let M1 := (GermNormalForm.rescale^[j+1] N).stabilize e
  let M2 := (GermNormalForm.rescale^[j+1] N').stabilize e
  let p : C(I × DiskSpace k,DiskSpace k) := ContinuousMap.snd
  let G := FiberGerm.changeBase p M2.germ * Q
  have hend (t : I) : FiberGerm.changeBase (atTime t) G =
      M2.germ * FiberGerm.changeBase (atTime t) Q := by
    rw [map_mul,changeBase_changeBase,
      show p.comp (atTime t) = ContinuousMap.id (DiskSpace k) from rfl,FiberGerm.changeBase_id]
    rfl
  let a0 : C(DiskSpace k,SquareMatrix (d+e)) := ⟨fun _ => Matrix.of.symm 1,continuous_const⟩
  have ha0 : IsInvertibleField a0 := fun _ => by
    change (1 : Matrix (Fin (d+e)) (Fin (d+e)) ℝ).det ≠ 0
    rw [det_one]
    exact one_ne_zero
  have e1 : linGerm a0 ha0 = 1 :=
    (represents_linGerm a0 ha0).congr represents_one fun _ => Eventually.of_forall fun z =>
      one_mulVec z.2
  have h0G : FiberGerm.changeBase (atTime 0) G = M1.germ * linGerm a0 ha0 := by
    rw [hend,h0,e1,mul_one]
    change stabGerm d e (GermNormalForm.rescale^[j+1] N').germ *
      stabGerm d e ((GermNormalForm.rescale^[j+1] N').germ⁻¹ *
        (GermNormalForm.rescale^[j+1] N).germ) =
      stabGerm d e (GermNormalForm.rescale^[j+1] N).germ
    rw [← map_mul,mul_inv_cancel_left]
  have h1G : FiberGerm.changeBase (atTime 1) G = M2.germ * linGerm a1 ha1 := by
    rw [hend,h1Q]
  have hext : FiberGerm.changeBase (sideMap (exteriorDisk k)) (FiberGerm.changeBase p M2.germ) ∈
      orthGerms (I × exteriorDisk k) (d+e) := by
    let q : C(I × exteriorDisk k,exteriorDisk k) := ContinuousMap.snd
    have h5 : p.comp (sideMap (exteriorDisk k)) =
        (⟨Subtype.val,continuous_subtype_val⟩ : C(exteriorDisk k,DiskSpace k)).comp q := rfl
    rw [changeBase_changeBase,h5,← changeBase_changeBase,M2.germ_eq]
    exact changeBase_mem_orthGerms q (matrixGerm_mem _ _)
  obtain ⟨A,hA,eA⟩ := exists_matrix_of_mem_orthGerms hext
  have hrelG : FiberGerm.changeBase (sideMap (exteriorDisk k)) G =
      linGerm (mulField A L) ((isInvertibleField_of_mem hA).mul hL) := by
    rw [map_mul,eA,hrel,matrixGerm_eq_linGerm,linGerm_mul]
  refine q1.trans (Eq.trans ?_ q2.symm)
  exact quot_eq_of_linear_family c hc xs ys M1 M2 hxs hys G a0 a1 ha0 ha1 h0G h1G _ _ hrelG

end Novikov.StableSmoothing
