module

public import Novikov.SerreClass.KSphere
public import Novikov.SerreClass.Projection.SphereClass

@[expose] public section

noncomputable section

open Matrix Set Function Topology Novikov.Cut Novikov.HomotopySphere
open scoped ComplexOrder TensorProduct Matrix.Norms.L2Operator MatrixOrder unitInterval

namespace Novikov.Serre.VectorK

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z]

def fibreRank (p : Bundle Z) (z : Z) : ℕ :=
  Module.finrank ℂ (LinearMap.range (toLin' (p.proj z)))

omit [CompactSpace Z] in
theorem trace_fibre (p : Bundle Z) (z : Z) : (p.proj z).trace = (fibreRank p z : ℂ) :=
  trace_idempotent _ (p.idem z)

theorem exists_columns {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : P * P = P) (hPh : Pᴴ = P) :
    ∃ U : Matrix (Fin n) (Fin (Module.finrank ℂ (LinearMap.range (toLin' P)))) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = P := by
  set f := toLin' P with hf
  set A : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := (LinearMap.range f).map
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap with hA
  have dim : Module.finrank ℂ A = Module.finrank ℂ (LinearMap.range f) :=
    LinearEquiv.finrank_map_eq _ _
  set b := (stdOrthonormalBasis ℂ A).reindex (finCongr dim) with hb
  set U : Matrix (Fin n) (Fin (Module.finrank ℂ (LinearMap.range f))) ℂ :=
    of fun i j => WithLp.ofLp (b j : EuclideanSpace ℂ (Fin n)) i with hU
  have dot : ∀ x y : EuclideanSpace ℂ (Fin n),
      inner ℂ x y = star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp y := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  have fixed : ∀ j, P *ᵥ WithLp.ofLp (b j : EuclideanSpace ℂ (Fin n)) =
      WithLp.ofLp (b j : EuclideanSpace ℂ (Fin n)) := by
    intro j
    obtain ⟨w,⟨z,hz⟩,e⟩ := (b j).2
    have ew : WithLp.ofLp (b j : EuclideanSpace ℂ (Fin n)) = w := by
      rw [← e]
      rfl
    rw [ew,← hz,hf,toLin'_apply,mulVec_mulVec,hP]
  refine ⟨U,?_,?_⟩
  · ext i j
    have o := orthonormal_iff_ite.mp b.orthonormal i j
    rw [Submodule.coe_inner,dot] at o
    rw [mul_apply,one_apply]
    exact o
  · refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    rw [toLin'_apply,toLin'_apply]
    set y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (P *ᵥ x) with hy
    have mem : y ∈ A := ⟨P *ᵥ x,⟨x,by rw [hf,toLin'_apply]⟩,rfl⟩
    have expand := congrArg (fun t : A => WithLp.ofLp (t : EuclideanSpace ℂ (Fin n)))
      (b.sum_repr' ⟨y,mem⟩)
    have coeff : ∀ j, inner ℂ (b j) (⟨y,mem⟩ : A) = (Uᴴ *ᵥ x) j := by
      intro j
      rw [Submodule.coe_inner,dot]
      change star (WithLp.ofLp (b j : EuclideanSpace ℂ (Fin n))) ⬝ᵥ (P *ᵥ x) = _
      rw [dotProduct_mulVec,show star (WithLp.ofLp (b j : EuclideanSpace ℂ (Fin n))) ᵥ* P =
        star (WithLp.ofLp (b j : EuclideanSpace ℂ (Fin n))) from by
          conv_rhs => rw [← fixed j]
          rw [star_mulVec,hPh]]
      rfl
    simp only [coeff] at expand
    rw [← mulVec_mulVec]
    have lhs : U *ᵥ (Uᴴ *ᵥ x) = WithLp.ofLp ((∑ j, (Uᴴ *ᵥ x) j • b j : A) :
        EuclideanSpace ℂ (Fin n)) := by
      rw [Submodule.coe_sum,WithLp.ofLp_sum]
      funext i
      rw [Finset.sum_apply,mulVec,dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      change U i j * (Uᴴ *ᵥ x) j = (Uᴴ *ᵥ x) j * U i j
      rw [mul_comm]
    exact lhs.trans expand

theorem exists_partialIsometry {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (Q : Matrix (Fin m) (Fin m) ℂ) (hP : P * P = P) (hPh : Pᴴ = P) (hQ : Q * Q = Q) (hQh : Qᴴ = Q)
    (h : Module.finrank ℂ (LinearMap.range (toLin' P)) =
      Module.finrank ℂ (LinearMap.range (toLin' Q))) :
    ∃ v : Matrix (Fin m) (Fin n) ℂ, vᴴ * v = P ∧ v * vᴴ = Q := by
  obtain ⟨U,U1,U2⟩ := exists_columns P hP hPh
  obtain ⟨W,W1,W2⟩ := exists_columns Q hQ hQh
  set W' := W.submatrix id (finCongr h) with hW'
  have W1' : W'ᴴ * W' = 1 := by
    rw [hW',conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,W1,
      submatrix_one_equiv]
  have W2' : W' * W'ᴴ = Q := by
    rw [hW',conjTranspose_submatrix,submatrix_mul_equiv,W2,submatrix_id_id]
  refine ⟨W' * Uᴴ,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc W'ᴴ,W1',
      Matrix.one_mul,U2]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,U1,
      Matrix.one_mul,W2']

omit [CompactSpace Z] in
theorem equivalent_of_discrete [DiscreteTopology Z] (p q : Bundle Z)
    (h : ∀ z, fibreRank p z = fibreRank q z) : Equivalent p q := by
  have key := fun z => exists_partialIsometry (p.proj z) (q.proj z) (p.idem z) (p.herm z)
    (q.idem z) (q.herm z) (h z)
  choose v hv using key
  exact ⟨⟨v,continuous_of_discreteTopology⟩,hv⟩

def classRank (z : Z) : Classes Z →+ ℤ :=
  AddMonoidHom.mk' (Quotient.lift (fun p => (fibreRank p z : ℤ)) fun p q h => by
    obtain ⟨v,hv⟩ := h
    have e : (p.proj z).trace = (q.proj z).trace := by
      rw [← (hv z).1,← (hv z).2,trace_mul_comm]
    rw [trace_fibre,trace_fibre] at e
    exact_mod_cast e) fun a b => by
    induction a, b using Quotient.inductionOn₂ with
    | h p q =>
      change (fibreRank (p.add q) z : ℤ) = fibreRank p z + fibreRank q z
      have e : ((p.add q).proj z).trace = (p.proj z).trace + (q.proj z).trace := by
        change (blockMat (p.proj z) (q.proj z)).trace = _
        unfold blockMat
        have re : ∀ M : Matrix (Fin p.n ⊕ Fin q.n) (Fin p.n ⊕ Fin q.n) ℂ,
            (reindex finSumFinEquiv finSumFinEquiv M).trace = M.trace := fun M => by
          simp only [Matrix.trace,Matrix.diag,reindex_apply,submatrix_apply]
          exact Equiv.sum_comp finSumFinEquiv.symm (fun i => M i i)
        rw [re]
        simp only [Matrix.trace,Matrix.diag,Fintype.sum_sum_type,fromBlocks_apply₁₁,
          fromBlocks_apply₂₂]
      rw [trace_fibre,trace_fibre,trace_fibre] at e
      exact_mod_cast e

def rankAt (z : Z) : K Z →+ ℤ := Algebra.GrothendieckAddGroup.lift (classRank z)

omit [CompactSpace Z] in
theorem rankAt_cls (z : Z) (p : Bundle Z) : rankAt z (cls p) = fibreRank p z :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply (classRank z))
    (Quotient.mk _ p)

omit [CompactSpace Z] in
theorem rankAt_pull {Y : Type} [TopologicalSpace Y] (f : C(Y,Z)) (y : Y) (x : K Z) :
    rankAt y (pull f x) = rankAt (f y) x := by
  obtain ⟨p,r,rfl⟩ := exists_bundle_sub x
  rw [map_sub,map_sub,map_sub,pull_cls,pull_cls,rankAt_cls,rankAt_cls,rankAt_cls,rankAt_cls]
  rfl

omit [CompactSpace Z] in
theorem fibreRank_constant (z : Z) (r : ℕ) : fibreRank (constantBundle Z r) z = r := by
  have h := trace_fibre (constantBundle Z r) z
  change (1 : Matrix (Fin r) (Fin r) ℂ).trace = _ at h
  rw [trace_one,Fintype.card_fin] at h
  exact_mod_cast h.symm

omit [CompactSpace Z] in
theorem eq_zero_of_discrete [DiscreteTopology Z] (x : K Z) (h : ∀ z, rankAt z x = 0) : x = 0 := by
  obtain ⟨p,r,rfl⟩ := exists_bundle_sub x
  have e : Equivalent p (constantBundle Z r) := equivalent_of_discrete _ _ fun z => by
    have := h z
    rw [map_sub,rankAt_cls,rankAt_cls,sub_eq_zero] at this
    exact_mod_cast this
  have : cls p = cls (constantBundle Z r) := by
    unfold cls
    exact congrArg _ (Quotient.sound (s := bundleSetoid Z) e)
  rw [this,sub_self]

theorem atMostLine_zero : AtMostLine 0 := by
  intro z z' hz hz' ne
  obtain ⟨N,N0,x,e⟩ := exists_rat z
  obtain ⟨N',N0',x',e'⟩ := exists_rat z'
  set pt : S 0 := ((fun _ => 0 : Fin 0 → ℝ) : S 0) with hpt
  have points : ∀ s : S 0, s = OnePoint.infty ∨ s = pt := by
    intro s
    induction s using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe a =>
      refine Or.inr (congrArg _ (funext fun i => i.elim0))
  have : Finite (S 0) := by
    refine Finite.of_surjective (fun b : Bool => if b then pt else OnePoint.infty) fun s => ?_
    rcases points s with h | h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  have : DiscreteTopology (S 0) := Finite.instDiscreteTopology
  have low : ∀ (w : V (S 0)) (M : ℤ) (y : K (S 0)), Reduced w → M • w = rat (S 0) y →
      rankAt OnePoint.infty y = 0 := by
    intro w M y hw ey
    have h : rat (S 0) (pull (base 0) y) = 0 := by
      rw [← vmap_rat,← ey,map_zsmul,hw,smul_zero]
    obtain ⟨L,L0,hL⟩ := (rat_eq_zero _).mp h
    have h' := congrArg (rankAt OnePoint.infty) hL
    rw [map_zsmul,map_zero,rankAt_pull] at h'
    exact (smul_eq_zero.mp h').resolve_left L0
  have r0 := low z N x hz e
  have r0' := low z' N' x' hz' e'
  set k := rankAt pt x with hk
  set k' := rankAt pt x' with hk'
  have k0 : k' ≠ 0 := by
    intro c
    have x0 : x' = 0 := eq_zero_of_discrete x' fun s => by
      rcases points s with h | h <;> rw [h]
      · exact r0'
      · rw [← hk',c]
    rw [x0,map_zero] at e'
    have : (N' : ℚ) • z' = 0 := by rwa [Int.cast_smul_eq_zsmul]
    exact ne ((smul_eq_zero.mp this).resolve_left (Int.cast_ne_zero.mpr N0'))
  have rel : k' • x = k • x' := by
    refine sub_eq_zero.mp (eq_zero_of_discrete _ fun s => ?_)
    rw [map_sub,map_zsmul,map_zsmul]
    rcases points s with h | h <;> rw [h]
    · rw [r0,r0',smul_zero,smul_zero,sub_zero]
    · rw [← hk,← hk',smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  refine ⟨k' * N,k * N',mul_ne_zero k0 N0,?_⟩
  rw [mul_smul,mul_smul,e,e',← map_zsmul,← map_zsmul,rel]

theorem atMostLine_even (m : ℕ) : AtMostLine (2*m) := by
  induction m with
  | zero => exact atMostLine_zero
  | succ m ih => exact atMostLine_step _ ih

end Novikov.Serre.VectorK
