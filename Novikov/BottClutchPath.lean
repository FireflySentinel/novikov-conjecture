module

public import Novikov.BottCylinder
public import Novikov.BottClutchCompare

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Matrix

namespace Novikov.BottIndex

set_option backward.isDefEq.respectTransparency false

section Path

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [StarRing D]
    [StarModule ℝ D] [ContinuousStar D]

omit [NormedAlgebra ℝ D] [CompleteSpace D] [StarModule ℝ D] in
theorem clutchPair_u (P J : D) (hP : P*P=P) (hPJ : star P*J=J*P)
    (U V : C(I × LoopCircle,D))
    (hUV : ∀ w,U w*V w=1 ∧ V w*U w=1)
    (hUP : ∀ z,Commute (U (1,z)) P) (hUJ : ∀ w,star (U w)*J*U w=J)
    (hJ : star J=J) (hJJ : J*J=1) (z : LoopCircle) :
    (clutchPair P J hP hPJ U V hUV hUP hUJ hJ hJJ).u z=projectedUnitary (U (1,z)) P := rfl

omit [NormedAlgebra ℝ D] [CompleteSpace D] [StarModule ℝ D] in
theorem clutchPair_v (P J : D) (hP : P*P=P) (hPJ : star P*J=J*P)
    (U V : C(I × LoopCircle,D))
    (hUV : ∀ w,U w*V w=1 ∧ V w*U w=1)
    (hUP : ∀ z,Commute (U (1,z)) P) (hUJ : ∀ w,star (U w)*J*U w=J)
    (hJ : star J=J) (hJJ : J*J=1) (z : LoopCircle) :
    (clutchPair P J hP hPJ U V hUV hUP hUJ hJ hJJ).v z=projectedUnitary (V (1,z)) P := rfl

theorem clutchPair_path_compare (P : D) (hP : P*P=P)
    (J : D) (hJ : star J=J) (hJJ : J*J=1) (hPJ : star P*J=J*P)
    (f : C(I × (I × LoopCircle),D)) (hf : ∀ w,f w*f w=f w)
    (hfJ : ∀ w,star (f w)*J=J*f w)
    (hbottom : ∀ s z,f (s,0,z)=P) (htop : ∀ s z,f (s,1,z)=P)
    (U₀ V₀ U₁ V₁ : C(I × LoopCircle,D))
    (hUV₀ : ∀ w,U₀ w*V₀ w=1 ∧ V₀ w*U₀ w=1)
    (hUV₁ : ∀ w,U₁ w*V₁ w=1 ∧ V₁ w*U₁ w=1)
    (hU₀ : ∀ w,U₀ w*P=f (0,w)*U₀ w)
    (hU₁ : ∀ w,U₁ w*P=f (1,w)*U₁ w)
    (hUJ₀ : ∀ w,star (U₀ w)*J*U₀ w=J)
    (hUJ₁ : ∀ w,star (U₁ w)*J*U₁ w=J)
    (hU₀₀ : ∀ z,U₀ (0,z)=1) (hU₁₀ : ∀ z,U₁ (0,z)=1)
    (hU₀P : ∀ z,Commute (U₀ (1,z)) P) (hU₁P : ∀ z,Commute (U₁ (1,z)) P) :
    Nonempty (Path (clutchPair P J hP hPJ U₁ V₁ hUV₁ hU₁P hUJ₁ hJ hJJ)
      (clutchPair P J hP hPJ U₀ V₀ hUV₀ hU₀P hUJ₀ hJ hJJ)) := by
  obtain ⟨T,S,hTS,hTJ,hT₀,hT₁⟩ := projectedUnitary_path_compare P hP J hJ hJJ hPJ f hf hfJ
    hbottom htop U₀ V₀ U₁ V₁ hUV₀ hUV₁ hU₀ hU₁ hUJ₀ hUJ₁ hU₀₀ hU₁₀
  let c (t : I) : RelativePair (ContinuousMap.const LoopCircle J) :=
    ⟨(T.curry t,S.curry t),by
      refine ⟨?_,?_,?_⟩
      · ext z
        exact (hTS (t,z)).1
      · ext z
        exact (hTS (t,z)).2
      · ext z
        change star (T (t,z))*J*T (t,z)=J
        rw [hTJ,mul_assoc,(hTS (t,z)).2,mul_one]⟩
  have hc : Continuous c := (T.curry.continuous.prodMk S.curry.continuous).subtype_mk _
  refine ⟨{ toFun := c, continuous_toFun := hc,source' := ?_,target' := ?_ }⟩
  · apply RelativePair.ext_u
    ext z
    exact (hT₀ z).trans (clutchPair_u P J hP hPJ U₁ V₁ hUV₁ hU₁P hUJ₁ hJ hJJ z).symm
  · apply RelativePair.ext_u
    ext z
    exact (hT₁ z).trans (clutchPair_u P J hP hPJ U₀ V₀ hUV₀ hU₀P hUJ₀ hJ hJJ z).symm

end Path

section HyperbolicTransport

variable {R ι : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R]
    [StarModule ℝ R] [ContinuousStar R] [Fintype ι] [DecidableEq ι]

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [Fintype ι] [DecidableEq ι] in
theorem hyperbolicProjection_continuous {X : Type*} [TopologicalSpace X]
    {q : X → Matrix ι ι R} (hq : Continuous q) : Continuous fun x => hyperbolicProjection (q x) := by
  apply continuous_matrix
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · exact hq.matrix_elem i j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_star.comp (hq.matrix_elem j i)

def hyperbolicCylinder (q : C(Cut.Sphere,Matrix ι ι R)) :
    C(I × LoopCircle,Matrix (ι⊕ι) (ι⊕ι) R) :=
  ⟨fun w => hyperbolicProjection (sphereCylinder q w),
    hyperbolicProjection_continuous (sphereCylinder q).continuous⟩

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [DecidableEq ι] in
theorem hyperbolicCylinder_boundary (q : C(Cut.Sphere,Matrix ι ι R)) (z : LoopCircle) :
    hyperbolicCylinder q (0,z)=hyperbolicProjection (q OnePoint.infty) ∧
      hyperbolicCylinder q (1,z)=hyperbolicProjection (q OnePoint.infty) := by
  change hyperbolicProjection (sphereCylinder q (0,z))=_ ∧
    hyperbolicProjection (sphereCylinder q (1,z))=_
  exact ⟨congrArg hyperbolicProjection (sphereCylinder_bottom q z),
    congrArg hyperbolicProjection (sphereCylinder_top q z)⟩

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [ContinuousStar R] [DecidableEq ι] in
theorem hyperbolicProjection_commute (p : Matrix ι ι R) :
    Commute firstBlock (hyperbolicProjection p) := by
  change firstBlock * hyperbolicProjection p=hyperbolicProjection p*firstBlock
  simp [firstBlock,hyperbolicProjection,fromBlocks_multiply]

end HyperbolicTransport

end Novikov.BottIndex
