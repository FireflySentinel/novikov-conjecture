module

public import Novikov.BottSquare
public import Novikov.BottLoopPair
public import Novikov.BottHyperbolic

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Matrix

namespace Novikov.BottIndex

section Cylinder

variable {D : Type*} [NormedAddCommGroup D]

def sphereSquare (f : C(Cut.Sphere,D)) : C(I × I,D) :=
  ⟨fun st => f (squareToSphere (st.2,st.1)),f.continuous.comp
    (squareToSphere.continuous.comp (continuous_snd.prodMk continuous_fst))⟩

theorem sphereSquare_closed (f : C(Cut.Sphere,D)) (s : I) :
    sphereSquare f (s,0)=sphereSquare f (s,1) := by
  change f (squareToSphere (0,s))=f (squareToSphere (1,s))
  rw [squareToSphere_boundary 0 s (Or.inl rfl),squareToSphere_boundary 1 s (Or.inr (Or.inl rfl))]

def sphereCylinder (f : C(Cut.Sphere,D)) : C(I × LoopCircle,D) :=
  let F := closedLoopFamily (sphereSquare f) (sphereSquare_closed f)
  ⟨fun w => F w.1 w.2,continuous_eval.comp
    (((continuous_closedLoopFamily (sphereSquare f) (sphereSquare_closed f)).comp continuous_fst).prodMk continuous_snd)⟩

theorem sphereCylinder_apply (f : C(Cut.Sphere,D)) (s t : I) :
    sphereCylinder f (s,(t:ℝ))=f (squareToSphere (t,s)) :=
  closedLoopFamily_apply (sphereSquare f) (sphereSquare_closed f) s t

theorem sphereCylinder_bottom (f : C(Cut.Sphere,D)) (z : LoopCircle) :
    sphereCylinder f (0,z)=f OnePoint.infty := by
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  rw [sphereCylinder_apply,squareToSphere_boundary _ _ (Or.inr (Or.inr (Or.inl rfl)))]

theorem sphereCylinder_top (f : C(Cut.Sphere,D)) (z : LoopCircle) :
    sphereCylinder f (1,z)=f OnePoint.infty := by
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  rw [sphereCylinder_apply,squareToSphere_boundary _ _ (Or.inr (Or.inr (Or.inr rfl)))]

def sphereSquareFamily {X : Type*} [TopologicalSpace X] (f : C(X × Cut.Sphere,D)) : C((X × I) × I,D) :=
  ⟨fun w => f (w.1.1,squareToSphere (w.2,w.1.2)),f.continuous.comp
    (continuous_fst.fst.prodMk (squareToSphere.continuous.comp (continuous_snd.prodMk continuous_fst.snd)))⟩

theorem sphereSquareFamily_closed {X : Type*} [TopologicalSpace X] (f : C(X × Cut.Sphere,D)) (w : X × I) :
    sphereSquareFamily f (w,0)=sphereSquareFamily f (w,1) := by
  change f (w.1,squareToSphere (0,w.2))=f (w.1,squareToSphere (1,w.2))
  rw [squareToSphere_boundary 0 w.2 (Or.inl rfl),squareToSphere_boundary 1 w.2 (Or.inr (Or.inl rfl))]

def sphereCylinderFamily {X : Type*} [TopologicalSpace X] (f : C(X × Cut.Sphere,D)) : C(X × (I × LoopCircle),D) :=
  let F := closedLoopFamily (sphereSquareFamily f) (sphereSquareFamily_closed f)
  ⟨fun w => F (w.1,w.2.1) w.2.2,continuous_eval.comp
    (((continuous_closedLoopFamily (sphereSquareFamily f) (sphereSquareFamily_closed f)).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)⟩

theorem sphereCylinderFamily_apply {X : Type*} [TopologicalSpace X] (f : C(X × Cut.Sphere,D))
    (x : X) (s t : I) : sphereCylinderFamily f (x,s,(t:ℝ))=f (x,squareToSphere (t,s)) :=
  closedLoopFamily_apply (sphereSquareFamily f) (sphereSquareFamily_closed f) (x,s) t

theorem sphereCylinderFamily_bottom {X : Type*} [TopologicalSpace X] (f : C(X × Cut.Sphere,D))
    (x : X) (z : LoopCircle) : sphereCylinderFamily f (x,0,z)=f (x,OnePoint.infty) := by
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  rw [sphereCylinderFamily_apply,squareToSphere_boundary _ _ (Or.inr (Or.inr (Or.inl rfl)))]

theorem sphereCylinderFamily_top {X : Type*} [TopologicalSpace X] (f : C(X × Cut.Sphere,D))
    (x : X) (z : LoopCircle) : sphereCylinderFamily f (x,1,z)=f (x,OnePoint.infty) := by
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  rw [sphereCylinderFamily_apply,squareToSphere_boundary _ _ (Or.inr (Or.inr (Or.inr rfl)))]

end Cylinder

section TransportPair

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [StarRing D]
    [StarModule ℝ D] [ContinuousStar D]

def clutchPair (P J : D) (hP : P*P=P) (hPJ : star P*J=J*P)
    (U V : C(I × LoopCircle,D))
    (hUV : ∀ w,U w*V w=1 ∧ V w*U w=1)
    (hUP : ∀ z,Commute (U (1,z)) P) (hUJ : ∀ w,star (U w)*J*U w=J)
    (hJ : star J=J) (hJJ : J*J=1) : RelativePair (ContinuousMap.const LoopCircle J) := by
  let u : C(LoopCircle,D) := ⟨fun z => projectedUnitary (U (1,z)) P,
    ((((U.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const).add
      continuous_const).sub continuous_const)⟩
  let v : C(LoopCircle,D) := ⟨fun z => projectedUnitary (V (1,z)) P,
    ((((V.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const).add
      continuous_const).sub continuous_const)⟩
  have h (z : LoopCircle) := projectedUnitary_inverse _ _ _ hP (hUV (1,z)).1 (hUV (1,z)).2 (hUP z)
  refine ⟨(u,v),?_,?_,?_⟩
  · ext z
    exact (h z).1
  · ext z
    exact (h z).2
  · ext z
    change star (projectedUnitary (U (1,z)) P)*J*projectedUnitary (U (1,z)) P=J
    rw [projectedUnitary_orthogonal _ _ _ _ hP hJ hJJ hPJ (hUV (1,z)).1 (hUV (1,z)).2
      (hUP z) (hUJ (1,z)),mul_assoc,(h z).2,mul_one]

end TransportPair

section Hyperbolic

variable {A ι : Type*} [Ring A] [StarRing A] [Fintype ι]

def hyperbolicFlip : Matrix (ι ⊕ ι) (ι ⊕ ι) A := fromBlocks 1 0 0 (-1)

omit [StarRing A] in
theorem hyperbolicFlip_sq : (hyperbolicFlip (A:=A) (ι:=ι))*hyperbolicFlip=1 := by
  simp [hyperbolicFlip,fromBlocks_multiply]

theorem hyperbolicFlip_antiunitary :
    (hyperbolicFlip (A:=A) (ι:=ι))ᴴ*freeHyperbolicPairing*hyperbolicFlip=-freeHyperbolicPairing := by
  simp [hyperbolicFlip,freeHyperbolicPairing,Matrix.fromBlocks_conjTranspose,fromBlocks_multiply,
    Matrix.fromBlocks_neg]

omit [StarRing A] in
theorem hyperbolicFlip_commute {X : Matrix (ι ⊕ ι) (ι ⊕ ι) A} (h : Commute firstBlock X) :
    Commute hyperbolicFlip X := by
  rw [commute_firstBlock h]
  change fromBlocks 1 0 0 (-1)*fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂=
    fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂*fromBlocks 1 0 0 (-1)
  simp [fromBlocks_multiply]

end Hyperbolic

end Novikov.BottIndex
