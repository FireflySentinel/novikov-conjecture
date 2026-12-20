module

public import Mathlib
public import NovikovDefinitions.BottLine
public import NovikovDefinitions.BottProduct

@[expose] public section

noncomputable section

open scoped Classical Matrix TensorProduct
open Matrix Novikov.Cut

namespace Novikov.BottPeriodicity

def constantStar (Y R : Type*) [TopologicalSpace Y] [NormedRing R] [StarRing R] [ContinuousStar R] :
    R →⋆ₙ+* C(Y,R) where
  toFun := ContinuousMap.const Y
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

def evaluationStar (Y R : Type*) [TopologicalSpace Y] [NormedRing R] [StarRing R] [ContinuousStar R] (x : Y) :
    C(Y,R) →⋆ₙ+* R where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

section Beta

variable (R : Type*) [NormedRing R] [NormedAlgebra ℂ R] [StarRing R]
  [StarModule ℂ R] [ContinuousStar R]

def betaExterior {δ : ℝ} (hδ : 0 < δ) : Witt R →+ Witt C(Sphere,R) :=
  ((Witt.exterior (lineForm hδ)) - (Witt.exterior scalarReferenceForm)).comp
    (Witt.map (constantStar Sphere R))

def betaRational {δ : ℝ} (hδ : 0 < δ) :
    RationalWitt R →ₗ[ℤ] RationalWitt C(Sphere,R) :=
  TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) (betaExterior R hδ).toIntLinearMap

end Beta

end Novikov.BottPeriodicity

namespace Novikov.Cut

open BottPeriodicity

abbrev Sigma (n : ℕ) := Fin n → Sphere

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R] [ContinuousStar R] [NormedStarGroup R]

def collapseCoord {n : ℕ} (j : Fin n) (x : Sigma n) : Sigma n :=
  fun k => if k=j then OnePoint.infty else x k

def collapseStar {n : ℕ} (j : Fin n) : C(Sigma n,R) →⋆ₙ+* C(Sigma n,R) where
  toFun f := f.comp ⟨collapseCoord j,by
    apply continuous_pi
    intro k
    by_cases h : k=j
    · simp [collapseCoord,h,continuous_const]
    · simp [collapseCoord,h,continuous_apply]⟩
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

def splitLast (n : ℕ) (x : Sigma (n+1)) : Sphere × Sigma n :=
  (x (Fin.last n),fun k=>x k.castSucc)

def joinStar (n : ℕ) : C(Sphere,C(Sigma n,R)) →⋆ₙ+* C(Sigma (n+1),R) where
  toFun f := f.uncurry.comp ⟨splitLast n,(continuous_apply (Fin.last n)).prodMk (continuous_pi fun k=>continuous_apply k.castSucc)⟩
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

def betaStep (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : Witt C(Sigma n,R) →+ Witt C(Sigma (n+1),R) :=
  (Witt.map (joinStar n)).comp (betaExterior C(Sigma n,R) hδ)

def reduceCoord {n : ℕ} (j : Fin n) : Witt C(Sigma n,R) →+ Witt C(Sigma n,R) :=
  AddMonoidHom.id _ - Witt.map (collapseStar j)

def reducePartial (n : ℕ) : ℕ → (Witt C(Sigma n,R) →+ Witt C(Sigma n,R))
  | 0 => AddMonoidHom.id _
  | k+1 => if hk : k < n then (reduceCoord (⟨k,hk⟩:Fin n)).comp (reducePartial n k)
      else reducePartial n k

def fullyReduced (n : ℕ) : Witt C(Sigma n,R) →+ Witt C(Sigma n,R) := reducePartial n n

def betaIteration {δ : ℝ} (hδ : 0 < δ) :
    (n : ℕ) → Witt R →+ Witt C(Sigma n,R)
  | 0 => Witt.map (constantStar (Sigma 0) R)
  | n+1 => (betaStep n hδ).comp (betaIteration hδ n)

variable {ι : Type*}

def constantMatrix (J : Matrix ι ι R) (Y : Type*) [TopologicalSpace Y] :
    Matrix ι ι C(Y,R) := J.map (constantStar Y R)

end Novikov.Cut
