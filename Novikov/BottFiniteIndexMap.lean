module

public import Novikov.BottFiniteIndex

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct
open Matrix Bost

namespace Novikov.BottIndex

section StarRing

variable {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]

variable (f : A →+* B) (hs : ∀ x : A, f (star x)=star (f x))

def ringStarHom : A →⋆ₙ+* B where
  toFun := f
  map_zero' := map_zero f
  map_add' := map_add f
  map_mul' := map_mul f
  map_star' := hs

end StarRing

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]
    [NormedRing B] [NormedAlgebra ℂ B] [NormedAlgebra ℝ B] [CompleteSpace B]
    [StarRing B] [StarModule ℂ B] [StarModule ℝ B] [ContinuousStar B]

variable (f : A →+* B) (hs : ∀ x : A, f (star x)=star (f x))

variable (hf : ∃ C : ℝ,∀ x, ‖f x‖ ≤ C*‖x‖) (hlin : ∀ (r : ℝ) (x : A),f (r • x)=r • f x)

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [NormedAlgebra ℂ B] [NormedAlgebra ℝ B] [CompleteSpace B] [StarRing B] [StarModule ℂ B] [StarModule ℝ B] [ContinuousStar B] in
private theorem mappedPairing (m : ℕ) (J : A) :
    f.mapMatrix.mapMatrix (Cut.signedPairing (diag m J))=Cut.signedPairing (diag m (f J)) := by
  ext i j k l
  fin_cases i <;> fin_cases j <;> by_cases h : k=l <;>
    simp [Cut.signedPairing,diag,h]

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [NormedAlgebra ℂ B] [NormedAlgebra ℝ B] [CompleteSpace B] [StarModule ℂ B] [StarModule ℝ B] [ContinuousStar B] in
private theorem mappedReference (m : ℕ) (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (hJ' : star (f J)=f J) (hJJ' : f J*f J=1) :
    (endpointReference m J hJ hJJ).flatten.map (ringStarHom f hs)=
      (endpointReference m (f J) hJ' hJJ').flatten := by
  have hp : f.mapMatrix.mapMatrix (endpointReference m J hJ hJJ).projection=
        (endpointReference m (f J) hJ' hJJ').projection := by
    ext i j k l
    fin_cases i <;> fin_cases j <;> by_cases h : k=l <;>
      simp [endpointReference,endpointData,HermitianFormData.projectionForm,h]
  apply HermitianFormData.ext'
  · ext i j
    exact congrArg (fun q : Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) B) => q i.1 j.1 i.2 j.2) hp
  · have h : f.mapMatrix.mapMatrix ((endpointReference m J hJ hJJ).gram)=
        (endpointReference m (f J) hJ' hJJ').gram := by
      change f.mapMatrix.mapMatrix (Cut.signedPairing (diag m J)*(endpointReference m J hJ hJJ).projection)=_
      rw [map_mul,mappedPairing f m J,hp]
      rfl
    ext i j
    exact congrArg (fun q : Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) B) => q i.1 j.1 i.2 j.2) h
  · have h : f.mapMatrix.mapMatrix ((endpointReference m J hJ hJJ).inverse)=
        (endpointReference m (f J) hJ' hJJ').inverse := by
      change f.mapMatrix.mapMatrix ((endpointReference m J hJ hJJ).projection*Cut.signedPairing (diag m J))=_
      rw [map_mul,mappedPairing f m J,hp]
      rfl
    ext i j
    exact congrArg (fun q : Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) B) => q i.1 j.1 i.2 j.2) h

include hlin in
theorem finiteIndexForm_map (m : ℕ) (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (hJ' : star (f J)=f J) (hJJ' : f J*f J=1)
    (a : Laurent A) (ha : indexAdmissible m J a) (hb : indexAdmissible m (f J) (ringLaurentMap f hf a)) :
    (finiteIndexForm m J hJ hJJ a ha).flatten.map (ringStarHom f hs)=
      (finiteIndexForm m (f J) hJ' hJJ' (ringLaurentMap f hf a) hb).flatten := by
  let P := finiteIndexForm m J hJ hJJ a ha
  let Q := finiteIndexForm m (f J) hJ' hJJ' (ringLaurentMap f hf a) hb
  have hp : f.mapMatrix.mapMatrix P.projection=Q.projection := by
    change f.mapMatrix.mapMatrix (correctedColumn m a (sharpLaurent J a))=
      correctedColumn m (ringLaurentMap f hf a) (sharpLaurent (f J) (ringLaurentMap f hf a))
    rw [correctedColumn_map f hlin hf (Ell1.continuous_of_bounded f.toAddMonoidHom hf) m a (sharpLaurent J a) ha]
    rw [← ringLaurentMap_sharp f hf hs]
    rfl
  have hg : f.mapMatrix.mapMatrix P.gram=Q.gram := by
    change f.mapMatrix.mapMatrix (Cut.signedPairing (diag m J)*P.projection)=_
    rw [map_mul,mappedPairing f m J,hp]
    rfl
  have hi : f.mapMatrix.mapMatrix P.inverse=Q.inverse := by
    change f.mapMatrix.mapMatrix (P.projection*Cut.signedPairing (diag m J))=_
    rw [map_mul,mappedPairing f m J,hp]
    rfl
  apply HermitianFormData.ext'
  · ext i j
    exact congrArg (fun q : Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) B) => q i.1 j.1 i.2 j.2) hp
  · ext i j
    exact congrArg (fun q : Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) B) => q i.1 j.1 i.2 j.2) hg
  · ext i j
    exact congrArg (fun q : Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) B) => q i.1 j.1 i.2 j.2) hi

include hlin in
theorem finiteIndexClass_map (m : ℕ) (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (hJ' : star (f J)=f J) (hJJ' : f J*f J=1)
    (a : Laurent A) (ha : indexAdmissible m J a) (hb : indexAdmissible m (f J) (ringLaurentMap f hf a)) :
    Witt.map (ringStarHom f hs) (finiteIndexClass m J hJ hJJ a ha)=
      finiteIndexClass m (f J) hJ' hJJ' (ringLaurentMap f hf a) hb := by
  unfold finiteIndexClass
  simp only [map_sub,Witt.flatten_ofData,Witt.map_ofData]
  rw [finiteIndexForm_map f hs hf hlin m J hJ hJJ hJ' hJJ' a ha hb,mappedReference f hs m J hJ hJJ hJ' hJJ']

end Novikov.BottIndex
