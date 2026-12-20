module

public import Novikov.LFormationMatrixIso
public import Novikov.LFormationRelative

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Filter Matrix
open scoped Classical Matrix Matrix.Norms.Operator Topology

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint

variable {R : Type} [NormedRing R] [StarRing R] [ContinuousStar R]
  {Z : Type*} {l : Filter Z} {P Q S : Karoubi (RingFree R)}

abbrev MatrixHomTendsto (f : Z → (P ⟶ Q)) (l : Filter Z) (a : P ⟶ Q) : Prop :=
  Tendsto (fun z => projectiveMorphismMatrix (f z)) l (𝓝 (projectiveMorphismMatrix a))

omit [StarRing R] [ContinuousStar R] in
theorem MatrixHomTendsto_const (a : P ⟶ Q) :
    MatrixHomTendsto (fun _ : Z => a) l a := tendsto_const_nhds

omit [StarRing R] [ContinuousStar R] in
theorem MatrixHomTendsto_comp {f : Z → (P ⟶ Q)} {g : Z → (Q ⟶ S)}
    {a : P ⟶ Q} {b : Q ⟶ S} (hf : MatrixHomTendsto f l a) (hg : MatrixHomTendsto g l b) :
    MatrixHomTendsto (fun z => f z≫g z) l (a≫b) := by
  have h : Continuous (fun x : Matrix S.X.ι Q.X.ι R × Matrix Q.X.ι P.X.ι R => x.1*x.2) :=
    continuous_fst.matrix_mul continuous_snd
  unfold MatrixHomTendsto
  simp only [projectiveMorphismMatrix_comp]
  exact h.continuousAt.tendsto.comp (hg.prodMk_nhds hf)

omit [StarRing R] [ContinuousStar R] in
theorem MatrixHomTendsto_add {f g : Z → (P ⟶ Q)} {a b : P ⟶ Q}
    (hf : MatrixHomTendsto f l a) (hg : MatrixHomTendsto g l b) :
    MatrixHomTendsto (fun z => f z+g z) l (a+b) := hf.add hg

omit [StarRing R] [ContinuousStar R] in
theorem MatrixHomTendsto_sub {f g : Z → (P ⟶ Q)} {a b : P ⟶ Q}
    (hf : MatrixHomTendsto f l a) (hg : MatrixHomTendsto g l b) :
    MatrixHomTendsto (fun z => f z-g z) l (a-b) := by
  have h (x y : P ⟶ Q) : projectiveMorphismMatrix (x-y)=projectiveMorphismMatrix x-projectiveMorphismMatrix y := by
    ext i j
    simp only [projectiveMorphismMatrix,matrixHom,sub_eq_add_neg,Matrix.add_apply,Matrix.neg_apply]
    rfl
  unfold MatrixHomTendsto
  simp only [h]
  exact hf.sub hg

theorem MatrixHomTendsto_adjoint {f : Z → (P ⟶ Q)} {a : P ⟶ Q}
    (hf : MatrixHomTendsto f l a) :
    MatrixHomTendsto (fun z => projectiveAdjoint (ringAdjoint R) (f z)) l
      (projectiveAdjoint (ringAdjoint R) a) := by
  have h : Continuous (fun x : Matrix Q.X.ι P.X.ι R => xᴴ) :=
    continuous_matrix fun i j => continuous_star.comp (continuous_id.matrix_elem j i)
  exact h.continuousAt.tendsto.comp hf

theorem MatrixHomTendsto_transpose {f : Z → (projectiveDualObj (ringAdjoint R) P ⟶ Q)}
    {a : projectiveDualObj (ringAdjoint R) P ⟶ Q} (hf : MatrixHomTendsto f l a) :
    MatrixHomTendsto (fun z => pairingTranspose (ringAdjoint R) (f z)) l
      (pairingTranspose (ringAdjoint R) a) := by
  have h : Continuous (fun x : Matrix Q.X.ι P.X.ι R => xᴴ) :=
    continuous_matrix fun i j => continuous_star.comp (continuous_id.matrix_elem j i)
  exact h.continuousAt.tendsto.comp hf

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

omit [StarRing R] [ContinuousStar R] in
theorem MatrixHomTendsto_lift {f : Z → (P ⟶ Q)} {g : Z → (P ⟶ S)} {a : P ⟶ Q} {b : P ⟶ S}
    (hf : MatrixHomTendsto f l a) (hg : MatrixHomTendsto g l b) :
    MatrixHomTendsto (fun z => biprod.lift (f z) (g z)) l (biprod.lift a b) := by
  simpa only [biprod.lift_eq] using
    MatrixHomTendsto_add (MatrixHomTendsto_comp hf (MatrixHomTendsto_const biprod.inl))
      (MatrixHomTendsto_comp hg (MatrixHomTendsto_const biprod.inr))

omit [StarRing R] [ContinuousStar R] in
theorem MatrixHomTendsto_desc {f : Z → (P ⟶ S)} {g : Z → (Q ⟶ S)} {a : P ⟶ S} {b : Q ⟶ S}
    (hf : MatrixHomTendsto f l a) (hg : MatrixHomTendsto g l b) :
    MatrixHomTendsto (fun z => biprod.desc (f z) (g z)) l (biprod.desc a b) := by
  simpa only [biprod.desc_eq] using
    MatrixHomTendsto_add (MatrixHomTendsto_comp (MatrixHomTendsto_const biprod.fst) hf)
      (MatrixHomTendsto_comp (MatrixHomTendsto_const biprod.snd) hg)

end Novikov
