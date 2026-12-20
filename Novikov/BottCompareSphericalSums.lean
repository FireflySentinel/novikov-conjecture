module

public import Novikov.BottSphericalForm
public import Novikov.BottStableIndexData

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix Bost

namespace Novikov.BottIndex

set_option backward.isDefEq.respectTransparency false

universe u

variable {R : Type u} {d e f g : Type}
    [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype f] [DecidableEq f] [Fintype g] [DecidableEq g]

local instance compareSphericalCoefficientStar : ContinuousStar C(Sphere,R) :=
  ⟨by apply ContinuousMap.continuous_of_continuous_uncurry; exact continuous_star.comp continuous_eval⟩

local instance compareSphericalMatrixTopology (k : Type*) [Fintype k] [DecidableEq k] : TopologicalSpace (Matrix k k R) :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
      (Matrix.linftyOpNormedRing : NormedRing (Matrix k k R))))))

local instance compareSphericalMatrixStar (k : Type*) [Fintype k] [DecidableEq k] : ContinuousStar (Matrix k k R) :=
  inferInstanceAs (@ContinuousStar (Matrix k k R) instTopologicalSpaceMatrix inferInstance)

def SphericalForm.indexFamily (a : SphericalForm R d) : IndexLoopFamily.{u} :=
  indexFamilyOfRelativePair a.pairing a.selfAdjoint a.involution a.clutch

def SphericalForm.index (a : SphericalForm R d) (m N : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (h : indexAdmissible m a.pairing (sampledLaurent F c N a.pairing a.clutch.u)) : RationalWitt R :=
  sampledMatrixIndex m N F c a.pairing a.selfAdjoint a.involution a.clutch.u h

theorem SphericalForm.index_sum (a : SphericalForm R d) (b : SphericalForm R e)
    (m N r : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (hm : 4*N ≤ m)
    (hs : indexAdmissible m (a.sum b).pairing (sampledLaurent F c N (a.sum b).pairing (a.sum b).clutch.u))
    (ha : indexAdmissible m a.pairing (sampledLaurent F c N a.pairing a.clutch.u))
    (hb : indexAdmissible m b.pairing (sampledLaurent F c N b.pairing b.clutch.u))
    (h : (indexFamilyProduct a.selfAdjoint a.involution b.selfAdjoint b.involution a.clutch b.clutch).Good r F c N) :
    (a.sum b).index m N F c hs=a.index m N F c ha+b.index m N F c hb := by
  have hGood : polarSamplingGood F c (a.pairing,b.pairing) (loopPair a.clutch.u b.clutch.u) r := h.1 0
  have hpair : indexAdmissible m (a.pairing,b.pairing)
      (sampledLaurent F c N (a.pairing,b.pairing) (loopPair a.clutch.u b.clutch.u)) := h.2 N le_rfl m hm 0
  have hsum : (a.sum b).clutch.u=blockLoop a.clutch.u b.clutch.u := by
    have hh := a.sum_clutch b
    exact congrArg (fun x : RelativePair (ContinuousMap.const LoopCircle (blockPair a.pairing b.pairing)) => x.u) hh
  have h' : indexAdmissible m (blockPair a.pairing b.pairing)
      (sampledLaurent F c N (blockPair a.pairing b.pairing) (blockLoop a.clutch.u b.clutch.u)) := by
    rw [← hsum]; exact hs
  have hh := sampledMatrixIndex_block m N F c a.pairing b.pairing a.selfAdjoint a.involution
    b.selfAdjoint b.involution a.clutch.u b.clutch.u r hGood ha hb hpair h'
  unfold SphericalForm.index
  have hEq : sampledMatrixIndex m N F c (a.sum b).pairing (a.sum b).selfAdjoint
      (a.sum b).involution (a.sum b).clutch.u hs=
    sampledMatrixIndex m N F c (blockPair a.pairing b.pairing)
      (blockPair_selfAdjoint _ _ a.selfAdjoint b.selfAdjoint)
      (blockPair_square _ _ a.involution b.involution) (blockLoop a.clutch.u b.clutch.u) h' := by
    generalize he : (a.sum b).clutch.u=u at hs ⊢
    rw [he] at hsum
    subst u
    rfl
  exact hEq.trans hh

theorem compareSphericalSums (a : SphericalForm R d) (b : SphericalForm R e) (x : SphericalForm R f) (y : SphericalForm R g)
    (h : Witt.ofData a.data+Witt.ofData b.data=Witt.ofData x.data+Witt.ofData y.data)
    (extra : List IndexLoopFamily.{u}) :
    ∃ (r N m : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ), 1 ≤ N ∧ 4*N ≤ m ∧
      (∀ s∈extra,s.Good r F c N) ∧
      ∃ (ha : indexAdmissible m a.pairing (sampledLaurent F c N a.pairing a.clutch.u))
        (hb : indexAdmissible m b.pairing (sampledLaurent F c N b.pairing b.clutch.u))
        (hx : indexAdmissible m x.pairing (sampledLaurent F c N x.pairing x.clutch.u))
        (hy : indexAdmissible m y.pairing (sampledLaurent F c N y.pairing y.clutch.u)),
        a.index m N F c ha+b.index m N F c hb=x.index m N F c hx+y.index m N F c hy := by
  have he : Witt.ofData (a.sum b).data=Witt.ofData (x.sum y).data := by
    simpa only [SphericalForm.sum_data,Witt.ofData_sum] using h
  let P := a.sum b
  let Q := x.sum y
  have H : StableClutchData P.pairing Q.pairing P.clutch Q.clutch := P.stableClutchData_of_class Q he
  let s := indexFamilyProduct a.selfAdjoint a.involution b.selfAdjoint b.involution a.clutch b.clutch
  let t := indexFamilyProduct x.selfAdjoint x.involution y.selfAdjoint y.involution x.clutch y.clutch
  let spec := [a.indexFamily,b.indexFamily,x.indexFamily,y.indexFamily,s,t]++extra
  obtain ⟨r,N,m,F,c,hN,hm,hGood,hP,hQ,hI⟩ :=
    compareStableClutchData_sampledIndex P.pairing Q.pairing P.selfAdjoint P.involution Q.selfAdjoint Q.involution
      P.clutch Q.clutch H spec
  have ha : indexAdmissible m a.pairing (sampledLaurent F c N a.pairing a.clutch.u) :=
    (hGood a.indexFamily (by simp [spec])).2 N le_rfl m hm 0
  have hb : indexAdmissible m b.pairing (sampledLaurent F c N b.pairing b.clutch.u) :=
    (hGood b.indexFamily (by simp [spec])).2 N le_rfl m hm 0
  have hx : indexAdmissible m x.pairing (sampledLaurent F c N x.pairing x.clutch.u) :=
    (hGood x.indexFamily (by simp [spec])).2 N le_rfl m hm 0
  have hy : indexAdmissible m y.pairing (sampledLaurent F c N y.pairing y.clutch.u) :=
    (hGood y.indexFamily (by simp [spec])).2 N le_rfl m hm 0
  have hs := SphericalForm.index_sum a b m N r F c hm hP ha hb (hGood s (by simp [spec]))
  have ht := SphericalForm.index_sum x y m N r F c hm hQ hx hy (hGood t (by simp [spec]))
  refine ⟨r,N,m,F,c,hN,hm,fun z hz=>hGood z (List.mem_append.mpr (Or.inr hz)),ha,hb,hx,hy,?_⟩
  exact hs.symm.trans (hI.trans ht)

end Novikov.BottIndex
