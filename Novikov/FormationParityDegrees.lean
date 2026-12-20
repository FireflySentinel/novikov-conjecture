module

public import Novikov.FormationParityFold

@[expose] public section

noncomputable section

open scoped Classical

namespace Novikov.AdditiveAdjoint

def formationDegreeInterval (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) ((N:ℤ)+3)

abbrev formationEvenDegree (N : ℕ) := ↥((formationDegreeInterval N).filter Even)
abbrev formationOddDegree (N : ℕ) := ↥((formationDegreeInterval N).filter (fun i => ¬Even i))

def formationEvenEmbedding (N : ℕ) : formationEvenDegree N ↪ ℤ := ⟨Subtype.val,Subtype.val_injective⟩
def formationOddEmbedding (N : ℕ) : formationOddDegree N ↪ ℤ := ⟨Subtype.val,Subtype.val_injective⟩

theorem formationDegreeInterval_reverse (N : ℕ) (i : ℤ) :
    3-i ∈ formationDegreeInterval N ↔ i ∈ formationDegreeInterval N := by
  simp only [formationDegreeInterval,Finset.mem_Icc]
  omega

theorem formationDegreeParity_reverse (i : ℤ) : Even (3-i) ↔ ¬Even i := by
  simp only [Int.even_iff]
  omega

def formationDegreeReverse (N : ℕ) : formationEvenDegree N ≃ formationOddDegree N where
  toFun i := ⟨3-i.val,by
    have hi := Finset.mem_filter.mp i.property
    exact Finset.mem_filter.mpr ⟨(formationDegreeInterval_reverse N _).mpr hi.1,
      fun h => ((formationDegreeParity_reverse _).mp h) hi.2⟩⟩
  invFun j := ⟨3-j.val,by
    have hj := Finset.mem_filter.mp j.property
    exact Finset.mem_filter.mpr ⟨(formationDegreeInterval_reverse N _).mpr hj.1,
      (formationDegreeParity_reverse _).mpr hj.2⟩⟩
  left_inv i := Subtype.ext (by change 3-(3-i.val)=i.val; omega)
  right_inv i := Subtype.ext (by change 3-(3-i.val)=i.val; omega)

def formationDegreeTwo (N : ℕ) : formationEvenDegree N := ⟨2,by
  simp [formationDegreeInterval,Int.even_iff]
  omega⟩

def formationDegreeOne (N : ℕ) : formationOddDegree N := ⟨1,by
  simp [formationDegreeInterval,Int.even_iff]
  omega⟩

end Novikov.AdditiveAdjoint
