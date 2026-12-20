module

public import Novikov.BottMatrixIndex
public import Novikov.BottIndexFamily
public import Novikov.BottGeneralStableClutch

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix Bost

namespace Novikov.BottIndex

universe u

set_option backward.isDefEq.respectTransparency false

section Product

variable {A B : Type*} [NormedRing A] [NormedRing B] [StarRing A] [StarRing B] [ContinuousStar A] [ContinuousStar B]

def relativePairProduct {J : A} {K : B} (x : RelativePair (ContinuousMap.const LoopCircle J))
    (y : RelativePair (ContinuousMap.const LoopCircle K)) : RelativePair (ContinuousMap.const LoopCircle (J,K)) := by
  refine ⟨(loopPair x.u y.u,loopPair x.v y.v),?_,?_,?_⟩
  · apply ContinuousMap.ext
    intro t
    apply Prod.ext
    · exact congrArg (fun a : C(LoopCircle,A) => a t) x.uv
    · exact congrArg (fun a : C(LoopCircle,B) => a t) y.uv
  · apply ContinuousMap.ext
    intro t
    apply Prod.ext
    · exact congrArg (fun a : C(LoopCircle,A) => a t) x.vu
    · exact congrArg (fun a : C(LoopCircle,B) => a t) y.vu
  · apply ContinuousMap.ext
    intro t
    apply Prod.ext
    · exact congrArg (fun a : C(LoopCircle,A) => a t) x.unitary
    · exact congrArg (fun a : C(LoopCircle,B) => a t) y.unitary

end Product

section Matrix

variable {R : Type u} {ι κ μ ν : Type} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]

local instance stableIndexMatrixTopology (d : Type*) [Fintype d] [DecidableEq d] : TopologicalSpace (Matrix d d R) :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
      (Matrix.linftyOpNormedRing : NormedRing (Matrix d d R))))))

local instance stableIndexMatrixStar (d : Type*) [Fintype d] [DecidableEq d] : ContinuousStar (Matrix d d R) :=
  inferInstanceAs (@ContinuousStar (Matrix d d R) instTopologicalSpaceMatrix inferInstance)

local notation "D" => Matrix ((ι⊕κ)⊕(μ⊕ν)) ((ι⊕κ)⊕(μ⊕ν)) R

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem blockPair_selfAdjoint (J : Matrix ι ι R) (K : Matrix κ κ R) (hJ : Jᴴ=J) (hK : Kᴴ=K) :
    (blockPair J K)ᴴ=blockPair J K := by simp [blockPair,Matrix.fromBlocks_conjTranspose,hJ,hK]

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] in
theorem blockPair_square (J : Matrix ι ι R) (K : Matrix κ κ R) (hJ : J*J=1) (hK : K*K=1) :
    blockPair J K*blockPair J K=1 := by simp [blockPair,Matrix.fromBlocks_multiply,hJ,hK]

def indexFamilyProduct {J : Matrix ι ι R} {K : Matrix κ κ R} (hJ : Jᴴ=J) (hJJ : J*J=1) (hK : Kᴴ=K) (hKK : K*K=1)
    (x : RelativePair (ContinuousMap.const LoopCircle J)) (y : RelativePair (ContinuousMap.const LoopCircle K)) : IndexLoopFamily.{u} :=
  indexFamilyOfRelativePair (J,K) (Prod.ext hJ hK) (Prod.ext hJJ hKK) (relativePairProduct x y)

theorem indexFamilyGood_mono (s : IndexLoopFamily.{u}) (r N N' : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (h : s.Good r F c N) (hN : N ≤ N') : s.Good r F c N' :=
  ⟨h.1,fun n hn m hm x => h.2 n (hN.trans hn) m hm x⟩

theorem compareStableClutch_sampledIndex
    (J : Matrix ι ι R) (K : Matrix κ κ R) (L : Matrix μ μ R) (M : Matrix ν ν R)
    (hJ : Jᴴ=J) (hJJ : J*J=1) (hK : Kᴴ=K) (hKK : K*K=1)
    (hL : Lᴴ=L) (hLL : L*L=1) (hM : Mᴴ=M) (hMM : M*M=1)
    (S : D) (hS : S*S=1) (hSJ : star S*blockPair (blockPair J K) (blockPair L M)*S=blockPair (blockPair J K) (blockPair L M))
    (x : RelativePair (ContinuousMap.const LoopCircle J)) (y : RelativePair (ContinuousMap.const LoopCircle K))
    (z : RelativePair (ContinuousMap.const LoopCircle L)) (w : RelativePair (ContinuousMap.const LoopCircle M))
    (Fy : Matrix κ κ R) (Fw : Matrix ν ν R)
    (hFy : Fy*Fy=1) (hFyStar : Fyᴴ=Fy) (hFyJ : star Fy*K*Fy=-K) (hy : ∀ t,Commute Fy (y.u t))
    (hFw : Fw*Fw=1) (hFwStar : Fwᴴ=Fw) (hFwJ : star Fw*M*Fw=-M) (hw : ∀ t,Commute Fw (w.u t))
    (H : Path (conjugateRelativePair (blockRelativePair (blockRelativePair x y)
        (RelativePair.one (ContinuousMap.const LoopCircle (blockPair L M)))) S hS hSJ)
      (blockRelativePair (RelativePair.one (ContinuousMap.const LoopCircle (blockPair J K))) (blockRelativePair z w)))
    (extra : List IndexLoopFamily.{u}) :
    ∃ (r N m : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ), 1 ≤ N ∧ 4*N ≤ m ∧
      (∀ s∈extra,s.Good r F c N) ∧
      ∃ (hx : indexAdmissible m J (sampledLaurent F c N J x.u))
        (hz : indexAdmissible m L (sampledLaurent F c N L z.u)),
        sampledMatrixIndex m N F c J hJ hJJ x.u hx=sampledMatrixIndex m N F c L hL hLL z.u hz := by
  let J₁ := blockPair J K
  let J₂ := blockPair L M
  let J₃ := blockPair J₁ J₂
  have hJ₁ : J₁ᴴ=J₁ := blockPair_selfAdjoint J K hJ hK
  have hJJ₁ : J₁*J₁=1 := blockPair_square J K hJJ hKK
  have hJ₂ : J₂ᴴ=J₂ := blockPair_selfAdjoint L M hL hM
  have hJJ₂ : J₂*J₂=1 := blockPair_square L M hLL hMM
  have hJ₃ : J₃ᴴ=J₃ := blockPair_selfAdjoint J₁ J₂ hJ₁ hJ₂
  have hJJ₃ : J₃*J₃=1 := blockPair_square J₁ J₂ hJJ₁ hJJ₂
  let a := blockRelativePair x y
  let b := blockRelativePair z w
  let ea := RelativePair.one (ContinuousMap.const LoopCircle J₁)
  let eb := RelativePair.one (ContinuousMap.const LoopCircle J₂)
  let U := blockRelativePair a eb
  let V := blockRelativePair ea b
  let UH := conjugateRelativePair U S hS hSJ
  let sx := indexFamilyOfRelativePair J hJ hJJ x
  let sy := indexFamilyOfRelativePair K hK hKK y
  let sz := indexFamilyOfRelativePair L hL hLL z
  let sw := indexFamilyOfRelativePair M hM hMM w
  let sa := indexFamilyOfRelativePair J₁ hJ₁ hJJ₁ a
  let sb := indexFamilyOfRelativePair J₂ hJ₂ hJJ₂ b
  let sea := indexFamilyOfRelativePair J₁ hJ₁ hJJ₁ ea
  let seb := indexFamilyOfRelativePair J₂ hJ₂ hJJ₂ eb
  let sU := indexFamilyOfRelativePair J₃ hJ₃ hJJ₃ U
  let sV := indexFamilyOfRelativePair J₃ hJ₃ hJJ₃ V
  let sUH := indexFamilyOfRelativePair J₃ hJ₃ hJJ₃ UH
  let sH := indexFamilyOfRelativePath J₃ hJ₃ hJJ₃ H H.continuous
  let sx_y := indexFamilyProduct hJ hJJ hK hKK x y
  let sz_w := indexFamilyProduct hL hLL hM hMM z w
  let sa_eb := indexFamilyProduct hJ₁ hJJ₁ hJ₂ hJJ₂ a eb
  let sea_b := indexFamilyProduct hJ₁ hJJ₁ hJ₂ hJJ₂ ea b
  let specs := [sx,sy,sz,sw,sa,sb,sea,seb,sU,sV,sUH,sH,sx_y,sz_w,sa_eb,sea_b]++extra
  obtain ⟨r,F,c,N₀,hall⟩ := exists_indexLoopFamilyGood specs
  let N := max 1 N₀
  let m := 4*N+1
  have hN : N₀ ≤ N := le_max_right _ _
  have hm : 4*N ≤ m := by dsimp [m]; omega
  have hall' (s : IndexLoopFamily.{u}) (hs : s∈specs) : s.Good r F c N :=
    indexFamilyGood_mono s r N₀ N F c (hall s hs) hN
  have gx := (hall' sx (by simp [specs])).1 0
  have gy := (hall' sy (by simp [specs])).1 0
  have gz := (hall' sz (by simp [specs])).1 0
  have gw := (hall' sw (by simp [specs])).1 0
  have ga := (hall' sa (by simp [specs])).1 0
  have gb := (hall' sb (by simp [specs])).1 0
  have gU := (hall' sU (by simp [specs])).1 0
  have gxy := (hall' sx_y (by simp [specs])).1 0
  have gzw := (hall' sz_w (by simp [specs])).1 0
  have gaeb := (hall' sa_eb (by simp [specs])).1 0
  have geab := (hall' sea_b (by simp [specs])).1 0
  have gH t := (hall' sH (by simp [specs])).1 t
  have hx := (hall' sx (by simp [specs])).2 N le_rfl m hm 0
  have hy₀ := (hall' sy (by simp [specs])).2 N le_rfl m hm 0
  have hz := (hall' sz (by simp [specs])).2 N le_rfl m hm 0
  have hw₀ := (hall' sw (by simp [specs])).2 N le_rfl m hm 0
  have ha := (hall' sa (by simp [specs])).2 N le_rfl m hm 0
  have hb := (hall' sb (by simp [specs])).2 N le_rfl m hm 0
  have hea := (hall' sea (by simp [specs])).2 N le_rfl m hm 0
  have heb := (hall' seb (by simp [specs])).2 N le_rfl m hm 0
  have hU := (hall' sU (by simp [specs])).2 N le_rfl m hm 0
  have hV := (hall' sV (by simp [specs])).2 N le_rfl m hm 0
  have hUH := (hall' sUH (by simp [specs])).2 N le_rfl m hm 0
  have hxy := (hall' sx_y (by simp [specs])).2 N le_rfl m hm 0
  have hzw := (hall' sz_w (by simp [specs])).2 N le_rfl m hm 0
  have haeb := (hall' sa_eb (by simp [specs])).2 N le_rfl m hm 0
  have heab := (hall' sea_b (by simp [specs])).2 N le_rfl m hm 0
  have hH t := (hall' sH (by simp [specs])).2 N le_rfl m hm t
  change indexAdmissible m J (sampledLaurent F c N J x.u) at hx
  change indexAdmissible m L (sampledLaurent F c N L z.u) at hz
  refine ⟨r,N,m,F,c,le_max_left _ _,hm,fun s hs => hall' s (List.mem_append.mpr (Or.inr hs)),hx,hz,?_⟩
  let Ix := sampledMatrixIndex m N F c J hJ hJJ x.u hx
  let Iy := sampledMatrixIndex m N F c K hK hKK y.u hy₀
  let Iz := sampledMatrixIndex m N F c L hL hLL z.u hz
  let Iw := sampledMatrixIndex m N F c M hM hMM w.u hw₀
  let Ia := sampledMatrixIndex m N F c J₁ hJ₁ hJJ₁ a.u ha
  let Ib := sampledMatrixIndex m N F c J₂ hJ₂ hJJ₂ b.u hb
  let Iea := sampledMatrixIndex m N F c J₁ hJ₁ hJJ₁ ea.u hea
  let Ieb := sampledMatrixIndex m N F c J₂ hJ₂ hJJ₂ eb.u heb
  let IU := sampledMatrixIndex m N F c J₃ hJ₃ hJJ₃ U.u hU
  let IV := sampledMatrixIndex m N F c J₃ hJ₃ hJJ₃ V.u hV
  let IUS := sampledMatrixIndex m N F c J₃ hJ₃ hJJ₃ UH.u hUH
  have hIa : Ia=Ix+Iy := sampledMatrixIndex_block m N F c J K hJ hJJ hK hKK x.u y.u r gxy hx hy₀ hxy ha
  have hIb : Ib=Iz+Iw := sampledMatrixIndex_block m N F c L M hL hLL hM hMM z.u w.u r gzw hz hw₀ hzw hb
  have hIU : IU=Ia+Ieb := sampledMatrixIndex_block m N F c J₁ J₂ hJ₁ hJJ₁ hJ₂ hJJ₂ a.u eb.u r gaeb ha heb haeb hU
  have hIV : IV=Iea+Ib := sampledMatrixIndex_block m N F c J₁ J₂ hJ₁ hJJ₁ hJ₂ hJJ₂ ea.u b.u r geab hea hb heab hV
  have hIea : Iea=0 := sampledMatrixIndex_one m N F c J₁ hJ₁ hJJ₁ hea
  have hIeb : Ieb=0 := sampledMatrixIndex_one m N F c J₂ hJ₂ hJJ₂ heb
  have hIy : Iy=0 := sampledMatrixIndex_antiunitary m N F c K Fy hK hKK hFy hFyStar hFyJ y.u r gy hy hy₀
  have hIw : Iw=0 := sampledMatrixIndex_antiunitary m N F c M Fw hM hMM hFw hFwStar hFwJ w.u r gw hw hw₀
  have hconj : IUS=IU := sampledMatrixIndex_conjugate m N F c J₃ S hJ₃ hJJ₃ hS hSJ U.u r gU hU hUH
  have hpath : IUS=IV := by
    have he := sampledMatrixIndex_path m N F c J₃ hJ₃ hJJ₃ (fun t => (H t).u)
      (RelativePair.continuous_u.comp H.continuous) r gH hH 0 1
    change sampledMatrixIndex m N F c J₃ hJ₃ hJJ₃ (H 0).u (hH 0)=
      sampledMatrixIndex m N F c J₃ hJ₃ hJJ₃ (H 1).u (hH 1) at he
    simpa only [H.source,H.target] using he
  have he := hconj.symm.trans hpath
  rw [hIU,hIV,hIa,hIb,hIea,hIeb,hIy,hIw,add_zero,zero_add,add_zero,add_zero] at he
  exact he

end Matrix

end Novikov.BottIndex
