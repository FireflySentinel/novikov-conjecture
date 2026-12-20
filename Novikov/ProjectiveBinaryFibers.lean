module

public import Novikov.ComplexProjectiveBinaryProduct
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.LocalAtTarget

@[expose] public section

noncomputable section

open Polynomial Set Topology
open scoped BigOperators Polynomial Classical

namespace Novikov

def binaryRootCoefficients {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i => (binaryRootPolynomial z).coeff i.val

private theorem binaryRootPolynomial_prod_multiset {n : ℕ} (z : Fin n → ℂ) :
    binaryRootPolynomial z =
      ((List.ofFn z : Multiset ℂ).map fun a => (Polynomial.X : ℂ[X]) - Polynomial.C a).prod := by
  unfold binaryRootPolynomial
  rw [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,Fin.prod_ofFn]
  rfl

theorem binaryRootPolynomial_roots {n : ℕ} (z : Fin n → ℂ) :
    (binaryRootPolynomial z).roots = (List.ofFn z : Multiset ℂ) := by
  rw [binaryRootPolynomial_prod_multiset,Polynomial.roots_multiset_prod_X_sub_C]

private theorem binaryRootPolynomial_monicDegree {n : ℕ} (z : Fin n → ℂ) :
    (binaryRootPolynomial z).IsMonicOfDegree n :=
  (Polynomial.isMonicOfDegree_iff _ _).mpr
    ⟨(binaryRootPolynomial_natDegree z).le,binaryRootPolynomial_coeff_last z⟩

theorem binaryRootCoefficients_eq_iff {n : ℕ} (z w : Fin n → ℂ) :
    binaryRootCoefficients z=binaryRootCoefficients w ↔ binaryRootPolynomial z=binaryRootPolynomial w := by
  refine ⟨fun h => ?_,fun h => congrArg (fun p : ℂ[X] => fun i : Fin n => p.coeff i.val) h⟩
  ext m
  by_cases hm : m<n
  · exact congrFun h ⟨m,hm⟩
  · exact (binaryRootPolynomial_monicDegree z).coeff_eq
      (binaryRootPolynomial_monicDegree w) (Nat.le_of_not_gt hm)

private def monicCoefficientPolynomial {n : ℕ} (b : Fin n → ℂ) : ℂ[X] :=
  Polynomial.X^n + ∑ i, Polynomial.monomial i.val (b i)

private theorem monicCoefficientPolynomial_coeff (n : ℕ) (b : Fin n → ℂ) (i : Fin n) :
    (monicCoefficientPolynomial b).coeff i.val=b i := by
  unfold monicCoefficientPolynomial
  rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,ite_eq_right i.isLt.ne,
    zero_add,Polynomial.finsetSum_coeff,Finset.sum_eq_single i]
  · exact Polynomial.coeff_monomial_same _ _
  · intro j _ hji
    exact Polynomial.coeff_monomial_of_ne _ (fun he => hji (Fin.ext he.symm))
  · exact fun h => (h (Finset.mem_univ i)).elim

private theorem monicCoefficientPolynomial_monicDegree {n : ℕ} (b : Fin n → ℂ) :
    (monicCoefficientPolynomial b).IsMonicOfDegree n := by
  apply (Polynomial.isMonicOfDegree_iff _ _).mpr
  unfold monicCoefficientPolynomial
  constructor
  · apply Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le n)
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_monomial_le (b i)).trans i.isLt.le
  · rw [Polynomial.coeff_add,Polynomial.coeff_X_pow_self,Polynomial.finsetSum_coeff]
    have h : (∑ i : Fin n,(Polynomial.monomial i.val (b i)).coeff n)=0 :=
      Finset.sum_eq_zero fun i _ => Polynomial.coeff_monomial_of_ne _ i.isLt.ne'
    rw [h,add_zero]

theorem binaryRootCoefficients_surjective (n : ℕ) :
    Function.Surjective (binaryRootCoefficients (n:=n)) := by
  intro b
  let p := monicCoefficientPolynomial b
  have hp := monicCoefficientPolynomial_monicDegree b
  have hn : p.roots.toList.length=n := (Multiset.length_toList _).trans
    ((IsAlgClosed.card_roots_eq_natDegree (p:=p)).trans hp.natDegree_eq)
  let z : Fin n → ℂ := fun i => p.roots.toList.get (Fin.cast hn.symm i)
  have hz : List.ofFn z=p.roots.toList :=
    (List.ofFn_congr hn p.roots.toList.get).symm.trans (List.ofFn_get _)
  have he : binaryRootPolynomial z=p := by
    rw [binaryRootPolynomial_prod_multiset,hz,Multiset.coe_toList]
    exact ((IsAlgClosed.splits p).eq_prod_roots_of_monic hp.monic).symm
  exact ⟨z,funext fun i => (congrArg (fun f : ℂ[X] => f.coeff i.val) he).trans
    (monicCoefficientPolynomial_coeff n b i)⟩

theorem binaryRootCoefficients_comp_perm {n : ℕ} (z : Fin n → ℂ) (e : Equiv.Perm (Fin n)) :
    binaryRootCoefficients (z ∘ e)=binaryRootCoefficients z := by
  apply (binaryRootCoefficients_eq_iff _ _).mpr
  exact Equiv.prod_comp e (fun i => (Polynomial.X : ℂ[X]) - Polynomial.C (z i))

theorem binaryRootCoefficients_eq_iff_perm {n : ℕ} {z w : Fin n → ℂ} (hz : Function.Injective z) :
    binaryRootCoefficients w=binaryRootCoefficients z ↔ ∃ e : Equiv.Perm (Fin n), w=z ∘ e := by
  refine ⟨fun h => ?_,?_⟩
  swap
  · rintro ⟨e,rfl⟩
    exact binaryRootCoefficients_comp_perm z e
  have hroots : (List.ofFn w : Multiset ℂ)=(List.ofFn z : Multiset ℂ) := by
    rw [←binaryRootPolynomial_roots,←binaryRootPolynomial_roots,(binaryRootCoefficients_eq_iff _ _).mp h]
  have hrange : Set.range w=Set.range z := by
    ext a
    rw [←List.mem_ofFn' w a,←List.mem_ofFn' z a]
    calc
      a∈List.ofFn w ↔ a∈(List.ofFn w : Multiset ℂ) := Multiset.mem_coe.symm
      _ ↔ a∈(List.ofFn z : Multiset ℂ) := by rw [hroots]
      _ ↔ _ := Multiset.mem_coe
  have hf (i : Fin n) : ∃ j, z j=w i := by
    change w i∈Set.range z
    rw [←hrange]
    exact Set.mem_range_self i
  let e i := (hf i).choose
  have he (i : Fin n) : z (e i)=w i := (hf i).choose_spec
  have hs : Function.Surjective e := by
    intro i
    have hi : z i∈Set.range w := hrange.symm ▸ Set.mem_range_self i
    obtain ⟨j,hj⟩ := hi
    exact ⟨j,hz ((he j).trans hj)⟩
  exact ⟨Equiv.ofBijective e ⟨Finite.injective_iff_surjective.mpr hs,hs⟩,funext fun i => (he i).symm⟩

def projectiveBinaryFactorChart (n : ℕ) :
    (Fin n → ℂ) ≃ₜ
      ((projectiveBinaryProduct n) ⁻¹' complexProjectiveChartDomain (n+1) (Fin.last n)) where
  toFun z := ⟨fun i => (complexProjectiveAffineInverse (Fin.last 1) (fun _ => -z i)).val,
    (projectiveBinaryProduct_chart_iff _).mpr fun i => (complexProjectiveAffineInverse (Fin.last 1)
      (fun _ => -z i)).property⟩
  invFun p i :=
    -complexProjectiveAffineCoordinates (Fin.last 1)
      ⟨p.val i,(projectiveBinaryProduct_chart_iff _).mp p.property i⟩ 0
  left_inv z := by
    funext i
    change -complexProjectiveAffineCoordinates (Fin.last 1)
      (complexProjectiveAffineInverse (Fin.last 1) (fun _ => -z i)) 0=z i
    rw [complexProjectiveAffineCoordinates_inverse,neg_neg]
  right_inv p := by
    apply Subtype.ext
    funext i
    let u : complexProjectiveChartDomain 2 (Fin.last 1) :=
      ⟨p.val i,(projectiveBinaryProduct_chart_iff _).mp p.property i⟩
    let z := complexProjectiveAffineCoordinates (Fin.last 1) u
    change (complexProjectiveAffineInverse (Fin.last 1) (fun _ => - -z 0)).val=u.val
    have hz : (fun _ : Fin 1 => - -z 0)=z := by
      funext j
      rw [neg_neg,Subsingleton.elim j (0 : Fin 1)]
    rw [hz,complexProjectiveAffineInverse_coordinates]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_subtype_val.comp ((complexProjectiveAffineInverse_continuous (Fin.last 1)).comp
      (continuous_pi fun _ => (continuous_apply i).neg))
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact ((continuous_apply 0).comp ((complexProjectiveAffineChart (Fin.last 1)).continuous.comp
      (((continuous_apply i).comp continuous_subtype_val).subtype_mk _))).neg

theorem binaryRootCoefficients_chart (n : ℕ) :
    (complexProjectiveAffineChart (Fin.last n)) ∘
      (complexProjectiveChartDomain (n+1) (Fin.last n)).restrictPreimage (projectiveBinaryProduct n) ∘
        projectiveBinaryFactorChart n = binaryRootCoefficients (n:=n) := by
  funext z
  change complexProjectiveAffineCoordinates (Fin.last n)
    ⟨projectiveBinaryProduct n (fun i => (complexProjectiveAffineInverse (Fin.last 1) (fun _ => -z i)).val),
      (projectiveBinaryFactorChart n z).property⟩=binaryRootCoefficients z
  have he : (⟨projectiveBinaryProduct n (fun i =>
      (complexProjectiveAffineInverse (Fin.last 1) (fun _ => -z i)).val),
      (projectiveBinaryFactorChart n z).property⟩ : complexProjectiveChartDomain (n+1) (Fin.last n)) =
      complexProjectiveAffineInverse (Fin.last n) (binaryRootCoefficients z) :=
    Subtype.ext (projectiveBinaryProduct_affine z)
  rw [he,complexProjectiveAffineCoordinates_inverse]

theorem binaryRootCoefficients_quotient (n : ℕ) :
    IsQuotientMap (binaryRootCoefficients (n:=n)) := by
  rw [←binaryRootCoefficients_chart]
  apply IsClosedMap.isQuotientMap
  · exact (complexProjectiveAffineChart (Fin.last n)).isClosedMap.comp
      (((projectiveBinaryProduct_continuous n).isClosedMap.restrictPreimage _).comp
        (projectiveBinaryFactorChart n).isClosedMap)
  · exact (complexProjectiveAffineChart (Fin.last n)).continuous.comp
      ((projectiveBinaryProduct_continuous n).restrictPreimage.comp
        (projectiveBinaryFactorChart n).continuous)
  · rw [binaryRootCoefficients_chart]
    exact binaryRootCoefficients_surjective n

def binaryRootPermutation {n : ℕ} (e : Equiv.Perm (Fin n)) : (Fin n → ℂ) ≃ₜ (Fin n → ℂ) :=
  (Homeomorph.piCongrLeft (Y:=fun _ => ℂ) e).symm

private theorem binaryRootCoefficients_saturation {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : ∀ z ∈ U, Function.Injective z) :
    binaryRootCoefficients ⁻¹' (binaryRootCoefficients '' U) =
      ⋃ e : Equiv.Perm (Fin n), binaryRootPermutation e '' U := by
  ext w
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨e,rfl⟩ := (binaryRootCoefficients_eq_iff_perm (hU z hz)).mp he.symm
    exact Set.mem_iUnion.mpr ⟨e,z,hz,rfl⟩
  · intro h
    obtain ⟨e,z,hz,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨z,hz,(binaryRootCoefficients_comp_perm z e).symm⟩

theorem binaryRootCoefficients_isOpen_image {n : ℕ} {U : Set (Fin n → ℂ)}
    (ho : IsOpen U) (hU : ∀ z ∈ U, Function.Injective z) :
    IsOpen (binaryRootCoefficients '' U) := by
  apply (binaryRootCoefficients_quotient n).isCoinducing.isOpen_preimage.mp
  rw [binaryRootCoefficients_saturation hU]
  exact isOpen_iUnion fun e => (binaryRootPermutation e).isOpenMap _ ho

theorem injective_of_mem_disjoint_pi {n : ℕ} {V : Fin n → Set ℂ}
    (hV : Pairwise fun i j => Disjoint (V i) (V j)) {z : Fin n → ℂ} (hz : z∈(univ : Set (Fin n)).pi V) :
    Function.Injective z := by
  intro i j he
  by_contra hij
  exact Set.disjoint_left.mp (hV hij) (hz i (mem_univ i))
    (he.symm ▸ hz j (mem_univ j))

theorem binaryRootCoefficients_injOn_pi {n : ℕ} {V : Fin n → Set ℂ}
    (hV : Pairwise fun i j => Disjoint (V i) (V j)) :
    Set.InjOn binaryRootCoefficients ((univ : Set (Fin n)).pi V) := by
  intro z hz w hw he
  obtain ⟨e,rfl⟩ := (binaryRootCoefficients_eq_iff_perm (injective_of_mem_disjoint_pi hV hz)).mp he.symm
  funext i
  have hi : e i=i := by
    by_contra h
    exact Set.disjoint_left.mp (hV h) (hz (e i) (mem_univ _)) (hw i (mem_univ _))
  exact congrArg z hi.symm

def binaryRootSheet {n : ℕ} (V : Fin n → Set ℂ) (ho : ∀ i, IsOpen (V i))
    (hV : Pairwise fun i j => Disjoint (V i) (V j)) : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ) := by
  let U := (univ : Set (Fin n)).pi V
  have hU : IsOpen U := isOpen_set_pi finite_univ fun i _ => ho i
  let e := (binaryRootCoefficients_injOn_pi hV).toPartialEquiv binaryRootCoefficients U
  refine OpenPartialHomeomorph.ofContinuousOpenRestrict e
    (binaryRootCoefficients_quotient n).continuous.continuousOn ?_ hU
  intro A hA
  have hA' : IsOpen (Subtype.val '' A : Set (Fin n → ℂ)) := hU.isOpenMap_subtype_val _ hA
  rw [show e.source.domRestrict e = binaryRootCoefficients ∘ Subtype.val from rfl,Set.image_comp]
  exact binaryRootCoefficients_isOpen_image hA' (fun _ ⟨w,_,hw⟩ =>
    injective_of_mem_disjoint_pi hV (hw ▸ w.property))

theorem binaryRootCoefficients_fiber_card {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    Nat.card {w : Fin n → ℂ // binaryRootCoefficients w=binaryRootCoefficients z}=n.factorial := by
  let f (e : Equiv.Perm (Fin n)) :
      {w : Fin n → ℂ // binaryRootCoefficients w=binaryRootCoefficients z} :=
    ⟨z ∘ e,binaryRootCoefficients_comp_perm z e⟩
  have hi : Function.Injective f := by
    intro e e' h
    apply Equiv.ext
    intro i
    exact hz (congrFun (congrArg Subtype.val h) i)
  have hs : Function.Surjective f := by
    rintro ⟨w,hw⟩
    obtain ⟨e,he⟩ := (binaryRootCoefficients_eq_iff_perm hz).mp hw
    exact ⟨e,Subtype.ext he.symm⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]

def projectiveFactorAffineMap (n : ℕ) (z : Fin n → ℂ) : Fin n → ComplexProjectiveSpace 2 :=
  (projectiveBinaryFactorChart n z).val

theorem projectiveFactorAffineMap_openEmbedding (n : ℕ) :
    IsOpenEmbedding (projectiveFactorAffineMap n) :=
  ((complexProjectiveChartDomain_open (n+1) (Fin.last n)).preimage
    (projectiveBinaryProduct_continuous n)).isOpenEmbedding_subtypeVal.comp
    (projectiveBinaryFactorChart n).isOpenEmbedding

def projectiveMonicAffineMap (n : ℕ) (b : Fin n → ℂ) : ComplexProjectiveSpace (n+1) :=
  (complexProjectiveAffineInverse (Fin.last n) b).val

theorem projectiveMonicAffineMap_openEmbedding (n : ℕ) :
    IsOpenEmbedding (projectiveMonicAffineMap n) :=
  (complexProjectiveChartDomain_open (n+1) (Fin.last n)).isOpenEmbedding_subtypeVal.comp
    (complexProjectiveAffineChart (Fin.last n)).symm.isOpenEmbedding

theorem projectiveBinaryProduct_affineMap (n : ℕ) (z : Fin n → ℂ) :
    projectiveBinaryProduct n (projectiveFactorAffineMap n z) =
      projectiveMonicAffineMap n (binaryRootCoefficients z) :=
  projectiveBinaryProduct_affine z

theorem projectiveBinaryProduct_regular_fiber {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    (projectiveBinaryProduct n) ⁻¹' {projectiveMonicAffineMap n (binaryRootCoefficients z)} =
      Set.range (fun e : Equiv.Perm (Fin n) => projectiveFactorAffineMap n (z ∘ e)) := by
  ext p
  constructor
  · intro hp
    have h : projectiveBinaryProduct n p=projectiveMonicAffineMap n (binaryRootCoefficients z) :=
      Set.mem_singleton_iff.mp hp
    have hpU : projectiveBinaryProduct n p∈complexProjectiveChartDomain (n+1) (Fin.last n) := by
      rw [h]
      exact (complexProjectiveAffineInverse (Fin.last n) (binaryRootCoefficients z)).property
    let v := (projectiveBinaryFactorChart n).symm ⟨p,hpU⟩
    have hv : projectiveFactorAffineMap n v=p :=
      congrArg Subtype.val ((projectiveBinaryFactorChart n).apply_symm_apply ⟨p,hpU⟩)
    have hcoeff : binaryRootCoefficients v=binaryRootCoefficients z := by
      apply (projectiveMonicAffineMap_openEmbedding n).isEmbedding.injective
      rw [←projectiveBinaryProduct_affineMap,hv,h]
    obtain ⟨e,he⟩ := (binaryRootCoefficients_eq_iff_perm hz).mp hcoeff
    exact ⟨e,(congrArg (projectiveFactorAffineMap n) he).symm.trans hv⟩
  · rintro ⟨e,rfl⟩
    exact Set.mem_singleton_iff.mpr ((projectiveBinaryProduct_affineMap n _).trans
      (congrArg (projectiveMonicAffineMap n) (binaryRootCoefficients_comp_perm z e)))

def projectiveBinarySheet {n : ℕ} (V : Fin n → Set ℂ) :
    Set (Fin n → ComplexProjectiveSpace 2) :=
  projectiveFactorAffineMap n '' (univ : Set (Fin n)).pi V

theorem projectiveBinarySheet_open {n : ℕ} {V : Fin n → Set ℂ} (ho : ∀ i, IsOpen (V i)) :
    IsOpen (projectiveBinarySheet V) :=
  (projectiveFactorAffineMap_openEmbedding n).isOpenMap _
    (isOpen_set_pi Set.finite_univ fun i _ => ho i)

theorem projectiveBinaryProduct_sheet_openEmbedding {n : ℕ} {V : Fin n → Set ℂ}
    (ho : ∀ i, IsOpen (V i)) (hd : Pairwise fun i j => Disjoint (V i) (V j)) :
    IsOpenEmbedding (fun p : projectiveBinarySheet V => projectiveBinaryProduct n p.val) := by
  let A := projectiveBinarySheet V
  let f (p : A) := projectiveBinaryProduct n p.val
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap ((projectiveBinaryProduct_continuous n).comp continuous_subtype_val)
  · intro p q hpq
    obtain ⟨z,hz,hzp⟩ := p.property
    obtain ⟨w,hw,hwq⟩ := q.property
    apply Subtype.ext
    have hcoeff : binaryRootCoefficients z=binaryRootCoefficients w := by
      apply (projectiveMonicAffineMap_openEmbedding n).isEmbedding.injective
      rw [←projectiveBinaryProduct_affineMap,←projectiveBinaryProduct_affineMap,hzp,hwq]
      exact hpq
    exact hzp.symm.trans ((congrArg (projectiveFactorAffineMap n)
      (binaryRootCoefficients_injOn_pi hd hz hw hcoeff)).trans hwq)
  · intro s hs
    let t := (projectiveFactorAffineMap n) ⁻¹' (Subtype.val '' s : Set (Fin n → ComplexProjectiveSpace 2))
    have ht : IsOpen t := (projectiveFactorAffineMap_openEmbedding n).continuous.isOpen_preimage _
      ((projectiveBinarySheet_open ho).isOpenMap_subtype_val _ hs)
    have htV : ∀ z∈t, Function.Injective z := by
      rintro z ⟨p,_,he⟩
      obtain ⟨w,hw,hwz⟩ := p.property
      have hz : w=z := (projectiveFactorAffineMap_openEmbedding n).isEmbedding.injective (hwz.trans he)
      exact injective_of_mem_disjoint_pi hd (hz ▸ hw)
    have himage : f '' s = projectiveMonicAffineMap n '' (binaryRootCoefficients '' t) := by
      ext b
      constructor
      · rintro ⟨p,hp,rfl⟩
        obtain ⟨z,_,he⟩ := p.property
        refine ⟨binaryRootCoefficients z,⟨z,⟨p,hp,he.symm⟩,rfl⟩,?_⟩
        exact (projectiveBinaryProduct_affineMap n z).symm.trans
          (congrArg (projectiveBinaryProduct n) he)
      · rintro ⟨_,⟨z,⟨p,hp,hp'⟩,rfl⟩,rfl⟩
        exact ⟨p,hp,(congrArg (projectiveBinaryProduct n) hp').trans (projectiveBinaryProduct_affineMap n z)⟩
    change IsOpen (f '' s)
    rw [himage]
    exact (projectiveMonicAffineMap_openEmbedding n).isOpenMap _
      (binaryRootCoefficients_isOpen_image ht htV)

theorem projectiveBinarySheet_perm_disjoint {n : ℕ} {V : Fin n → Set ℂ}
    (hd : Pairwise fun i j => Disjoint (V i) (V j)) :
    Pairwise fun e e' : Equiv.Perm (Fin n) =>
      Disjoint (projectiveBinarySheet (V ∘ e)) (projectiveBinarySheet (V ∘ e')) := by
  intro e e' he
  apply Set.disjoint_left.mpr
  rintro p ⟨z,hz,rfl⟩ ⟨w,hw,hwz⟩
  obtain rfl : w=z := (projectiveFactorAffineMap_openEmbedding n).isEmbedding.injective hwz
  apply he
  apply Equiv.ext
  intro i
  by_contra hii
  exact Set.disjoint_left.mp (hd hii) (hz i (mem_univ i)) (hw i (mem_univ i))

end Novikov
