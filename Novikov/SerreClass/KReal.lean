module

public import Novikov.SerreClass.KConj
public import Novikov.SerreClass.Projection.Statements
public import Novikov.SerreClass.HomotopyTorsion
public import Novikov.HomotopySphere.Framed.Obstruction.Gauss
public import Novikov.SpecialCharacteristic

@[expose] public section

noncomputable section

open Matrix Set Function Topology CategoryTheory Novikov.Cut Novikov.PontryaginDef
open Novikov.HomotopySphere HomologicalComplex
open scoped ComplexOrder TensorProduct Topology.Homotopy unitInterval ComplexConjugate

namespace Novikov.Serre

open VectorK

theorem isOfFinOrder_pi_two_plane {k d : ℕ} (hk : 2 < k) (hd : 2 < d)
    (V : OrientedPlane (k+d) k) (a : π_ 2 (OrientedPlane (k+d) k) V) : IsOfFinOrder a := by
  have : SimplyConnectedSpace (OrientedPlane (k+d) k) :=
    simplyConnectedSpace_orientedPlane (k+d) k d (by omega) (by omega) (by omega)
  refine isOfFinOrder_of_cubical_acyclic (x := V) 2 (fun i hi => ?_) 0 (by omega)
    (fun z hz => ?_) a
  · obtain rfl : i = 0 := by omega
    exact (HomotopyGroup.pi1EquivFundamentalGroup (X := OrientedPlane (k+d) k)
      (x := V)).subsingleton
  have zero : Limits.IsZero (rationalHomology (TopCat.of (OrientedPlane (k+d) k)) 2) := by
    have : Subsingleton (rationalHomology (TopCat.of (OrientedPlane (k+d) k)) 2) :=
      subsingleton_of_forall_eq 0 fun x =>
        orientedPlane_homology_vanishing (k+d) k 2 hk (by omega) (by decide) x
    exact ModuleCat.isZero_of_subsingleton _
  have cube : ((cubeFunctor ℚ).obj (TopCat.of (OrientedPlane (k+d) k))).ExactAt 2 := by
    rw [exactAt_iff_isZero_homology]
    exact zero.of_iso (cubeHomologyIso ℚ (TopCat.of (OrientedPlane (k+d) k)) 2)
  rw [exactAt_iff' _ 3 2 1 (by simp) (by simp),ShortComplex.moduleCat_exact_iff] at cube
  obtain ⟨w,hw⟩ := cube z ((cubeFunctor_d _ _ _).trans hz)
  exact ⟨w,(cubeFunctor_d _ _ _).symm.trans hw⟩

def realBundle {X : Type} [TopologicalSpace X] (p : Bundle X) : Bundle X :=
  ofIndex ⟨fun x => (realify (p.proj x)).map Complex.ofRealHom,
      (continuous_realify p.proj.continuous).matrix_map Complex.continuous_ofReal⟩
    (fun x => by
      change (realify (p.proj x)).map Complex.ofRealHom *
        (realify (p.proj x)).map Complex.ofRealHom = (realify (p.proj x)).map Complex.ofRealHom
      rw [← Matrix.map_mul,← realify_mul,p.idem])
    (fun x => by
      change ((realify (p.proj x)).map Complex.ofRealHom)ᴴ =
        (realify (p.proj x)).map Complex.ofRealHom
      have h : (realify (p.proj x))ᵀ = realify (p.proj x) := by
        rw [← realify_conjTranspose,p.herm]
      refine Matrix.ext fun i j => ?_
      change conj (((realify (p.proj x)) j i : ℝ) : ℂ) = ((realify (p.proj x)) i j : ℂ)
      rw [Complex.conj_ofReal]
      exact congrArg _ (congrFun (congrFun h i) j))

theorem realBundle_real {X : Type} [TopologicalSpace X] (p : Bundle X) (x : X)
    (i j : Fin (realBundle p).n) : ((realBundle p).proj x i j).im = 0 :=
  Complex.ofReal_im _

theorem equivalent_realBundle {X : Type} [TopologicalSpace X] (p : Bundle X) :
    Equivalent (p.add p.conj) (realBundle p) := by
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hc
  have cc : conj c = c := Complex.conj_ofReal _
  have two : c * c = 1/2 := by
    rw [hc,← Complex.ofReal_mul,← mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    ring
  set U : Matrix (Fin p.n ⊕ Fin p.n) (Fin p.n ⊕ Fin p.n) ℂ :=
    fromBlocks (c • 1) (c • 1) ((-Complex.I * c) • 1) ((Complex.I * c) • 1) with hU
  have Uh : Uᴴ = fromBlocks (c • 1) ((Complex.I * c) • 1) (c • 1) ((-Complex.I * c) • 1) := by
    rw [hU,fromBlocks_conjTranspose]
    simp only [conjTranspose_smul,conjTranspose_one,star_mul',star_neg,Complex.star_def,
      Complex.conj_I,cc,neg_neg]
  have ii : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have UU : Uᴴ * U = 1 := by
    rw [Uh,hU,fromBlocks_multiply,← fromBlocks_one]
    congr 1 <;> simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,← add_smul]
    all_goals first
      | (rw [show c * c + Complex.I * c * (-Complex.I * c) = 1 by
            linear_combination (2:ℂ) * two - c * c * ii,one_smul])
      | (rw [show c * c + Complex.I * c * (Complex.I * c) = 0 by
            linear_combination c * c * ii,zero_smul])
      | (rw [show c * c + -Complex.I * c * (-Complex.I * c) = 0 by
            linear_combination c * c * ii,zero_smul])
      | (rw [show c * c + -Complex.I * c * (Complex.I * c) = 1 by
            linear_combination (2:ℂ) * two - c * c * ii,one_smul])
  have key : ∀ P : Matrix (Fin p.n) (Fin p.n) ℂ,
      U * fromBlocks P 0 0 (P.map (starRingEnd ℂ)) * Uᴴ =
        (realify P).map Complex.ofRealHom := by
    intro P
    have eA : (P.map Complex.re).map Complex.ofRealHom =
        (1/2 : ℂ) • (P + P.map (starRingEnd ℂ)) := by
      refine Matrix.ext fun i j => ?_
      change ((P i j).re : ℂ) = 1/2 * (P i j + conj (P i j))
      rw [Complex.add_conj]
      push_cast
      ring
    have eB : (P.map Complex.im).map Complex.ofRealHom =
        (-Complex.I/2 : ℂ) • (P - P.map (starRingEnd ℂ)) := by
      refine Matrix.ext fun i j => ?_
      change ((P i j).im : ℂ) = -Complex.I/2 * (P i j - conj (P i j))
      rw [Complex.sub_conj]
      push_cast
      linear_combination ((P i j).im : ℂ) * ii
    have eN : (-(P.map Complex.im)).map Complex.ofRealHom =
        (Complex.I/2 : ℂ) • (P - P.map (starRingEnd ℂ)) := by
      have e : (-(P.map Complex.im)).map Complex.ofRealHom =
          -((P.map Complex.im).map Complex.ofRealHom) := by
        refine Matrix.ext fun i j => ?_
        exact map_neg Complex.ofRealHom _
      rw [e,eB,← neg_smul]
      congr 1
      ring
    unfold realify
    rw [fromBlocks_map,eA,eB,eN,Uh,hU,fromBlocks_multiply,fromBlocks_multiply]
    congr 1
    all_goals simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      Matrix.mul_zero,add_zero,zero_add,smul_smul]
    all_goals refine Matrix.ext fun i j => ?_
    all_goals simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    · linear_combination (P i j + P.map (starRingEnd ℂ) i j) * two
    · linear_combination (Complex.I * (P i j - P.map (starRingEnd ℂ) i j)) * two
    · linear_combination (-Complex.I * (P i j - P.map (starRingEnd ℂ) i j)) * two
    · linear_combination (P i j + P.map (starRingEnd ℂ) i j) * two -
        (c * c * (P i j + P.map (starRingEnd ℂ) i j)) * ii
  set D : C(X, Matrix (Fin p.n ⊕ Fin p.n) (Fin p.n ⊕ Fin p.n) ℂ) :=
    ⟨fun x => fromBlocks (p.proj x) 0 0 ((p.proj x).map (starRingEnd ℂ)),
      Continuous.matrix_fromBlocks p.proj.continuous continuous_const continuous_const
        (p.proj.continuous.matrix_map Complex.continuous_conj)⟩ with hD
  have Di : ∀ x, D x * D x = D x := fun x => by
    change fromBlocks _ 0 0 _ * fromBlocks _ 0 0 _ = fromBlocks _ 0 0 _
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,p.idem,← Matrix.map_mul]
  have Dh : ∀ x, (D x)ᴴ = D x := fun x => by
    change (fromBlocks _ 0 0 _)ᴴ = fromBlocks _ 0 0 _
    rw [fromBlocks_conjTranspose,p.herm,
      show ((p.proj x).map (starRingEnd ℂ))ᴴ = (p.proj x).map (starRingEnd ℂ) from p.conj.herm x,
      conjTranspose_zero]
  have first : Equivalent (p.add p.conj) (ofIndex D Di Dh) :=
    equivalent_blocks (P := p.proj) (Q := p.conj.proj) (hi := p.idem) (hh := p.herm)
      (hi' := p.conj.idem) (hh' := p.conj.herm) (fun _ => rfl) |> fun e => by
        refine Equivalent.trans ?_ e
        exact Equivalent.add
          (equivalent_of_reindex (Fintype.equivFin (Fin p.n)) fun _ => rfl)
          (equivalent_of_reindex (Fintype.equivFin (Fin p.n)) fun _ => rfl)
  refine first.trans (ofIndex_equivalent ⟨fun x => U * D x,
    continuous_const.matrix_mul D.continuous⟩ fun x => ?_)
  change (U * D x)ᴴ * (U * D x) = D x ∧
    U * D x * (U * D x)ᴴ = (realify (p.proj x)).map Complex.ofRealHom
  constructor
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,UU,Matrix.one_mul,Dh,Di]
  · rw [conjTranspose_mul,Dh,← Matrix.mul_assoc,Matrix.mul_assoc U (D x) (D x),Di]
    exact key (p.proj x)

theorem pull_constant {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(Y,X))
    (m : ℕ) : pull f (cls (constantBundle X m)) = cls (constantBundle Y m) := by
  rw [pull_cls]
  rfl

theorem exists_plane_of_reduced_real {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p : Bundle (S n))
    (real : ∀ x i j, (p.proj x i j).im = 0) (m : ℕ)
    (red : pull (base n) (cls p - cls (constantBundle (S n) m)) = 0) :
    ∃ f : C(S n, OrientedPlane ((n+2)+(n+2)) (n+2)),
      cls (planeBundle f) - cls (planeBundle (ContinuousMap.const (S n) (f OnePoint.infty))) =
        cls p - cls (constantBundle (S n) m) := by
  obtain ⟨f,a,b,h⟩ := exists_plane_of_real_bundle (k := n+2) (d := n+2) hn (by omega) (by omega)
    p real
  refine ⟨f,?_⟩
  have ta : ∀ c, trivialBundle (S n) c = constantBundle (S n) c := fun _ => rfl
  rw [ta,ta] at h
  have h' := congrArg (pull (base n)) h
  rw [map_add,map_add,pull_constant,pull_constant] at h'
  have e1 : pull (base n) (cls (planeBundle f)) =
      cls (planeBundle (ContinuousMap.const (S n) (f OnePoint.infty))) := by
    rw [pull_cls]
    rfl
  have e2 : pull (base n) (cls p) = cls (constantBundle (S n) m) := by
    rwa [map_sub,pull_constant,sub_eq_zero] at red
  rw [e1,e2] at h'
  have x := eq_sub_of_add_eq h
  have y := eq_sub_of_add_eq h'
  rw [x,y]
  abel

theorem isOfFinAddOrder_planeK {k d n : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : n+1 < k)
    (hd : n+1 < d) (f : C(S n, OrientedPlane (k+d) k)) (h : IsOfFinOrder (sphereClass f)) :
    ∃ N : ℤ, N ≠ 0 ∧ N • (cls (planeBundle f) -
      cls (planeBundle (ContinuousMap.const (S n) (f OnePoint.infty)))) = 0 := by
  have t := (planeK hn hk hd (f OnePoint.infty)).isOfFinOrder h
  rw [planeK_sphereClass] at t
  obtain ⟨N,N0,e⟩ := isOfFinOrder_iff_zpow_eq_one.mp t
  rw [← ofAdd_zsmul] at e
  exact ⟨N,N0,e⟩

theorem real_two (x : K (S 2)) (red : pull (base 2) x = 0) : rat (S 2) (x + conjK x) = 0 := by
  obtain ⟨p,r,hx⟩ := exists_bundle_sub x
  have hc : conjK (cls (constantBundle (S 2) r)) = cls (constantBundle (S 2) r) := by
    rw [conjK_cls]
    refine cls_eq_of_equivalent (equivalent_of_reindex (Equiv.refl _) fun z => ?_)
    change (1 : Matrix (Fin r) (Fin r) ℂ) = reindex (Equiv.refl _) (Equiv.refl _)
      ((1 : Matrix (Fin r) (Fin r) ℂ).map (starRingEnd ℂ))
    rw [reindex_refl_refl,Matrix.map_one _ (map_zero _) (map_one _)]
  have twice : cls (constantBundle (S 2) (r+r)) =
      cls (constantBundle (S 2) r) + cls (constantBundle (S 2) r) := by
    rw [← cls_add]
    refine cls_eq_of_equivalent (equivalent_of_reindex (Equiv.refl _) fun z => ?_)
    change blockMat (1 : Matrix (Fin r) (Fin r) ℂ) (1 : Matrix (Fin r) (Fin r) ℂ) =
      reindex (Equiv.refl (Fin (r+r))) (Equiv.refl (Fin (r+r)))
        (1 : Matrix (Fin (r+r)) (Fin (r+r)) ℂ)
    rw [reindex_refl_refl]
    unfold blockMat
    rw [fromBlocks_one,reindex_apply,submatrix_one_equiv]
  have e : x + conjK x = cls (realBundle p) - cls (constantBundle (S 2) (r+r)) := by
    rw [hx,map_sub,hc,conjK_cls,
      ← cls_eq_of_equivalent (equivalent_realBundle p),cls_add,twice]
    abel
  have red' : pull (base 2) (cls (realBundle p) - cls (constantBundle (S 2) (r+r))) = 0 := by
    have c : pull (base 2) (conjK x) = conjK (pull (base 2) x) := by
      rw [hx]
      simp only [map_sub,conjK_cls,pull_cls]
      rfl
    rw [← e,map_add,c,red,map_zero,add_zero]
  obtain ⟨f,hf⟩ := exists_plane_of_reduced_real (n := 2) le_rfl (realBundle p)
    (realBundle_real p) (r+r) red'
  have torsion := isOfFinOrder_pi_two_plane (k := 4) (d := 4) (by omega) (by omega) _
    (sphereClass f)
  obtain ⟨N,N0,h⟩ := isOfFinAddOrder_planeK (n := 2) (k := 4) (d := 4) le_rfl (by omega)
    (by omega) f torsion
  rw [e,← hf]
  exact (rat_eq_zero _).mpr ⟨N,N0,h⟩

theorem sign_base : Sign 2 (-1) :=
  sign_two real_two

theorem conjK_planeBundle {X : Type} [TopologicalSpace X] [CompactSpace X] {q k : ℕ}
    (f : C(X, OrientedPlane q k)) : conjK (cls (planeBundle f)) = cls (planeBundle f) := by
  rw [conjK_cls]
  refine cls_eq_of_equivalent (equivalent_of_reindex (Equiv.refl _) fun x => ?_)
  obtain ⟨A,hA⟩ := Quotient.mk_surjective (f x)
  obtain ⟨e,h⟩ := planeBundle_apply f x A hA.symm
  change (planeBundle f).proj x = reindex (Equiv.refl _) (Equiv.refl _)
    (((planeBundle f).proj x).map (starRingEnd ℂ))
  rw [reindex_refl_refl,h]
  refine Matrix.ext fun i j => ?_
  change (((A.1 * A.1ᵀ) (finCongr e i) (finCongr e j) : ℝ) : ℂ) =
    conj (((A.1 * A.1ᵀ) (finCongr e i) (finCongr e j) : ℝ) : ℂ)
  rw [Complex.conj_ofReal]

theorem isOfFinOrder_sphereClass_of_not_dvd {k d n : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : n+1 < k)
    (hd : n+1 < d) (h4 : ¬4 ∣ n) (f : C(S n, OrientedPlane (k+d) k)) :
    IsOfFinOrder (sphereClass f) := by
  set x : K (S n) := cls (planeBundle f) -
    cls (planeBundle (ContinuousMap.const (S n) (f OnePoint.infty))) with hx
  have red : pull (base n) x = 0 := by
    rw [hx,map_sub,pull_cls,pull_cls,sub_eq_zero]
    rfl
  have rzero : rat (S n) x = 0 := by
    rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
    · obtain ⟨j,hj⟩ : ∃ j, n = 4*j+2 := by
        refine ⟨(n-2)/4,?_⟩
        omega
      subst hj
      refine real_torsion sign_base j x red ?_
      rw [hx,map_sub,conjK_planeBundle,conjK_planeBundle]
    · subst hm
      refine trivial_odd m _ ?_
      unfold VectorK.Reduced
      rw [vmap_rat,red,map_zero]
  obtain ⟨N,N0,e⟩ := (rat_eq_zero _).mp rzero
  refine isOfFinOrder_of_planeK hn hk hd _ _ ?_
  rw [planeK_sphereClass]
  refine isOfFinOrder_iff_zpow_eq_one.mpr ⟨N,N0,?_⟩
  rw [← ofAdd_zsmul,← hx,e]
  rfl

end Novikov.Serre
