module

public import Novikov.SerreClass.KCircle
public import Novikov.SerreClass.Projection.Homotopy

@[expose] public section

noncomputable section

open Matrix Set Function Topology Novikov.Cut Novikov.BottPeriodicity
open scoped ComplexOrder TensorProduct unitInterval ComplexConjugate

namespace Novikov.Serre.VectorK

variable {Y Z : Type} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace Z] [CompactSpace Z]

def conjStar (Z : Type) [TopologicalSpace Z] : C(Z,ℂ) →⋆ₙ+* C(Z,ℂ) where
  toFun f := ⟨fun z => conj (f z),Complex.continuous_conj.comp f.continuous⟩
  map_zero' := by ext; exact map_zero (starRingEnd ℂ)
  map_add' f g := by ext z; exact map_add (starRingEnd ℂ) (f z) (g z)
  map_mul' f g := by ext z; exact map_mul (starRingEnd ℂ) (f z) (g z)
  map_star' _ := by ext; rfl

def Bundle.conj (p : Bundle Z) : Bundle Z where
  n := p.n
  proj := ⟨fun z => (p.proj z).map (starRingEnd ℂ),p.proj.continuous.matrix_map Complex.continuous_conj⟩
  idem z := by
    change (p.proj z).map (starRingEnd ℂ) * (p.proj z).map (starRingEnd ℂ) =
      (p.proj z).map (starRingEnd ℂ)
    rw [← Matrix.map_mul,p.idem]
  herm z := by
    change ((p.proj z).map (starRingEnd ℂ))ᴴ = (p.proj z).map (starRingEnd ℂ)
    rw [← conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),p.herm]

omit [CompactSpace Z] in
theorem Equivalent.conj {p q : Bundle Z} (h : Equivalent p q) : Equivalent p.conj q.conj := by
  obtain ⟨v,hv⟩ := h
  refine ⟨⟨fun z => (v z).map (starRingEnd ℂ),v.continuous.matrix_map Complex.continuous_conj⟩,
    fun z => ?_⟩
  change ((v z).map (starRingEnd ℂ))ᴴ * (v z).map (starRingEnd ℂ) =
      (p.proj z).map (starRingEnd ℂ) ∧
    (v z).map (starRingEnd ℂ) * ((v z).map (starRingEnd ℂ))ᴴ = (q.proj z).map (starRingEnd ℂ)
  rw [← conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),← Matrix.map_mul,← Matrix.map_mul,
    (hv z).1,(hv z).2]
  exact ⟨rfl,rfl⟩

def classConj : Classes Z →+ Classes Z where
  toFun := Quotient.map Bundle.conj fun _ _ h => Equivalent.conj h
  map_zero' := congrArg (Quotient.mk (bundleSetoid Z))
    (by
      unfold Bundle.conj Bundle.zero
      congr 1
      ext z i
      exact i.elim0)
  map_add' a b := by
    induction a, b using Quotient.inductionOn₂ with
    | h p q =>
      refine Quotient.sound (s := bundleSetoid Z) (equivalent_of_reindex (Equiv.refl _) fun z => ?_)
      change blockMat ((p.proj z).map (starRingEnd ℂ)) ((q.proj z).map (starRingEnd ℂ)) =
        reindex (Equiv.refl _) (Equiv.refl _)
          ((blockMat (p.proj z) (q.proj z)).map (starRingEnd ℂ))
      rw [reindex_refl_refl]
      unfold blockMat
      simp only [reindex_apply,← submatrix_map,fromBlocks_map,Matrix.map_zero _ (map_zero _)]

def conjK : K Z →+ K Z :=
  Algebra.GrothendieckAddGroup.lift
    ((Algebra.GrothendieckAddGroup.of (M := Classes Z)).comp classConj)

omit [CompactSpace Z] in
theorem conjK_cls (p : Bundle Z) : conjK (cls p) = cls p.conj :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply
    ((Algebra.GrothendieckAddGroup.of (M := Classes Z)).comp classConj)) (Quotient.mk _ p)

omit [CompactSpace Z] in
theorem toWitt_conjK (x : K Z) : toWitt (conjK x) = Witt.map (conjStar Z) (toWitt x) := by
  have key : ∀ p : Bundle Z, toWitt (conjK (cls p)) =
      Witt.map (conjStar Z) (toWitt (cls p)) := by
    intro p
    rw [conjK_cls,toWitt_cls,toWitt_cls]
    unfold bundleWitt
    change _ = Witt.map (conjStar Z) (Witt.of (positiveData p.proj p.idem p.herm).toFin)
    rw [Witt.map_of]
    refine congrArg Witt.of (congrArg (HermitianForm.mk _) (data_ext ?_ ?_ ?_))
    · rfl
    · change (positiveData p.conj.proj p.conj.idem p.conj.herm).gram.submatrix _ _ =
        ((positiveData p.proj p.idem p.herm).gram.submatrix _ _).map (conjStar Z)
      rw [positiveData_gram,positiveData_gram]
      rfl
    · change (positiveData p.conj.proj p.conj.idem p.conj.herm).inverse.submatrix _ _ =
        ((positiveData p.proj p.idem p.herm).inverse.submatrix _ _).map (conjStar Z)
      rw [positiveData_inverse,positiveData_inverse]
      rfl
  have hom : (toWitt (X := Z)).comp conjK = (Witt.map (conjStar Z)).comp (toWitt (X := Z)) := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    refine AddMonoidHom.ext fun c => ?_
    induction c using Quotient.inductionOn with
    | h p => exact key p
  exact DFunLike.congr_fun hom x

def conjV (Z : Type) [TopologicalSpace Z] : V Z →ₗ[ℤ] V Z := RationalWitt.map (conjStar Z)

theorem conjV_rat (x : K Z) : conjV Z (rat Z x) = rat Z (conjK x) := by
  change RationalWitt.map (conjStar Z) (1 ⊗ₜ[ℤ] toWitt x) = 1 ⊗ₜ[ℤ] toWitt (conjK x)
  rw [RationalWitt.map_tmul,toWitt_conjK]

omit [CompactSpace Y] [CompactSpace Z] in
theorem conjV_vmap (f : C(Y,Z)) (z : V Z) : conjV Y (vmap f z) = vmap f (conjV Z z) := by
  unfold conjV vmap
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp,← LinearMap.comp_apply,
    ← RationalWitt.map_comp]
  have e : (conjStar Y).comp (compStar f) = (compStar f).comp (conjStar Z) :=
    NonUnitalStarRingHom.ext fun _ => ContinuousMap.ext fun _ => rfl
  rw [e]

theorem vmap_neg_one {W : Type} [TopologicalSpace W] (z : V W) (N : ℤ) (N0 : N ≠ 0)
    (h : N • z = 0) [CompactSpace W] : z = 0 := by
  have : (N : ℚ) • z = 0 := by rwa [Int.cast_smul_eq_zsmul]
  exact (smul_eq_zero.mp this).resolve_left (Int.cast_ne_zero.mpr N0)

theorem vmap_homotopic {f g : C(Y,Z)} (h : f.Homotopic g) (z : V Z) : vmap f z = vmap g z := by
  obtain ⟨H⟩ := h
  have same : pull f = pull g := by
    have key : ∀ p : Bundle Z, pull f (cls p) = pull g (cls p) := by
      intro p
      rw [pull_cls,pull_cls]
      have e : Equivalent (p.pull f) (p.pull g) := by
        have first : Equivalent (p.pull f) (ofIndex (p.proj.comp f) (fun y => p.idem _)
            (fun y => p.herm _)) :=
          equivalent_of_reindex (Fintype.equivFin (Fin p.n)) fun _ => rfl
        have last : Equivalent (ofIndex (p.proj.comp g) (fun y => p.idem _) (fun y => p.herm _))
            (p.pull g) :=
          (show Equivalent (p.pull g) (ofIndex (p.proj.comp g) (fun y => p.idem _)
            (fun y => p.herm _)) from
              equivalent_of_reindex (Fintype.equivFin (Fin p.n)) fun _ => rfl).symm
        refine first.trans (Equivalent.trans ?_ last)
        exact ofIndex_equivalent_of_homotopy (p.proj.comp H.toContinuousMap)
          (fun _ => p.idem _) (fun _ => p.herm _)
          (fun y => congrArg p.proj (H.apply_zero y)) (fun y => congrArg p.proj (H.apply_one y))
      unfold cls
      exact congrArg _ (Quotient.sound (s := bundleSetoid Y) e)
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    refine AddMonoidHom.ext fun c => ?_
    induction c using Quotient.inductionOn with
    | h p => exact key p
  obtain ⟨N,N0,x,e⟩ := exists_rat z
  refine sub_eq_zero.mp (vmap_neg_one _ N N0 ?_)
  rw [smul_sub,← map_zsmul,← map_zsmul,e,vmap_rat,vmap_rat,same,sub_self]

section Reflection

variable {N : ℕ}

def mirror (v z : Fin N → ℝ) : Fin N → ℝ := z - (2 * ∑ j, v j * z j) • v

theorem mirror_mirror (v : Fin N → ℝ) (hv : ∑ j, v j * v j = 1) (z : Fin N → ℝ) :
    mirror v (mirror v z) = z := by
  have dot : ∑ j, v j * mirror v z j = -∑ j, v j * z j := by
    simp only [mirror,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
    have e : ∑ j, v j * ((2 * ∑ i, v i * z i) * v j) = 2 * ∑ i, v i * z i := by
      have : ∀ j, v j * ((2 * ∑ i, v i * z i) * v j) = (2 * ∑ i, v i * z i) * (v j * v j) :=
        fun j => by ring
      simp only [this,← Finset.mul_sum,hv,mul_one]
    rw [e]
    ring
  change mirror v z - (2 * ∑ j, v j * mirror v z j) • v = z
  rw [dot]
  unfold mirror
  module

def extendPoint (f : (Fin N → ℝ) → (Fin N → ℝ)) (s : S N) : S N := OnePoint.map f s

theorem continuous_extend_family {T : Type} [TopologicalSpace T] [CompactSpace T]
    (f : T → (Fin N → ℝ) → (Fin N → ℝ)) (hf : Continuous fun p : T × (Fin N → ℝ) => f p.1 p.2)
    (inv : ∀ t z, f t (f t z) = z) : Continuous fun p : T × S N => OnePoint.map (f p.1) p.2 := by
  refine continuous_def.mpr fun U hU => isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨t,s⟩ := p
  induction s using OnePoint.rec with
  | infty =>
    have h : OnePoint.infty ∈ U := hp
    set C : Set (Fin N → ℝ) := (((↑) : (Fin N → ℝ) → S N) ⁻¹' U)ᶜ with hC
    have comp : IsCompact C := ((OnePoint.isOpen_iff_of_mem h).mp hU).2
    set D := (fun p : T × (Fin N → ℝ) => f p.1 p.2) '' (univ ×ˢ C) with hD
    have Dc : IsCompact D := (isCompact_univ.prod comp).image hf
    have nb : ((↑) : (Fin N → ℝ) → S N) '' Dᶜ ∪ {OnePoint.infty} ∈ 𝓝 (OnePoint.infty : S N) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨Dc.isClosed,Dc⟩
    refine Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem nb) fun q hq => ?_
    obtain ⟨t',s'⟩ := q
    rcases hq.2 with ⟨d,hd,rfl⟩ | e
    · change ((f t' d : Fin N → ℝ) : S N) ∈ U
      by_contra bad
      exact hd ⟨(t',f t' d),⟨mem_univ _,bad⟩,inv t' d⟩
    · rw [mem_singleton_iff] at e
      subst e
      exact h
  | coe z =>
    have open2 : IsOpenEmbedding fun q : T × (Fin N → ℝ) => (q.1,(q.2 : S N)) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    rw [show (t,(z : S N)) = (fun q : T × (Fin N → ℝ) => (q.1,(q.2 : S N))) (t,z) from rfl,
      ← open2.map_nhds_eq]
    exact (OnePoint.continuous_coe.comp hf).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)

end Reflection

def unitVector (N : ℕ) (i : Fin N) : Fin N → ℝ := Pi.single i 1

theorem unitVector_norm (N : ℕ) (i : Fin N) : ∑ j, unitVector N i j * unitVector N i j = 1 := by
  simp [unitVector,Pi.single_apply]

theorem continuous_mirror {N : ℕ} {T : Type} [TopologicalSpace T] (v : T → Fin N → ℝ)
    (hv : Continuous v) : Continuous fun p : T × (Fin N → ℝ) => mirror (v p.1) p.2 := by
  have a := hv.comp (continuous_fst : Continuous fun p : T × (Fin N → ℝ) => p.1)
  have c : Continuous fun p : T × (Fin N → ℝ) => 2 * ∑ j, v p.1 j * p.2 j :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).comp a).mul ((continuous_apply j).comp continuous_snd))
  exact continuous_snd.sub (c.smul a)

def reflect (N : ℕ) (i : Fin N) : C(S N, S N) :=
  ⟨fun s => OnePoint.map (mirror (unitVector N i)) s,
    (continuous_extend_family (T := PUnit) (fun _ => mirror (unitVector N i))
      (continuous_mirror (fun _ : PUnit => unitVector N i) continuous_const)
      (fun _ z => mirror_mirror _ (unitVector_norm N i) z)).comp
        (continuous_const.prodMk continuous_id : Continuous fun s : S N => (PUnit.unit,s))⟩

theorem mirror_unit_apply (N : ℕ) (i : Fin N) (z : Fin N → ℝ) (j : Fin N) :
    mirror (unitVector N i) z j = if j = i then -z j else z j := by
  have dot : ∑ l, unitVector N i l * z l = z i := by
    simp [unitVector,Pi.single_apply]
  unfold mirror
  rw [Pi.sub_apply,Pi.smul_apply,dot]
  simp only [smul_eq_mul,unitVector,Pi.single_apply]
  split_ifs with h
  · subst h
    ring
  · ring

theorem reflect_homotopic (N : ℕ) (i j : Fin N) (ij : i ≠ j) :
    (reflect N i).Homotopic (reflect N j) := by
  set v : I → Fin N → ℝ := fun t =>
    Real.cos (Real.pi/2 * t) • unitVector N i + Real.sin (Real.pi/2 * t) • unitVector N j with hv
  have vc : Continuous v := by
    have c : Continuous fun t : I => Real.pi/2 * (t:ℝ) := continuous_const.mul continuous_subtype_val
    exact ((Real.continuous_cos.comp c).smul continuous_const).add
      ((Real.continuous_sin.comp c).smul continuous_const)
  have vn : ∀ t, ∑ l, v t l * v t l = 1 := by
    intro t
    have e : ∀ l, v t l * v t l =
        Real.cos (Real.pi/2 * t) ^ 2 * (unitVector N i l * unitVector N i l) +
          Real.sin (Real.pi/2 * t) ^ 2 * (unitVector N j l * unitVector N j l) := by
      intro l
      have z : unitVector N i l * unitVector N j l = 0 := by
        simp only [unitVector,Pi.single_apply]
        split_ifs with a b
        · exact absurd (a.symm.trans b) ij
        all_goals simp
      simp only [hv,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination
        (2 * Real.cos (Real.pi/2 * t) * Real.sin (Real.pi/2 * t)) * z
    simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,unitVector_norm,mul_one,
      Real.cos_sq_add_sin_sq]
  have cont := continuous_extend_family (fun t => mirror (v t)) (continuous_mirror v vc)
    (fun t z => mirror_mirror _ (vn t) z)
  refine ⟨{
    toContinuousMap := ⟨fun p => OnePoint.map (mirror (v p.1)) p.2,cont⟩
    map_zero_left := fun s => ?_
    map_one_left := fun s => ?_ }⟩
  · have e : v 0 = unitVector N i := by simp [hv]
    change OnePoint.map (mirror (v 0)) s = OnePoint.map (mirror (unitVector N i)) s
    rw [e]
  · have e : v 1 = unitVector N j := by simp [hv]
    change OnePoint.map (mirror (v 1)) s = OnePoint.map (mirror (unitVector N j)) s
    rw [e]

def flip : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun p => (-p.1,p.2),continuous_fst.neg.prodMk continuous_snd⟩

def mirrorSphere : C(Sphere, Sphere) :=
  (⟨(Homeomorph.onePointCongr ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ))),
    (Homeomorph.onePointCongr ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ))).continuous⟩ :
      C(Sphere, Sphere))

theorem mirrorSphere_infty : mirrorSphere OnePoint.infty = OnePoint.infty :=
  rfl

theorem mirrorSphere_coe (a : ℝ × ℝ) : mirrorSphere (a : Sphere) = ((-a.1,a.2) : ℝ × ℝ) :=
  rfl

theorem reflect_smash_zero (n : ℕ) (a : Sphere) (b : S n) :
    reflect (n+2) 0 (smash n (a,b)) = smash n (mirrorSphere a,b) := by
  induction a using OnePoint.rec with
  | infty =>
    rw [mirrorSphere_infty,smash_left]
    rfl
  | coe a =>
    induction b using OnePoint.rec with
    | infty =>
      rw [smash_right,smash_right]
      rfl
    | coe b =>
      change ((mirror (unitVector (n+2) 0) (Fin.cons a.1 (Fin.cons a.2 b)) : Fin (n+2) → ℝ) :
        S (n+2)) = ((Fin.cons (-a.1) (Fin.cons a.2 b) : Fin (n+2) → ℝ) : S (n+2))
      refine congrArg _ (funext fun j => ?_)
      rw [mirror_unit_apply]
      induction j using Fin.cases with
      | zero => simp
      | succ j => simp [Fin.succ_ne_zero]

theorem reflect_smash_two (n : ℕ) (i : Fin n) (a : Sphere) (b : S n) :
    reflect (n+2) i.succ.succ (smash n (a,b)) = smash n (a,reflect n i b) := by
  induction a using OnePoint.rec with
  | infty =>
    rw [smash_left,smash_left]
    rfl
  | coe a =>
    induction b using OnePoint.rec with
    | infty =>
      have e : reflect n i OnePoint.infty = OnePoint.infty := rfl
      rw [e,smash_right]
      rfl
    | coe b =>
      change ((mirror (unitVector (n+2) i.succ.succ) (Fin.cons a.1 (Fin.cons a.2 b)) :
          Fin (n+2) → ℝ) : S (n+2)) =
        ((Fin.cons a.1 (Fin.cons a.2 (mirror (unitVector n i) b)) : Fin (n+2) → ℝ) : S (n+2))
      refine congrArg _ (funext fun j => ?_)
      rw [mirror_unit_apply]
      induction j using Fin.cases with
      | zero => simp [(Fin.succ_ne_zero _).symm]
      | succ j =>
        induction j using Fin.cases with
        | zero =>
          have ne : Fin.succ (0 : Fin (n+1)) ≠ i.succ.succ := fun e =>
            (Fin.succ_ne_zero i) (Fin.succ_injective _ e).symm
          rw [ite_eq_right ne]
          rfl
        | succ j =>
          simp only [Fin.cons_succ,Fin.succ_inj,mirror_unit_apply]

theorem column_proj_conj (a d : ℂ) :
    (Column.proj a d).map (starRingEnd ℂ) = Column.proj (conj a) (conj d) := by
  ext i j
  change conj (Column.col a d i * Column.row a d j) =
    Column.col (conj a) (conj d) i * Column.row (conj a) (conj d) j
  have c : ∀ i, conj (Column.col a d i) = Column.col (conj a) (conj d) i := by
    intro i
    fin_cases i <;> simp [Column.col,map_ofNat]
  have r : ∀ j, conj (Column.row a d j) = Column.row (conj a) (conj d) j := by
    intro j
    fin_cases j <;> simp [Column.row,map_ofNat]
  rw [map_mul,c,r]

theorem loop_neg (ξ : ℝ) : loop (-ξ) = conj (loop ξ) := by
  have ramp_neg : Novikov.Cut.ramp ((-ξ+1)/2) = 1 - Novikov.Cut.ramp ((ξ+1)/2) := by
    unfold Novikov.Cut.ramp
    have e : (-ξ+1)/2 = 1 - (ξ+1)/2 := by ring
    rw [e]
    set t := (ξ+1)/2
    rcases le_total t 0 with a | a
    · rw [min_eq_left (by linarith : (1:ℝ) ≤ 1-t),max_eq_right zero_le_one,
        min_eq_right (by linarith : t ≤ 1),max_eq_left a,sub_zero]
    rcases le_total t 1 with b | b
    · rw [min_eq_right (by linarith : 1-t ≤ 1),max_eq_right (by linarith : (0:ℝ) ≤ 1-t),
        min_eq_right b,max_eq_right a]
    · rw [min_eq_right (by linarith : 1-t ≤ 1),max_eq_left (by linarith : 1-t ≤ 0),
        min_eq_left b,max_eq_right zero_le_one,sub_self]
  unfold loop
  rw [← Complex.exp_conj,ramp_neg]
  set r := Novikov.Cut.ramp ((ξ+1)/2)
  have c : conj (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * r : ℝ) : ℂ) * -Complex.I := by
    rw [map_mul,Complex.conj_ofReal,Complex.conj_I]
  have e : ((2 * Real.pi * (1-r) : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi:ℂ) * Complex.I + ((2 * Real.pi * r : ℝ) : ℂ) * -Complex.I := by
    push_cast
    ring
  rw [c,e,Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul]

def Mirrored (a : HermitianFormData C(Sphere,ℂ) (Fin 3)) : Prop :=
  a.projection.map (conjStar Sphere) = a.projection.map (compStar mirrorSphere) ∧
    a.gram.map (conjStar Sphere) = a.gram.map (compStar mirrorSphere) ∧
      a.inverse.map (conjStar Sphere) = a.inverse.map (compStar mirrorSphere)

theorem mirrored_mul (P J : Matrix (Fin 3) (Fin 3) C(Sphere,ℂ))
    (mP : P.map (conjStar Sphere) = P.map (compStar mirrorSphere))
    (mJ : J.map (conjStar Sphere) = J.map (compStar mirrorSphere)) :
    (J * P).map (conjStar Sphere) = (J * P).map (compStar mirrorSphere) := by
  rw [Matrix.map_mul,Matrix.map_mul,mP,mJ]

theorem third_mirrored : (Column.third C(Sphere,ℂ)).map (conjStar Sphere) =
    (Column.third C(Sphere,ℂ)).map (compStar mirrorSphere) := by
  refine Matrix.ext fun i j => ContinuousMap.ext fun t => ?_
  change conj ((Column.third C(Sphere,ℂ) i j) t) =
    (Column.third C(Sphere,ℂ) i j) (mirrorSphere t)
  by_cases h : (2 : Fin 3) = i ∧ (2 : Fin 3) = j
  · obtain ⟨rfl,rfl⟩ := h
    exact map_one (starRingEnd ℂ)
  · have e : Column.third C(Sphere,ℂ) i j = 0 := by
      simp [Column.third,Matrix.single,h]
    rw [e]
    exact map_zero (starRingEnd ℂ)

theorem pairing_mirrored : scalarPairingFamily.map (conjStar Sphere) =
    scalarPairingFamily.map (compStar mirrorSphere) := by
  refine Matrix.ext fun i j => ContinuousMap.ext fun t => ?_
  change conj ((scalarPairingFamily i j) t) = (scalarPairingFamily i j) (mirrorSphere t)
  have constant : ∀ u : Sphere, (scalarPairingFamily i j) u = signedPairing (1:ℂ) i j := by
    intro u
    fin_cases i <;> fin_cases j <;> rfl
  have real : conj (signedPairing (1:ℂ) i j) = signedPairing (1:ℂ) i j := by
    fin_cases i <;> fin_cases j <;> simp [signedPairing]
  rw [constant,constant,real]

theorem scalarLineAt_conj (δ : ℝ) (t : Sphere) :
    (scalarLineAt δ t).map (starRingEnd ℂ) = scalarLineAt δ (mirrorSphere t) := by
  induction t using OnePoint.rec with
  | infty =>
    change (Column.third ℂ).map (starRingEnd ℂ) = Column.third ℂ
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Column.third,Matrix.single]
  | coe a =>
    rw [mirrorSphere_coe]
    change (scalarLine δ a.1 a.2).map (starRingEnd ℂ) = scalarLine δ (-a.1) a.2
    unfold scalarLine
    set w : ℂ := 1 + (chi δ a.2 : ℂ)*(loop a.1-1) with hw
    have e : 1 + (chi δ a.2 : ℂ)*(loop (-a.1)-1) = conj w := by
      rw [hw,loop_neg,map_add,map_mul,map_sub,map_one,Complex.conj_ofReal]
    change (Column.proj w (star w)).map (starRingEnd ℂ) =
      Column.proj (1 + (chi δ a.2 : ℂ)*(loop (-a.1)-1))
        (star (1 + (chi δ a.2 : ℂ)*(loop (-a.1)-1)))
    rw [column_proj_conj,e]
    rfl

theorem line_mirrored {δ : ℝ} (hδ : 0 < δ) : Mirrored (lineForm hδ) := by
  have mP : (scalarLineFamily hδ).map (conjStar Sphere) =
      (scalarLineFamily hδ).map (compStar mirrorSphere) := by
    refine Matrix.ext fun i j => ContinuousMap.ext fun t => ?_
    exact congrFun (congrFun (scalarLineAt_conj δ t) i) j
  exact ⟨mP,mirrored_mul _ _ mP pairing_mirrored,mirrored_mul _ _ pairing_mirrored mP⟩

theorem reference_mirrored : Mirrored scalarReferenceForm :=
  ⟨third_mirrored,mirrored_mul _ _ third_mirrored pairing_mirrored,
    mirrored_mul _ _ pairing_mirrored third_mirrored⟩

def conjUncurry (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] :
    C(Sphere, C(Z,ℂ)) →⋆ₙ+* C(Sphere × Z, ℂ) :=
  (conjStar (Sphere × Z)).comp (uncurryStar Z)

def mirrorUncurry (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] :
    C(Sphere, C(Z,ℂ)) →⋆ₙ+* C(Sphere × Z, ℂ) :=
  (compStar (mirrorSphere.prodMap (ContinuousMap.id Z))).comp (uncurryStar Z)

theorem exterior_mirrored [T2Space Z] (a : HermitianFormData C(Sphere,ℂ) (Fin 3))
    (h : Mirrored a) (b : HermitianForm C(Z,ℂ)) :
    (a.exteriorProduct (b.map (constantStar Sphere C(Z,ℂ))).data).map (conjUncurry Z) =
      (a.exteriorProduct
        ((b.map (conjStar Z)).map (constantStar Sphere C(Z,ℂ))).data).map (mirrorUncurry Z) := by
  have key : ∀ (A : Matrix (Fin 3) (Fin 3) C(Sphere,ℂ))
      (B : Matrix (Fin b.size) (Fin b.size) C(Z,ℂ)),
      A.map (conjStar Sphere) = A.map (compStar mirrorSphere) →
      (scalarTensor A (B.map (constantStar Sphere C(Z,ℂ)))).map (conjUncurry Z) =
        (scalarTensor A ((B.map (conjStar Z)).map
          (constantStar Sphere C(Z,ℂ)))).map (mirrorUncurry Z) := by
    intro A B hA
    refine Matrix.ext fun i j => ContinuousMap.ext fun t => ?_
    have e := DFunLike.congr_fun (congrFun (congrFun hA i.1) j.1) t.1
    change conj (A i.1 j.1 t.1 * B i.2 j.2 t.2) =
      A i.1 j.1 (mirrorSphere t.1) * conj (B i.2 j.2 t.2)
    rw [map_mul]
    exact congrArg (· * conj (B i.2 j.2 t.2)) e
  exact data_ext (key _ _ h.1) (key _ _ h.2.1) (key _ _ h.2.2)

theorem betaExterior_mirrored [T2Space Z] (w : Witt C(Z,ℂ)) :
    Witt.map (conjUncurry Z) (betaExterior C(Z,ℂ) (one_pos (α := ℝ)) w) =
      Witt.map (mirrorUncurry Z)
        (betaExterior C(Z,ℂ) (one_pos (α := ℝ)) (Witt.map (conjStar Z) w)) := by
  have hom : (Witt.map (conjUncurry Z)).comp (betaExterior C(Z,ℂ) (one_pos (α := ℝ))) =
      (Witt.map (mirrorUncurry Z)).comp
        ((betaExterior C(Z,ℂ) (one_pos (α := ℝ))).comp (Witt.map (conjStar Z))) := by
    refine Witt.hom_ext fun b => ?_
    change Witt.map (conjUncurry Z) (betaExterior C(Z,ℂ) _ (Witt.of b)) =
      Witt.map (mirrorUncurry Z) (betaExterior C(Z,ℂ) _ (Witt.map (conjStar Z) (Witt.of b)))
    rw [Witt.map_of,betaExterior_on_form,betaExterior_on_form,map_sub,map_sub,witt_map_ofData,
      witt_map_ofData,witt_map_ofData,witt_map_ofData,
      exterior_mirrored _ (line_mirrored one_pos),exterior_mirrored _ reference_mirrored]
    rfl
  exact DFunLike.congr_fun hom w

theorem conjV_bott [T2Space Z] (y : V Z) :
    conjV (Sphere × Z) (bott Z y) =
      vmap (mirrorSphere.prodMap (ContinuousMap.id Z)) (bott Z (conjV Z y)) := by
  have h : ((conjV (Sphere × Z)).comp (bott Z)) =
      (vmap (mirrorSphere.prodMap (ContinuousMap.id Z))).comp ((bott Z).comp (conjV Z)) := by
    refine TensorProduct.ext' fun q w => ?_
    change RationalWitt.map (conjStar (Sphere × Z))
        (RationalWitt.map (uncurryStar Z) (betaRational C(Z,ℂ) one_pos (q ⊗ₜ[ℤ] w))) =
      RationalWitt.map (compStar (mirrorSphere.prodMap (ContinuousMap.id Z)))
        (RationalWitt.map (uncurryStar Z)
          (betaRational C(Z,ℂ) one_pos (RationalWitt.map (conjStar Z) (q ⊗ₜ[ℤ] w))))
    rw [RationalWitt.map_tmul,betaRational_tmul,betaRational_tmul,RationalWitt.map_tmul,
      RationalWitt.map_tmul,RationalWitt.map_tmul,RationalWitt.map_tmul]
    refine congrArg (q ⊗ₜ[ℤ] ·) ?_
    have m := betaExterior_mirrored (Z := Z) w
    unfold conjUncurry mirrorUncurry at m
    rw [Witt.map_comp,Witt.map_comp] at m
    exact m
  exact LinearMap.congr_fun h y

theorem conjK_zero_sphere : conjK (Z := S 0) = AddMonoidHom.id (K (S 0)) := by
  have : Finite (S 0) := by
    refine Finite.of_surjective
      (fun b : Bool => if b then ((fun _ => 0 : Fin 0 → ℝ) : S 0) else OnePoint.infty) fun s => ?_
    induction s using OnePoint.rec with
    | infty => exact ⟨false,rfl⟩
    | coe a =>
      refine ⟨true,?_⟩
      change ((fun _ => 0 : Fin 0 → ℝ) : S 0) = (a : S 0)
      exact congrArg _ (funext fun i : Fin 0 => i.elim0)
  have : DiscreteTopology (S 0) := Finite.instDiscreteTopology
  refine AddMonoidHom.ext fun x => sub_eq_zero.mp (eq_zero_of_discrete _ fun t => ?_)
  obtain ⟨p,r,rfl⟩ := exists_bundle_sub x
  have rank : ∀ b : Bundle (S 0), fibreRank b.conj t = fibreRank b t := by
    intro b
    have h1 := trace_fibre b.conj t
    have h2 := trace_fibre b t
    have e : (b.conj.proj t).trace = conj ((b.proj t).trace) := by
      change ((b.proj t).map (starRingEnd ℂ)).trace = _
      exact (AddMonoidHom.map_trace (starRingEnd ℂ).toAddMonoidHom (b.proj t)).symm
    rw [h1,h2,map_natCast] at e
    exact_mod_cast e
  rw [AddMonoidHom.id_apply,map_sub,map_sub,map_sub,conjK_cls,conjK_cls,map_sub,
    rankAt_cls,rankAt_cls,rankAt_cls,rankAt_cls,rank,rank,sub_self]

def Antipodal (n : ℕ) (i : Fin n) : Prop := ∀ z : V (S n), Reduced z → vmap (reflect n i) z = -z

def Sign (n : ℕ) (ε : ℤ) : Prop := ∀ z : V (S n), Reduced z → conjV (S n) z = ε • z

theorem sign_two
    (real : ∀ x : K (S 2), pull (base 2) x = 0 → rat (S 2) (x + conjK x) = 0) :
    Sign 2 (-1) := by
  intro z hz
  obtain ⟨N,N0,x,e⟩ := exists_rat z
  set x' := x - pull (base 2) x with hx'
  have torsion : rat (S 2) (pull (base 2) x) = 0 := by
    rw [← vmap_rat,← e,map_zsmul,hz,smul_zero]
  have e' : N • z = rat (S 2) x' := by rw [hx',map_sub,torsion,sub_zero,e]
  have red : pull (base 2) x' = 0 := by
    have twice : ∀ w : K (S 2), pull (base 2) (pull (base 2) w) = pull (base 2) w := by
      intro w
      obtain ⟨p,r,rfl⟩ := exists_bundle_sub w
      simp only [map_sub,pull_cls]
      rfl
    rw [hx',map_sub,twice,sub_self]
  have h := real x' red
  rw [map_add,← e',← conjV_rat,← e',map_zsmul,← smul_add] at h
  have : z + conjV (S 2) z = 0 := vmap_neg_one _ N N0 h
  rw [neg_one_zsmul]
  exact eq_neg_of_add_eq_zero_right this

theorem odd_two (s : Sign 2 (-1)) : Antipodal 2 0 := by
  intro z hz
  obtain ⟨y,hy,e⟩ := reduced_bott_step 0 z hz
  have fixed : conjV (S 0) y = y := by
    obtain ⟨N,N0,x,hx⟩ := exists_rat y
    refine sub_eq_zero.mp (vmap_neg_one _ N N0 ?_)
    rw [smul_sub,← map_zsmul,hx,conjV_rat,conjK_zero_sphere,AddMonoidHom.id_apply,sub_self]
  have h := conjV_bott (Z := S 0) y
  rw [fixed,← e,conjV_vmap,s z hz,vmap_comp] at h
  have compat : (smash 0).comp (mirrorSphere.prodMap (ContinuousMap.id (S 0))) =
      (reflect 2 0).comp (smash 0) :=
    ContinuousMap.ext fun p => (reflect_smash_zero 0 p.1 p.2).symm
  rw [compat,← vmap_comp] at h
  have inj : (-1 : ℤ) • z = vmap (reflect 2 0) z := by
    refine sub_eq_zero.mp (rat_injective_of_collapse (collapse_smash 0) _ ?_)
    rw [map_sub,h,sub_self]
  rw [← inj,neg_one_zsmul]

theorem reduced_reflect {n : ℕ} (i : Fin n) (z : V (S n)) (hz : Reduced z) :
    Reduced (vmap (reflect n i) z) := by
  unfold Reduced at *
  rw [vmap_comp]
  have e : (reflect n i).comp (base n) = base n := ContinuousMap.ext fun _ => rfl
  rw [e,hz]

theorem sign_step (n : ℕ) (hn : 1 ≤ n) (ε : ℤ) (odd : ∀ i : Fin n, Antipodal n i) (s : Sign n ε) :
    (∀ i : Fin (n+2), Antipodal (n+2) i) ∧ Sign (n+2) (-ε) := by
  have high : ∀ i : Fin n, Antipodal (n+2) i.succ.succ := by
    intro i z hz
    obtain ⟨y,hy,e⟩ := reduced_bott_step n z hz
    have h := vmap_bott (Y := S n) (reflect n i) y
    rw [odd i y hy,map_neg,← e,vmap_comp] at h
    have compat : (smash n).comp ((ContinuousMap.id Sphere).prodMap (reflect n i)) =
        (reflect (n+2) i.succ.succ).comp (smash n) :=
      ContinuousMap.ext fun p => (reflect_smash_two n i p.1 p.2).symm
    rw [compat,← vmap_comp] at h
    refine sub_eq_zero.mp (rat_injective_of_collapse (collapse_smash n) _ ?_)
    rw [map_sub,map_neg,h,sub_self]
  have all : ∀ i : Fin (n+2), Antipodal (n+2) i := by
    intro i z hz
    set i0 : Fin n := ⟨0,hn⟩ with hi0
    by_cases c : i = i0.succ.succ
    · rw [c]
      exact high i0 z hz
    rw [vmap_homotopic (reflect_homotopic (n+2) i i0.succ.succ c)]
    exact high i0 z hz
  refine ⟨all,fun z hz => ?_⟩
  obtain ⟨y,hy,e⟩ := reduced_bott_step n z hz
  have h := conjV_bott (Z := S n) y
  rw [s y hy,map_zsmul,map_zsmul,← e,conjV_vmap,vmap_comp] at h
  have compat : (smash n).comp (mirrorSphere.prodMap (ContinuousMap.id (S n))) =
      (reflect (n+2) 0).comp (smash n) :=
    ContinuousMap.ext fun p => (reflect_smash_zero n p.1 p.2).symm
  rw [compat,← vmap_comp,all 0 z hz,map_neg,smul_neg,← neg_smul] at h
  refine sub_eq_zero.mp (rat_injective_of_collapse (collapse_smash n) _ ?_)
  rw [map_sub,map_zsmul,h,sub_self]

theorem sign_even (s : Sign 2 (-1)) (m : ℕ) :
    (∀ i : Fin (2*m+2), Antipodal (2*m+2) i) ∧ Sign (2*m+2) ((-1)^(m+1)) := by
  induction m with
  | zero =>
    have h0 := odd_two s
    refine ⟨fun i => ?_,by simpa using s⟩
    change Fin 2 at i
    change Antipodal 2 i
    by_cases c : i = 0
    · rw [c]
      exact h0
    intro z hz
    rw [vmap_homotopic (reflect_homotopic 2 i 0 c)]
    exact h0 z hz
  | succ m ih =>
    have h := sign_step (2*m+2) (by omega) _ ih.1 ih.2
    refine ⟨h.1,?_⟩
    have e : ((-1:ℤ))^(m+1+1) = -(-1)^(m+1) := by
      rw [pow_succ,mul_neg_one]
    rw [e]
    exact h.2

theorem real_torsion (s : Sign 2 (-1)) (m : ℕ) (x : K (S (4*m+2)))
    (red : pull (base (4*m+2)) x = 0) (real : conjK x = x) : rat (S (4*m+2)) x = 0 := by
  have h := (sign_even s (2*m)).2
  have e1 : 2*(2*m)+2 = 4*m+2 := by omega
  have e2 : ((-1:ℤ))^(2*m+1) = -1 := by
    rw [pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
  rw [e1,e2] at h
  have r : Reduced (rat (S (4*m+2)) x) := by
    unfold Reduced
    rw [vmap_rat,red,map_zero]
  have c := h _ r
  rw [conjV_rat,real,neg_one_zsmul] at c
  refine vmap_neg_one _ 2 two_ne_zero ?_
  rw [two_zsmul]
  nth_rewrite 2 [c]
  rw [add_neg_cancel]

end Novikov.Serre.VectorK
