module

public import Novikov.SerreClass.WittIso
public import Novikov.BottSurjectivity

@[expose] public section

noncomputable section

open Matrix Set Function Topology Novikov.BottPeriodicity Novikov.Cut
open scoped ComplexOrder TensorProduct nonZeroDivisors

namespace Novikov.Serre.VectorK

variable {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
  [TopologicalSpace Z] [CompactSpace Z]

abbrev V (Z : Type) [TopologicalSpace Z] := RationalWitt C(Z,ℂ)

def compStar (f : C(Y,Z)) : C(Z,ℂ) →⋆ₙ+* C(Y,ℂ) where
  toFun g := g.comp f
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def vmap (f : C(Y,Z)) : V Z →ₗ[ℤ] V Y := RationalWitt.map (compStar f)

omit [CompactSpace X] [CompactSpace Y] [CompactSpace Z] in
theorem vmap_comp (f : C(X,Y)) (g : C(Y,Z)) (z : V Z) :
    vmap f (vmap g z) = vmap (g.comp f) z := by
  unfold vmap
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp]
  rfl

def rat (Z : Type) [TopologicalSpace Z] [CompactSpace Z] : K Z →+ V Z :=
  (TensorProduct.mk ℤ ℚ (Witt C(Z,ℂ)) 1).toAddMonoidHom.comp toWitt

theorem rat_eq_zero (x : K Z) : rat Z x = 0 ↔ ∃ N : ℤ, N ≠ 0 ∧ N • x = 0 := by
  have : IsLocalization (nonZeroDivisors ℤ) ℚ := Rat.isFractionRing
  have : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ (Witt C(Z,ℂ)) 1) :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ
  change TensorProduct.mk ℤ ℚ (Witt C(Z,ℂ)) 1 (toWitt x) = 0 ↔ _
  rw [IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)]
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N,nonZeroDivisors.coe_ne_zero N,?_⟩
    have h := congrArg wittHom (show (N:ℤ) • toWitt x = 0 from hN)
    rwa [map_zsmul,wittHom_toWitt,map_zero] at h
  · rintro ⟨N,N0,h⟩
    refine ⟨⟨N,mem_nonZeroDivisors_of_ne_zero N0⟩,?_⟩
    change N • toWitt x = 0
    rw [← map_zsmul,h,map_zero]

theorem exists_rat (z : V Z) : ∃ N : ℤ, N ≠ 0 ∧ ∃ x : K Z, N • z = rat Z x := by
  have : IsLocalization (nonZeroDivisors ℤ) ℚ := Rat.isFractionRing
  have : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ (Witt C(Z,ℂ)) 1) :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ
  obtain ⟨⟨w,N⟩,h⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ (Witt C(Z,ℂ)) 1) z
  refine ⟨N,nonZeroDivisors.coe_ne_zero N,wittHom w,?_⟩
  change (N:ℤ) • z = TensorProduct.mk ℤ ℚ (Witt C(Z,ℂ)) 1 (toWitt (wittHom w))
  rw [toWitt_wittHom]
  exact h

omit [CompactSpace Y] [CompactSpace Z] in
theorem toWitt_pull (f : C(Y,Z)) (x : K Z) :
    toWitt (pull f x) = Witt.map (compStar f) (toWitt x) := by
  have key : ∀ p : Bundle Z, toWitt (pull f (cls p)) =
      Witt.map (compStar f) (toWitt (cls p)) := by
    intro p
    rw [pull_cls,toWitt_cls,toWitt_cls]
    unfold bundleWitt
    change _ = Witt.map (compStar f) (Witt.of (positiveData p.proj p.idem p.herm).toFin)
    rw [Witt.map_of]
    refine congrArg Witt.of (congrArg (HermitianForm.mk _) (data_ext ?_ ?_ ?_))
    · rfl
    · change (positiveData (p.pull f).proj (p.pull f).idem (p.pull f).herm).gram.submatrix _ _ =
        ((positiveData p.proj p.idem p.herm).gram.submatrix _ _).map (compStar f)
      rw [positiveData_gram,positiveData_gram]
      rfl
    · change (positiveData (p.pull f).proj (p.pull f).idem (p.pull f).herm).inverse.submatrix _ _ =
        ((positiveData p.proj p.idem p.herm).inverse.submatrix _ _).map (compStar f)
      rw [positiveData_inverse,positiveData_inverse]
      rfl
  have hom : (toWitt (X := Y)).comp (pull f) = (Witt.map (compStar f)).comp (toWitt (X := Z)) := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    refine AddMonoidHom.ext fun c => ?_
    induction c using Quotient.inductionOn with
    | h p => exact key p
  exact DFunLike.congr_fun hom x

theorem vmap_rat (f : C(Y,Z)) (x : K Z) : vmap f (rat Z x) = rat Y (pull f x) := by
  change RationalWitt.map (compStar f) (1 ⊗ₜ[ℤ] toWitt x) = 1 ⊗ₜ[ℤ] toWitt (pull f x)
  rw [RationalWitt.map_tmul,toWitt_pull]

omit [CompactSpace Z] in
theorem exists_bundle_sub (x : K Z) : ∃ p : Bundle Z, ∃ r : ℕ,
    x = cls p - cls (constantBundle Z r) := by
  obtain ⟨⟨a,s⟩,h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (Classes Z))).surj x
  obtain ⟨s,_⟩ := s
  induction a using Quotient.inductionOn with
  | h a =>
  induction s using Quotient.inductionOn with
  | h b =>
  obtain ⟨c,hc⟩ := exists_complement b
  refine ⟨a.add c,b.n,?_⟩
  have h1 : x + cls b = cls a := h
  have h2 : cls (a.add c) = cls a + cls c := by
    unfold cls
    rw [← map_add]
    rfl
  have h3 : cls (constantBundle Z b.n) = cls b + cls c := by
    have e : (Quotient.mk (bundleSetoid Z) (constantBundle Z b.n) : Classes Z) =
        Quotient.mk (bundleSetoid Z) b + Quotient.mk (bundleSetoid Z) c :=
      (Quotient.sound (s := bundleSetoid Z) hc).symm
    unfold cls
    rw [e,map_add]
  rw [h2,h3,← h1]
  abel

omit [CompactSpace Z] in
theorem cls_add (p q : Bundle Z) : cls (p.add q) = cls p + cls q := by
  unfold cls
  rw [← map_add]
  rfl

theorem rat_injective_of_collapse {A B W : Type} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace W] [CompactSpace W]
    {q : C(A × B, W)} {a₀ : A} {b₀ : B} (hq : Collapse q a₀ b₀) (z : V W) (h : vmap q z = 0) :
    z = 0 := by
  obtain ⟨N,N0,x,e⟩ := exists_rat z
  have h1 : rat (A × B) (pull q x) = 0 := by
    rw [← vmap_rat,← e,map_zsmul,h,smul_zero]
  obtain ⟨M,M0,h2⟩ := (rat_eq_zero _).mp h1
  obtain ⟨p,r,hx⟩ := exists_bundle_sub (M • x)
  have h3 : cls (p.pull q) = cls (constantBundle (A × B) r) := by
    have h4 : pull q (M • x) = 0 := by rw [map_zsmul,h2]
    rw [hx,map_sub,pull_cls,pull_cls,sub_eq_zero] at h4
    exact h4
  obtain ⟨c,hc⟩ := exists_trivial_of_cls_eq h3
  have hc' : Equivalent ((p.add (constantBundle W c)).pull q) (constantBundle (A × B) (r+c)) := hc
  have triv := trivial_of_pull_trivial hq _ _ hc'
  have h5 : cls (p.add (constantBundle W c)) = cls (constantBundle W (r+c)) := by
    unfold cls
    exact congrArg _ (Quotient.sound (s := bundleSetoid W) triv)
  have h6 : cls (constantBundle W (r+c)) =
      cls (constantBundle W r) + cls (constantBundle W c) := by
    rw [← cls_add]
    unfold cls
    refine congrArg _ (Quotient.sound (s := bundleSetoid W)
      (equivalent_of_reindex (Equiv.refl _) fun x => ?_))
    change blockMat (1 : Matrix (Fin r) (Fin r) ℂ) (1 : Matrix (Fin c) (Fin c) ℂ) =
      reindex (Equiv.refl (Fin (r+c))) (Equiv.refl (Fin (r+c)))
        (1 : Matrix (Fin (r+c)) (Fin (r+c)) ℂ)
    rw [reindex_refl_refl]
    unfold blockMat
    rw [fromBlocks_one,reindex_apply,submatrix_one_equiv]
  rw [cls_add,h6,add_left_inj] at h5
  have h7 : M • x = 0 := by rw [hx,h5,sub_self]
  have h8 : rat W x = 0 := (rat_eq_zero x).mpr ⟨M,M0,h7⟩
  rw [h8] at e
  rw [← Int.cast_smul_eq_zsmul ℚ] at e
  exact (smul_eq_zero.mp e).resolve_left (Int.cast_ne_zero.mpr N0)

abbrev S (n : ℕ) := OnePoint (Fin n → ℝ)

def smashFun (n : ℕ) : Sphere → S n → S (n+2)
  | some a, some b => some (Fin.cons a.1 (Fin.cons a.2 b) : Fin (n+2) → ℝ)
  | _, _ => OnePoint.infty

theorem continuous_smash (n : ℕ) : Continuous fun p : Sphere × S n => smashFun n p.1 p.2 := by
  refine continuous_def.mpr fun U hU => isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have joined : Continuous fun c : (ℝ × ℝ) × (Fin n → ℝ) =>
      (Fin.cons c.1.1 (Fin.cons c.1.2 c.2) : Fin (n+2) → ℝ) := by
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero => exact continuous_fst.comp continuous_fst
    | succ i =>
      induction i using Fin.cases with
      | zero => exact continuous_snd.comp continuous_fst
      | succ i => exact (continuous_apply i).comp continuous_snd
  have finite : ∀ (a : ℝ × ℝ) (b : Fin n → ℝ),
      smashFun n (some a) (some b) ∈ U →
      (fun p : Sphere × S n => smashFun n p.1 p.2) ⁻¹' U ∈ 𝓝 ((a : Sphere),(b : S n)) := by
    intro a b h
    have open2 : IsOpenEmbedding fun c : (ℝ × ℝ) × (Fin n → ℝ) =>
        (((c.1 : ℝ × ℝ) : Sphere),((c.2 : Fin n → ℝ) : S n)) :=
      OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe
    rw [show (((a : Sphere),(b : S n)) : Sphere × S n) =
      (fun c : (ℝ × ℝ) × (Fin n → ℝ) => (((c.1 : ℝ × ℝ) : Sphere),((c.2 : Fin n → ℝ) : S n))) (a,b)
      from rfl,← open2.map_nhds_eq]
    refine (OnePoint.continuous_coe.comp joined).continuousAt.preimage_mem_nhds
      (hU.mem_nhds h)
  have top : OnePoint.infty ∈ U → ∀ (a : Sphere) (b : S n),
      a = OnePoint.infty ∨ b = OnePoint.infty →
      (fun p : Sphere × S n => smashFun n p.1 p.2) ⁻¹' U ∈ 𝓝 (a,b) := by
    intro h a b hab
    set C : Set (Fin (n+2) → ℝ) := (((↑) : (Fin (n+2) → ℝ) → S (n+2)) ⁻¹' U)ᶜ with hC
    have comp : IsCompact C := ((OnePoint.isOpen_iff_of_mem h).mp hU).2
    let head : (Fin (n+2) → ℝ) → ℝ × ℝ := fun y => (y 0,y 1)
    let tail : (Fin (n+2) → ℝ) → (Fin n → ℝ) := fun y i => y i.succ.succ
    have ch : Continuous head := (continuous_apply 0).prodMk (continuous_apply 1)
    have ct : Continuous tail := continuous_pi fun i => continuous_apply _
    have value : ∀ (c : ℝ × ℝ) (d : Fin n → ℝ), c ∉ head '' C ∨ d ∉ tail '' C →
        smashFun n (some c) (some d) ∈ U := by
      intro c d hcd
      change ((Fin.cons c.1 (Fin.cons c.2 d) : Fin (n+2) → ℝ) : S (n+2)) ∈ U
      by_contra bad
      have mem : (Fin.cons c.1 (Fin.cons c.2 d) : Fin (n+2) → ℝ) ∈ C := bad
      rcases hcd with hc | hd
      · exact hc ⟨_,mem,rfl⟩
      · exact hd ⟨_,mem,rfl⟩
    rcases hab with rfl | rfl
    · have nb : ((↑) : ℝ × ℝ → Sphere) '' (head '' C)ᶜ ∪ {OnePoint.infty} ∈
          𝓝 (OnePoint.infty : Sphere) :=
        OnePoint.hasBasis_nhds_infty.mem_of_mem
          ⟨(comp.image ch).isClosed,comp.image ch⟩
      refine Filter.mem_of_superset (prod_mem_nhds nb Filter.univ_mem) fun p hp => ?_
      obtain ⟨a',b'⟩ := p
      rcases hp.1 with ⟨c,hc,rfl⟩ | e
      · induction b' using OnePoint.rec with
        | infty => exact h
        | coe d => exact value c d (Or.inl hc)
      · rw [Set.mem_singleton_iff] at e
        subst e
        cases b' using OnePoint.rec <;> exact h
    · have nb : ((↑) : (Fin n → ℝ) → S n) '' (tail '' C)ᶜ ∪ {OnePoint.infty} ∈
          𝓝 (OnePoint.infty : S n) :=
        OnePoint.hasBasis_nhds_infty.mem_of_mem
          ⟨(comp.image ct).isClosed,comp.image ct⟩
      refine Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem nb) fun p hp => ?_
      obtain ⟨a',b'⟩ := p
      rcases hp.2 with ⟨d,hd,rfl⟩ | e
      · induction a' using OnePoint.rec with
        | infty => exact h
        | coe c => exact value c d (Or.inr hd)
      · rw [Set.mem_singleton_iff] at e
        subst e
        cases a' using OnePoint.rec <;> exact h
  obtain ⟨a,b⟩ := p
  induction a using OnePoint.rec with
  | infty =>
    have h : OnePoint.infty ∈ U := by
      cases b using OnePoint.rec <;> exact hp
    exact top h _ _ (Or.inl rfl)
  | coe a =>
    induction b using OnePoint.rec with
    | infty => exact top hp _ _ (Or.inr rfl)
    | coe b => exact finite a b hp

def smash (n : ℕ) : C(Sphere × S n, S (n+2)) :=
  ⟨fun p => smashFun n p.1 p.2,continuous_smash n⟩

theorem smash_left (n : ℕ) (b : S n) : smash n (OnePoint.infty,b) = OnePoint.infty := by
  change smashFun n OnePoint.infty b = _
  cases b using OnePoint.rec <;> rfl

theorem smash_right (n : ℕ) (a : Sphere) : smash n (a,OnePoint.infty) = OnePoint.infty := by
  change smashFun n a OnePoint.infty = _
  cases a using OnePoint.rec <;> rfl

theorem collapse_smash (n : ℕ) : Collapse (smash n) OnePoint.infty OnePoint.infty := by
  have at0 : smash n (OnePoint.infty,OnePoint.infty) = OnePoint.infty := smash_left n _
  have cases0 : ∀ p : Sphere × S n, (p.1 = OnePoint.infty ∨ p.2 = OnePoint.infty) ∨
      ∃ (c : ℝ × ℝ) (d : Fin n → ℝ), p = ((c : Sphere),(d : S n)) := by
    rintro ⟨a,b⟩
    induction a using OnePoint.rec with
    | infty => exact Or.inl (Or.inl rfl)
    | coe c =>
      induction b using OnePoint.rec with
      | infty => exact Or.inl (Or.inr rfl)
      | coe d => exact Or.inr ⟨c,d,rfl⟩
  have wedge : ∀ p : Sphere × S n, p.1 = OnePoint.infty ∨ p.2 = OnePoint.infty →
      smash n p = OnePoint.infty := by
    rintro ⟨a,b⟩ (h | h)
    · change a = OnePoint.infty at h
      rw [h,smash_left]
    · change b = OnePoint.infty at h
      rw [h,smash_right]
  have surj : Surjective (smash n) := by
    intro y
    induction y using OnePoint.rec with
    | infty => exact ⟨_,at0⟩
    | coe y =>
      refine ⟨(((y 0,y 1) : ℝ × ℝ),((fun i => y i.succ.succ : Fin n → ℝ) : S n)),?_⟩
      refine congrArg _ (funext fun i => ?_)
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        induction i using Fin.cases with
        | zero => rfl
        | succ i => rfl
  refine ⟨(smash n).continuous.isClosedMap.isQuotientMap (smash n).continuous surj,
    fun a b h => ?_,fun p p' h => ?_⟩
  · rw [at0]
    exact wedge (a,b) h
  · rcases cases0 p with hp | ⟨c,d,rfl⟩ <;> rcases cases0 p' with hp' | ⟨c',d',rfl⟩
    · exact Or.inr ⟨hp,hp'⟩
    · rw [wedge p hp] at h
      exact absurd h.symm (OnePoint.coe_ne_infty _)
    · rw [wedge p' hp'] at h
      exact absurd h (OnePoint.coe_ne_infty _)
    · refine Or.inl ?_
      have e := OnePoint.coe_injective h
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      have et : d = d' := funext fun i => congrFun e i.succ.succ
      have ec : c = c' := Prod.ext e0 e1
      rw [ec,et]

def uncurryStar (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] :
    C(Sphere, C(Z,ℂ)) →⋆ₙ+* C(Sphere × Z, ℂ) where
  toFun f := f.uncurry
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def curryStar (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] :
    C(Sphere × Z, ℂ) →⋆ₙ+* C(Sphere, C(Z,ℂ)) where
  toFun f := f.curry
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def bott (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] : V Z →ₗ[ℤ] V (Sphere × Z) :=
  (RationalWitt.map (uncurryStar Z)).comp (betaRational C(Z,ℂ) (one_pos (α := ℝ)))

theorem curry_uncurry_witt [T2Space Z] (w : RationalWitt C(Sphere, C(Z,ℂ))) :
    RationalWitt.map (curryStar Z) (RationalWitt.map (uncurryStar Z) w) = w := by
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp]
  have e : (curryStar Z).comp (uncurryStar Z) = NonUnitalStarRingHom.id _ :=
    NonUnitalStarRingHom.ext fun _ => ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl
  rw [e,RationalWitt.map_id]
  rfl

theorem uncurry_curry_witt [T2Space Z] (w : V (Sphere × Z)) :
    RationalWitt.map (uncurryStar Z) (RationalWitt.map (curryStar Z) w) = w := by
  unfold V at *
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp]
  have e : (uncurryStar Z).comp (curryStar Z) = NonUnitalStarRingHom.id _ :=
    NonUnitalStarRingHom.ext fun _ => ContinuousMap.ext fun _ => rfl
  rw [e,RationalWitt.map_id]
  rfl

theorem bott_injective [T2Space Z] : Injective (bott Z) := by
  intro a b h
  have h' := congrArg (RationalWitt.map (curryStar Z)) h
  change RationalWitt.map (curryStar Z) (RationalWitt.map (uncurryStar Z) _) =
    RationalWitt.map (curryStar Z) (RationalWitt.map (uncurryStar Z) _) at h'
  rw [curry_uncurry_witt,curry_uncurry_witt] at h'
  exact betaRational_injective one_pos h'

def atInfinity (Z : Type) [TopologicalSpace Z] : C(Z, Sphere × Z) :=
  ContinuousMap.prodMk (ContinuousMap.const Z OnePoint.infty) (ContinuousMap.id Z)

theorem exists_bott [T2Space Z] (w : V (Sphere × Z)) (h : vmap (atInfinity Z) w = 0) :
    ∃ y : V Z, w = bott Z y := by
  set w' := RationalWitt.map (curryStar Z) w with hw'
  have ker : RationalWitt.map (evaluationStar Sphere C(Z,ℂ) (OnePoint.infty : Sphere)) w' = 0 := by
    rw [hw',← LinearMap.comp_apply,← RationalWitt.map_comp]
    exact h
  obtain ⟨y,hy⟩ := bottMap_surjective (R := C(Z,ℂ)) one_pos ⟨w',ker⟩
  refine ⟨y,?_⟩
  have e : betaRational C(Z,ℂ) one_pos y = w' := congrArg Subtype.val hy
  change w = RationalWitt.map (uncurryStar Z) (betaRational C(Z,ℂ) _ y)
  rw [e,hw',uncurry_curry_witt]

theorem vmap_bott [T2Space Y] [T2Space Z] (g : C(Y,Z)) (y : V Z) :
    vmap ((ContinuousMap.id Sphere).prodMap g) (bott Z y) = bott Y (vmap g y) := by
  have nat := betaRational_natural (R := C(Z,ℂ)) (D := C(Y,ℂ)) (compStar g)
    (ContinuousMap.continuous_precomp g) (fun _ _ => rfl) (one_pos (α := ℝ))
  have h := LinearMap.congr_fun nat y
  change RationalWitt.map (functionStarMap Sphere (compStar g) (ContinuousMap.continuous_precomp g))
      (betaRational C(Z,ℂ) one_pos y) =
    betaRational C(Y,ℂ) one_pos (RationalWitt.map (compStar g) y) at h
  change RationalWitt.map (compStar ((ContinuousMap.id Sphere).prodMap g))
      (RationalWitt.map (uncurryStar Z) (betaRational C(Z,ℂ) one_pos y)) =
    RationalWitt.map (uncurryStar Y)
      (betaRational C(Y,ℂ) one_pos (RationalWitt.map (compStar g) y))
  have r : (compStar ((ContinuousMap.id Sphere).prodMap g)).comp (uncurryStar Z) =
      (uncurryStar Y).comp
        (functionStarMap Sphere (compStar g) (ContinuousMap.continuous_precomp g)) :=
    NonUnitalStarRingHom.ext fun _ => ContinuousMap.ext fun _ => rfl
  rw [← h,← LinearMap.comp_apply,← RationalWitt.map_comp,r,RationalWitt.map_comp,
    LinearMap.comp_apply]

def base (n : ℕ) : C(S n, S n) := ContinuousMap.const (S n) OnePoint.infty

def Reduced {n : ℕ} (z : V (S n)) : Prop := vmap (base n) z = 0

theorem reduced_bott_step (n : ℕ) (z : V (S (n+2))) (hz : Reduced z) :
    ∃ y : V (S n), Reduced y ∧ vmap (smash n) z = bott (S n) y := by
  have zero : ∀ (W : Type) [TopologicalSpace W] [CompactSpace W] (f : C(W, S (n+2))),
      (∀ w, f w = OnePoint.infty) → vmap f z = 0 := by
    intro W _ _ f hf
    have e : f = (base (n+2)).comp f := ContinuousMap.ext hf
    rw [e,← vmap_comp,hz,map_zero]
  have h : vmap (atInfinity (S n)) (vmap (smash n) z) = 0 := by
    rw [vmap_comp]
    exact zero _ _ fun b => smash_left n b
  obtain ⟨y,hy⟩ := exists_bott _ h
  refine ⟨y,?_,hy⟩
  refine bott_injective ?_
  rw [map_zero,← vmap_bott,← hy,vmap_comp]
  exact zero _ _ fun p => smash_right n p.1

def AtMostLine (n : ℕ) : Prop :=
  ∀ z z' : V (S n), Reduced z → Reduced z' → z' ≠ 0 → ∃ a b : ℤ, a ≠ 0 ∧ a • z = b • z'

def Trivial (n : ℕ) : Prop := ∀ z : V (S n), Reduced z → z = 0

theorem atMostLine_step (n : ℕ) (h : AtMostLine n) : AtMostLine (n+2) := by
  intro z z' hz hz' ne
  obtain ⟨y,hy,e⟩ := reduced_bott_step n z hz
  obtain ⟨y',hy',e'⟩ := reduced_bott_step n z' hz'
  have ne' : y' ≠ 0 := by
    intro c
    rw [c,map_zero] at e'
    exact ne (rat_injective_of_collapse (collapse_smash n) z' e')
  obtain ⟨a,b,a0,ab⟩ := h y y' hy hy' ne'
  refine ⟨a,b,a0,?_⟩
  refine sub_eq_zero.mp (rat_injective_of_collapse (collapse_smash n) _ ?_)
  rw [map_sub,map_zsmul,map_zsmul,e,e',← map_zsmul,← map_zsmul,ab,sub_self]

theorem trivial_step (n : ℕ) (h : Trivial n) : Trivial (n+2) := by
  intro z hz
  obtain ⟨y,hy,e⟩ := reduced_bott_step n z hz
  rw [h y hy,map_zero] at e
  exact rat_injective_of_collapse (collapse_smash n) z e

end Novikov.Serre.VectorK
