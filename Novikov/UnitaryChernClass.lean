module

public import Novikov.UnitaryChern
public import Novikov.TorusChernRing
public import Novikov.UniversalTopPontryagin
public import Novikov.SimplicialCohomologyNaturality

@[expose] public section

noncomputable section

namespace Novikov.PontryaginDef

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial Matrix TensorProduct

theorem freeHomologyMap_iso_bijective {S T : SSet.{0}} (e : S ≅ T) (n : ℕ) :
    Function.Bijective (freeHomologyMap e.hom n) := by
  refine ⟨fun a b h => ?_,fun y => ⟨freeHomologyMap e.inv n y,?_⟩⟩
  · have h' := congrArg (freeHomologyMap e.inv n) h
    rwa [←freeHomologyMap_comp_apply,←freeHomologyMap_comp_apply,e.hom_inv_id,freeHomologyMap_id_apply,
      freeHomologyMap_id_apply] at h'
  · rw [←freeHomologyMap_comp_apply,e.inv_hom_id,freeHomologyMap_id_apply]

theorem circleBar_homology_finrank (k : ℕ) :
    Module.finrank ℚ ((freeSimplicialComplex circleBarSet).homology (2*k))=1 := by
  let e₁ := LinearEquiv.ofBijective _ (freeHomologyMap_iso_bijective circleBarComparison (2*k))
  let e₂ := LinearEquiv.ofBijective _ (borelProjection_homology_bijective (G := Circle) (F := UnitComplexVector (k+1))
    (2*k+1) (2*k) (by omega) (fun j hj => sphere_homology_vanishing k j hj))
  let e₃ := LinearEquiv.ofBijective _ (circleQuotient_homology_bijective k (2*k))
  let e₄ := (freeSingularHomologyIso (complexProjectiveTop k) (2*k)).toLinearEquiv
  rw [(e₁.trans (e₂.symm.trans (e₃.trans (e₄.trans (complexProjectiveHomologyEvenEquiv k k le_rfl))))).finrank_eq,
    Module.finrank_self]

theorem circleBar_homology_odd (q : ℕ) (hq : Odd q) : IsZero ((freeSimplicialComplex circleBarSet).homology q) := by
  have h := ModuleCat.subsingleton_of_isZero (circleClassifying_odd_vanishing q hq)
  have : Subsingleton ((freeSimplicialComplex circleBarSet).homology q) :=
    (LinearEquiv.ofBijective _ (freeHomologyMap_iso_bijective circleBarComparison q)).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

theorem circleBar_homology_generator (k : ℕ) :
    ∃ u : (freeSimplicialComplex circleBarSet).homology (2*k), ∀ w : (freeSimplicialComplex circleBarSet).homology (2*k),
      w=simplicialFreeCohomologyClass (circleChernPowerCochain k) w • u := by
  have h₁ := circleBar_homology_finrank k
  have : FiniteDimensional ℚ ((freeSimplicialComplex circleBarSet).homology (2*k)) :=
    Module.finite_of_finrank_eq_succ h₁
  obtain ⟨v,hv,hs⟩ := finrank_eq_one_iff'.mp h₁
  let x := simplicialFreeCohomologyClass (circleChernPowerCochain k)
  have hx : x v≠0 := by
    intro h
    refine circleChernPowerClass_ne_zero k (LinearMap.ext fun w => ?_)
    obtain ⟨c,hc⟩ := hs w
    change x w=0
    rw [←hc,map_smul,h,smul_zero]
  refine ⟨(x v)⁻¹ • v,fun w => ?_⟩
  obtain ⟨c,hc⟩ := hs w
  change w=x w • (x v)⁻¹ • v
  rw [←hc,map_smul,smul_eq_mul,smul_smul,mul_assoc,mul_inv_cancel₀ hx,mul_one]

theorem torusZero_subsingleton (q : SimplexCategoryᵒᵖ) : Subsingleton ((torusClassifyingSimplicialSet 0).obj q) :=
  ⟨fun a b => by
    apply AdditiveBarSimplex.extensionality
    funext j
    apply ContinuousMap.ext
    intro x
    exact Subsingleton.elim (α := Fin 0→RealCircle) _ _⟩

def torusZeroVertex : (torusClassifyingSimplicialSet 0) _⦋0⦌ := ⟨fun _ => 0,rfl⟩

theorem torus_odd_vanishing (n q : ℕ) (hq : Odd q) :
    IsZero ((freeSimplicialComplex (torusClassifyingSimplicialSet n)).homology q) := by
  induction n generalizing q with
  | zero =>
    have := torusZero_subsingleton
    obtain ⟨j,rfl⟩ : ∃ j, q=j+1 := ⟨q-1,by
      obtain ⟨k,hk⟩ := hq
      omega⟩
    exact point_homology_vanishing _ torusZeroVertex j
  | succ n ih =>
    have hp : IsZero ((freeSimplicialComplex (simplicialProduct circleBarSet (torusClassifyingSimplicialSet n))).homology q) := by
      refine product_odd_vanishing _ _ q (fun a b hab => ?_)
      rcases Nat.even_or_odd a with ha | ha
      · refine Or.inr (ih b ?_)
        rw [←hab] at hq
        exact (Nat.odd_add'.mp hq).mpr ha
      · exact Or.inl (circleBar_homology_odd a ha)
    have h := ModuleCat.subsingleton_of_isZero hp
    have : Subsingleton ((freeSimplicialComplex (torusClassifyingSimplicialSet (n+1))).homology q) := by
      refine (show Function.Surjective (freeHomologyMap (torusConsMap n) q) from fun y => ?_).subsingleton
      let s : torusClassifyingSimplicialSet (n+1) ⟶ simplicialProduct circleBarSet (torusClassifyingSimplicialSet n) :=
        { app := fun r => TypeCat.ofHom fun p => ((torusBarProjection (n+1) 0).app r p,
            (torusReindex (Fin.succ : Fin n→Fin (n+1))).app r p)
          naturality := fun _ _ _ => rfl }
      have hs : s ≫ torusConsMap n=𝟙 _ := by
        apply NatTrans.ext
        funext r
        apply ConcreteCategory.hom_ext
        intro p
        let p' : AdditiveBarSimplex (Fin (n+1)→RealCircle) r.unop := p
        apply AdditiveBarSimplex.extensionality
        funext j
        apply ContinuousMap.ext
        intro x
        exact Fin.cons_self_tail (p'.vertices j x)
      refine ⟨freeHomologyMap s q y,?_⟩
      rw [←freeHomologyMap_comp_apply,hs,freeHomologyMap_id_apply]
    exact ModuleCat.isZero_of_subsingleton _

def torusConsInverse (n : ℕ) : torusClassifyingSimplicialSet (n+1) ⟶
    simplicialProduct circleBarSet (torusClassifyingSimplicialSet n) where
  app r := TypeCat.ofHom fun p => ((torusBarProjection (n+1) 0).app r p,
    (torusReindex (Fin.succ : Fin n→Fin (n+1))).app r p)
  naturality _ _ _ := rfl

theorem torusConsInverse_consMap (n : ℕ) : torusConsInverse n ≫ torusConsMap n=𝟙 _ := by
  apply NatTrans.ext
  funext r
  apply ConcreteCategory.hom_ext
  intro p
  let p' : AdditiveBarSimplex (Fin (n+1)→RealCircle) r.unop := p
  apply AdditiveBarSimplex.extensionality
  funext j
  apply ContinuousMap.ext
  intro x
  exact Fin.cons_self_tail (p'.vertices j x)

def torusMonomialCons {n d : ℕ} (a : ℕ) (ha : a ≤ d) (e : torusMonomialIndex n (d-a)) : torusMonomialIndex (n+1) d :=
  ⟨Fin.cons a e.val,by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [e.property]
    omega⟩

theorem torusMonomialCons_eval (n d : ℕ) (e : torusMonomialIndex (n+1) d) (i j : ℕ) (h : i+j=2*d)
    (a : simplicialCycles circleBarSet i) (b : simplicialCycles (torusClassifyingSimplicialSet n) j)
    (hi : i=2*e.val 0) (hj : j=2*(∑ k : Fin n,e.val k.succ)) :
    torusMonomialClass (n+1) d e (freeHomologyMap (torusConsMap n) (2*d) (simplicialPureCrossClass (2*d) i j h a b))=
      simplicialFreeCohomologyClass (circleChernPowerCochain (e.val 0))
          (chainClass (freeSimplicialComplex circleBarSet) (2*e.val 0) (hi ▸ a))*
        torusMonomialClass n (∑ k : Fin n,e.val k.succ) ⟨fun k => e.val k.succ,rfl⟩
          (chainClass (freeSimplicialComplex (torusClassifyingSimplicialSet n)) _ (hj ▸ b)) := by
  subst hi hj
  have h₁ := simplicialClassPullback_apply_homology (torusConsMap n) (2*d)
    (torusMonomialClass (n+1) d e) (simplicialPureCrossClass (2*d) _ _ h a b)
  refine h₁.symm.trans ?_
  unfold torusMonomialClass
  rw [simplicialClassPullback_classes _ _ (torusMonomialCochain_closed _ _ _ _),torusMonomialCochain_cons]
  exact (simplicialCrossAt_eval_pure _ _ _ (circleChernPowerCochain_closed _) (torusMonomialCochain_closed _ _ _ _) a b).trans
    (congrArg₂ (·*·) (simplicialFreeCohomologyClass_eval _ (circleChernPowerCochain_closed _) a).symm
      (simplicialFreeCohomologyClass_eval _ (torusMonomialCochain_closed _ _ _ _) b).symm)

theorem torusMonomialCons_eval_off (n d : ℕ) (e : torusMonomialIndex (n+1) d) (i j : ℕ) (h : i+j=2*d)
    (a : simplicialCycles circleBarSet i) (b : simplicialCycles (torusClassifyingSimplicialSet n) j)
    (hi : i≠2*e.val 0) :
    torusMonomialClass (n+1) d e (freeHomologyMap (torusConsMap n) (2*d) (simplicialPureCrossClass (2*d) i j h a b))=0 := by
  have h₁ := simplicialClassPullback_apply_homology (torusConsMap n) (2*d)
    (torusMonomialClass (n+1) d e) (simplicialPureCrossClass (2*d) _ _ h a b)
  refine h₁.symm.trans ?_
  unfold torusMonomialClass
  rw [simplicialClassPullback_classes _ _ (torusMonomialCochain_closed _ _ _ _),torusMonomialCochain_cons]
  exact simplicialCrossAt_eval_off _ h hi _ _ (circleChernPowerCochain_closed _) (torusMonomialCochain_closed _ _ _ _) a b

theorem torusMonomial_span (n d : ℕ) (L : simplicialFreeCohomology (torusClassifyingSimplicialSet n) (2*d)) :
    L ∈ Submodule.span ℚ (Set.range (torusMonomialClass n d)) := by
  induction n generalizing d with
  | zero =>
    have := torusZero_subsingleton
    cases d with
    | zero =>
      let e : torusMonomialIndex 0 0 := ⟨fun k => Fin.elim0 k,by simp⟩
      obtain ⟨z,hz⟩ := torusMonomialCochain_detected 0 0 e.val e.property
      have h₁ := hz e.val e.property
      rw [ite_eq_left rfl,Fin.prod_univ_zero] at h₁
      let v : freeSimplicialChain (torusClassifyingSimplicialSet 0) 0 := Finsupp.single torusZeroVertex 1
      have hsing (c : freeSimplicialChain (torusClassifyingSimplicialSet 0) 0) : c=c torusZeroVertex • v := by
        refine Finsupp.ext fun x => ?_
        rw [Subsingleton.elim x torusZeroVertex,Finsupp.smul_apply,smul_eq_mul]
        change c torusZeroVertex=c torusZeroVertex*(Finsupp.single torusZeroVertex (1:ℚ)) torusZeroVertex
        rw [Finsupp.single_eq_same,mul_one]
      have hv : v∈simplicialCycles (torusClassifyingSimplicialSet 0) 0 := by
        change (freeSimplicialComplex (torusClassifyingSimplicialSet 0)).d 0 0 _=0
        rw [(freeSimplicialComplex (torusClassifyingSimplicialSet 0)).shape _ _ (by simp)]
        rfl
      let g := chainClass (freeSimplicialComplex (torusClassifyingSimplicialSet 0)) 0 ⟨v,hv⟩
      have hg (w : (freeSimplicialComplex (torusClassifyingSimplicialSet 0)).homology 0) : ∃ t : ℚ, w=t • g := by
        obtain ⟨c,rfl⟩ := chainClass_surjective (freeSimplicialComplex (torusClassifyingSimplicialSet 0)) 0 w
        let c' : freeSimplicialChain (torusClassifyingSimplicialSet 0) 0 := c.1
        refine ⟨c' torusZeroVertex,?_⟩
        refine Eq.trans ?_ (map_smul (chainClass _ 0) _ _)
        exact congrArg (chainClass _ 0) (Subtype.ext (hsing c'))
      obtain ⟨t,ht⟩ := hg (chainClass _ _ z)
      have h₂ : torusMonomialClass 0 0 e g≠0 := by
        intro h
        change torusMonomialClass 0 0 e (chainClass _ _ z)=1 at h₁
        rw [ht,map_smul,h,smul_zero] at h₁
        exact zero_ne_one h₁
      have h₃ : L=(L g*(torusMonomialClass 0 0 e g)⁻¹) • torusMonomialClass 0 0 e := by
        refine LinearMap.ext fun w => ?_
        obtain ⟨s,hs⟩ := hg w
        rw [hs,map_smul,LinearMap.smul_apply,map_smul]
        simp only [smul_eq_mul]
        field_simp
      rw [h₃]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e,rfl⟩)
    | succ d =>
      have h := ModuleCat.subsingleton_of_isZero
        (point_homology_vanishing (torusClassifyingSimplicialSet 0) torusZeroVertex (2*d+1))
      have : Subsingleton ((freeSimplicialComplex (torusClassifyingSimplicialSet 0)).homology (2*(d+1))) := h
      have h₀ : L=0 := LinearMap.ext fun w => by
        rw [Subsingleton.elim w 0,map_zero,map_zero]
      rw [h₀]
      exact Submodule.zero_mem _
  | succ n ih =>
    choose u hu using circleBar_homology_generator
    let B (a : ℕ) (ha : a≤d) : (freeSimplicialComplex (torusClassifyingSimplicialSet n)).homology (2*(d-a)) →ₗ[ℚ]
        (freeSimplicialComplex (simplicialProduct circleBarSet (torusClassifyingSimplicialSet n))).homology (2*d) :=
      (simplicialKunnethEquiv circleBarSet (torusClassifyingSimplicialSet n) (2*d)).symm.toLinearMap ∘ₗ
        gradedBidegreeInsert (fun i j => ((freeSimplicialComplex circleBarSet).homology i) ⊗[ℚ]
          ((freeSimplicialComplex (torusClassifyingSimplicialSet n)).homology j)) (2*d) (2*a) (2*(d-a)) (by omega) ∘ₗ
        TensorProduct.mk ℚ _ _ (u a)
    have hB (a : ℕ) (ha : a≤d) (x : simplicialCycles circleBarSet (2*a))
        (y : simplicialCycles (torusClassifyingSimplicialSet n) (2*(d-a))) :
        simplicialPureCrossClass (2*d) (2*a) (2*(d-a)) (by omega) x y=
          simplicialFreeCohomologyClass (circleChernPowerCochain a) (chainClass _ _ x) • B a ha (chainClass _ _ y) := by
      apply (simplicialKunnethEquiv circleBarSet (torusClassifyingSimplicialSet n) (2*d)).injective
      rw [simplicialKunneth_pure,map_smul]
      change _=simplicialFreeCohomologyClass (circleChernPowerCochain a) (chainClass _ _ x) •
        (simplicialKunnethEquiv circleBarSet (torusClassifyingSimplicialSet n) (2*d))
          ((simplicialKunnethEquiv circleBarSet (torusClassifyingSimplicialSet n) (2*d)).symm
            (gradedBidegreeInsert (fun i j => ((freeSimplicialComplex circleBarSet).homology i) ⊗[ℚ]
              ((freeSimplicialComplex (torusClassifyingSimplicialSet n)).homology j)) (2*d) (2*a) (2*(d-a)) (by omega)
              (u a ⊗ₜ[ℚ] chainClass _ _ y)))
      rw [LinearEquiv.apply_symm_apply,←map_smul,TensorProduct.smul_tmul',←hu a (chainClass _ _ x)]
    have hB' (a : ℕ) (ha : a≤d) (y : simplicialCycles (torusClassifyingSimplicialSet n) (2*(d-a)))
        (x : simplicialCycles circleBarSet (2*a)) (hx : chainClass _ _ x=u a)
        (hx1 : simplicialFreeCohomologyClass (circleChernPowerCochain a) (u a)=1) :
        B a ha (chainClass _ _ y)=simplicialPureCrossClass (2*d) (2*a) (2*(d-a)) (by omega) x y := by
      rw [hB a ha x y,hx,hx1,one_smul]
    have hu1 (a : ℕ) : simplicialFreeCohomologyClass (circleChernPowerCochain a) (u a)=1 := by
      have h₁ : simplicialFreeCohomologyClass (circleChernPowerCochain a) (u a)≠0 := by
        intro h
        refine circleChernPowerClass_ne_zero a (LinearMap.ext fun w => ?_)
        rw [hu a w,map_smul,h,smul_zero]
        rfl
      have h₂ := congrArg (simplicialFreeCohomologyClass (circleChernPowerCochain a)) (hu a (u a))
      rw [map_smul,smul_eq_mul] at h₂
      exact mul_right_cancel₀ h₁ (h₂.symm.trans (one_mul _).symm)
    have hψ (a : Fin (d+1)) : ∃ μ : torusMonomialIndex n (d-a.val) →₀ ℚ,
        Finsupp.linearCombination ℚ (torusMonomialClass n (d-a.val)) μ=
          L ∘ₗ freeHomologyMap (torusConsMap n) (2*d) ∘ₗ B a.val (Nat.le_of_lt_succ a.isLt) :=
      Finsupp.mem_span_range_iff_exists_finsupp.mp (ih (d-a.val) _)
    choose μ hμ using hψ
    let M : simplicialFreeCohomology (torusClassifyingSimplicialSet (n+1)) (2*d) :=
      ∑ a : Fin (d+1), (μ a).sum fun e c => c • torusMonomialClass (n+1) d
        (torusMonomialCons a.val (Nat.le_of_lt_succ a.isLt) e)
    have hM : M ∈ Submodule.span ℚ (Set.range (torusMonomialClass (n+1) d)) :=
      Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun e _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
    have key : L ∘ₗ freeHomologyMap (torusConsMap n) (2*d)=M ∘ₗ freeHomologyMap (torusConsMap n) (2*d) := by
      refine LinearMap.ext fun z => ?_
      induction z using simplicialPureCrossClass_induction (2*d) with
      | h0 => simp only [map_zero]
      | ha a b ha hb => simp only [map_add,ha,hb]
      | hp i j h x y =>
        rcases Nat.even_or_odd' i with ⟨a,rfl|rfl⟩
        swap
        · have h₀ := ModuleCat.subsingleton_of_isZero (circleBar_homology_odd (2*a+1) ⟨a,rfl⟩)
          have hz : simplicialPureCrossClass (2*d) (2*a+1) j h x y=0 := by
            apply (simplicialKunnethEquiv circleBarSet (torusClassifyingSimplicialSet n) (2*d)).injective
            rw [simplicialKunneth_pure,map_zero,Subsingleton.elim (chainClass _ (2*a+1) x) 0,
              TensorProduct.zero_tmul,map_zero]
          simp only [hz,map_zero]
        have ha : a≤d := by omega
        obtain rfl : j=2*(d-a) := by omega
        rw [hB a ha x y]
        simp only [map_smul]
        refine congrArg _ ?_
        obtain ⟨w,hw⟩ := chainClass_surjective (freeSimplicialComplex circleBarSet) (2*a) (u a)
        have h₁ := LinearMap.congr_fun (hμ ⟨a,by omega⟩) (chainClass _ _ y)
        refine h₁.symm.trans ?_
        change _=M (freeHomologyMap (torusConsMap n) (2*d) (B a ha (chainClass _ _ y)))
        unfold M
        rw [LinearMap.sum_apply,Finset.sum_eq_single (⟨a,by omega⟩ : Fin (d+1))]
        · rw [Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.sum,LinearMap.sum_apply,LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [LinearMap.smul_apply,LinearMap.smul_apply]
          refine congrArg _ ?_
          rw [hB' a ha y w hw (hu1 a)]
          have hsum : ∑ k : Fin n,(torusMonomialCons a ha e).val k.succ=d-a := by
            change ∑ k : Fin n,(Fin.cons a e.val : Fin (n+1)→ℕ) k.succ=d-a
            simp only [Fin.cons_succ]
            exact e.property
          rw [torusMonomialCons_eval n d (torusMonomialCons a ha e) (2*a) (2*(d-a)) (by omega) w y rfl
            (congrArg (2*·) hsum).symm]
          change _=simplicialFreeCohomologyClass (circleChernPowerCochain a) (chainClass _ _ w)*_
          rw [hw,hu1,one_mul]
          have hgen : ∀ (N : ℕ) (f : torusMonomialIndex n N) (hN : N=d-a) (hf : ∀ k, f.val k=e.val k),
              torusMonomialClass n (d-a) e (chainClass _ _ y)=
                torusMonomialClass n N f (chainClass _ _ ((congrArg (2*·) hN).symm ▸ y)) := by
            intro N f hN hf
            subst hN
            have : f=e := Subtype.ext (funext hf)
            rw [this]
          exact hgen _ _ hsum (fun k => Fin.cons_succ (α := fun _ => ℕ) a e.val k)
        · intro b _ hb
          rw [Finsupp.sum,LinearMap.sum_apply]
          refine Finset.sum_eq_zero fun e _ => ?_
          rw [LinearMap.smul_apply,hB' a ha y w hw (hu1 a),torusMonomialCons_eval_off,smul_zero]
          change 2*a≠2*b.val
          intro h'
          exact hb (Fin.ext (by
            change b.val=a
            omega))
        · exact fun h' => (h' (Finset.mem_univ _)).elim
    have hLM : L=M := by
      refine LinearMap.ext fun z => ?_
      have h₁ := LinearMap.congr_fun key (freeHomologyMap (torusConsInverse n) (2*d) z)
      rwa [LinearMap.comp_apply,LinearMap.comp_apply,←freeHomologyMap_comp_apply,torusConsInverse_consMap,
        freeHomologyMap_id_apply] at h₁
    rw [hLM]
    exact hM

def torusDetecting (n d : ℕ) (e : torusMonomialIndex n d) :
    (freeSimplicialComplex (torusClassifyingSimplicialSet n)).homology (2*d) :=
  chainClass _ _ (torusMonomialCochain_detected n d e.val e.property).choose

theorem torusDetecting_eval (n d : ℕ) (e f : torusMonomialIndex n d) :
    torusMonomialClass n d f (torusDetecting n d e)=if f.val=e.val then (∏ i,(e.val i).factorial : ℚ) else 0 :=
  (torusMonomialCochain_detected n d e.val e.property).choose_spec f.val f.property

theorem torusDetecting_ext {n d : ℕ} {L L' : simplicialFreeCohomology (torusClassifyingSimplicialSet n) (2*d)}
    (h : ∀ e, L (torusDetecting n d e)=L' (torusDetecting n d e)) : L=L' := by
  classical
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (torusMonomial_span n d (L-L'))
  have h₀ : c=0 := by
    refine Finsupp.ext fun e => ?_
    have h₁ : (c.sum fun i a => a • torusMonomialClass n d i) (torusDetecting n d e)=0 := by
      rw [hc,LinearMap.sub_apply,h e,sub_self]
    rw [Finsupp.sum,LinearMap.sum_apply,Finset.sum_eq_single e] at h₁
    · rw [LinearMap.smul_apply,torusDetecting_eval,ite_eq_left rfl,smul_eq_mul] at h₁
      exact (mul_eq_zero.mp h₁).resolve_right
        (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    · intro f _ hf
      rw [LinearMap.smul_apply,torusDetecting_eval,ite_eq_right (fun h => hf (Subtype.ext h)),smul_zero]
    · intro he
      rw [Finsupp.notMem_support_iff.mp he,zero_smul]
      rfl
  rw [h₀,Finsupp.sum_zero_index] at hc
  exact sub_eq_zero.mp hc.symm

def torusInsertHom (m : ℕ) (i : Fin (m+1)) : (Fin m→RealCircle) →+ (Fin (m+1)→RealCircle) where
  toFun t := Fin.insertNth i 0 t
  map_zero' := by
    refine funext fun k => ?_
    cases k using Fin.succAboveCases i with
    | x => rw [Fin.insertNth_apply_same]; rfl
    | p k => rw [Fin.insertNth_apply_succAbove]; rfl
  map_add' a b := by
    refine funext fun k => ?_
    cases k using Fin.succAboveCases i with
    | x => simp only [Pi.add_apply,Fin.insertNth_apply_same,add_zero]
    | p k => simp only [Pi.add_apply,Fin.insertNth_apply_succAbove]

def torusInsert (m : ℕ) (i : Fin (m+1)) : torusClassifyingSimplicialSet m ⟶ torusClassifyingSimplicialSet (m+1) :=
  additiveBarMap (torusInsertHom m i) (continuous_pi fun k => by
    cases k using Fin.succAboveCases i with
    | x =>
      change Continuous fun t : Fin m→RealCircle => (Fin.insertNth i (0:RealCircle) t : Fin (m+1)→RealCircle) i
      simp only [Fin.insertNth_apply_same]
      exact continuous_const
    | p k =>
      change Continuous fun t : Fin m→RealCircle => (Fin.insertNth i (0:RealCircle) t : Fin (m+1)→RealCircle) (i.succAbove k)
      simp only [Fin.insertNth_apply_succAbove]
      exact continuous_apply k)

theorem torusInsert_projection (m : ℕ) (i : Fin (m+1)) (j : Fin m) :
    torusInsert m i≫torusBarProjection (m+1) (i.succAbove j)=torusBarProjection m j := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro p
  let p' : AdditiveBarSimplex (Fin m→RealCircle) q.unop := p
  apply AdditiveBarSimplex.extensionality
  funext k
  apply ContinuousMap.ext
  intro x
  exact Fin.insertNth_apply_succAbove (α := fun _ => RealCircle) i 0 (p'.vertices k x) j

def torusToZero (m : ℕ) : torusClassifyingSimplicialSet m ⟶ torusClassifyingSimplicialSet 0 :=
  torusReindex (fun k : Fin 0 => Fin.elim0 k)

theorem torusInsert_projection_self (m : ℕ) (i : Fin (m+1)) :
    torusInsert m i≫torusBarProjection (m+1) i=
      torusToZero m≫additiveBarMap (0 : (Fin 0→RealCircle) →+ RealCircle) continuous_const := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro p
  let p' : AdditiveBarSimplex (Fin m→RealCircle) q.unop := p
  apply AdditiveBarSimplex.extensionality
  funext k
  apply ContinuousMap.ext
  intro x
  exact Fin.insertNth_apply_same (α := fun _ => RealCircle) i 0 (p'.vertices k x)

theorem torusInsert_root (m : ℕ) (i : Fin (m+1)) (j : Fin m) :
    simplicialEvenPullback (torusInsert m i) (torusChernRingRoot (m+1) (i.succAbove j))=torusChernRingRoot m j := by
  unfold torusChernRingRoot
  rw [←RingHom.comp_apply,simplicialEvenPullback_comp,torusInsert_projection]

theorem torusInsert_root_self (m : ℕ) (i : Fin (m+1)) :
    simplicialEvenPullback (torusInsert m i) (torusChernRingRoot (m+1) i)=0 := by
  unfold torusChernRingRoot
  rw [←RingHom.comp_apply,simplicialEvenPullback_comp,torusInsert_projection_self,←simplicialEvenPullback_comp,
    RingHom.comp_apply]
  have h : simplicialEvenPullback (additiveBarMap (0 : (Fin 0→RealCircle) →+ RealCircle) continuous_const)
      circleChernRingClass=0 := by
    unfold circleChernRingClass
    rw [simplicialEvenPullback_of]
    have := torusZero_subsingleton
    have hz := ModuleCat.subsingleton_of_isZero
      (point_homology_vanishing (torusClassifyingSimplicialSet 0) torusZeroVertex 1)
    have : Subsingleton ((freeSimplicialComplex (torusClassifyingSimplicialSet 0)).homology (2*1)) := hz
    refine (congrArg _ (LinearMap.ext fun w => ?_)).trans (map_zero _)
    rw [Subsingleton.elim w 0,map_zero,map_zero]
  rw [h,map_zero]

theorem torusInsert_monomial (m d : ℕ) (i : Fin (m+1)) (a : torusMonomialIndex m d) (f : torusMonomialIndex (m+1) d) :
    torusMonomialClass (m+1) d f (freeHomologyMap (torusInsert m i) (2*d) (torusDetecting m d a))=
      if f.val=Fin.insertNth i 0 a.val then (∏ k,(a.val k).factorial : ℚ) else 0 := by
  have h₁ := (simplicialClassPullback_apply_homology (torusInsert m i) (2*d)
    (torusMonomialClass (m+1) d f) (torusDetecting m d a)).symm
  change torusMonomialClass (m+1) d f (homologyMap (freeSimplicialComplexMap (torusInsert m i)) (2*d)
    (torusDetecting m d a))=_
  refine h₁.trans ?_
  have h₂ : simplicialEvenPullback (torusInsert m i) (∏ k,torusChernRingRoot (m+1) k^(f.val k))=
      DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet m)) d
        (simplicialClassPullback (torusInsert m i) (2*d) (torusMonomialClass (m+1) d f)) := by
    rw [torusMonomialClass_ringProduct (m+1) d f.val f.property,simplicialEvenPullback_of]
    rfl
  rw [map_prod,Fin.prod_univ_succAbove _ i] at h₂
  simp only [map_pow,torusInsert_root_self,torusInsert_root] at h₂
  by_cases hf : f.val i=0
  · have hs : ∑ k : Fin m,f.val (i.succAbove k)=d := by
      have h₀ := f.property
      rw [Fin.sum_univ_succAbove _ i,hf,zero_add] at h₀
      exact h₀
    rw [hf,pow_zero,one_mul,torusMonomialClass_ringProduct m d _ hs] at h₂
    have h₃ := DirectSum.of_injective (β := simplicialEvenCohomology (torusClassifyingSimplicialSet m)) d h₂
    rw [←h₃]
    refine (torusDetecting_eval m d a ⟨_,hs⟩).trans ?_
    refine if_congr ⟨fun h => funext fun k => ?_,fun h => funext fun k => ?_⟩ rfl rfl
    · cases k using Fin.succAboveCases i with
      | x => rw [Fin.insertNth_apply_same,hf]
      | p k =>
        rw [Fin.insertNth_apply_succAbove]
        exact congrFun h k
    · change f.val (i.succAbove k)=a.val k
      rw [h,Fin.insertNth_apply_succAbove]
  · rw [zero_pow hf,zero_mul] at h₂
    have h₃ : simplicialClassPullback (torusInsert m i) (2*d) (torusMonomialClass (m+1) d f)=0 :=
      DirectSum.of_injective (β := simplicialEvenCohomology (torusClassifyingSimplicialSet m)) d
        (h₂.symm.trans (map_zero _).symm)
    rw [h₃,LinearMap.zero_apply,ite_eq_right]
    intro h
    exact hf (by rw [h,Fin.insertNth_apply_same])

def torusMonomialInsert {m d : ℕ} (i : Fin (m+1)) (a : torusMonomialIndex m d) : torusMonomialIndex (m+1) d :=
  ⟨Fin.insertNth i 0 a.val,by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,zero_add]
    exact a.property⟩

theorem torusInsert_detecting (m d : ℕ) (i : Fin (m+1)) (a : torusMonomialIndex m d) :
    freeHomologyMap (torusInsert m i) (2*d) (torusDetecting m d a)=
      torusDetecting (m+1) d (torusMonomialInsert i a) := by
  classical
  have key (L : simplicialFreeCohomology (torusClassifyingSimplicialSet (m+1)) (2*d)) :
      L (freeHomologyMap (torusInsert m i) (2*d) (torusDetecting m d a))=
        L (torusDetecting (m+1) d (torusMonomialInsert i a)) := by
    induction torusMonomial_span (m+1) d L using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f,rfl⟩ := hx
      rw [torusInsert_monomial,torusDetecting_eval]
      refine if_congr Iff.rfl ?_ rfl
      change _=∏ k,(((Fin.insertNth i 0 a.val : Fin (m+1)→ℕ) k).factorial : ℚ)
      rw [Fin.prod_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Nat.factorial_zero,Nat.cast_one,one_mul]
    | zero => rfl
    | add x y _ _ hx hy => rw [LinearMap.add_apply,LinearMap.add_apply,hx,hy]
    | smul c x _ hx => rw [LinearMap.smul_apply,LinearMap.smul_apply,hx]
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp (fun L => ?_) |> sub_eq_zero.mp
  rw [map_sub,key,sub_self]

def IsTorusElementary (m d : ℕ) (L : simplicialFreeCohomology (torusClassifyingSimplicialSet m) (2*d)) : Prop :=
  ∀ e : torusMonomialIndex m d, L (torusDetecting m d e)=if ∀ k, e.val k≤1 then 1 else 0

theorem torusInsert_elementary_eval (m d : ℕ) (i : Fin (m+1))
    (L : simplicialFreeCohomology (torusClassifyingSimplicialSet (m+1)) (2*d)) (a : torusMonomialIndex m d) :
    simplicialClassPullback (torusInsert m i) (2*d) L (torusDetecting m d a)=
      L (torusDetecting (m+1) d (torusMonomialInsert i a)) := by
  refine (simplicialClassPullback_apply_homology (torusInsert m i) (2*d) L (torusDetecting m d a)).trans ?_
  exact congrArg L (torusInsert_detecting m d i a)

theorem torusMonomialInsert_le {m d : ℕ} (i : Fin (m+1)) (a : torusMonomialIndex m d) :
    (∀ k, (torusMonomialInsert i a).val k≤1) ↔ ∀ k, a.val k≤1 := by
  constructor
  · intro h k
    have h₁ := h (i.succAbove k)
    change (Fin.insertNth i 0 a.val : Fin (m+1)→ℕ) (i.succAbove k)≤1 at h₁
    rwa [Fin.insertNth_apply_succAbove] at h₁
  · intro h k
    change (Fin.insertNth i 0 a.val : Fin (m+1)→ℕ) k≤1
    cases k using Fin.succAboveCases i with
    | x =>
      rw [Fin.insertNth_apply_same]
      exact Nat.zero_le 1
    | p k =>
      rw [Fin.insertNth_apply_succAbove]
      exact h k

theorem IsTorusElementary.insert {m d : ℕ} {L : simplicialFreeCohomology (torusClassifyingSimplicialSet (m+1)) (2*d)}
    (h : IsTorusElementary (m+1) d L) (i : Fin (m+1)) :
    IsTorusElementary m d (simplicialClassPullback (torusInsert m i) (2*d) L) := by
  intro a
  rw [torusInsert_elementary_eval,h]
  exact if_congr (torusMonomialInsert_le i a) rfl rfl

theorem torusMonomialInsert_remove {m d : ℕ} (e : torusMonomialIndex (m+1) d) (i : Fin (m+1)) (hi : e.val i=0) :
    ∃ a : torusMonomialIndex m d, torusMonomialInsert i a=e := by
  have hs : ∑ k : Fin m,e.val (i.succAbove k)=d := by
    have h₀ := e.property
    rw [Fin.sum_univ_succAbove _ i,hi,zero_add] at h₀
    exact h₀
  refine ⟨⟨_,hs⟩,Subtype.ext (funext fun k => ?_)⟩
  change (Fin.insertNth i 0 (fun k => e.val (i.succAbove k)) : Fin (m+1)→ℕ) k=e.val k
  cases k using Fin.succAboveCases i with
  | x => rw [Fin.insertNth_apply_same,hi]
  | p k => rw [Fin.insertNth_apply_succAbove]

theorem torusMonomialIndex_zero_entry {m d : ℕ} (hd : d < m+1) (e : torusMonomialIndex (m+1) d) :
    ∃ i, e.val i=0 := by
  by_contra h
  have h₁ : ∑ _i : Fin (m+1),1≤∑ i,e.val i :=
    Finset.sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.mpr fun h' => h ⟨i,h'⟩
  rw [e.property,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h₁
  omega

theorem IsTorusElementary.of_insert {m d : ℕ} (hd : d < m+1)
    {L : simplicialFreeCohomology (torusClassifyingSimplicialSet (m+1)) (2*d)}
    (h : ∀ i, IsTorusElementary m d (simplicialClassPullback (torusInsert m i) (2*d) L)) :
    IsTorusElementary (m+1) d L := by
  intro e
  obtain ⟨i,hi⟩ := torusMonomialIndex_zero_entry hd e
  obtain ⟨a,rfl⟩ := torusMonomialInsert_remove e i hi
  rw [←torusInsert_elementary_eval,h i a]
  exact if_congr (torusMonomialInsert_le i a).symm rfl rfl

def unitaryConjugation {N : ℕ} (b : UnitaryMatrices N) : UnitaryMatrices N →ₜ* UnitaryMatrices N where
  toFun a := b*a*star b
  map_one' := by
    change b*1*star b=1
    rw [mul_one]
    exact Unitary.mul_star_self_of_mem b.property |> Subtype.ext
  map_mul' x y := by
    have h : star b*b=1 := Subtype.ext (Unitary.star_mul_self_of_mem b.property)
    change b*(x*y)*star b=(b*x*star b)*(b*y*star b)
    simp only [mul_assoc]
    rw [←mul_assoc (star b) b,h,one_mul]
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const

theorem unitaryConjugation_homology {A : Type} [TopologicalSpace A] [Monoid A] [ContinuousMul A] {N : ℕ}
    (f : A →ₜ* UnitaryMatrices N) (b : UnitaryMatrices N) (n : ℕ) :
    freeHomologyMap (monoidClassifyingMap f) n=
      freeHomologyMap (monoidClassifyingMap ((unitaryConjugation b).comp f)) n :=
  freeHomologyMap_homotopy (conjugationHomotopy f _ b (star b)
    (Subtype.ext (Unitary.mul_star_self_of_mem b.property))
    (Subtype.ext (Unitary.star_mul_self_of_mem b.property)) (fun _ => rfl)) n

def unitaryPermutation {N : ℕ} (π : Fin N ≃ Fin N) : UnitaryMatrices N :=
  ⟨(1 : Matrix (Fin N) (Fin N) ℂ).submatrix π id,by
    apply Matrix.mem_unitaryGroup_iff.mpr
    have h : star ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix π id)=(1 : Matrix (Fin N) (Fin N) ℂ).submatrix id π := by
      rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one]
    rw [h]
    exact (Matrix.submatrix_mul_equiv (1 : Matrix (Fin N) (Fin N) ℂ) 1 π (Equiv.refl _) π).trans
      (by rw [Matrix.one_mul,Matrix.submatrix_one_equiv])⟩

theorem unitaryPermutation_conjugation {N : ℕ} (π : Fin N ≃ Fin N) (a : UnitaryMatrices N) (i j : Fin N) :
    (unitaryConjugation (unitaryPermutation π) a).val i j=a.val (π i) (π j) := by
  have h : star ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix π id)=(1 : Matrix (Fin N) (Fin N) ℂ).submatrix id π := by
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one]
  have h₁ : (1 : Matrix (Fin N) (Fin N) ℂ).submatrix π id*a.val=a.val.submatrix π id :=
    (Matrix.submatrix_mul_equiv (1 : Matrix (Fin N) (Fin N) ℂ) a.val π (Equiv.refl _) id).trans
      (by rw [Matrix.one_mul])
  have h₂ : a.val.submatrix π id*(1 : Matrix (Fin N) (Fin N) ℂ).submatrix id π=a.val.submatrix π π :=
    (Matrix.submatrix_mul_equiv a.val (1 : Matrix (Fin N) (Fin N) ℂ) π (Equiv.refl _) π).trans
      (by rw [Matrix.mul_one])
  change ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix π id*a.val*
    star ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix π id)) i j=_
  rw [h,h₁,h₂]
  rfl

theorem unitaryBundleClassifying_stabilize_eq (m : ℕ) :
    unitaryBundleClassifying_stabilize m=monoidClassifyingMap (unitaryStabilize m) := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro p
  refine singleObj_functor_ext (fun i j u => ?_)
  apply ContinuousMap.ext
  intro x
  let a : classifyingSimplex (UnitaryMatrices m) q.unop := p
  let g : UnitaryMatrices m := (show C(SimplexWeight q.unop,UnitaryMatrices m) from a.map u) x
  change unitaryStabilization m g=unitaryStabilize m g
  apply Subtype.ext
  have h : unitaryStabilize m g=unitaryBlockSum m 1 (g,1) := rfl
  rw [h]
  ext k l
  rw [unitaryBlockSum_val]
  change Matrix.fromBlocks g.val 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) (finSumFinEquiv.symm k) (finSumFinEquiv.symm l)=_
  induction k using Fin.lastCases with
  | last =>
    have hk : finSumFinEquiv.symm (Fin.last m : Fin (m+1))=Sum.inr (0 : Fin 1) := finSumFinEquiv_symm_last
    rw [hk]
    induction l using Fin.lastCases with
    | last =>
      rw [hk,dite_eq_right (fun h => lt_irrefl m h.1),dite_eq_left ⟨le_rfl,le_rfl⟩]
      change (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0=(1 : Matrix (Fin 1) (Fin 1) ℂ) _ _
      rw [Matrix.one_apply_eq,Subsingleton.elim (⟨(Fin.last m).val-m,_⟩ : Fin 1) 0,Matrix.one_apply_eq]
    | cast l =>
      have hl : finSumFinEquiv.symm (l.castSucc : Fin (m+1))=Sum.inl l := finSumFinEquiv_symm_apply_castAdd l
      rw [hl,dite_eq_right (fun h => lt_irrefl m h.1),dite_eq_right (fun h => not_lt.mpr h.2 l.isLt)]
      rfl
  | cast k =>
    have hk : finSumFinEquiv.symm (k.castSucc : Fin (m+1))=Sum.inl k := finSumFinEquiv_symm_apply_castAdd k
    rw [hk]
    induction l using Fin.lastCases with
    | last =>
      have hl : finSumFinEquiv.symm (Fin.last m : Fin (m+1))=Sum.inr (0 : Fin 1) := finSumFinEquiv_symm_last
      rw [hl,dite_eq_right (fun h => lt_irrefl m h.2),dite_eq_right (fun h => not_lt.mpr h.1 k.isLt)]
      rfl
    | cast l =>
      have hl : finSumFinEquiv.symm (l.castSucc : Fin (m+1))=Sum.inl l := finSumFinEquiv_symm_apply_castAdd l
      rw [hl,dite_eq_left ⟨k.isLt,l.isLt⟩]
      rfl

theorem torusInsert_diagonal_homology (m n : ℕ) (i : Fin (m+1))
    (x : (freeSimplicialComplex (torusClassifyingSimplicialSet m)).homology n) :
    freeHomologyMap (torusDiagonalClassifying (m+1)) n (freeHomologyMap (torusInsert m i) n x)=
      freeHomologyMap (unitaryBundleClassifying_stabilize m) n (freeHomologyMap (torusDiagonalClassifying m) n x) := by
  let π : Fin (m+1) ≃ Fin (m+1) := (finSuccEquiv' i).trans finSuccEquivLast.symm
  have hπ₀ : π i=Fin.last m := by
    change finSuccEquivLast.symm (finSuccEquiv' i i)=_
    rw [finSuccEquiv'_at,finSuccEquivLast_symm_none]
  have hπ₁ (k : Fin m) : π (i.succAbove k)=k.castSucc := by
    change finSuccEquivLast.symm (finSuccEquiv' i (i.succAbove k))=_
    rw [finSuccEquiv'_succAbove,finSuccEquivLast_symm_some]
  have hsn (t : Fin m→RealCircle) (k : Fin (m+1)) :
      (Fin.snoc t 0 : Fin (m+1)→RealCircle) (π k)=(Fin.insertNth i 0 t : Fin (m+1)→RealCircle) k := by
    cases k using Fin.succAboveCases i with
    | x => rw [hπ₀,Fin.snoc_last,Fin.insertNth_apply_same]
    | p k => rw [hπ₁,Fin.snoc_castSucc,Fin.insertNth_apply_succAbove]
  have hst (t : Fin m→RealCircle) :
      unitaryStabilize m (torusUnitaryDiagonal m t)=torusUnitaryDiagonal (m+1) (Fin.snoc t 0) := by
    rw [←unitaryBlockSum_diagonal,realCircleHomeomorph_zero]
    have h : circleToUnitary 1=1 := map_one circleToUnitary
    rw [h]
    rfl
  have hfac : torusInsert m i ≫ torusDiagonalClassifying (m+1)=
      torusDiagonalClassifying m ≫
        monoidClassifyingMap ((unitaryConjugation (unitaryPermutation π)).comp (unitaryStabilize m)) := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro p
    refine singleObj_functor_ext (fun a b u => ?_)
    apply ContinuousMap.ext
    intro w
    let p' : AdditiveBarSimplex (Fin m→RealCircle) q.unop := p
    change torusUnitaryDiagonal (m+1) ((Fin.insertNth i 0 (p'.vertices b w) : Fin (m+1)→RealCircle)-
        Fin.insertNth i 0 (p'.vertices a w))=
      unitaryConjugation (unitaryPermutation π) (unitaryStabilize m
        (torusUnitaryDiagonal m (p'.vertices b w-p'.vertices a w)))
    rw [hst]
    have h₀ : (Fin.insertNth i 0 (p'.vertices b w) : Fin (m+1)→RealCircle)-Fin.insertNth i 0 (p'.vertices a w)=
        Fin.insertNth i 0 (p'.vertices b w-p'.vertices a w) :=
      (map_sub (torusInsertHom m i) _ _).symm
    rw [h₀]
    apply Subtype.ext
    ext k l
    rw [unitaryPermutation_conjugation]
    change Matrix.diagonal (fun k : Fin (m+1) =>
        (realCircleHomeomorph ((Fin.insertNth i 0 (p'.vertices b w-p'.vertices a w) : Fin (m+1)→RealCircle) k) : ℂ)) k l=
      Matrix.diagonal (fun k : Fin (m+1) =>
        (realCircleHomeomorph ((Fin.snoc (p'.vertices b w-p'.vertices a w) 0 : Fin (m+1)→RealCircle) k) : ℂ))
        (π k) (π l)
    by_cases h : k=l
    · subst h
      rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,hsn]
    · rw [Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (fun e => h (π.injective e))]
  have h₁ : freeHomologyMap (torusDiagonalClassifying (m+1)) n (freeHomologyMap (torusInsert m i) n x)=
      freeHomologyMap (monoidClassifyingMap ((unitaryConjugation (unitaryPermutation π)).comp (unitaryStabilize m))) n
        (freeHomologyMap (torusDiagonalClassifying m) n x) :=
    (freeHomologyMap_comp_apply _ _ _ _).symm.trans
      ((congrArg (fun t => freeHomologyMap t n x) hfac).trans (freeHomologyMap_comp_apply _ _ _ _))
  refine h₁.trans ?_
  rw [unitaryBundleClassifying_stabilize_eq]
  exact (LinearMap.congr_fun (unitaryConjugation_homology (unitaryStabilize m) (unitaryPermutation π) n) _).symm

theorem torusInsert_unitaryClass (m n : ℕ) (i : Fin (m+1))
    (c : simplicialFreeCohomology (unitaryBundleClassifyingSimplicialSet (m+1)) n) :
    simplicialClassPullback (torusInsert m i) n (simplicialClassPullback (torusDiagonalClassifying (m+1)) n c)=
      simplicialClassPullback (torusDiagonalClassifying m) n
        (simplicialClassPullback (unitaryBundleClassifying_stabilize m) n c) := by
  refine LinearMap.ext fun x => ?_
  simp only [simplicialClassPullback_apply_homology]
  exact congrArg c (torusInsert_diagonal_homology m n i x)

theorem exists_unitaryChern_bottom (m : ℕ) :
    ∃ c : simplicialFreeCohomology (unitaryBundleClassifyingSimplicialSet (m+1)) (2*(m+1)),
      IsTorusElementary (m+1) (m+1)
        (simplicialClassPullback (torusDiagonalClassifying (m+1)) (2*(m+1)) c) := by
  classical
  obtain ⟨e',he₁',he₂'⟩ := exists_unitaryEuler m
  have hdeg : 2*m+2=2*(m+1) := by omega
  have : ∃ e : simplicialFreeCohomology (unitaryBundleClassifyingSimplicialSet (m+1)) (2*(m+1)),
      (∀ x, e (freeHomologyMap (monoidClassifyingMap (unitaryStabilize m)) (2*(m+1)) x)=0) ∧ e≠0 := by
    rw [←hdeg]
    exact ⟨e',he₁',he₂'⟩
  obtain ⟨e,he₁,he₂⟩ := this
  let L := simplicialClassPullback (torusDiagonalClassifying (m+1)) (2*(m+1)) e
  have hz : ∀ i, simplicialClassPullback (torusInsert m i) (2*(m+1)) L=0 := by
    intro i
    rw [torusInsert_unitaryClass]
    have h : simplicialClassPullback (unitaryBundleClassifying_stabilize m) (2*(m+1)) e=0 := by
      refine LinearMap.ext fun x => ?_
      rw [simplicialClassPullback_apply_homology,unitaryBundleClassifying_stabilize_eq]
      exact he₁ x
    refine LinearMap.ext fun x => ?_
    rw [simplicialClassPullback_apply_homology,h,LinearMap.zero_apply,LinearMap.zero_apply]
  have hone : ∑ _i : Fin (m+1),1=m+1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  let one : torusMonomialIndex (m+1) (m+1) := ⟨fun _ => 1,hone⟩
  have hoff (f : torusMonomialIndex (m+1) (m+1)) (hf : f≠one) : L (torusDetecting (m+1) (m+1) f)=0 := by
    have h0 : ∃ i, f.val i=0 := by
      by_contra h
      have hge : ∀ i ∈ Finset.univ, 1≤f.val i := fun i _ => Nat.one_le_iff_ne_zero.mpr fun h' => h ⟨i,h'⟩
      have h₁ := (Finset.sum_eq_sum_iff_of_le hge).mp (hone.trans f.property.symm)
      exact hf (Subtype.ext (funext fun i => (h₁ i (Finset.mem_univ i)).symm))
    obtain ⟨i,hi⟩ := h0
    obtain ⟨a,rfl⟩ := torusMonomialInsert_remove f i hi
    rw [←torusInsert_elementary_eval,hz i,LinearMap.zero_apply]
  have hne : L (torusDetecting (m+1) (m+1) one)≠0 := by
    intro h
    have hL : L=0 := by
      refine torusDetecting_ext fun f => ?_
      rw [LinearMap.zero_apply]
      by_cases hf : f=one
      · rw [hf,h]
      · exact hoff f hf
    refine he₂ (LinearMap.ext fun y => ?_)
    obtain ⟨x,rfl⟩ := torusDiagonalClassifying_homology_surjective (m+1) (Nat.le_add_left 1 m) (2*(m+1)) y
    have h₁ := LinearMap.congr_fun hL x
    rwa [simplicialClassPullback_apply_homology] at h₁
  refine ⟨(L (torusDetecting (m+1) (m+1) one))⁻¹ • e,fun f => ?_⟩
  have h : simplicialClassPullback (torusDiagonalClassifying (m+1)) (2*(m+1))
      ((L (torusDetecting (m+1) (m+1) one))⁻¹ • e) (torusDetecting (m+1) (m+1) f)=
      (L (torusDetecting (m+1) (m+1) one))⁻¹ * L (torusDetecting (m+1) (m+1) f) := by
    change _=_*simplicialClassPullback (torusDiagonalClassifying (m+1)) (2*(m+1)) e (torusDetecting (m+1) (m+1) f)
    simp only [simplicialClassPullback_apply_homology,LinearMap.smul_apply,smul_eq_mul]
  rw [h]
  by_cases hf : f=one
  · subst hf
    rw [inv_mul_cancel₀ hne,ite_eq_left (fun _ => le_rfl)]
  · rw [hoff f hf,mul_zero,ite_eq_right]
    intro hle
    have h₁ := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := f.val) (g := fun _ => 1)
      (fun i _ => hle i)).mp (f.property.trans hone.symm)
    exact hf (Subtype.ext (funext fun i => h₁ i (Finset.mem_univ i)))

theorem exists_unitaryChern_lift (m d : ℕ) (hd : d ≤ m)
    (c : simplicialFreeCohomology (unitaryBundleClassifyingSimplicialSet m) (2*d))
    (hc : IsTorusElementary m d (simplicialClassPullback (torusDiagonalClassifying m) (2*d) c)) :
    ∃ c' : simplicialFreeCohomology (unitaryBundleClassifyingSimplicialSet (m+1)) (2*d),
      simplicialClassPullback (unitaryBundleClassifying_stabilize m) (2*d) c'=c ∧
      IsTorusElementary (m+1) d (simplicialClassPullback (torusDiagonalClassifying (m+1)) (2*d) c') := by
  have hbij : Function.Bijective (freeHomologyMap (unitaryBundleClassifying_stabilize m) (2*d)) := by
    rw [unitaryBundleClassifying_stabilize_eq]
    exact unitaryStabilize_homology_bijective m (2*d) (by omega)
  let E := LinearEquiv.ofBijective _ hbij
  have h : simplicialClassPullback (unitaryBundleClassifying_stabilize m) (2*d) (c ∘ₗ E.symm.toLinearMap)=c := by
    refine LinearMap.ext fun x => ?_
    rw [simplicialClassPullback_apply_homology]
    exact congrArg c (E.symm_apply_apply x)
  refine ⟨c ∘ₗ E.symm.toLinearMap,h,IsTorusElementary.of_insert (Nat.lt_succ_of_le hd) fun i => ?_⟩
  rw [torusInsert_unitaryClass,h]
  exact hc

theorem exists_unitaryChern (d : ℕ) (hd : 1≤d) :
    ∃ c : ∀ m, simplicialFreeCohomology (unitaryBundleClassifyingSimplicialSet m) (2*d),
      (∀ m, simplicialClassPullback (unitaryBundleClassifying_stabilize m) (2*d) (c (m+1))=c m) ∧
      ∀ m, IsTorusElementary m d (simplicialClassPullback (torusDiagonalClassifying m) (2*d) (c m)) := by
  obtain ⟨k,rfl⟩ : ∃ k, d=k+1 := ⟨d-1,by omega⟩
  let d := k+1
  let P (r : ℕ) := {c : simplicialFreeCohomology (unitaryBundleClassifyingSimplicialSet (d+r)) (2*d) //
    IsTorusElementary (d+r) d (simplicialClassPullback (torusDiagonalClassifying (d+r)) (2*d) c)}
  have step (r : ℕ) (c : P r) : ∃ c' : P (r+1),
      simplicialClassPullback (unitaryBundleClassifying_stabilize (d+r)) (2*d) c'.val=c.val := by
    obtain ⟨c',h₁,h₂⟩ := exists_unitaryChern_lift (d+r) d (Nat.le_add_right d r) c.val c.property
    exact ⟨⟨c',h₂⟩,h₁⟩
  choose next hnext using step
  obtain ⟨c₀,hc₀⟩ := exists_unitaryChern_bottom k
  let v : ∀ r, P r := fun r => Nat.rec (motive := P) ⟨c₀,hc₀⟩ next r
  let K := Functor.ofSequence unitaryBundleClassifying_stabilize
  have hle (m : ℕ) : m ≤ d+m := Nat.le_add_left m d
  let c (m : ℕ) := simplicialClassPullback (K.map (homOfLE (hle m))) (2*d) (v m).val
  have hcompat (m : ℕ) : simplicialClassPullback (unitaryBundleClassifying_stabilize m) (2*d) (c (m+1))=c m := by
    have h₁ : unitaryBundleClassifying_stabilize m ≫ K.map (homOfLE (hle (m+1)))=
        K.map (homOfLE (hle m)) ≫ unitaryBundleClassifying_stabilize (d+m) := by
      have hs (n : ℕ) : unitaryBundleClassifying_stabilize n=K.map (homOfLE (Nat.le_succ n)) :=
        (Functor.ofSequence_map_homOfLE_succ unitaryBundleClassifying_stabilize n).symm
      rw [hs m,hs (d+m)]
      exact (K.map_comp _ _).symm.trans ((congrArg K.map (Subsingleton.elim _ _)).trans (K.map_comp _ _))
    refine (simplicialClassPullback_comp _ _ _ _).trans ?_
    rw [h₁]
    exact (simplicialClassPullback_comp _ _ _ _).symm.trans (congrArg _ (hnext m (v m)))
  refine ⟨c,hcompat,fun m => ?_⟩
  have down (n : ℕ) (b : simplicialFreeCohomology (unitaryBundleClassifyingSimplicialSet (n+1)) (2*d))
      (hb : IsTorusElementary (n+1) d (simplicialClassPullback (torusDiagonalClassifying (n+1)) (2*d) b)) :
      IsTorusElementary n d (simplicialClassPullback (torusDiagonalClassifying n) (2*d)
        (simplicialClassPullback (unitaryBundleClassifying_stabilize n) (2*d) b)) := by
    rw [←torusInsert_unitaryClass n (2*d) (Fin.last n)]
    exact hb.insert (Fin.last n)
  have all (n : ℕ) (h : m ≤ n) (b : simplicialFreeCohomology (unitaryBundleClassifyingSimplicialSet n) (2*d))
      (hb : IsTorusElementary n d (simplicialClassPullback (torusDiagonalClassifying n) (2*d) b)) :
      IsTorusElementary m d (simplicialClassPullback (torusDiagonalClassifying m) (2*d)
        (simplicialClassPullback (K.map (homOfLE h)) (2*d) b)) := by
    induction n, h using Nat.le_induction with
    | base =>
      have h₀ : K.map (homOfLE (le_refl m))=𝟙 _ := K.map_id m
      have h₁ : simplicialClassPullback (K.map (homOfLE (le_refl m))) (2*d) b=b := by
        rw [h₀]
        refine LinearMap.ext fun x => ?_
        exact (simplicialClassPullback_apply_homology _ _ _ _).trans (congrArg b (freeHomologyMap_id_apply _ _ _))
      rw [h₁]
      exact hb
    | succ n h ih =>
      have h₁ : K.map (homOfLE (Nat.le_succ_of_le h))=K.map (homOfLE h) ≫ unitaryBundleClassifying_stabilize n := by
        have hs : unitaryBundleClassifying_stabilize n=K.map (homOfLE (Nat.le_succ n)) :=
          (Functor.ofSequence_map_homOfLE_succ unitaryBundleClassifying_stabilize n).symm
        rw [hs]
        exact K.map_comp _ _
      have h₂ : simplicialClassPullback (K.map (homOfLE (Nat.le_succ_of_le h))) (2*d) b=
          simplicialClassPullback (K.map (homOfLE h)) (2*d)
            (simplicialClassPullback (unitaryBundleClassifying_stabilize n) (2*d) b) := by
        rw [h₁]
        exact (simplicialClassPullback_comp _ _ _ _).symm
      rw [h₂]
      exact ih _ (down n b hb)
  exact all (d+m) (hle m) (v m).val (v m).property

end Novikov.PontryaginDef
